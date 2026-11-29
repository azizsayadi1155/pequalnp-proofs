import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72559

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 19]⟩], 23⟩

def okOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.and => true
  | PEqualNP.CircuitLowerBounds.GateOp.or => true
  | _ => false

def shapeB (C : PEqualNP.CircuitLowerBounds.Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : PEqualNP.CircuitLowerBounds.Circuit} (h : shapeB C = true) : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have hp := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨?_, hp.2⟩
  have h1 := hp.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [okOp]

theorem wit_ok : PEqualNP.MetaComplexity.Monotone2 wit := shapeB_sound (by decide +kernel)

theorem wit_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  decide +kernel

theorem wit_size : wit.size ≤ 16 := by decide +kernel

set_option maxRecDepth 200000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495586 (5 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72559

theorem PEqualNP.Outside.L_meta_72559 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495586 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72559.wit, PEqualNP.Outside.L_meta_72559.wit_ok, PEqualNP.Outside.L_meta_72559.wit_reads, PEqualNP.Outside.L_meta_72559.wit_size, PEqualNP.Outside.L_meta_72559.wit_rep⟩
