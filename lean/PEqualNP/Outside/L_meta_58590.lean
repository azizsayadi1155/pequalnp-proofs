import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58590

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 15]⟩], 19⟩

def okOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.and => true
  | PEqualNP.CircuitLowerBounds.GateOp.or => true
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false

def shapeB (C : PEqualNP.CircuitLowerBounds.Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : PEqualNP.CircuitLowerBounds.Circuit} (h : shapeB C = true) : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  have hp := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨?_, hp.2⟩
  have h1 := hp.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [okOp]

theorem wit_ok : PEqualNP.MetaComplexity.FanInTwo wit := shapeB_sound (by decide +kernel)

theorem wit_size : wit.size ≤ 14 := by decide +kernel

set_option maxRecDepth 200000 in
theorem wit_rep : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343998 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58590

theorem PEqualNP.Outside.L_meta_58590 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343998 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58590.wit, PEqualNP.Outside.L_meta_58590.wit_ok, PEqualNP.Outside.L_meta_58590.wit_size,
    PEqualNP.Outside.L_meta_58590.wit_rep⟩
