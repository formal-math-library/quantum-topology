/-
The step of Kashiwara's grand loop, and the loop.
-/
import Canon.Lemmas.Crystal.Loop.StepLower
import Canon.Lemmas.Crystal.Loop.StepRaise
import Canon.Lemmas.Crystal.Loop.Orthonormal

/-!
# The grand loop

`LoopInv.succ`: the induction hypothesis of Kashiwara's grand loop at height `l` implies it at
height `l + 1`, by the steps `LoopInv.raiseStable_succ` (`A`), `LoopInv.raiseMonomial_succ` (`B`),
`LoopInv.lowerRaise_succ` (`N`) and `formOrthonormal_succ` (`O`).  Hence it holds at every height
(`loopInv`).
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

section Step

variable {l : ℕ}

/-- **The step of the grand loop**: the induction hypothesis at height `l` implies it at height
`l + 1`. -/
theorem LoopInv.succ (h : LoopInv C l) : LoopInv C (l + 1) := by
  have hA := h.raiseStable_succ
  have hB := h.raiseMonomial_succ hA
  have hN := h.lowerRaise_succ hA
  have hO := fun n : I → ℕ => formOrthonormal_succ (hA n) (hB n) (hN n) (h.formOrthonormal n)
    (fun i w hw hm => h.kashiwaraE_kashiwaraF_mono hw i hm)
  exact
    { stable := fun n ξ hξ i x hx hxξ => hA n i ξ hξ x ⟨hx, hxξ⟩
      raise_mono := fun n w hw i => hB n i w hw
      lower_raise := fun n w hw i he => hN n i w hw
        (fun hm => he ((hA n).kashiwaraE_mem_X_smul i (by rwa [degree_weight]) hm
          (mono_mem_weightSpace C n w))) he
      form_mem := fun n ξ hξ x hx hxξ y hy hyξ =>
        (hA n).formRegular ξ hξ x ⟨hx, hxξ⟩ y ⟨hy, hyξ⟩
      form_mono := fun n w w' hw hww' h1 h2 => hO n w w' hw hww' h1 h2 }

/-- **The grand loop**: the induction hypothesis holds at every height. -/
theorem loopInv (C : CartanDatum I) (l : ℕ) : LoopInv C l := by
  induction l with
  | zero => exact LoopInv.zero C
  | succ l ih => exact ih.succ

end Step

end IntegrableModule.RootForm

end QuantumGroup
