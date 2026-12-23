/-
The gradient of the rounded profile under a reflection.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar

/-!
# The gradient under a reflection

* `Canon.StandardCollar.gradient_reverseAxis`: a reflection keeping the rounded profile of the
  standard handlebody turns its gradient.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.StandardCollar

open HandlebodyProfile RegularFunction

variable (g : ℕ)

/-- The gradient of the rounded profile turns with a reflection that keeps the profile. -/
theorem gradient_reverseAxis
    (hL : ∀ q, HandlebodyProfile.rounded g (reverseAxis 1 q) = HandlebodyProfile.rounded g q)
    (q : EuclideanSpace ℝ (Fin 3)) :
    gradient g (reverseAxis 1 q) = reverseAxis 1 (gradient g q) := by
  have h : fderiv ℝ (HandlebodyProfile.rounded g) q =
      (fderiv ℝ (HandlebodyProfile.rounded g) (reverseAxis 1 q)).comp
        (reverseAxis (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) := by
    rw [← (reverseAxis (1 : Fin 3)).comp_right_fderiv]
    exact congrArg (fun f => fderiv ℝ f q) (funext fun y => (hL y).symm)
  ext i
  rw [reverseAxis_apply, gradient, gradient]
  simp only [h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have e : reverseAxis (1 : Fin 3) (EuclideanSpace.single i 1) =
      (if i = 1 then (-1 : ℝ) else 1) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [reverseAxis_apply]; split_ifs <;> simp
    · split_ifs <;> simp [reverseAxis_apply, hj]
  rw [e, map_smul]
  split_ifs <;> simp

end Canon.StandardCollar
