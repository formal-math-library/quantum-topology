/-
The product of a list of two forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial

/-!
# The product of a list of two forms

It is their wedge product.
-/

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of two forms as one form. -/
theorem wedgeForm_two {a b : ℕ}
    (f : V [⋀^Fin a]→L[ℝ] ℝ) (g : V [⋀^Fin b]→L[ℝ] ℝ) :
    wedgeForm (a + b) [(⟨a, f⟩ : HomForm V), ⟨b, g⟩] = Manifold.wedgeAt f g := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [wedgeForm_apply, wedgeValue_cons_wedgeForm (⟨a, f⟩ : HomForm V) [⟨b, g⟩]
    (M := b) (by simp [degreeSum]) rfl]
  refine congrArg₂ (fun x y => Manifold.wedgeAt f x y)
    (ContinuousAlternatingMap.ext fun u => ?_) rfl
  rw [wedgeForm_apply, wedgeValue_singleton_apply]

end BVBFV
