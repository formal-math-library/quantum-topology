import Canon.Lemmas.DefectTQFT.Gray.Blend
import Canon.Lemmas.DefectTQFT.Gray.FibreInverse
import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse

/-!
# Moving one coordinate of space

A piecewise affine function increasing in one coordinate gives a piecewise affine homeomorphism
of space that changes this coordinate alone.

## Main results

* `DefectTQFT.exists_axisHomeomorph`: moving one coordinate by an amount depending on the others.
* `DefectTQFT.marginNodes`: the six nodes of an axis around a core with margins.
-/

open Set Function

namespace DefectTQFT

variable {ι : Type*} [Fintype ι]

/-- A piecewise affine function that increases from `-∞` to `∞` in one coordinate defines a
piecewise affine homeomorphism changing that coordinate alone. -/
theorem exists_axisHomeomorph [DecidableEq ι] (i : ι) {f : ℝ × (ι → ℝ) → ℝ}
    (hf : IsPiecewiseAffine f) (hmono : ∀ q, StrictMono fun s => f (s, q))
    (hsurj : ∀ q, Surjective fun s => f (s, q)) (hindep : ∀ s q r, f (s, update q i r) = f (s, q)) :
    ∃ S : (ι → ℝ) ≃ₜ (ι → ℝ), IsPiecewiseAffine S ∧ IsPiecewiseAffine S.symm ∧
      ∀ q, S q = update q i (f (q i, q)) := by
  have hpa : ∀ g : ℝ × (ι → ℝ) → ℝ, IsPiecewiseAffine g →
      IsPiecewiseAffine fun q : ι → ℝ => update q i (g (q i, q)) := fun g hg =>
    IsPiecewiseAffine.pi fun j => by
      by_cases h : j = i
      · subst h
        simpa using hg.comp ((IsPiecewiseAffine.id.apply j).prodMk IsPiecewiseAffine.id)
      · simpa [h] using IsPiecewiseAffine.id.apply j
  have hinv := isPiecewiseAffine_fibreInverse hf hmono hsurj
  have hindep' : ∀ s q r, fibreInverse f (s, update q i r) = fibreInverse f (s, q) := fun s q r =>
    (hmono q).injective (by
      show f (fibreInverse f (s, update q i r), q) = f (fibreInverse f (s, q), q)
      rw [apply_fibreInverse hsurj, ← hindep _ q r, apply_fibreInverse hsurj])
  refine ⟨{ toFun := fun q => update q i (f (q i, q))
            invFun := fun q => update q i (fibreInverse f (q i, q))
            left_inv := fun q => ?_
            right_inv := fun q => ?_
            continuous_toFun := (hpa f hf).continuous
            continuous_invFun := (hpa _ hinv).continuous }, hpa f hf, hpa _ hinv, fun _ => rfl⟩
  · simp [hindep', fibreInverse_apply hmono]
  · simp [hindep, apply_fibreInverse hsurj]

/-- The nodes on one axis: the outer box, the hole and the core. -/
def marginNodes (L l a b u U : ℝ) : ℕ → ℝ
  | 0 => L
  | 1 => l
  | 2 => a
  | 3 => b
  | 4 => u
  | _ => U

end DefectTQFT
