/-
Signs of intersections in a symplectisation depend only on the orientation.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume

/-!
# Contact forms with one orientation

The volume forms of the symplectisations of two positive contact forms are positive multiples of
each other, so they give the same signs of intersections.

## Main results

* `EmbeddedContact.exists_volume_eq_mul`: the volume forms.
* `EmbeddedContact.intersectionSign_congr`: the signs of intersections.
-/

open Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- Contact forms with one orientation give volume forms that are positive multiples. -/
theorem exists_volume_eq_mul (hα : IsContactForm o α) (hα' : IsContactForm o α') (x : M) :
    ∃ r > 0, ∀ w, volume α' x w = r * volume α x w := by
  let e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
    (EuclideanSpace ℝ (Fin 3)) := Module.finBasis ℝ _
  have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let b := e.adjustToOrientation (o.toFun x)
  let b' (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := b (finCongr finrank_euclideanSpace_fin.symm i)
  let v : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := ![(1, 0), (0, b' 0), (0, b' 1), (0, b' 2)]
  have hv {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) :
      0 < volume α x v := by
    have h1 := hα.2 x b (e.orientation_adjustToOrientation (o.toFun x))
    have h2 : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![b' 0, b' 1, b' 2] := by
      funext i
      fin_cases i <;> rfl
    rw [volume_line]
    exact h1.trans_eq (congrArg (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x) h2)
  let f : Module.Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank ((volume_ne_zero_iff hα x).1 (hv hα).ne') (by simp)
  have hf : ⇑f = v := by simp [f]
  have h1 (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (w) :
      volume α x w = volume α x v * f.det w := by
    rw [← volumeForm_apply, ← volumeForm_apply, ← hf]
    exact congrArg (fun g : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => g w)
      ((volumeForm α x).toAlternatingMap.eq_smul_basis_det f)
  refine ⟨volume α' x v / volume α x v, div_pos (hv hα') (hv hα), fun w => ?_⟩
  rw [h1 α' w, h1 α w, ← mul_assoc, div_mul_cancel₀ _ (hv hα).ne']

/-- The signs of intersections depend only on the orientation. -/
theorem intersectionSign_congr {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] (hα : IsContactForm o α) (hα' : IsContactForm o α')
    (g : D → ℝ × M) (g' : D' → ℝ × M) (z : D) (w : D') :
    intersectionSign α' g g' z w = intersectionSign α g g' z w := by
  obtain ⟨r, hr, h⟩ := exists_volume_eq_mul hα hα' (g z).2
  rw [intersectionSign, intersectionSign, h, sign_mul, sign_pos hr, one_mul]

end EmbeddedContact
