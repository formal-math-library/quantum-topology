/-
Points where a holomorphic curve in a symplectisation is tangent to the direction of the line.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation

/-!
# Curves tangent to the direction of the line

Where the normal part of the translation vanishes, a holomorphic curve is tangent to the cylinder
over a trajectory of the Reeb field.

## Main results

* `EmbeddedContact.isVerticalAt_of_normalPart_eq_zero`
-/

open FarFloer.Taubes Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}

/-- **A curve is vertical** at a point where it is tangent to the direction of the line. -/
theorem isVerticalAt_of_normalPart_eq_zero (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hz : v.IsHolomorphicAt α J z)
    (h : normalPart α J v z (1, 0) = 0) : IsVerticalAt α v z := by
  have hS := isStableStructure_of_isContactForm hα hJ
  let x := (v.map z).2
  let D : ℂ →L[ℝ] ℝ × Space := curveDeriv v z
  let R : Space := reebVector α x
  obtain ⟨a, ha⟩ : ∃ a : ℂ, D a = (1, 0) := by
    rw [normalPart, sub_apply, sub_eq_zero, sum_apply] at h
    refine ⟨∑ h ∈ ({1, Complex.I} : Finset ℂ),
      ((metricForm α J x (D h) (D h))⁻¹ • metricForm α J x (D h)) (1, 0) • h, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun h _ => map_smul D _ h).trans h.symm
  have hb : D (Complex.I * a) = (0, R) := by
    refine (complexStructure_curveDeriv hS hz a).symm.trans ?_
    rw [show curveDeriv v z a = (1, 0) from ha]
    let L : Space →L[ℝ] Space := J x
    refine Prod.ext (show -contactCovector α x 0 = 0 by simp) (show (1 : ℝ) • R + L 0 = R from ?_)
    rw [map_zero, one_smul, add_zero]
  have ha0 : a ≠ 0 := by
    rintro rfl
    simpa using congrArg Prod.fst ha
  intro k w
  have hk : D k = (k / a).re • (1, 0) + (k / a).im • (0, R) := by
    rw [← ha, ← hb, ← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ ha0]
  rw [show v.projDeriv z k = (k / a).im • R from (congrArg Prod.snd hk).trans (by simp)]
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  have h2 : η ![R, w] = 0 := hS.extDeriv_field x w
  have h3 : η (Function.update ![R, w] 0 ((k / a).im • ![R, w] 0)) = 0 := by
    rw [η.map_update_smul, Function.update_eq_self, h2, smul_zero]
  refine (congrArg η (funext fun i => ?_)).trans h3
  fin_cases i <;> rfl

end EmbeddedContact
