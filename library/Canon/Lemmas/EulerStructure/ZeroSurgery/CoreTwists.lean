/-
Twists along the new core of the surgery along the great circle framed by zero.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Values

/-!
# Twists along the new core

In the surgery along the great circle framed by `0` the new tube is unique as a map, so the
degree on the meridian sphere does not depend on which copy of it is used, and a twist along any
copy raises the degree of a structure by one.

## Main results

* `Manifold3.ZeroSurgery.eq_of_isNewTube`: the new tube is unique.
* `Manifold3.ZeroSurgery.hasSphereDegree_mk_twist`: a twist raises the degree by one.
-/

open scoped Manifold ContDiff Topology
open Set Metric SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K K' : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {V : Knot.Tube K'}

/-- **The new tube is unique.** -/
theorem eq_of_isNewTube [T2Space M] (hT' : IsNewTube φ T') (hV : IsNewTube φ V) : V 0 = T' 0 := by
  funext p
  obtain ⟨t, w⟩ := p
  have key : ∀ w : ℂ, w ≠ 0 → V 0 (t, w) = T' 0 (t, w) := fun w hw => by
    obtain ⟨a, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    rw [hV, hT']
  exact congrFun ((((V.continuous 0).comp (continuous_const.prodMk continuous_id))).ext_on
    (dense_compl_singleton 0) ((T'.continuous 0).comp (continuous_const.prodMk continuous_id))
    key) w

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {u v G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The degree does not depend on the copy of the new tube. -/
theorem hasSphereDegree_iff_of_eq (he : V 0 = T' 0) {d : ℤ} :
    HasSphereDegree φ V 1 G d ↔ HasSphereDegree φ T' 1 G d := by
  have h : innerReading V G 1 = innerReading T' G 1 := by
    funext ζ
    simp only [innerReading, Knot.Tube.coords]
    congr 1
    exact congrArg (fun f : ℝ × ℂ → M =>
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (0, ((1 : ℝ) : ℂ) * ζ)).inverse
        (G (f (0, ((1 : ℝ) : ℂ) * ζ)))) he
  simp only [HasSphereDegree, h]

/-- **A twist along a copy of the new core raises the degree by one.** -/
theorem hasSphereDegree_mk_twist
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) (hT' : IsNewTube φ T')
    (hV : IsNewTube φ V) {hu : IsRelativeVectorField (𝓡 3) u}
    (hv : IsRelativeVectorField (𝓡 3) v) (htw : IsTwistOn univ V u v)
    {hG : IsRelativeVectorField (𝓡 3) G} (hmk : mk u hu = mk G hG) {d : ℤ}
    (hd : HasSphereDegree φ T' 1 G d) : HasSphereDegree φ T' 1 v (d + 1) := by
  have := hφ.1
  have he := eq_of_isNewTube hT' hV
  rw [← hasSphereDegree_iff_of_eq he] at hd ⊢
  exact hasSphereDegree_twist hφ hV hu hv htw (hd.congr hφ hV le_rfl (Quotient.exact hmk.symm) hG)

end Manifold3.ZeroSurgery
