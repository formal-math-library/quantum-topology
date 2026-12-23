/-
Tests for the normalised LMO invariant of a rational homology sphere.
-/
import Canon.LMO.NormalizedInvariant
import Canon.LMO.ZInvariant.Sanity
import Canon.Manifold3.RationalHomologySphere.Sanity

/-!
# Tests for the normalised LMO invariant

* The 3-sphere has the value `1`; on manifolds whose first homology has order one the values are
  those of the series of Le, Murakami and Ohtsuki.
* A value and the order of the first homology determine the normalised value: it exists, it
  begins with the empty graph, and different normalised values come from different values.
* The lens space `L(4, 1)` has a normalised value with degree one part a quarter of that of its
  series: `θ/32`.
* No normalised value off rational homology spheres: none for the empty manifold.
-/

noncomputable section

namespace LMO

namespace NormalizedInvariantSanity

open scoped Manifold

open Jacobi Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Property. Only rational homology spheres have a normalised value. -/
theorem not_isNormalizedValue_of_not (M : BordismB.ClosedOrientedManifold 3)
    (h : ¬ IsRationalHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ) :
    ¬ IsNormalizedValue M z := fun hz => h hz.1

/-- Property. From every value `w` of a rational homology sphere exactly one series is obtained
whose terms, multiplied by the powers of the order of the first homology, are those of `w`, and
it is a normalised value. -/
theorem existsUnique_of_isValue (M : BordismB.ClosedOrientedManifold 3)
    (h : IsRationalHomologySphere (𝓡 3) M.carrier) (w : Space.Completed ℂ) (hw : IsValue M w) :
    (∃! z : Space.Completed ℂ, ∀ d : ℕ,
      GradedCompletion.component (Space.degreePart ℂ) d z =
        ((firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
          GradedCompletion.component (Space.degreePart ℂ) d w) ∧
      ∃ z : Space.Completed ℂ, IsNormalizedValue M z ∧ ∀ d : ℕ,
        GradedCompletion.component (Space.degreePart ℂ) d z =
          ((firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
            GradedCompletion.component (Space.degreePart ℂ) d w := by
  have hne : (firstHomologyOrder M.carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (RationalHomologySphereSanity.firstHomologyOrder_pos h).ne'
  let z : Space.Completed ℂ :=
    ⟨PowerSeries.mk fun d => ((firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
      PowerSeries.coeff d (w : PowerSeries (Space ℂ Empty)), fun d => by
        rw [PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (w.2 d)⟩
  have hz : ∀ d : ℕ, GradedCompletion.component (Space.degreePart ℂ) d z =
      ((firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
        GradedCompletion.component (Space.degreePart ℂ) d w := fun d => by
    change PowerSeries.coeff d (z : PowerSeries (Space ℂ Empty)) =
      ((firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
        PowerSeries.coeff d (w : PowerSeries (Space ℂ Empty))
    simp only [z, PowerSeries.coeff_mk]
  refine ⟨⟨z, hz, fun z' hz' => Subtype.ext (PowerSeries.ext fun d => ?_)⟩, z,
    ⟨h, w, hw, fun d => ?_⟩, hz⟩
  · exact (hz' d).trans (hz d).symm
  · change PowerSeries.coeff d (w : PowerSeries (Space ℂ Empty)) =
      (firstHomologyOrder M.carrier : ℂ) ^ d • PowerSeries.coeff d (z : PowerSeries (Space ℂ Empty))
    simp only [z, PowerSeries.coeff_mk, smul_smul, mul_inv_cancel₀ (pow_ne_zero d hne), one_smul]

/-- Property. A rational homology sphere has a normalised value exactly when it has a value. -/
theorem exists_isNormalizedValue_iff (M : BordismB.ClosedOrientedManifold 3)
    (h : IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃ z, IsNormalizedValue M z) ↔ ∃ w, IsValue M w :=
  ⟨fun ⟨_, _, w, hw, _⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ =>
    let ⟨z, hz, _⟩ := (existsUnique_of_isValue M h w hw).2
    ⟨z, hz⟩⟩

/-- Property. If a manifold has only one value it has at most one normalised value. -/
theorem eq_of_isValue_unique (M : BordismB.ClosedOrientedManifold 3)
    (hu : ∀ w w', IsValue M w → IsValue M w' → w = w') {z z' : Space.Completed ℂ}
    (hz : IsNormalizedValue M z) (hz' : IsNormalizedValue M z') : z = z' := by
  obtain ⟨h, w, hw, e⟩ := hz
  obtain ⟨-, w', hw', e'⟩ := hz'
  obtain rfl := hu w w' hw hw'
  have hne : (firstHomologyOrder M.carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (RationalHomologySphereSanity.firstHomologyOrder_pos h).ne'
  exact Subtype.ext (PowerSeries.ext fun d =>
    smul_right_injective _ (pow_ne_zero d hne) ((e d).symm.trans (e' d)))

/-- Property. Every normalised value begins with the empty graph. -/
theorem component_zero_of_isNormalizedValue :
    ∀ (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ),
      IsNormalizedValue M z → GradedCompletion.component (Space.degreePart ℂ) 0 z = 1 := by
  rintro M z ⟨-, w, hw, e⟩
  have h0 := e 0
  rw [pow_zero, one_smul] at h0
  exact h0.symm.trans (ZInvariantSanity.component_zero_of_isValue M w hw)

/-- Non-example. The zero series is a normalised value of no manifold. -/
theorem not_isNormalizedValue_zero (M : BordismB.ClosedOrientedManifold 3) :
    ¬ IsNormalizedValue M 0 := by
  intro h
  have h0 := component_zero_of_isNormalizedValue M 0 h
  rw [map_zero] at h0
  exact Space.TruncationSanity.one_ne_zero_test ℂ h0.symm

/-- Property. If the first homology has order one, the normalised values are the values of the
series of Le, Murakami and Ohtsuki. -/
theorem isNormalizedValue_iff_isValue (M : BordismB.ClosedOrientedManifold 3)
    (h : IsRationalHomologySphere (𝓡 3) M.carrier) (h1 : firstHomologyOrder M.carrier = 1)
    (z : Space.Completed ℂ) : IsNormalizedValue M z ↔ IsValue M z := by
  constructor
  · rintro ⟨-, w, hw, e⟩
    obtain rfl : w = z := Subtype.ext (PowerSeries.ext fun d => by simpa [h1] using e d)
    exact hw
  · exact fun hw => ⟨h, z, hw, fun d => by simp [h1]⟩

/-- Value. The 3-sphere with its standard orientation has the value `1`. -/
theorem isNormalizedValue_sphere_one : IsNormalizedValue UniversalSanity.sphere 1 :=
  (isNormalizedValue_iff_isValue UniversalSanity.sphere
    RationalHomologySphereSanity.isRationalHomologySphere_sphere.1
    RationalHomologySphereSanity.isRationalHomologySphere_sphere.2 1).2
    ZInvariantSanity.isValue_sphere_one

/-- The first homology of the lens space `L(4, 1)` has order four. -/
theorem firstHomologyOrder_lensFour :
    IsRationalHomologySphere (𝓡 3) ZInvariantSanity.lensFour.carrier ∧
      firstHomologyOrder ZInvariantSanity.lensFour.carrier = 4 := by
  obtain ⟨h, hcard⟩ :=
    RationalHomologySphereSanity.isRationalHomologySphere_sphereQuotient Quaternion.quarterSubgroup
  refine ⟨h, hcard.trans ?_⟩
  have hc : IsCyclic Quaternion.quarterSubgroup := by
    unfold Quaternion.quarterSubgroup
    infer_instance
  let _ : CommGroup Quaternion.quarterSubgroup := IsCyclic.commGroup
  exact (Nat.card_congr
    (Abelianization.equivOfComm (H := Quaternion.quarterSubgroup)).symm.toEquiv).trans
      Quaternion.card_quarterSubgroup

/-- Value. The lens space `L(4, 1)` with the orientation of the 3-sphere has a normalised value
with the terms `1` of degree zero and `θ/32` of degree one. -/
theorem exists_isNormalizedValue_lensFour :
    ∃ z : Space.Completed ℂ, IsNormalizedValue ZInvariantSanity.lensFour z ∧
      GradedCompletion.component (Space.degreePart ℂ) 0 z = 1 ∧
      GradedCompletion.component (Space.degreePart ℂ) 1 z =
        (1 / 32 : ℂ) • Diagram.theta.cls ℂ := by
  obtain ⟨h, h4⟩ := firstHomologyOrder_lensFour
  obtain ⟨hw, hw1⟩ := ZInvariantSanity.isValue_lensFour
  obtain ⟨z, hz, e⟩ := (existsUnique_of_isValue _ h _ hw).2
  refine ⟨z, hz, component_zero_of_isNormalizedValue _ z hz, ?_⟩
  rw [e 1, hw1, h4, smul_smul]
  norm_num

/-- Non-example. The empty manifold has no normalised value. -/
theorem not_isNormalizedValue_empty :
    ∀ z : Space.Completed ℂ,
      ¬ IsNormalizedValue (BordismB.ClosedOrientedManifold.empty 3) z := fun z => by
  rintro ⟨-, w, hw, -⟩
  exact ZInvariantSanity.not_isValue_empty w hw

end NormalizedInvariantSanity

end LMO

end
