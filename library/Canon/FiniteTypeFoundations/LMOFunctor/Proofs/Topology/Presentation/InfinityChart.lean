/-
The ball around the point at infinity of the three-sphere.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The chart at infinity

The opposite of inverse stereographic projection is a chart around the point at infinity.  It
sends `0` there and `-x / |x|²` to the point `x` of space, so a ray to the origin in it is a ray
to infinity in space.

## Main results

* `FiniteTypeFoundations.isLocalDiffeomorph_neg_toSphereThree`
* `FiniteTypeFoundations.neg_toSphereThree_inversion`
* `FiniteTypeFoundations.neg_toSphereThree_smul_mem`: the segments to `0` from points outside the
  cube stay outside the cube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The opposite of inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_neg_toSphereThree :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : Space => -Canon.toSphereThree y := fun y =>
  let e : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree :=
    ⟨Equiv.neg _, contMDiff_neg_sphere, contMDiff_neg_sphere⟩
  (Canon.isLocalDiffeomorphAt_toSphereThree y).comp (K := 𝓡 3) (P := Canon.SphereThree)
    (e.isLocalDiffeomorph _)

/-- The chart at infinity is injective. -/
theorem injective_neg_toSphereThree :
    Function.Injective fun y : Space => -Canon.toSphereThree y :=
  neg_injective.comp Canon.toSphereThree_injective

/-- The chart at infinity sends the origin to infinity. -/
theorem neg_toSphereThree_zero :
    -Canon.toSphereThree (0 : Space) = Canon.SphereThree.northPole := by
  ext i
  fin_cases i <;>
    simp [Canon.toSphereThree, Canon.SphereThree.northPole, Canon.SphereThree.mk', Canon.sqLength]

/-- The chart at infinity sends `-x / |x|²` to `x`. -/
theorem neg_toSphereThree_inversion {x : Space} (hx : x ≠ 0) :
    -Canon.toSphereThree (-((‖x‖ ^ 2)⁻¹ • x)) = Canon.toSphereThree x := by
  have hn : Canon.sqLength x = ‖x‖ ^ 2 := by
    simp [Canon.sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have hp := (Canon.sqLength_add_one_pos x).ne'
  have hsq : Canon.sqLength (-((‖x‖ ^ 2)⁻¹ • x)) = (Canon.sqLength x)⁻¹ := by
    rw [← hn] at h0 ⊢
    simp only [Canon.sqLength, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    field_simp
  rw [hn] at hp
  ext i
  fin_cases i <;> simp [Canon.toSphereThree, Canon.SphereThree.mk', hsq, hn] <;> field_simp <;>
    ring

/-- A segment to the origin in the chart at infinity from a point outside the cube stays outside
the cube. -/
theorem neg_toSphereThree_smul_mem {x : Space} (hx : x ∉ openCube) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) :
    -Canon.toSphereThree (μ • -((‖x‖ ^ 2)⁻¹ • x)) ∈ (Canon.toSphereThree '' openCube)ᶜ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [openCube])
  rcases hμ.1.eq_or_lt with rfl | hpos
  · rw [zero_smul, neg_toSphereThree_zero]
    exact fun ⟨z, _, e⟩ => Canon.toSphereThree_ne_northPole z e
  · have e : μ • -((‖x‖ ^ 2)⁻¹ • x) = -((‖μ⁻¹ • x‖ ^ 2)⁻¹ • (μ⁻¹ • x)) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), smul_smul, smul_neg, smul_smul]
      congr 2
      field_simp
    rw [e, neg_toSphereThree_inversion (smul_ne_zero (inv_ne_zero hpos.ne') hx0)]
    rintro ⟨z, hz, hzx⟩
    obtain rfl := Canon.toSphereThree_injective hzx
    have h1 : ∀ i, |(μ⁻¹ • x) i| < 1 → |x i| < 1 := fun i hi => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos] at hi
      exact (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hpos).2 hμ.2)).trans_lt hi
    exact hx ⟨h1 0 hz.1, h1 1 hz.2.1, h1 2 hz.2.2⟩

end FiniteTypeFoundations

end
