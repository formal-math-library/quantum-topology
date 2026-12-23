/-
The stabilisers of the Maurer–Cartan connections on quotients of the three-sphere.
-/
import Canon.Gauge.Irreducible
import Canon.Gauge.GaugeEquivalence.Witnesses.MaurerCartan
import Canon.Lemmas.Gauge.CoverStabilizer
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# Stabilisers of the Maurer–Cartan connections on quotients of the three-sphere

For a finite group `G` of unit quaternions the Maurer–Cartan form of the three-sphere descends
to a flat `SU(2)`-connection on the orbit space, with holonomy the inclusion of `G` in `SU(2)`.
Its cohomology of degree zero is the space of matrices of `su(2)` commuting with `G`: it
vanishes, and the connection is irreducible, as soon as two elements of `G` do not commute, and
it has dimension three, and the connection is not irreducible, when `G` is contained in
`{1, -1}`.

## Main results

* `Gauge.MaurerCartan.eq_quotientForm_of_pullback`: the connection on the orbit space is
  determined by its pull-back to the sphere.
* `Gauge.MaurerCartan.subsingleton_twistedCohomology_zero_quotientForm`,
  `Gauge.MaurerCartan.isIrreducible_quotientForm`: for a group with two elements that do not
  commute.
* `Gauge.MaurerCartan.isIrreducible_quotientForm_binaryIcosahedral`: on the Poincaré homology
  sphere.
* `Gauge.MaurerCartan.finrank_twistedCohomology_zero_quotientForm`,
  `Gauge.MaurerCartan.not_isIrreducible_quotientForm`: for a group contained in `{1, -1}`.
* `Gauge.MaurerCartan.finrank_twistedCohomology_zero_quotientForm_signSubgroup`: on the real
  projective three-space.
-/

open Metric Matrix
open scoped Quaternion Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

/-- The generators `s` and `t` of the binary icosahedral group do not commute. -/
theorem BinaryIcosahedral.s_mul_t_ne : BinaryIcosahedral.s * BinaryIcosahedral.t ≠
    BinaryIcosahedral.t * BinaryIcosahedral.s := by
  have h1 : (BinaryIcosahedral.s : ℍ[ℝ]) * BinaryIcosahedral.t =
      BinaryIcosahedral.toQuat (BinaryIcosahedral.c8 0 0 (-1) 1 1 1 2 0) :=
    BinaryIcosahedral.toQuat_mul (by decide)
  have h2 : (BinaryIcosahedral.t : ℍ[ℝ]) * BinaryIcosahedral.s =
      BinaryIcosahedral.toQuat (BinaryIcosahedral.c8 0 0 1 1 2 0 (-1) 1) :=
    BinaryIcosahedral.toQuat_mul (by decide)
  intro h
  have h3 := congrArg (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) h
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, h1, h2] at h3
  exact absurd (BinaryIcosahedral.toQuat_injective h3) (by decide)

namespace Gauge.MaurerCartan

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The orbit projection of the three-sphere is smooth. -/
theorem contMDiff_mk : ContMDiff (𝓡 3) (𝓡 3) ∞ (SphereQuotient.mk G) :=
  (SphereQuotient.isLocalDiffeomorph_mk G).contMDiff.of_le le_top

/-- The gauge transformation `sphereGauge` has value `1` at the unit quaternion `1`. -/
theorem sphereGauge_one : sphereGauge 1 = 1 := by
  rw [sphereGauge_apply]
  simp

/-- A connection on the orbit space whose pull-back to the sphere is the Maurer–Cartan form
`x⁻¹ dx` is the connection `quotientForm G`. -/
theorem eq_quotientForm_of_pullback
    (A : Connection (𝓡 3) (SphereQuotient G) (specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (SphereQuotient.mk G x) ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v] =
        Quaternion.toMatrix (star (x : ℍ[ℝ]) *
          mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    A = quotientForm G := by
  refine Connection.ext_apply fun q w => ?_
  obtain ⟨x, rfl⟩ := SphereQuotient.mk_surjective G q
  obtain ⟨v, rfl⟩ := (((SphereQuotient.isLocalDiffeomorph_mk G) x).mfderivToContinuousLinearEquiv
    (by simp)).surjective w
  exact (hA x v).trans ((form_apply x v).symm.trans (form_apply_eq G x v))

/-- If two elements of the finite group `G` of unit quaternions do not commute, the cohomology
of degree zero of the Maurer–Cartan connection on the orbit space vanishes. -/
theorem subsingleton_twistedCohomology_zero_quotientForm {g h : sphere (0 : ℍ[ℝ]) 1}
    (hg : g ∈ G) (hh : h ∈ G) (hne : g * h ≠ h * g) :
    Subsingleton ((quotientForm G).twistedCohomology 0) := by
  refine Connection.subsingleton_twistedCohomology_zero_of_cover (contMDiff_mk G)
    (SphereQuotient.mk_surjective G) (form_apply_eq G) sphereGauge carries_trivial_form
    (x₁ := 1) (y₁ := g) (x₂ := 1) (y₂ := h)
    ((SphereQuotient.mk_eq_mk_iff G).mpr ⟨g, hg, (mul_one g).symm⟩)
    ((SphereQuotient.mk_eq_mk_iff G).mpr ⟨h, hh, (mul_one h).symm⟩) ?_
  rw [sphereGauge_one, Ring.inverse_one, mul_one, mul_one, sphereGauge_apply, sphereGauge_apply,
    ← map_mul, ← map_mul]
  intro hc
  refine hne (Subtype.ext ?_)
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul]
  exact Quaternion.toMatrix_injective hc

/-- If two elements of the finite group `G` of unit quaternions do not commute, the
Maurer–Cartan connection on the orbit space is irreducible. -/
theorem isIrreducible_quotientForm {g h : sphere (0 : ℍ[ℝ]) 1}
    (hg : g ∈ G) (hh : h ∈ G) (hne : g * h ≠ h * g) : (quotientForm G).IsIrreducible :=
  (Connection.isIrreducible_su2_iff_subsingleton (quotientForm G)).2
    (subsingleton_twistedCohomology_zero_quotientForm G hg hh hne)

/-- If the finite group `G` of unit quaternions is contained in `{1, -1}`, the cohomology of
degree zero of the Maurer–Cartan connection on the orbit space has dimension three. -/
theorem finrank_twistedCohomology_zero_quotientForm (hG : ∀ g ∈ G, g = 1 ∨ g = -1) :
    Module.finrank ℝ ((quotientForm G).twistedCohomology 0) = 3 := by
  refine Connection.finrank_twistedCohomology_zero_of_cover (n := ω) le_top
    (SphereQuotient.isLocalDiffeomorph_mk G) (SphereQuotient.mk_surjective G)
    (form_apply_eq G) sphereGauge carries_trivial_form fun x y hxy => ?_
  obtain ⟨g, hg, rfl⟩ := (SphereQuotient.mk_eq_mk_iff G).mp hxy
  rw [sphereGauge_mul, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_of_mem_specialUnitaryGroup (sphereGauge.mem' x)), mul_one]
  rcases hG g hg with rfl | rfl
  · exact Or.inl sphereGauge_one
  · refine Or.inr ?_
    rw [sphereGauge_apply]
    simp

/-- If the finite group `G` of unit quaternions is contained in `{1, -1}`, the Maurer–Cartan
connection on the orbit space is not irreducible. -/
theorem not_isIrreducible_quotientForm (hG : ∀ g ∈ G, g = 1 ∨ g = -1) :
    ¬ (quotientForm G).IsIrreducible := fun h => by
  have hs := (Connection.isIrreducible_su2_iff_subsingleton (quotientForm G)).1 h
  have h3 := finrank_twistedCohomology_zero_quotientForm G hG
  rw [Module.finrank_zero_of_subsingleton] at h3
  exact absurd h3 (by norm_num)

/-- On the Poincaré homology sphere, the orbit space of the binary icosahedral group, the
cohomology of degree zero of the Maurer–Cartan connection vanishes. -/
theorem subsingleton_twistedCohomology_zero_quotientForm_binaryIcosahedral :
    Subsingleton ((quotientForm Quaternion.binaryIcosahedral).twistedCohomology 0) :=
  subsingleton_twistedCohomology_zero_quotientForm _ Quaternion.s_mem_binaryIcosahedral
    Quaternion.t_mem_binaryIcosahedral BinaryIcosahedral.s_mul_t_ne

/-- On the Poincaré homology sphere, the orbit space of the binary icosahedral group, the
Maurer–Cartan connection is irreducible. -/
theorem isIrreducible_quotientForm_binaryIcosahedral :
    (quotientForm Quaternion.binaryIcosahedral).IsIrreducible :=
  isIrreducible_quotientForm _ Quaternion.s_mem_binaryIcosahedral
    Quaternion.t_mem_binaryIcosahedral BinaryIcosahedral.s_mul_t_ne

/-- On the real projective three-space, the orbit space of the group `{1, -1}`, the cohomology
of degree zero of the Maurer–Cartan connection has dimension three. -/
theorem finrank_twistedCohomology_zero_quotientForm_signSubgroup :
    Module.finrank ℝ ((quotientForm Quaternion.signSubgroup).twistedCohomology 0) = 3 :=
  finrank_twistedCohomology_zero_quotientForm _ fun _ hg => Quaternion.mem_signSubgroup_iff.1 hg

/-- On the real projective three-space, the orbit space of the group `{1, -1}`, the
Maurer–Cartan connection is not irreducible. -/
theorem not_isIrreducible_quotientForm_signSubgroup :
    ¬ (quotientForm Quaternion.signSubgroup).IsIrreducible :=
  not_isIrreducible_quotientForm _ fun _ hg => Quaternion.mem_signSubgroup_iff.1 hg

end Gauge.MaurerCartan

end
