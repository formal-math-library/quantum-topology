/-
Relative vector fields on the closed interval `[0, 1]` and on cylinders.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold.CylinderEnd
import Canon.Lemmas.Manifold.IntervalOverPoint

/-!
# Relative vector fields on the closed interval and on cylinders

The interval `[0, 1]` is a compact manifold with boundary its two end points.  In the preferred
chart at an end point the interval is read as a half-line issued from `0`, so a tangent vector
at an end point is directed out of the interval exactly when its coordinate is negative.  Read
in the real line through the inclusion of the interval, a vector directed outwards is negative
at `0` and positive at `1`; a continuous vector field directed outwards at both ends therefore
has a zero.  The unit field `∂/∂t`, in the direction of increasing `t`, has no zero and is
transverse to the boundary, but it is directed into the interval at `0`.

On a cylinder `N × [0, 1]` over a manifold `N` without boundary there is room to avoid the zero:
a relative vector field `w` of `N`, taken along the levels `N × {t}`, plus the field
`(2 t - 1) ∂/∂t` along the interval, is directed outwards along both ends `N × {0}` and
`N × {1}` and vanishes nowhere.

## Main definitions

* `SmoothEulerStructure.cylinderField w`: the vector field `(w, (2 t - 1) ∂/∂t)` of the cylinder
  `N × [0, 1]`.

## Main results

* `SmoothEulerStructure.isOutward_unitInterval_end_iff`: at an end point of `[0, 1]`, a tangent
  vector is directed outwards exactly when its coordinate in the preferred chart is negative.
* `SmoothEulerStructure.continuous_unitInterval_one`: the unit field `∂/∂t` of `[0, 1]` is
  continuous; `SmoothEulerStructure.isOutward_unitInterval_one` and
  `SmoothEulerStructure.isOutward_unitInterval_zero_neg`: it is directed outwards at `1`, and its
  opposite is directed outwards at `0`.
* `SmoothEulerStructure.not_isRelativeVectorField_unitInterval`: the interval `[0, 1]` has no
  relative vector field.
* `SmoothEulerStructure.mfderiv_subtypeVal_cylinderField`: read in the real line, the component of
  `cylinderField w` along the interval at `(x, t)` is `2 t - 1`, at the ends too.
* `SmoothEulerStructure.isRelativeVectorField_cylinderField`: for a relative vector field `w` of
  a manifold `N` without boundary, `cylinderField w` is a relative vector field of `N × [0, 1]`.
-/

open scoped Manifold Topology ContDiff
open Set

namespace SmoothEulerStructure

/-- At an end point of the interval `[0, 1]`, the tangent vector with coordinate `v` in the
preferred chart is directed out of the interval exactly when `v 0 < 0`: both charts read the
interval as a half-line issued from the end point. -/
theorem isOutward_unitInterval_end_iff {t : unitInterval} (ht : t = 0 ∨ t = 1)
    (v : EuclideanSpace ℝ (Fin 1)) : IsOutward (𝓡∂ 1) t v ↔ v 0 < 0 := by
  have h := Manifold.eventually_sub_smul_mem_interior_range_iff (0 : EuclideanHalfSpace 1) rfl v
  rw [Manifold.extChartAt_euclideanHalfSpace_self] at h
  unfold IsOutward
  rw [Manifold.extChartAt_unitInterval_end ht]
  exact h

/-- The unit vector field `∂/∂t` of the interval `[0, 1]`, in the direction of increasing `t`,
is a continuous section of the tangent bundle: it is the image of the constant field `1` of the
real line under the retraction of the line onto the interval. -/
theorem continuous_unitInterval_one :
    Continuous fun t : unitInterval =>
      (⟨t, 1⟩ : TangentBundle (𝓡∂ 1) unitInterval) := by
  have hc := ContMDiffOn.continuousOn_tangentMapWithin
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)) le_rfl
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hin : Continuous fun t : unitInterval =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((t : ℝ), (1 : ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  refine (hc.comp_continuous hin fun t => t.2).congr fun t => ?_
  refine Bundle.TotalSpace.ext (projIcc_val zero_le_one t) ?_
  change HEq (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (t : ℝ)
    (1 : TangentSpace 𝓘(ℝ) (t : ℝ))) (1 : TangentSpace (𝓡∂ 1) t)
  rw [mfderivWithin_projIcc_one t.2, projIcc_val]

/-- At the end point `1` of the interval `[0, 1]`, the unit vector `∂/∂t` is directed out of the
interval. -/
theorem isOutward_unitInterval_one :
    IsOutward (𝓡∂ 1) (1 : unitInterval) (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval)) := by
  refine (isOutward_unitInterval_end_iff (Or.inr rfl) _).2 ?_
  refine lt_of_eq_of_lt (IntervalOverPoint.one_tangent_coord 1) ?_
  simp [IntervalOverPoint.chartSign]

/-- At the end point `0` of the interval `[0, 1]`, the unit vector `∂/∂t` is directed into the
interval: its opposite is directed out of it. -/
theorem isOutward_unitInterval_zero_neg :
    IsOutward (𝓡∂ 1) (0 : unitInterval) (-(1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) := by
  refine (isOutward_unitInterval_end_iff (Or.inl rfl) _).2 ?_
  have h : WithLp.ofLp (-(1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) 0 =
      -WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval)) 0 := rfl
  refine lt_of_eq_of_lt (h.trans (congrArg Neg.neg (IntervalOverPoint.one_tangent_coord 0))) ?_
  simp [IntervalOverPoint.chartSign]

/-- The unit vector `∂/∂t` of the interval `[0, 1]` is not zero. -/
theorem unitInterval_one_ne_zero (t : unitInterval) : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
  intro h
  have h1 := IntervalOverPoint.one_tangent_coord t
  rw [h] at h1
  exact IntervalOverPoint.chartSign_ne_zero t h1.symm

/-- **The interval `[0, 1]` has no relative vector field.**  A continuous vector field directed
out of the interval at both end points is, read in the real line, negative at `0` and positive
at `1`, so it vanishes somewhere. -/
theorem not_isRelativeVectorField_unitInterval
    (u : ∀ t : unitInterval, TangentSpace (𝓡∂ 1) t) : ¬ IsRelativeVectorField (𝓡∂ 1) u := by
  rintro ⟨hc, hne, hout⟩
  let f : unitInterval → ℝ := fun t =>
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t (u t)
  have hfe : ∀ t, f t = IntervalOverPoint.chartSign t * WithLp.ofLp (u t) 0 := fun t =>
    IntervalOverPoint.mfderiv_subtypeVal t (u t)
  have hf : Continuous f :=
    (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      (contMDiff_subtypeVal_Icc.continuous_tangentMap
        (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)))).comp hc
  have hb : (𝓡∂ 1).boundary unitInterval = {0, 1} := boundary_Icc
  have h0 : f 0 < 0 := by
    have h := (isOutward_unitInterval_end_iff (Or.inl rfl) (u 0)).1 (hout 0 (by simp [hb]))
    rw [hfe]
    simpa [IntervalOverPoint.chartSign] using h
  have h1 : 0 < f 1 := by
    have h := (isOutward_unitInterval_end_iff (Or.inr rfl) (u 1)).1 (hout 1 (by simp [hb]))
    rw [hfe]
    simpa [IntervalOverPoint.chartSign] using h
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (0 : unitInterval))
    (mem_univ (1 : unitInterval)) hf.continuousOn (continuousOn_const (c := (0 : ℝ))) h0.le h1.le
  have ht' : IntervalOverPoint.chartSign t * WithLp.ofLp (u t) 0 = 0 := (hfe t).symm.trans ht
  refine hne t (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact (mul_eq_zero.1 ht').resolve_left (IntervalOverPoint.chartSign_ne_zero t)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The vector field of the cylinder `N × [0, 1]` whose value at `(x, t)` has the component
`w x` along `N` and the component `(2 t - 1) ∂/∂t` along the interval, where `∂/∂t` is the unit
tangent vector of the interval in the direction of increasing `t`.  Along the interval it is
directed towards `0` for `t < 1 / 2` and towards `1` for `t > 1 / 2`. -/
noncomputable def cylinderField (w : ∀ x : N, TangentSpace J x) (p : N × unitInterval) :
    TangentSpace (J.prod (𝓡∂ 1)) p :=
  ((w p.1, (2 * (p.2 : ℝ) - 1) • (1 : TangentSpace (𝓡∂ 1) p.2)) :
    TangentSpace J p.1 × TangentSpace (𝓡∂ 1) p.2)

/-- Read in the real line through the inclusion of the interval, the component of `cylinderField w`
along the interval at `(x, t)` is the number `2 t - 1`.  This holds also at the end `t = 1`, where
the preferred chart reverses the interval: the component `1` there is directed out of it. -/
theorem mfderiv_subtypeVal_cylinderField (w : ∀ x : N, TangentSpace J x) (p : N × unitInterval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p.2 (cylinderField w p).2 =
      (2 * (p.2 : ℝ) - 1 : ℝ) := by
  refine ((mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p.2).map_smul
    (2 * (p.2 : ℝ) - 1) (1 : TangentSpace (𝓡∂ 1) p.2)).trans ?_
  rw [mfderiv_subtypeVal_Icc_one]
  exact mul_one (2 * (p.2 : ℝ) - 1)

variable [IsManifold J 1 N]

/-- **A relative vector field on a cylinder.**  Let `w` be a relative vector field of a manifold
`N` without boundary.  On the cylinder `N × [0, 1]`, whose boundary is the union of the two ends
`N × {0}` and `N × {1}`, the field `(w, (2 t - 1) ∂/∂t)` is a relative vector field: it has no
zero because `w` has none, and along each end its component along the interval is the unit
vector directed out of the interval. -/
theorem isRelativeVectorField_cylinderField [J.Boundaryless] {w : ∀ x : N, TangentSpace J x}
    (hw : IsRelativeVectorField J w) :
    IsRelativeVectorField (J.prod (𝓡∂ 1)) (cylinderField w) := by
  refine ⟨?_, fun p h0 => hw.2.1 p.1 (congrArg Prod.fst h0), fun p hp => ?_⟩
  · have h2 : Continuous fun t : unitInterval =>
        (⟨t, (2 * (t : ℝ) - 1) • (1 : TangentSpace (𝓡∂ 1) t)⟩ :
          TangentBundle (𝓡∂ 1) unitInterval) := by
      have h := Manifold.continuous_tangent_smul_add_smul (p := fun t : unitInterval => t)
        (a := fun t : unitInterval => 2 * (t : ℝ) - 1) (b := fun _ => (0 : ℝ))
        continuous_unitInterval_one continuous_unitInterval_one (by fun_prop) continuous_const
      simpa using h
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((hw.1.comp continuous_fst).prodMk (h2.comp continuous_snd))
  · rw [boundary_product] at hp
    have ht : p.2 = 0 ∨ p.2 = 1 := hp.2
    have hneg : WithLp.ofLp ((2 * (p.2 : ℝ) - 1) • (1 : TangentSpace (𝓡∂ 1) p.2)) 0 < 0 := by
      have h1 := IntervalOverPoint.one_tangent_coord p.2
      have h3 : WithLp.ofLp ((2 * (p.2 : ℝ) - 1) • (1 : TangentSpace (𝓡∂ 1) p.2)) 0 =
          (2 * (p.2 : ℝ) - 1) * WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) p.2) 0 := rfl
      rw [h3, h1]
      rcases ht with h | h <;> simp [h, IntervalOverPoint.chartSign]
    have h := (isOutward_unitInterval_end_iff ht _).2 hneg
    unfold IsOutward at h ⊢
    rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq, J.range_eq_univ,
      interior_univ]
    filter_upwards [h] with s hs
    exact ⟨mem_univ _, hs⟩

end Cylinder

end SmoothEulerStructure
