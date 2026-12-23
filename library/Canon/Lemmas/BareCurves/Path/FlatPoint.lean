/-
The cotangent bundle of three-space in the resolved conifold.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.Geometry.Conifold.Transition
import Canon.Lemmas.FurtherProofs.SkeinCount.SpherePoint

/-!
# The cotangent bundle of three-space in the resolved conifold

The map `flatPoint` is the lift of stereographic projection to the cotangent bundles, followed by
the conifold transition.  It identifies the cotangent bundle of three-space, without its zero
section, with an open part of the resolved conifold.

## Main results

* `BareCurves.contDiffOn_flatPoint`, `BareCurves.injOn_flatPoint`,
  `BareCurves.image_flatPoint`, `BareCurves.range_fderiv_flatPoint`: the map is smooth and
  injective; its values and its differential.
* `BareCurves.level_flatPoint`, `BareCurves.flatPoint_smul`, `BareCurves.coneForm_flatPoint`: the
  level, the radial flow and the symplectic form.
-/

open ConifoldTransition Filter KnotContact Manifold Metric Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-! ### The lift of stereographic projection to the cotangent bundles -/

/-- The map of the cotangent bundles over stereographic projection. -/
private def lift (q : Phase) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (spherePoint q.1, ((1 + ‖q.1‖ ^ 2) / 2) ^ 2 • fderiv ℝ spherePoint q.1 q.2)

/-- The map is the lift, followed by the conifold transition. -/
private theorem flatPoint_eq (q : Phase) : flatPoint q = conifoldMap (lift q) :=
  rfl

/-- The lift is smooth. -/
private theorem contDiff_lift : ContDiff ℝ ∞ lift := by
  have h1 : ContDiff ℝ ∞ fun q : Phase => ((1 + ‖q.1‖ ^ 2) / 2) ^ 2 :=
    ((contDiff_const.add (contDiff_fst.norm_sq ℝ)).div_const 2).pow 2
  exact (contDiff_spherePoint.comp contDiff_fst).prodMk
    (h1.smul (((contDiff_spherePoint.fderiv_right (m := ∞) (by simp)).comp
      contDiff_fst).clm_apply contDiff_snd))

/-- The lift keeps the values of the covectors. -/
private theorem inner_lift (q : Phase) (v : Space) :
    ⟪(lift q).2, fderiv ℝ spherePoint q.1 v⟫ = ⟪q.2, v⟫ := by
  have h : 1 + ‖q.1‖ ^ 2 ≠ 0 := by positivity
  rw [lift, real_inner_smul_left, inner_fderiv_spherePoint]
  field_simp

/-- The length of the lift of a covector. -/
private theorem norm_lift (q : Phase) : ‖(lift q).2‖ = (1 + ‖q.1‖ ^ 2) / 2 * ‖q.2‖ := by
  have h : 1 + ‖q.1‖ ^ 2 ≠ 0 := by positivity
  have h1 := inner_fderiv_spherePoint q.1 q.2 q.2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [lift, norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The values of the lift are covectors of the sphere. -/
private theorem lift_mem (q : Phase) : lift q ∈ cotangentSphere := by
  refine ⟨norm_spherePoint _, ?_⟩
  have h := fderiv_mem_cotangentSphereTangent (f := fun x => (spherePoint x, 0)) (x := q.1)
    ((contDiff_spherePoint.prodMk contDiff_const).differentiable (by simp) _)
    (Eventually.of_forall fun x => ⟨norm_spherePoint x, inner_zero_right _⟩) q.2
  rw [DifferentiableAt.fderiv_prodMk (contDiff_spherePoint.differentiable (by simp) _)
    (differentiableAt_const _)] at h
  rw [lift, inner_smul_right]
  exact mul_eq_zero_of_right _ h.1

/-- The lift keeps the zero section. -/
private theorem lift_ne_zero {q : Phase} : (lift q).2 ≠ 0 ↔ q.2 ≠ 0 := by
  have h : 1 + ‖q.1‖ ^ 2 ≠ 0 := by positivity
  rw [← norm_ne_zero_iff, norm_lift, mul_ne_zero_iff, norm_ne_zero_iff]
  exact and_iff_right (div_ne_zero h two_ne_zero)

/-- The lift is injective. -/
private theorem injective_lift : Function.Injective lift := fun p q h => by
  have h1 : p.1 = q.1 := injective_spherePoint (congrArg Prod.fst h)
  refine Prod.ext h1 (ext_inner_right ℝ fun v => ?_)
  rw [← inner_lift, ← inner_lift, h, h1]

/-- The lift keeps the symplectic forms. -/
private theorem canonicalForm_lift (q u v : Phase) :
    canonicalForm (lift q) ![fderiv ℝ lift q u, fderiv ℝ lift q v] = phaseForm ![u, v] := by
  have hl := (contDiff_lift.differentiable (by simp) q).hasFDerivAt
  have hS := (contDiff_spherePoint.differentiable (by simp) q.1).hasFDerivAt
  have hS' := ((contDiff_spherePoint.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) q.1).hasFDerivAt
  have h1 : ∀ u, (fderiv ℝ lift q u).1 = fderiv ℝ spherePoint q.1 u.1 := fun u =>
    DFunLike.congr_fun (hl.fst.unique (hS.comp q hasFDerivAt_fst)) u
  have h2 : ∀ u w, ⟪(fderiv ℝ lift q u).2, fderiv ℝ spherePoint q.1 w⟫ =
      ⟪u.2, w⟫ - ⟪(lift q).2, fderiv ℝ (fderiv ℝ spherePoint) q.1 u.1 w⟫ := fun u w => by
    have h3 := hl.snd.inner ℝ ((hS'.comp q hasFDerivAt_fst).clm_apply (hasFDerivAt_const w q))
    have h4 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).inner ℝ (hasFDerivAt_const w q)
    have h5 := DFunLike.congr_fun (h3.unique (h4.congr_of_eventuallyEq
      (Eventually.of_forall fun q => inner_lift q w))) u
    simp at h5
    linarith
  have h3 := (contDiff_spherePoint.contDiffAt (x := q.1)).isSymmSndFDerivAt
    minSmoothness_two_le u.1 v.1
  rw [canonicalForm_apply, phaseForm_apply, liouvillePairing, h1, h1, h2, h2, h3]
  ring

/-- Every covector of the sphere at a value of stereographic projection is a value of the lift. -/
private theorem exists_lift_eq {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) {x : Space} (hx : spherePoint x = a.1) :
    ∃ q, lift q = a ∧ q.1 = x := by
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h0 : ∀ v, ⟪a.1, fderiv ℝ spherePoint x v⟫ = 0 := fun v => by
    have h := (lift_mem (x, v)).2
    rw [lift, inner_smul_right, hx, mul_eq_zero] at h
    exact h.resolve_left (by positivity)
  let L : ℝ × Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearMap.toSpanSingleton ℝ _ a.1).coprod (fderiv ℝ spherePoint x).toLinearMap
  have hL : ∀ t v, L (t, v) = t • a.1 + fderiv ℝ spherePoint x v := fun _ _ => rfl
  have hLa : ∀ t v, ⟪a.1, L (t, v)⟫ = t := fun t v => by
    rw [hL, inner_add_right, inner_smul_right, h0, real_inner_self_eq_norm_sq, ha.1]
    simp
  have hs : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      ((injective_iff_map_eq_zero L).2 ?_)
    rintro ⟨t, v⟩ h
    have ht := hLa t v
    rw [h, inner_zero_right] at ht
    subst ht
    have h1 := inner_fderiv_spherePoint x v v
    rw [hL, zero_smul, zero_add] at h
    rw [h, inner_zero_right, zero_eq_mul, inner_self_eq_zero] at h1
    rw [h1.resolve_left (by positivity), Prod.mk_zero_zero]
  obtain ⟨⟨t, v⟩, hv⟩ := hs a.2
  have ht := hLa t v
  rw [hv, ha.2] at ht
  subst ht
  refine ⟨(x, (((1 + ‖x‖ ^ 2) / 2) ^ 2)⁻¹ • v), Prod.ext hx ?_, rfl⟩
  rw [← hv, hL, zero_smul, zero_add, lift, map_smul, smul_inv_smul₀ (by positivity)]

/-! ### The cotangent bundle in the resolved conifold -/

/-- The map is smooth off the zero section. -/
theorem contDiffOn_flatPoint : ContDiffOn ℝ ∞ flatPoint {q | q.2 ≠ 0} := fun q hq =>
  ((contDiffAt_conifoldMap (lift_mem q) (lift_ne_zero.2 hq)).comp q
    contDiff_lift.contDiffAt).contDiffWithinAt

/-- The map is injective off the zero section. -/
theorem injOn_flatPoint : InjOn flatPoint {q | q.2 ≠ 0} := fun p hp q hq h =>
  injective_lift (injOn_conifoldMap ⟨lift_mem p, lift_ne_zero.2 hp⟩
    ⟨lift_mem q, lift_ne_zero.2 hq⟩ h)

/-- All points off the zero section and the fibre of one point of the sphere are values. -/
theorem image_flatPoint : flatPoint '' {q | q.2 ≠ 0} =
    {x | x ∈ resolvedConifold ∧ x.2 ≠ 0 ∧
      (conifoldInverse x).1 ≠ !₂[1, 0, 0, 0]} := by
  have hr := range_spherePoint
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h := conifoldMap_mem (lift_mem q) (lift_ne_zero.2 hq)
    refine ⟨h.1, fun h0 => h.2 ⟨h.1, h0⟩, ?_⟩
    rw [flatPoint_eq, conifoldInverse_conifoldMap (lift_mem q) (lift_ne_zero.2 hq)]
    exact (hr.le (mem_range_self q.1)).2
  · rintro ⟨hx, hx0, hx1⟩
    obtain ⟨h1, h2, h3⟩ := conifoldMap_conifoldInverse ⟨hx, fun h => hx0 h.2⟩
    obtain ⟨y, hy⟩ := hr.ge ⟨mem_sphere_zero_iff_norm.2 h1.1, hx1⟩
    obtain ⟨q, hq, -⟩ := exists_lift_eq h1 hy
    exact ⟨q, lift_ne_zero.1 (hq ▸ h2), by rw [flatPoint_eq, hq, h3]⟩

/-- The level of a covector `y` at `x` is `(1 + |x|²) |y|`. -/
theorem level_flatPoint {q : Phase} (hq : q.2 ≠ 0) :
    level (flatPoint q) = (1 + ‖q.1‖ ^ 2) * ‖q.2‖ := by
  rw [level, flatPoint_eq, sum_normSq_conifoldMap (lift_mem q) (lift_ne_zero.2 hq), norm_lift]
  ring

/-- The radial flow multiplies the covectors. -/
theorem flatPoint_smul (q : Phase) (s : ℝ) :
    flatPoint (q.1, Real.exp s • q.2) = conifoldFlow s (flatPoint q) := by
  rw [flatPoint_eq, flatPoint_eq, ← conifoldMap_liouvilleFlow]
  refine congrArg conifoldMap (Prod.ext rfl ?_)
  rw [lift, map_smul, smul_comm]
  rfl

/-- The differential of the map. -/
private theorem fderiv_flatPoint {q : Phase} (hq : q.2 ≠ 0) (v : Phase) :
    fderiv ℝ flatPoint q v = fderiv ℝ conifoldMap (lift q) (fderiv ℝ lift q v) :=
  DFunLike.congr_fun (fderiv_comp q ((contDiffAt_conifoldMap (lift_mem q)
    (lift_ne_zero.2 hq)).differentiableAt (by simp)) (contDiff_lift.differentiable (by simp) q)) v

/-- The differential of the lift. -/
private theorem fderiv_lift_mem (q v : Phase) :
    fderiv ℝ lift q v ∈ cotangentSphereTangent (lift q) :=
  fderiv_mem_cotangentSphereTangent (contDiff_lift.differentiable (by simp) q)
    (Eventually.of_forall lift_mem) v

/-- The map pulls the form of the cone back to the symplectic form of the cotangent bundle. -/
theorem coneForm_flatPoint {q : Phase} (hq : q.2 ≠ 0) (u v : Phase) :
    coneForm ![fderiv ℝ flatPoint q u, fderiv ℝ flatPoint q v] = phaseForm ![u, v] := by
  rw [fderiv_flatPoint hq, fderiv_flatPoint hq, ResolvedConifoldTest.coneForm_conifoldMap _ _ _
    (lift_mem q) (lift_ne_zero.2 hq) (fderiv_lift_mem q u) (fderiv_lift_mem q v),
    canonicalForm_lift]

/-- The differential is injective. -/
theorem injective_fderiv_flatPoint {q : Phase} (hq : q.2 ≠ 0) :
    Function.Injective (fderiv ℝ flatPoint q) :=
  (injective_iff_map_eq_zero _).2 fun u hu => phase.nondegenerate q u fun v => by
    have h := coneForm_flatPoint hq u v
    rw [hu, ResolvedConifoldTest.coneForm_apply] at h
    exact h.symm.trans (by simp)

/-- The tangent spaces of the resolved conifold are the ranges of the differential. -/
theorem range_fderiv_flatPoint {q : Phase} (hq : q.2 ≠ 0) :
    range (fderiv ℝ flatPoint q) = resolvedConifoldTangent (flatPoint q) := by
  have hm := conifoldMap_mem (lift_mem q) (lift_ne_zero.2 hq)
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    rw [fderiv_flatPoint hq]
    exact fderiv_conifoldMap_mem (lift_mem q) (lift_ne_zero.2 hq) (fderiv_lift_mem q v)
  obtain ⟨c, hc0, hc, hcv⟩ := (mem_resolvedConifoldTangent_iff_exists_curve hm.1 v).1 hv
  have h0 : (conifoldMap (lift q)).2 ≠ 0 := fun h => hm.2 ⟨hm.1, h⟩
  have hc' : ∀ᶠ t in 𝓝 0, c t ∈ resolvedConifold \ zeroSection := by
    filter_upwards [hc, hcv.continuousAt.snd.eventually_ne (hc0 ▸ h0)] with t h h'
    exact ⟨h, fun h'' => h' h''.2⟩
  have hi := ((contDiffAt_conifoldInverse h0).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcv hc0.symm
  have hw := fderiv_mem_cotangentSphereTangent hi.differentiableAt
    (hc'.mono fun t ht => (conifoldMap_conifoldInverse ht).1) 1
  have hi0 : (conifoldInverse ∘ c) 0 = lift q := by
    rw [Function.comp_apply, hc0, conifoldInverse_conifoldMap (lift_mem q) (lift_ne_zero.2 hq)]
  rw [fderiv_apply_one_eq_deriv, hi.deriv, hi0] at hw
  obtain ⟨u, hu⟩ := exists_eq_of_injective (by simp) (lift_mem q) (fun u v huv =>
    injective_fderiv_flatPoint hq (by rw [fderiv_flatPoint hq, fderiv_flatPoint hq, huv]))
    (fderiv_lift_mem q) hw
  have h := ((contDiffAt_conifoldMap (lift_mem q) (lift_ne_zero.2 hq)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi hi0.symm
  refine ⟨u, ?_⟩
  rw [fderiv_flatPoint hq, hu]
  exact h.unique (hcv.congr_of_eventuallyEq (hc'.mono fun t ht =>
    (conifoldMap_conifoldInverse ht).2.2))

end BareCurves
