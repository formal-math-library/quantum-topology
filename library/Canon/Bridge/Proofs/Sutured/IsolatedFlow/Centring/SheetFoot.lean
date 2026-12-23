/-
The foot of a piece of a sheet on the diagram read on the middle surface of a completed flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Corners

/-!
# The sheet in the diagram

A piece of a surface in the open side, transverse to the field, which no orbit meets twice inside
the side and which lies off the orbits into the zeros of index one and out of those of index two,
is carried along the orbits onto an open piece of the diagram.  The traces of the discs go to the
circles, and the differential of the map undoes the frame of the diagram and forgets the field.

## Main definitions

* `Canon.Sutured.SideFlow.IsSection`: such a piece.
* `Canon.Sutured.FilledFlow.Reading.sheetFoot`: its map to the diagram.

## Main results

* `Canon.Sutured.FilledFlow.Reading.isOpenEmbedding_sheetFoot`
* `Canon.Sutured.FilledFlow.Reading.sheetFoot_mem_lower_iff`, `sheetFoot_mem_upper_iff`
* `Canon.Sutured.FilledFlow.Reading.mfderiv_back`
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A piece of a surface in the open side, transverse to the field, met at most once by each orbit
inside the side and off the orbits that end at a zero of index one or begin at one of index two. -/
structure SideFlow.IsSection {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
    (F : SideFlow o h s) (S : Set N) : Prop where
  pos : ∀ p ∈ S, 0 < h p
  notMem_stableIn : ∀ p ∈ S, ∀ i, p ∉ stableIn h F.field (F.low i)
  notMem_unstableIn : ∀ p ∈ S, ∀ j, p ∉ unstableIn h F.field (F.high j)
  transverse : ∀ p ∈ S, ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ f p = 0 ∧
    rateAlong F.field f p ≠ 0 ∧ ∀ᶠ x in 𝓝 p, f x = 0 → x ∈ S
  once : ∀ (c : ℝ → N) (t : ℝ), 0 < t →
    IsMIntegralCurveOn (I := 𝓡 3) c (fun y => F.field y) (Icc 0 t) →
      (∀ u ∈ Icc 0 t, 0 < h (c u)) → c 0 ∈ S → c t ∉ S

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s}

namespace FilledFlow

variable (G : FilledFlow K F) {S : Set M.carrier}

/-- Between two times inside the open side an orbit stays inside. -/
theorem pos_of_mem_Icc {x : M.carrier} {a b u : ℝ} (hu : u ∈ Icc a b)
    (ha : 0 < h (G.flow.flow a x)) (hb : 0 < h (G.flow.flow b x)) :
    0 < h (G.flow.flow u x) := by
  by_contra hle
  rcases le_total 0 (s (G.flow.flow u x)) with hs | hs
  · exact (G.nonpos_of_le hu.2 (not_lt.1 hle) hs).not_gt hb
  · exact (G.nonpos_of_ge hu.1 (not_lt.1 hle) hs).not_gt ha

/-- A section lies off both graphs. -/
theorem mem_range_of_section (hh : Continuous h) (hS : F.IsSection S) {p : M.carrier}
    (hp : p ∈ S) : p ∈ range G.middle.collar := by
  have hp0 := hS.pos p hp
  exact G.mem_range_collar_iff.2
    ⟨⟨fun e => (G.knot_outside 1).not_gt (e ▸ hp0),
        fun e => (G.knot_outside (-1)).not_gt (e ▸ hp0)⟩,
      fun i hi => hS.notMem_stableIn p hp i
        ((G.mem_stableIn_iff hh (F.low_zero i).1).2 ⟨hp0, hi⟩),
      fun j hj => hS.notMem_unstableIn p hp j
        ((G.mem_unstableIn_iff hh (F.high_zero j).1).2 ⟨hp0, hj⟩)⟩

/-- Of an orbit of the completed flow a section has at most one point. -/
theorem flow_notMem_section (hS : F.IsSection S) {p : M.carrier} (hp : p ∈ S) {t : ℝ}
    (ht : 0 < t) : G.flow.flow t p ∉ S := fun hq => by
  have hpos : ∀ u ∈ Icc 0 t, 0 < h (G.flow.flow u p) := fun u hu => G.pos_of_mem_Icc hu
    (by rw [G.flow.isFlow.map_zero]; exact hS.pos p hp) (hS.pos _ hq)
  refine hS.once (fun u => G.flow.flow u p) t ht (fun u hu => ?_) hpos ?_ hq
  · have hd := (G.flow.isFlow.isIntegralCurve p).isMIntegralCurveOn (Icc 0 t) u hu
    dsimp only at hd ⊢
    erw [G.field_eq _ (hpos u hu).le] at hd
    exact hd
  · rwa [G.flow.isFlow.map_zero]

namespace Reading

variable {G} {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- The point below depends smoothly on the point. -/
theorem contMDiffAt_back {x : M.carrier} (hx : x ∈ range G.middle.collar) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ R.back x :=
  R.foot.symm.contMDiff.contMDiffAt.comp x (contMDiffAt_fst.comp x
    (G.middle.contMDiffAt_coords hx))

/-- A piece that is a section goes along the orbits to the diagram. -/
def sheetFoot (hh : Continuous h) (hS : F.IsSection S) : C(S, D.Surface) where
  toFun p := R.back p
  continuous_toFun := continuous_iff_continuousAt.2 fun p =>
    (R.continuousAt_back (G.mem_range_of_section hh hS p.2)).comp continuousAt_subtype_val

variable (hh : Continuous h) (hS : F.IsSection S)
include hh hS

/-- The map is the point below. -/
@[simp]
theorem sheetFoot_apply (p : S) : R.sheetFoot hh hS p = R.back p := rfl

/-- Two points of a section do not lie over one point of the diagram. -/
theorem injective_sheetFoot : Injective (R.sheetFoot hh hS) := by
  intro p q hpq
  set a := (G.middle.coords (p : M.carrier)).2
  set b := (G.middle.coords (q : M.carrier)).2
  have hp := R.collar_back (G.mem_range_of_section hh hS p.2)
  have hq := R.collar_back (G.mem_range_of_section hh hS q.2)
  rw [← show R.back (p : M.carrier) = R.back (q : M.carrier) from hpq] at hq
  have e : G.flow.flow (b - a) (p : M.carrier) = q := by
    rw [← hp, G.middle.flow_collar, sub_add_cancel, hq]
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd (e.symm ▸ q.2) (G.flow_notMem_section hS p.2 (sub_pos.2 hab))
  · exact Subtype.ext (hp.symm.trans
      ((congrArg (fun u => G.middle.collar (R.foot (R.back (p : M.carrier)), u)) hab).trans hq))
  · refine absurd ?_ (G.flow_notMem_section hS q.2 (sub_pos.2 hab))
    rw [← e, ← G.flow.isFlow.map_add, sub_add_sub_cancel', sub_self, G.flow.isFlow.map_zero]
    exact p.2

/-- Near a point of a section the orbit of every nearby point of the diagram crosses it. -/
theorem nhds_le_map_sheetFoot (p : S) :
    𝓝 (R.sheetFoot hh hS p) ≤ map (R.sheetFoot hh hS) (𝓝 p) := by
  intro U hU
  rw [mem_map, mem_nhds_subtype] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨f, hf, hf0, ha, hfS⟩ := hS.transverse p p.2
  set a := rateAlong F.field f p
  have hpr := G.mem_range_of_section hh hS p.2
  set τ := (G.middle.coords (p : M.carrier)).2
  set y := R.back (p : M.carrier) with hy
  set c : D.Surface → ℝ → M.carrier := fun q t => G.middle.collar (R.foot q, t + τ)
  have hc : Continuous fun x : D.Surface × ℝ => c x.1 x.2 :=
    G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
      ((R.foot.continuous.comp continuous_fst).prodMk (continuous_snd.add continuous_const))
  have hcy : ∀ t, c y t = G.flow.flow t p := fun t => by
    conv_rhs => rw [← R.collar_back hpr, G.middle.flow_collar]
  have hg : HasDerivAt (fun t => f (G.flow.flow t p)) a 0 := by
    have h1 := (hf.mdifferentiable (by simp) (G.flow.flow 0 p)).hasMFDerivAt.comp 0
      (G.flow.isFlow.isIntegralCurve (p : M.carrier) 0)
    have hv : differential (𝓡 3) 𝓘(ℝ, ℝ) f (G.flow.flow 0 p)
        ((1 : ℝ) • G.flow.field (G.flow.flow 0 p)) = a := by
      rw [one_smul, G.flow.isFlow.map_zero, G.field_eq _ (hS.pos p p.2).le]
      rfl
    exact hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv
      (ContinuousLinearMap.ext_ring (hv.trans (one_smul ℝ a).symm)))
  obtain ⟨W, hWn, hW⟩ : ∃ W ∈ 𝓝 (p : M.carrier), ∀ x ∈ W, (f x = 0 → x ∈ S) ∧ x ∈ V :=
    ⟨_, inter_mem hfS hV, fun x hx => hx⟩
  have ht : Tendsto (fun t => G.flow.flow t p) (𝓝 0) (𝓝 (p : M.carrier)) :=
    (G.flow.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 _
      (G.flow.isFlow.map_zero _)
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < a * (t⁻¹ * f (G.flow.flow t p)) := by
    filter_upwards [((tendsto_const_nhds (x := a)).mul hg.tendsto_slope_zero).eventually
      (eventually_gt_nhds (mul_self_pos.2 ha))] with t h
    simpa [G.flow.isFlow.map_zero, hf0] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 hslope).and (ht.eventually (eventually_mem_nhds_iff.2 hWn)))
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ, 0 < δ ∧ δ < ε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩
  have hin : ∀ t ∈ Icc (-δ) δ, dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hsign : ∀ t ∈ Icc (-δ) δ, t ≠ 0 → 0 < a * (t⁻¹ * f (c y t)) := fun t ht h0 => by
    rw [hcy]
    exact (hball (hin t ht)).1 h0
  have hfc : ∀ t, ContinuousAt (fun q => f (c q t)) y := fun t =>
    (hf.continuous.comp (hc.comp (continuous_id.prodMk continuous_const))).continuousAt
  have hall : ∀ᶠ q in 𝓝 y, ∀ t ∈ Icc (-δ) δ, c q t ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact hc.continuousAt.eventually (show ∀ᶠ x in 𝓝 (c y t), x ∈ W by
      rw [hcy]
      exact (hball (hin t ht)).2)
  have hl : ∀ᶠ q in 𝓝 y, a * f (c q (-δ)) < 0 := by
    refine (continuousAt_const.mul (hfc (-δ))).eventually (eventually_lt_nhds ?_)
    have := hsign (-δ) ⟨le_rfl, by linarith⟩ (by linarith)
    rw [inv_neg, neg_mul, mul_neg, neg_pos, mul_left_comm] at this
    exact neg_of_mul_neg_right this (inv_pos.2 hδ).le
  have hr : ∀ᶠ q in 𝓝 y, 0 < a * f (c q δ) := by
    refine (continuousAt_const.mul (hfc δ)).eventually (eventually_gt_nhds ?_)
    have := hsign δ ⟨by linarith, le_rfl⟩ hδ.ne'
    rw [mul_left_comm] at this
    exact pos_of_mul_pos_right this (inv_pos.2 hδ).le
  show U ∈ 𝓝 y
  filter_upwards [hall, hl, hr] with q hq hql hqr
  obtain ⟨t, ht, ht0⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.2 (by linarith : -δ ≤ δ)) (right_mem_Icc.2 (by linarith : -δ ≤ δ))
    (continuous_const.mul (hf.continuous.comp
      (hc.comp (continuous_const.prodMk continuous_id)))).continuousOn
    (show (0 : ℝ) ∈ Icc (a * f (c q (-δ))) (a * f (c q δ)) from ⟨hql.le, hqr.le⟩)
  obtain ⟨htS, htV⟩ := hW _ (hq t ht)
  have hmem := htS ((mul_eq_zero.1 ht0).resolve_left ha)
  have hback : R.sheetFoot hh hS ⟨c q t, hmem⟩ = q := R.back_collar q _
  rw [← hback]
  exact hVU htV

/-- **A section is carried onto an open piece of the diagram.** -/
theorem isOpenEmbedding_sheetFoot : IsOpenEmbedding (R.sheetFoot hh hS) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (R.sheetFoot hh hS).continuous
    (R.injective_sheetFoot hh hS) (IsOpenMap.of_nhds_le (R.nhds_le_map_sheetFoot hh hS))

/-- Over a lower circle lie the points of the section on the disc out of its zero. -/
theorem sheetFoot_mem_lower_iff (p : S) (i : Fin D.d) :
    R.sheetFoot hh hS p ∈ range (D.lower i) ↔
      (p : M.carrier) ∈ unstableIn h F.field (F.low (R.lowIndex i)) := by
  rw [sheetFoot_apply, R.back_mem_lower_iff (G.mem_range_of_section hh hS p.2),
    G.mem_unstableIn_iff hh (F.low_zero _).1, and_iff_right (hS.pos p p.2)]

/-- Over an upper circle lie the points of the section on the disc into its zero. -/
theorem sheetFoot_mem_upper_iff (p : S) (j : Fin D.d) :
    R.sheetFoot hh hS p ∈ range (D.upper j) ↔
      (p : M.carrier) ∈ stableIn h F.field (F.high (R.highIndex j)) := by
  rw [sheetFoot_apply, R.back_mem_upper_iff (G.mem_range_of_section hh hS p.2),
    G.mem_stableIn_iff hh (F.high_zero _).1, and_iff_right (hS.pos p p.2)]

omit hh hS

/-- The differential of the point below undoes the frame of the diagram and forgets the field. -/
theorem mfderiv_back {x : M.carrier} (hx : x ∈ range G.middle.collar) (v : ℂ) (r : ℝ) :
    (differential (𝓡 3) 𝓘(ℝ, ℂ) R.back x)
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
        (R.foot (R.back x), (G.middle.coords x).2)
        (differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot (R.back x) v, r)) = v := by
  set P := R.back x
  set τ := (G.middle.coords x).2
  set Φ : D.Surface × ℝ → M.carrier := fun q => G.middle.collar (R.foot q.1, q.2)
  have hcx : Φ (P, τ) = x := R.collar_back hx
  have hb := ((R.contMDiffAt_back hx).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← hcx] at hb
  have hΦ : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) Φ (P, τ)
      ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (R.foot P, τ)).comp
        (((differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot P).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ))) :=
    ((G.middle.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt).comp
      ((P, τ) : D.Surface × ℝ)
      ((((R.foot.contMDiff.mdifferentiable (by simp)) P).hasMFDerivAt.comp
        ((P, τ) : D.Surface × ℝ)
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (P, τ))).prodMk
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (P, τ)))
  have hid : R.back ∘ Φ = Prod.fst := funext fun q => R.back_collar q.1 q.2
  have h1 := hb.comp ((P, τ) : D.Surface × ℝ) hΦ
  rw [hid, hcx] at h1
  exact DFunLike.congr_fun
    (h1.mfderiv.symm.trans (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (P, τ)).mfderiv) (v, r)

end Reading

end FilledFlow

end Canon.Sutured

end
