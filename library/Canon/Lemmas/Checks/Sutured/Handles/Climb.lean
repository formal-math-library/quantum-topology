/-
Fields on a compact 3-manifold along whose curves a height increases.
-/
import Canon.Lemmas.Checks.Sutured.Handles.StopTime
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.DiagramOfField.MaximalCurve

/-!
# Climbing fields

The field of a balanced diagram and its opposite have a height that increases along their curves.
So a curve goes on until the top, or for ever, and then it runs into a zero.

## Main definitions

* `Checks.Handles.IsClimb u g`: the height `g` increases along the curves of the field `u`.
* `Checks.Handles.RunsInto u x p`: the curve from `x` tends to `p`.

## Main results

* `Checks.Handles.IsClimb.reaches_or_endless`: the alternative, at every point.
* `Checks.Handles.IsClimb.eventually_reaches`: curves near a curve are as long.
* `Checks.Handles.isClimb_field`: the field of a balanced diagram.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {x y : M} {t : ℝ}

/-- The height `g` increases along the curves of the field `u`, whose zeros are finitely many
interior points, and reaches its extreme values `-1` and `1` on the boundary only. -/
structure IsClimb (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)
  continuous : Continuous g
  finite : {q | u q = 0}.Finite
  mem_interior : ∀ q, u q = 0 → q ∈ (𝓡∂ 3).interior M
  abs_le : ∀ q, |g q| ≤ 1
  abs_lt : ∀ q ∈ (𝓡∂ 3).interior M, |g q| < 1
  lt : ∀ x y t, 0 < t → CurveReaches u x t y → u x ≠ 0 → g x < g y
  interior_iff : ∀ x y t, CurveReaches u x t y → |g x| < 1 → |g y| < 1 →
    (x ∈ (𝓡∂ 3).interior M ↔ y ∈ (𝓡∂ 3).interior M)

/-- The curve of `u` from `x` tends to `p`. -/
def RunsInto (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (x p : M) : Prop :=
  ∃ c : ℝ → M, IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = x ∧ Tendsto c atTop (𝓝 p)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A height between those of two points of a curve is taken on the way. -/
theorem exists_level (hg : Continuous g) (ht : 0 ≤ t) (h : CurveReaches u x t y) {l : ℝ}
    (hl : l ∈ Icc (g x) (g y)) :
    ∃ z s, s ∈ Icc 0 t ∧ g z = l ∧ CurveReaches u x s z ∧ CurveReaches u z (t - s) y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  have hcc : ContinuousOn (g ∘ c) (Icc 0 t) := by
    rw [← uIcc_of_le ht]
    exact hg.comp_continuousOn hc.continuousOn
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc ht hcc hl
  have hs' : s ∈ uIcc 0 t := by rwa [uIcc_of_le ht]
  exact ⟨c s, s, hs, rfl,
    by simpa using CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hs',
    CurveReaches.of_curve hc ordConnected_uIcc hs' right_mem_uIcc⟩

variable [CompactSpace M] [T2Space M]

namespace IsClimb

variable (h : IsClimb u g)

include h

/-- A curve with a zero at its start is constant. -/
theorem eq_of_zero (h0 : u x = 0) (hxy : CurveReaches u x t y) : y = x :=
  hxy.eq h.smooth ⟨fun _ => x, (isMIntegralCurve_const h0).isMIntegralCurveOn _, rfl, rfl⟩

/-- The opposite field climbs with the opposite height. -/
protected theorem neg : IsClimb (fun q => -u q) fun q => -g q where
  smooth := by simpa using h.smooth.const_smul_section (a := (-1 : ℝ))
  continuous := h.continuous.neg
  finite := by simpa using h.finite
  mem_interior q hq := h.mem_interior q (neg_eq_zero.1 hq)
  abs_le q := (abs_neg _).trans_le (h.abs_le q)
  abs_lt q hq := (abs_neg _).trans_lt (h.abs_lt q hq)
  lt x y t ht hxy h0 := by
    have h1 : CurveReaches u x (-t) y := curveReaches_neg_iff.1 (by rwa [neg_neg])
    have h2 := h1.symm
    rw [neg_neg] at h2
    refine neg_lt_neg (h.lt y x t ht h2 fun hy => h0 ?_)
    rw [h.eq_of_zero hy h2, hy, neg_zero]
  interior_iff x y t hxy hx hy :=
    h.interior_iff x y (-t) (curveReaches_neg_iff.1 (by rwa [neg_neg])) (by rwa [abs_neg] at hx)
      (by rwa [abs_neg] at hy)

/-- Heights do not decrease. -/
theorem le (ht : 0 ≤ t) (hxy : CurveReaches u x t y) : g x ≤ g y := by
  by_cases h0 : u x = 0
  · rw [h.eq_of_zero h0 hxy]
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨c, -, rfl, rfl⟩ := hxy
    rfl
  · exact (h.lt x y t ht hxy h0).le

omit [CompactSpace M] [T2Space M] in
/-- At the top a curve ends. -/
theorem top (hx : g x = 1) (ht : 0 < t) : ¬ CurveReaches u x t y := fun hxy => by
  have h0 : u x ≠ 0 := fun h0 => (h.abs_lt x (h.mem_interior x h0)).ne (by rw [hx, abs_one])
  have := h.lt x y t ht hxy h0
  linarith [(_root_.abs_le.1 (h.abs_le y)).2]

/-- If starting points converge and the curves from them reach a closed set in bounded time, so
does the curve from the limit. -/
theorem exists_limit {ι : Type*} {l : Filter ι} [l.NeBot] {xs ys : ι → M} {ts : ι → ℝ} {b : ℝ}
    {F : Set M} (hF : IsClosed F) (hx : Tendsto xs l (𝓝 x)) (ht : ∀ᶠ i in l, ts i ∈ Icc 0 b)
    (hy : ∀ᶠ i in l, ys i ∈ F ∧ CurveReaches u (xs i) (ts i) (ys i)) :
    ∃ t ∈ Icc 0 b, ∃ y ∈ F, CurveReaches u x t y := by
  have hle := Ultrafilter.of_le l
  obtain ⟨s, hs, hts⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc 0 b)
    ((Ultrafilter.of l).map ts) (ht.filter_mono hle)
  have hy' := hy.filter_mono hle
  obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto h.smooth (hy'.mono fun i hi => hi.2)
    (hx.mono_left hle) (show Tendsto ts (Ultrafilter.of l : Filter ι) (𝓝 s) from hts)
  exact ⟨s, hs, z, hF.mem_of_tendsto hlim (hy'.mono fun i hi => hi.1), hz⟩

/-- **The alternative.**  The curve from a point reaches the top or goes on for ever. -/
theorem reaches_or_endless (x : M) :
    (∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x t y) ∨ ∀ r, 0 ≤ r → ∃ y, CurveReaches u x r y := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have key : ∀ y ∈ (𝓡∂ 3).interior M, (∃ t z, 0 ≤ t ∧ g z = 1 ∧ CurveReaches u y t z) ∨
      ∀ r, 0 ≤ r → ∃ z, CurveReaches u y r z := fun y hy => by
    by_cases h0 : u y = 0
    · exact Or.inr fun r _ => ⟨y, fun _ => y, (isMIntegralCurve_const h0).isMIntegralCurveOn _,
        rfl, rfl⟩
    rcases Sutured.exists_endless_or_mem_boundary h.smooth h.continuous h.finite
      (fun c a b hab hc h0 => h.lt _ _ _ (sub_pos.2 hab) (CurveReaches.of_curve hc ordConnected_Icc
        (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)) h0)
      (fun c a b hab hc ha hb => h.interior_iff _ _ _ (CurveReaches.of_curve hc ordConnected_Icc
        (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)) ha hb)
      h.abs_le hy (h.abs_lt y hy) h0 with ⟨c, p, hc, rfl, -⟩ | ⟨c, T, hT, hc, rfl, -, h1⟩
    · exact Or.inr fun r hr => ⟨c r, by
        simpa using CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)⟩
    · exact Or.inl ⟨T, c T, hT.le, h1, by
        simpa using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hT.le)
          (right_mem_Icc.2 hT.le)⟩
  refine or_iff_not_imp_right.2 fun hx => ?_
  push Not at hx
  obtain ⟨r, hr, hno⟩ := hx
  have hne : (𝓝[(𝓡∂ 3).interior M] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 ((𝓡∂ 3).dense_interior (M := M) x)
  -- near the point the curves are shorter than `r`, so they reach the top
  have hev : ∀ᶠ y in 𝓝[(𝓡∂ 3).interior M] x, ∃ t z, t ∈ Icc 0 r ∧ g z = 1 ∧
      CurveReaches u y t z := by
    have h1 : ∀ᶠ y in 𝓝[(𝓡∂ 3).interior M] x, ¬ ∃ z, CurveReaches u y r z := by
      by_contra hfr
      have hfr' : ∃ᶠ y in 𝓝[(𝓡∂ 3).interior M] x, ∃ z, CurveReaches u y r z := by
        simpa using hfr
      have hne' : (𝓝[(𝓡∂ 3).interior M] x ⊓ 𝓟 {y | ∃ z, CurveReaches u y r z}).NeBot :=
        frequently_mem_iff_neBot.1 hfr'
      choose! z hz using fun (y : M) (hy : ∃ z, CurveReaches u y r z) => hy
      obtain ⟨w, hw, -⟩ := exists_curveReaches_of_tendsto h.smooth
        (l := 𝓝[(𝓡∂ 3).interior M] x ⊓ 𝓟 {y | ∃ z, CurveReaches u y r z}) (qs := id) (ys := z)
        (ts := fun _ => r)
        (mem_inf_of_right (mem_principal.2 hz))
        (tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)) tendsto_const_nhds
      exact hno w hw
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyi
    obtain ⟨t, z, ht, hz, hyz⟩ := (key y hyi).resolve_right fun hall => hy (hall r hr)
    refine ⟨t, z, ⟨ht, le_of_not_gt fun hlt => hy ?_⟩, hz, hyz⟩
    obtain ⟨w, hw, -⟩ := exists_curveReaches_mid (s := r) hyz (by
      rw [uIcc_of_le ht]; exact ⟨hr, hlt.le⟩)
    exact ⟨w, hw⟩
  choose! T Z hT hZ using fun (y : M) (hy : ∃ t z, t ∈ Icc 0 r ∧ g z = 1 ∧ CurveReaches u y t z) =>
    hy
  obtain ⟨t, ht, z, hz, hxz⟩ := h.exists_limit (l := 𝓝[(𝓡∂ 3).interior M] x) (xs := id) (ys := Z)
    (isClosed_eq h.continuous continuous_const)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono fun y hy => hT y hy)
    (hev.mono fun y hy => hZ y hy)
  exact ⟨t, z, ht.1, hz, hxz⟩

/-- Curves near a curve that ends between the extreme heights are as long. -/
theorem eventually_reaches (hxy : CurveReaches u x t y) (hy : |g y| < 1) :
    ∀ᶠ x' in 𝓝 x, ∃ y', CurveReaches u x' t y' := by
  wlog ht : 0 ≤ t generalizing u g t
  · have := this h.neg (t := -t) (by simpa using hxy.neg) (by rwa [abs_neg]) (by linarith)
    simpa only [curveReaches_neg_iff] using this
  by_contra hfr
  have hne : (𝓝 x ⊓ 𝓟 {x' | ¬ ∃ y', CurveReaches u x' t y'}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hfr)
  have hno : ∀ᶠ x' in 𝓝 x ⊓ 𝓟 {x' | ¬ ∃ y', CurveReaches u x' t y'},
      ∃ r z, r ∈ Icc 0 t ∧ g z = 1 ∧ CurveReaches u x' r z := by
    refine mem_inf_of_right (mem_principal.2 fun x' hx' => ?_)
    obtain ⟨r, z, hr, hz, hx'z⟩ :=
      (h.reaches_or_endless x').resolve_right fun hall => hx' (hall t ht)
    refine ⟨r, z, ⟨hr, le_of_not_gt fun hlt => hx' ?_⟩, hz, hx'z⟩
    obtain ⟨w, hw, -⟩ := exists_curveReaches_mid (s := t) hx'z (by
      rw [uIcc_of_le hr]; exact ⟨ht, hlt.le⟩)
    exact ⟨w, hw⟩
  choose! T Z hT hZ using fun (y : M) (hy : ∃ r z, r ∈ Icc 0 t ∧ g z = 1 ∧ CurveReaches u y r z) =>
    hy
  obtain ⟨r, hr, z, hz, hxz⟩ := h.exists_limit (xs := id) (ys := Z)
    (isClosed_eq h.continuous continuous_const) (tendsto_id.mono_left inf_le_left)
    (hno.mono fun y hy => hT y hy) (hno.mono fun y hy => hZ y hy)
  have := h.le (sub_nonneg.2 hr.2) (curveReaches_between h.smooth hxz hxy)
  linarith [(_root_.abs_lt.1 hy).2, show g z = 1 from hz]

/-- An endless curve that is not constant runs into a zero higher up. -/
theorem exists_runsInto (hx : ∀ r, 0 ≤ r → ∃ y, CurveReaches u x r y) (h0 : u x ≠ 0) :
    ∃ p, u p = 0 ∧ g x < g p ∧ RunsInto u x p := by
  have : Nonempty M := ⟨x⟩
  choose! y hy using hx
  obtain ⟨c, hc, rfl, -⟩ := exists_endless_of_tendsto h.smooth (l := atTop) (qs := fun _ : ℝ => x)
    (ys := y) (ts := id) ((eventually_ge_atTop 0).mono fun r hr => hy r hr) tendsto_const_nhds
    tendsto_id
  obtain ⟨p, hp, hlt, hlim⟩ := Sutured.exists_tendsto_zero_of_strict h.smooth h.continuous h.finite
    (fun c a b hab hc h0 => h.lt _ _ _ (sub_pos.2 hab) (CurveReaches.of_curve hc ordConnected_Icc
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)) h0) hc h0
  exact ⟨p, hp, hlt, c, hc, rfl, hlim⟩

end IsClimb

/-- The field of a balanced diagram climbs with its height. -/
theorem isClimb_field {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o}
    (D : Sutured.BalancedDiagram γ) : IsClimb D.field D.height := by
  have hgl := D.isGradientLike
  have hT := D.tori_eq_empty
  have hcurve : ∀ {x y : M} {t : ℝ}, 0 ≤ t → CurveReaches D.field x t y →
      ∃ c : ℝ → M, IsMIntegralCurveOn c D.field (Icc 0 t) ∧ c 0 = x ∧ c t = y := fun ht h => by
    rwa [CurveReaches, uIcc_of_le ht] at h
  refine ⟨hgl.1, hgl.2.1.continuous, hgl.finite_zeros, fun q hq => ?_,
    fun q => abs_le.2 (hgl.2.2.2.2.2.2.1.1 q), fun q hq =>
      hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero) hq, fun x y t ht h h0 => ?_,
    fun x y t h hx hy => ?_⟩
  · rcases (hgl.2.2.2.1 q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hgl.2.2.2.2.1 i).1.1, (hgl.2.2.2.2.2.1 j).1.1]
  · obtain ⟨c, hc, rfl, rfl⟩ := hcurve ht.le h
    exact hgl.height_lt hT ht hc h0
  · rcases le_total 0 t with ht | ht
    · obtain ⟨c, hc, rfl, rfl⟩ := hcurve ht h
      exact hgl.mem_interior_iff_of_abs_lt hT ht hc hx hy
    · obtain ⟨c, hc, rfl, rfl⟩ := hcurve (neg_nonneg.2 ht) h.symm
      exact (hgl.mem_interior_iff_of_abs_lt hT (neg_nonneg.2 ht) hc hy hx).symm

end Checks.Handles

end
