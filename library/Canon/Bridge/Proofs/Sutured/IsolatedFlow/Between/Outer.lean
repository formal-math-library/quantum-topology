/-
The flow outside a thin cut, glued to that of the cut and cut off outside the side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Glued
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.NoReturn

/-!
# The flow outside a thin cut

For a thin cut and a narrow slab the band of the slab lies outside the cut.  The field between the
edges glues to the flow of the cut in a collar off the band, so that the level still increases at
its zeros between the edges; switched off outside the side, no orbit that has left the side comes
back to it, and none that has left the cut comes back to the cut.

## Main results

* `Canon.Sutured.IsEdgeFlow.cut_neg_after`
* `Canon.Sutured.IsGluedFlow.congr_side`
* `Canon.Sutured.BetweenData.exists_outerFlow`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {h s h₀ s₀ u : N → ℝ}

/-- **An orbit that leaves the cut does not come back.**  When a level with the sign of the cut on
its edge increases at its zeros between the edges and orbit segments with both ends in the side
lie in it, an orbit from a point of the edge of the cut where it leaves stays outside the cut. -/
theorem IsEdgeFlow.cut_neg_after {X : N → E3} {ψ : ℝ → N → N} (hE : IsEdgeFlow h₀ s₀ X ψ)
    (hside : ∀ x, 0 ≤ h₀ x → 0 < h x)
    (hseg : ∀ (x : N) (a b : ℝ), 0 ≤ h (ψ a x) → 0 ≤ h (ψ b x) →
      ∀ t ∈ Icc a b, 0 ≤ h (ψ t x))
    (hu : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) u)
    (hu₀ : ∀ y, h₀ y = 0 → (0 < u y ↔ 0 < s₀ y) ∧ (u y = 0 ↔ s₀ y = 0))
    (hlev : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong X u y) {x : N} (hx : h₀ x = 0)
    (hsx : 0 < s₀ x) {t : ℝ} (ht : 0 < t) : h₀ (ψ t x) < 0 := by
  by_contra! hpos
  have hhx : 0 < h x := hside x hx.ge
  have hin : ∀ w ∈ Icc 0 t, 0 ≤ h (ψ w x) :=
    hseg x 0 t (by rw [hE.isFlow.map_zero]; exact hhx.le) (hside _ hpos).le
  have hev : ∀ w ∈ Icc 0 t, h₀ (ψ w x) ≤ 0 ∧ 0 ≤ u (ψ w x) := fun w hw =>
    hE.level_forward hu hu₀ hlev hx.le ((hu₀ x hx).1.2 hsx).le hw.1
      fun v hv => hin v ⟨hv.1, hv.2.trans hw.2⟩
  have h0 : h₀ (ψ t x) = 0 := le_antisymm (hev t ⟨ht.le, le_rfl⟩).1 hpos
  obtain ⟨c, -, hr⟩ := hE.rate_edge
  rcases (hev t ⟨ht.le, le_rfl⟩).2.lt_or_eq with hup | hu0
  · -- there it would have to be inside just before
    have hrate : rateAlong X h₀ (ψ t x) < 0 := by
      rw [(hr _ h0).2, neg_lt_zero]
      exact mul_pos (hr _ h0).1 ((hu₀ _ h0).1.1 hup)
    obtain ⟨r, hr1, hr2⟩ := ((((hE.hasDerivAt_height x t).tendsto_slope_zero_left).eventually
      (gt_mem_nhds hrate)).and (Ioo_mem_nhdsLT (neg_lt_zero.2 ht))).exists
    rw [h0, sub_zero, smul_eq_mul] at hr1
    nlinarith [(hev (t + r) ⟨by linarith [hr2.1], by linarith [hr2.2]⟩).1, inv_lt_zero.2 hr2.2]
  · -- there the level would have to be negative just before
    obtain ⟨r, hr1, hr2⟩ := ((((hE.isFlow.hasDerivAt_comp hu x t).tendsto_slope_zero_left).eventually
      (lt_mem_nhds (hlev _ (hside _ hpos).le h0.le hu0.symm))).and
        (Ioo_mem_nhdsLT (neg_lt_zero.2 ht))).exists
    rw [← hu0, sub_zero, smul_eq_mul] at hr1
    nlinarith [(hev (t + r) ⟨by linarith [hr2.1], by linarith [hr2.2]⟩).2, inv_lt_zero.2 hr2.2]

variable {o : Manifold.Orientation (𝓡 3) N} {F₀ : SideFlow o h₀ s₀} {ι : Type} {pl ph : ι → N}
  {Z Z' : N → E3} {H : N → ℝ}

/-- A field that is the glued one on the side is glued as well. -/
theorem IsGluedFlow.congr_side (hG : IsGluedFlow F₀ h s pl ph Z H) (hh : Continuous h)
    (hZ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 3) N))
    (heq : ∀ x, 0 ≤ h x → Z' x = Z x) : IsGluedFlow F₀ h s pl ph Z' H := by
  have hev : ∀ x, 0 < h x → ∀ᶠ y in 𝓝 x, Z' y = Z y := fun x hx => by
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact heq y hy.le
  have hr : ∀ (v : N → ℝ) x, 0 ≤ h x → rateAlong Z' v x = rateAlong Z v x := fun v x hx => by
    rw [rateAlong, rateAlong, heq x hx]
  obtain ⟨c, hc, hcZ⟩ := hG.rate_edge
  exact
    { hG with
      contMDiff_field := hZ'
      field_eq := fun x hx => (heq x (hG.side x hx).le).trans (hG.field_eq x hx)
      low_child := fun i => ⟨(hG.low_child i).1.congr (hev _ (hG.side _ (F₀.low_zero i).1.le)),
        (hG.low_child i).2⟩
      high_child := fun j => ⟨(hG.high_child j).1.congr (hev _ (hG.side _ (F₀.high_zero j).1.le)),
        (hG.high_child j).2⟩
      low_outside := fun k =>
        ⟨(hG.low_outside k).1, (hG.low_outside k).2.1,
          (hG.low_outside k).2.2.1.congr (hev _ (hG.low_outside k).2.1),
          (hG.low_outside k).2.2.2⟩
      high_outside := fun k =>
        ⟨(hG.high_outside k).1, (hG.high_outside k).2.1,
          (hG.high_outside k).2.2.1.congr (hev _ (hG.high_outside k).2.1),
          (hG.high_outside k).2.2.2⟩
      zeros := fun x hx hx₀ h0 => hG.zeros x hx hx₀ (by rwa [← heq x hx])
      increases := fun x hx h0 => by rw [hr H x hx]; exact hG.increases x hx (by rwa [← heq x hx])
      rate_edge := ⟨c, hc, fun x hx => by rw [hr h x hx.ge]; exact hcZ x hx⟩
      rate_sign := fun x hx hsx => by rw [hr s x hx.ge]; exact hG.rate_sign x hx hsx }

namespace BetweenData

variable {φ : N → ℂ} (B : BetweenData h s φ)

include B in
/-- The band of the slab of width `r` lies outside a cut that is wide for it. -/
theorem band_outside {ε r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 8) (hC : 16 * r * C < ε) {x : N}
    (hx : 0 ≤ h x) (hxC : h x ≤ C) (ha : Real.cos (slabAngle r 4) ≤ (φ x).re) :
    Complex.normSq (φ x - 1) * h x - ε < 0 := by
  have hb0 : 0 ≤ slabAngle r 4 := by
    have : (0 : ℝ) ≤ Real.arctan (r * 4 / 2) := Real.arctan_nonneg.2 (by positivity)
    rw [slabAngle]; linarith
  have hb : slabAngle r 4 ≤ 4 * r := by
    have h1 : Real.arctan (r * 4 / 2) ≤ r * 4 / 2 := by
      conv_rhs => rw [← Real.tan_arctan (r * 4 / 2)]
      exact Real.le_tan (Real.arctan_nonneg.2 (by positivity)) (Real.arctan_lt_pi_div_two _)
    rw [slabAngle]; linarith
  have hg : Complex.normSq (φ x - 1) ≤ 16 * r ^ 2 := by
    rw [B.gauge_eq hx]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := slabAngle r 4),
      pow_le_pow_left₀ hb0 hb 2]
  have h2 : Complex.normSq (φ x - 1) * h x ≤ 16 * r ^ 2 * C :=
    mul_le_mul hg hxC hx (by positivity)
  have hC0 : 0 ≤ C := hx.trans hxC
  nlinarith [mul_le_mul_of_nonneg_right (show r ^ 2 ≤ r by nlinarith) hC0]

/-- **The flow outside a thin cut.**  Between the edges the field of the slab glues to the flow of
the cut in any collar off the band, keeping the level increasing at its zeros, and, switched off
outside the side, brings no orbit back to the side or to the cut. -/
theorem exists_outerFlow [CompactSpace N] [T2Space N] (hh : Chartwise.IsCompactSide h) {ε r : ℝ}
    (hε : 0 < ε) (hr : r ≠ 0) {f : N → ℝ} (hb : B.IsBetweenHeight ε r f)
    (hh₀ : Chartwise.IsCompactSide fun x => Complex.normSq (φ x - 1) * h x - ε)
    (F₀ : SideFlow o (fun x => Complex.normSq (φ x - 1) * h x - ε)
      fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im)
    (hband : ∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re →
      Complex.normSq (φ x - 1) * h x - ε < 0)
    [Finite ι] (hlow : ∀ k, Complex.normSq (φ (pl k) - 1) * h (pl k) - ε < 0 ∧ 0 < h (pl k) ∧
      IsLinearZero (B.field r) (pl k) 1 ∧ f (pl k) < 0)
    (hhigh : ∀ k, Complex.normSq (φ (ph k) - 1) * h (ph k) - ε < 0 ∧ 0 < h (ph k) ∧
      IsLinearZero (B.field r) (ph k) 2 ∧ 0 < f (ph k))
    (hinj : Injective (Sum.elim pl ph))
    (hzeros : ∀ x ∈ B.between ε, B.field r x = 0 → x ∈ range pl ∪ range ph)
    (hslab : ∀ x ∈ B.between ε, x ∈ B.slabZeros r → B.field r x = 0)
    {U₀ : Set N} (hU₀ : IsOpen U₀)
    (hhU₀ : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → x ∈ U₀) :
    ∃ (Z : N → E3) (H : N → ℝ) (ψ : ℝ → N → N) (δ : ℝ),
      IsGluedFlow F₀ h s pl ph Z H ∧ IsEdgeFlow h s Z ψ ∧
      IsEdgeFlow (fun x => Complex.normSq (φ x - 1) * h x - ε)
        (fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im) Z ψ ∧
      (∀ (x : N) (a b : ℝ), 0 ≤ h (ψ a x) → 0 ≤ h (ψ b x) → ∀ t ∈ Icc a b, 0 ≤ h (ψ t x)) ∧
      (∀ x ∈ B.between ε, B.level r x = 0 → 0 < rateAlong Z (B.level r) x) ∧
      (∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re → Z x = B.field r x) ∧
      0 < δ ∧ (∀ x, |Complex.normSq (φ x - 1) * h x - ε| ≤ δ → x ∈ U₀) ∧
      (∀ x, 0 ≤ h x → Complex.normSq (φ x - 1) * h x - ε ≤ -δ → Z x = B.field r x) ∧
      ∀ x, 0 ≤ h x → ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • F₀.field x + (1 - w) • B.field r x := by
  let g₀ : N → ℝ := fun x => Complex.normSq (φ x - 1) * h x - ε
  let t₀ : N → ℝ := fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp B.contMDiff_map
  have ht₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t₀ :=
    (B.contMDiff_gauge.mul B.contMDiff_sign).sub (B.contMDiff_height.mul him)
  have hside : ∀ x, 0 ≤ g₀ x → 0 < h x := fun x (hx : 0 ≤ Complex.normSq (φ x - 1) * h x - ε) =>
    pos_of_mul_pos_right (by linarith) (Complex.normSq_nonneg _)
  have hmem : ∀ x, 0 ≤ h x → g₀ x ≤ 0 → x ∈ B.between ε := fun x hx hx₀ =>
    ⟨hx, sub_nonpos.1 hx₀⟩
  have hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, B.field r x⟩ : TangentBundle (𝓡 3) N) :=
    B.contMDiff_base.add_section
      (((SlabAngle.contDiff_speedShift hr).contMDiff.comp B.contMDiff_map).smul_section
        B.contMDiff_across)
  obtain ⟨Ul, hUl, hhUl, hlevel⟩ := B.exists_nhds_level hb hr hε F₀.contMDiff_field F₀.rate_sign
  set A := {x | 0 ≤ h x} ∩ {x | Real.cos (slabAngle r 4) ≤ (φ x).re}
  have hA : IsClosed A := (isClosed_le continuous_const hh.contMDiff.continuous).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp B.contMDiff_map.continuous))
  obtain ⟨M, δ, Z, H, hG, -, hδ, hδU, hout, hconv⟩ := F₀.exists_isGluedFlow hh₀ ht₀
    hh.contMDiff.continuous hside hW hb.contMDiff hb.cut_rate (fun x hx => (hb.cut_sign x hx).1)
    (fun x hx => ⟨(hb.cut_sign x hx).2.1, (hb.cut_sign x hx).2.2.1⟩)
    ⟨fun _ => 1, continuous_const, fun x hx => ⟨one_pos, by rw [(hb.edge x hx).1, one_mul]⟩⟩
    (fun x hx hsx => (hb.edge x hx).2.1 hsx)
    (fun x hx => ⟨(hb.edge x hx).2.2.1, (hb.edge x hx).2.2.2.1⟩) hlow hhigh hinj
    (fun x hx hx₀ h0 => hzeros x (hmem x hx hx₀) h0)
    (fun x hx hx₀ hne => hb.increases x (hmem x hx hx₀) fun hm => hne (hslab x (hmem x hx hx₀) hm))
    ((hUl.inter hA.isOpen_compl).inter hU₀)
    (fun x hx => ⟨⟨hhUl x hx, fun hm => (hband x hm.1 hm.2).ne hx⟩, hhU₀ x hx⟩)
  obtain ⟨Z', hZ', heq, hcut⟩ := exists_outsideCutoff hh.contMDiff B.contMDiff_sign
    hG.contMDiff_field hG.rate_sign
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hZ'
  have hG' := hG.congr_side hh.contMDiff.continuous hZ' heq
  have hE : IsEdgeFlow h s Z' ψ :=
    ⟨hh, B.contMDiff_sign, hψ, hZ', hG'.rate_edge, hG'.rate_sign⟩
  have hr₀ : ∀ (v : N → ℝ) x, g₀ x = 0 → rateAlong Z' v x = rateAlong F₀.field v x :=
    fun v x hx => by rw [rateAlong, rateAlong, hG'.field_eq x hx.ge]
  obtain ⟨c, hc, hcF⟩ := F₀.rate_edge
  have hE₀ : IsEdgeFlow g₀ t₀ Z' ψ :=
    ⟨hh₀, ht₀, hψ, hZ', ⟨c, hc, fun x hx => by rw [hr₀ g₀ x hx]; exact hcF x hx⟩,
      fun x hx hsx => by rw [hr₀ t₀ x hx]; exact F₀.rate_sign x hx hsx⟩
  have hZW : ∀ x, 0 ≤ h x → g₀ x ≤ -δ → Z' x = B.field r x := fun x hx hx₀ =>
    (heq x hx).trans (hout x hx₀).1
  refine ⟨Z', H, ψ, δ, hG', hE, hE₀, fun x a b ha hb' t ht => hE.segment_nonneg hcut ha hb' ht,
    fun x hx h0 => ?_, fun x hx ha => hZW x hx ?_, hδ, fun x hx => (hδU x hx).2, hZW,
    fun x hx => by rw [heq x hx]; exact hconv x⟩
  · have hinc := hb.level_increases x hx h0
    rcases le_or_gt (g₀ x) (-δ) with hd | hd
    · rw [rateAlong, hZW x hx.1 hd]
      exact hinc
    have hxU := hlevel x (hδU x (abs_le.2 ⟨hd.le,
      by have h1 : g₀ x ≤ 0 := sub_nonpos.2 hx.2
         linarith⟩)).1.1 h0
    obtain ⟨w, hw, hwe⟩ := hconv x
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.level r) x
    show 0 < L (Z' x)
    rw [heq x hx.1, hwe, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 < L (F₀.field x) := hxU
    have h2 : 0 < L (B.field r x) := hinc
    rcases hw.1.lt_or_eq with hw0 | hw0
    · nlinarith [mul_nonneg (sub_nonneg.2 hw.2) h2.le, mul_pos hw0 h1]
    · rw [← hw0]; simpa using h2
  · have h0 : g₀ x < 0 := hband x hx ha
    by_contra hd
    exact (hδU x (abs_le.2 ⟨(not_le.1 hd).le, by linarith⟩)).1.2 ⟨hx, ha⟩

end BetweenData

end Canon.Sutured

end
