/-
Cuts which cross stems once.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Stem
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Cut

/-!
# Cuts across stems

The inside of a concentric disc of a star is replaced by the circle and one radius.  A cut which
misses the star is bent to the opposite radius inside the smaller disc; it then crosses the stem
once, on the circle, at a point chosen off finitely many given ones.

## Main results

* `DefectTQFT.Net.Disc.exists_stemCut`: the bent cut.
* `DefectTQFT.Net.Disc.stem_crossing`: near the crossing the stem is the circle, and it stays
  connected without a short arc of it.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

/-- The points of polar coordinates are periodic in the angle. -/
theorem polar_add_int_mul (c : Plane) (ρ α : ℝ) (k : ℤ) :
    polar c ρ (α + k * (2 * π)) = polar c ρ α := by
  simp only [polar]
  rw [(dir_eq_dir_iff (s := α + k * (2 * π)) (t := α)).2 ⟨-k, by push_cast; ring⟩]

/-- An angle which is no lift of another has a lift in the period after it. -/
theorem exists_lift_mem_Ioo {e α : ℝ} (h : ∀ k : ℤ, α ≠ e + k * (2 * π)) :
    ∃ k : ℤ, α + k * (2 * π) ∈ Ioo e (e + 2 * π) := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos e α
  have he : toIcoMod Real.two_pi_pos e α =
      α + ((-toIcoDiv Real.two_pi_pos e α : ℤ) : ℝ) * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos e α
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  rw [he] at hm
  refine ⟨_, hm.1.lt_of_ne fun h' => h (toIcoDiv Real.two_pi_pos e α) ?_, hm.2⟩
  push_cast at h'
  linarith

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace Disc

variable {W : Disc X} (hoff : W.radius < W.centre 0) {r : ℝ} (hr : 0 < r) (hrR : r < W.radius)
include hoff

/-- In the smaller disc, off the centre, the radius has its one angle. -/
theorem eq_lift_of_mem_spoke {a ρ α : ℝ} (hρ : ρ ∈ Ioc 0 W.radius)
    (h : W.coord.symm (polar W.centre ρ α) ∈ (W.shrink r hr hrR.le).spoke a) :
    ∃ k : ℤ, α = a + k * (2 * π) := by
  obtain ⟨-, s, hs, e⟩ := ((W.shrink r hr hrR.le).mem_spoke_iff (hrR.trans hoff)).1 h
  have e' : polar W.centre ρ α = polar W.centre s a := by
    rw [← (polar_point hoff (Ioc_subset_Icc_self hρ) α).2]
    exact e
  have hd := congrArg (fun z => dist z W.centre) e'
  simp only [dist_polar, abs_of_pos hρ.1, abs_of_nonneg hs.1] at hd
  subst hd
  exact dir_eq_dir_iff.1 (smul_right_injective Plane hρ.1.ne' (add_left_cancel e')).symm

/-- **The bent cut.** A cut which misses a closed set, with angles in a window on the inner radii,
is bent to the direction opposite to `a` inside.  It then meets the stem on the circle only, at a
point off the closed set, the radius and given finitely many points. -/
theorem exists_stemCut {G : Set X} (hG : IsClosed G) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    (h1r : r₁ < r) {t : ℝ → ℝ} (ht : ContDiffOn ℝ ∞ t (Icc r₀ W.radius))
    (htG : ∀ ρ ∈ Icc r₀ W.radius, W.coord.symm (polar W.centre ρ (t ρ)) ∉ G) {e a η : ℝ}
    (hwin : ∀ ρ ∈ Icc r₀ r, t ρ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η))
    (ha : a ∈ Ioo (e - η) (e + η)) (hη : 3 * η < π) {Q : Set X} (hQ : Q.Finite) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ ∞ u (Icc r₀ W.radius) ∧ (∀ ρ ∈ Icc r₀ r₁, u ρ = a + π) ∧
      u W.radius = t W.radius ∧ W.coord.symm (polar W.centre r (u r)) ∉ Q ∧
      W.coord.symm (polar W.centre r (u r)) ∉ G ∪ (W.shrink r hr hrR.le).spoke a ∧
      ∀ ρ ∈ Icc r₀ W.radius,
        W.coord.symm (polar W.centre ρ (u ρ)) ∈ (W.shrink r hr hrR.le).stem a G → ρ = r := by
  set U := W.shrink r hr hrR.le with hU
  set χ : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - r₁) / (r - r₁)) with hχdef
  set ψ : ℝ → ℝ := fun ρ => Real.smoothTransition ((W.radius - ρ) / (W.radius - r)) with hψdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ0 : ∀ ρ ≤ r₁, χ ρ = 0 := fun ρ h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ ρ ≥ r, χ ρ = 1 := fun ρ h => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hψr : ψ r = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 le_rfl)
  have hψR : ψ W.radius = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have hη0 : 0 < η := by linarith [ha.1, ha.2]
  have hIr : Icc r W.radius ⊆ Icc r₀ W.radius := Icc_subset_Icc_left (by linarith)
  have hrI : r ∈ Ioc 0 W.radius := ⟨hr, hrR.le⟩
  -- the bend keeps off the closed set beyond the circle
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ρ ∈ Icc r W.radius, ρ ∈ Icc r W.radius →
      W.coord.symm (polar W.centre ρ (t ρ + ε * ψ ρ)) ∉ G := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun ρ hρ => ?_
    have hco : ContinuousOn
        (fun z : ℝ × ℝ => W.coord.symm (polar W.centre z.2 (t z.2 + z.1 * ψ z.2)))
        (univ ×ˢ Icc r W.radius) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => t z.2) (univ ×ˢ Icc r W.radius) :=
        (ht.continuousOn.mono hIr).comp continuous_snd.continuousOn fun z hz => hz.2
      refine W.continuousOn_coord_symm.comp (continuousOn_const.add
        (continuous_snd.continuousOn.smul (continuous_dir.comp_continuousOn
          (h1.add (continuous_fst.continuousOn.mul
            (hψ.continuous.comp continuous_snd).continuousOn))))) fun z hz => ?_
      exact FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl
        ⟨hr.le.trans hz.2.1, hz.2.2⟩ _
    have h0 : W.coord.symm (polar W.centre ρ (t ρ + 0 * ψ ρ)) ∈ Gᶜ := by
      rw [zero_mul, add_zero]
      exact htG ρ (hIr hρ)
    filter_upwards [eventually_nhdsWithin_iff.1
      ((hco (0, ρ) ⟨mem_univ _, hρ⟩).eventually_mem (hG.isOpen_compl.mem_nhds h0))] with z hz hz2
    exact hz ⟨mem_univ _, hz2⟩
  obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.1 hev
  have hδη : 0 < min δ η := lt_min hδ hη0
  obtain ⟨ε, hεI, hεQ⟩ : ∃ ε ∈ Ioo (-(min δ η)) (min δ η),
      W.coord.symm (polar W.centre r (t r + ε)) ∉ Q := by
    by_contra hcon
    push Not at hcon
    refine ((Ioo_infinite (by linarith : -(min δ η) < min δ η)).image
      (f := fun ε => W.coord.symm (polar W.centre r (t r + ε)))
      fun x hx y hy h => ?_).not_finite (hQ.subset (image_subset_iff.2 hcon))
    have := injOn_circlePoint hoff hrI (p := t r - η) (q := t r + η) (by linarith)
      (x₁ := t r + x) ⟨by linarith [hx.1, min_le_right δ η], by linarith [hx.2, min_le_right δ η]⟩
      (x₂ := t r + y) ⟨by linarith [hy.1, min_le_right δ η], by linarith [hy.2, min_le_right δ η]⟩ h
    linarith
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hεI.1, min_le_left δ η], by linarith [hεI.2, min_le_left δ η]⟩
  set u : ℝ → ℝ := fun ρ => a + π + χ ρ * (t ρ + ε * ψ ρ - (a + π)) with hu
  have hu1 : ∀ ρ ≥ r, u ρ = t ρ + ε * ψ ρ := fun ρ h => by simp only [hu, hχ1 ρ h]; ring
  -- inside the circle the angles keep off the direction of the radius
  have hin : ∀ ρ ∈ Icc r₀ r, ∀ k : ℤ, u ρ ≠ a + k * (2 * π) := fun ρ hρ k he => by
    obtain ⟨h1, h2⟩ := hwin ρ hρ
    have hψ0 := Real.smoothTransition.nonneg ((W.radius - ρ) / (W.radius - r))
    have hψ1 := Real.smoothTransition.le_one ((W.radius - ρ) / (W.radius - r))
    have hχ0' := Real.smoothTransition.nonneg ((ρ - r₁) / (r - r₁))
    have hχ1' := Real.smoothTransition.le_one ((ρ - r₁) / (r - r₁))
    have hεη : |ε * ψ ρ| < η := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ψ ρ from hψ0)]
      refine (mul_le_of_le_one_right (abs_nonneg _) hψ1).trans_lt (abs_lt.2
        ⟨?_, ?_⟩) <;> linarith [hεI.1, hεI.2, min_le_right δ η]
    obtain ⟨h3, h4⟩ := abs_lt.1 hεη
    set v := t ρ + ε * ψ ρ
    have hv : v ∈ Ioo (e + η) (e + 2 * π - η) := ⟨by linarith, by linarith⟩
    have hm : a + π ∈ Ioo (e + η) (e + 2 * π - η) :=
      ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hlo : e + η < u ρ := by
      rcases (show 0 ≤ χ ρ from hχ0').eq_or_lt with h | h
      · simp only [hu, ← h]; linarith [hm.1]
      · simp only [hu]
        nlinarith [mul_pos h (sub_pos.2 hv.1), mul_nonneg (sub_nonneg.2 (show χ ρ ≤ 1 from hχ1'))
          (sub_pos.2 hm.1).le]
    have hhi : u ρ < e + 2 * π - η := by
      rcases (show 0 ≤ χ ρ from hχ0').eq_or_lt with h | h
      · simp only [hu, ← h]; linarith [hm.2]
      · simp only [hu]
        nlinarith [mul_pos h (sub_pos.2 hv.2), mul_nonneg (sub_nonneg.2 (show χ ρ ≤ 1 from hχ1'))
          (sub_pos.2 hm.2).le]
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      nlinarith [ha.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [ha.1, Real.pi_pos]
  have hUoff : U.radius < U.centre 0 := hrR.trans hoff
  refine ⟨u, contDiffOn_const.add (hχ.contDiffOn.mul
    ((ht.add (contDiffOn_const.mul hψ.contDiffOn)).sub contDiffOn_const)),
    fun ρ hρ => by simp [hu, hχ0 ρ hρ.2], by simp [hu1 _ hrR.le, hψR],
    by simpa [hu1 r le_rfl, hψr] using hεQ, ?_, fun ρ hρ hx => ?_⟩
  · rintro (h | h)
    · rw [hu1 r le_rfl] at h
      exact hδG hεδ r (left_mem_Icc.2 hrR.le) (left_mem_Icc.2 hrR.le) h
    · obtain ⟨k, hk⟩ := eq_lift_of_mem_spoke hoff hr hrR hrI h
      exact hin r ⟨(h01.trans h1r).le, le_rfl⟩ k hk
  · obtain ⟨hxW, hxe⟩ := polar_point hoff ⟨hr₀.le.trans hρ.1, hρ.2⟩ (u ρ)
    set x := W.coord.symm (polar W.centre ρ (u ρ))
    have hd : dist (W.coord x) W.centre = ρ := by
      rw [hxe, dist_polar, abs_of_pos (hr₀.trans_le hρ.1)]
    rcases lt_trichotomy ρ r with h | h | h
    · have hxo : x ∈ U.openPart :=
        ⟨hxW.1, mem_ball.2 (show dist (W.coord x) W.centre < r by rwa [hd])⟩
      obtain ⟨k, hk⟩ := eq_lift_of_mem_spoke hoff hr hrR ⟨hr₀.trans_le hρ.1, hρ.2⟩
        (Disc.stem_inter_openPart.le ⟨hx, hxo⟩).1
      exact absurd hk (hin ρ ⟨hρ.1, h.le⟩ k)
    · exact h
    · have hxU : x ∉ U.carrier := fun hc =>
        h.not_ge (hd.symm.trans_le (mem_closedBall.1 hc.2))
      have hxG : x ∈ G := ((Disc.stem_sdiff hUoff).le ⟨hx, hxU⟩).1
      exact absurd (show W.coord.symm (polar W.centre ρ (t ρ + ε * ψ ρ)) ∈ G from hu1 ρ h.le ▸ hxG)
        (hδG hεδ ρ ⟨h.le, hρ.2⟩ ⟨h.le, hρ.2⟩)

/-- A stem in a star is connected, also without a part of its circle which leaves that
connected and meets neither the star nor the radius. -/
theorem isPreconnected_stem_sdiff {n : ℕ} {G S : Set X} {θ : Fin n → ℝ → ℝ} (hs : IsStar G W θ)
    {a : ℝ} (hrim : _root_.IsPreconnected ((W.shrink r hr hrR.le).rim \ S))
    (hS : Disjoint S (G ∪ (W.shrink r hr hrR.le).spoke a)) :
    _root_.IsPreconnected (((W.shrink r hr hrR.le).stem a G ∩ W.carrier) \ S) := by
  set U := W.shrink r hr hrR.le
  have hUoff : U.radius < U.centre 0 := hrR.trans hoff
  obtain ⟨hjs, hjr⟩ := Disc.polar_mem_spoke_inter_rim (U := U) (u := a) hUoff
  set j := U.coord.symm (polar U.centre U.radius a)
  have hjS : j ∉ S := fun h => disjoint_left.1 hS h (Or.inr hjs)
  have hUW : U.carrier ⊆ W.carrier := Disc.carrier_shrink_subset _ _ _
  have hrimsub : U.rim \ S ⊆ (U.stem a G ∩ W.carrier) \ S := fun y hy =>
    ⟨⟨Or.inl (Or.inr hy.1), hUW (U.rim_subset_carrier hy.1)⟩, hy.2⟩
  refine isPreconnected_of_forall j fun y hy => ?_
  rcases hy.1.1 with (⟨hyG, hyo⟩ | hyr) | hys
  · -- a ray of the star
    have hyo' : r ≤ dist (W.coord y) W.centre :=
      not_lt.1 fun h => hyo ⟨hy.1.2.1, mem_ball.2 h⟩
    rcases mem_insert_iff.1 ((hs.mem_iff hy.1.2).1 hyG) with h | h
    · rw [h, dist_self] at hyo'
      linarith
    obtain ⟨i, ρ, hρ, he⟩ := mem_iUnion.1 h
    have hyρ : r ≤ ρ := by rwa [← he, dist_polar, abs_of_nonneg hρ.1] at hyo'
    set f : ℝ → X := fun σ => W.coord.symm (polar W.centre σ (θ i σ)) with hf
    have hfm : ∀ σ ∈ Icc r W.radius, f σ ∈ G ∧ f σ ∈ W.carrier ∧ f σ ∉ U.openPart := fun σ hσ => by
      obtain ⟨h1, h2⟩ := polar_point hoff ⟨hr.le.trans hσ.1, hσ.2⟩ (θ i σ)
      refine ⟨(hs.mem_iff h1).2 ?_, h1, fun h => ?_⟩
      · rw [h2]
        exact mem_insert_of_mem _ (mem_iUnion.2 ⟨i, σ, ⟨hr.le.trans hσ.1, hσ.2⟩, rfl⟩)
      · have h3 : dist (W.coord (f σ)) W.centre < r := mem_ball.1 h.2
        rw [hf] at h3
        simp only at h3
        rw [h2, dist_polar, abs_of_nonneg (hr.le.trans hσ.1)] at h3
        exact h3.not_ge hσ.1
    have hfS : ∀ σ ∈ Icc r W.radius, f σ ∉ S := fun σ hσ h =>
      disjoint_left.1 hS h (Or.inl (hfm σ hσ).1)
    have hfr : f r ∈ U.rim := by
      obtain ⟨h1, h2⟩ := polar_point hoff ⟨hr.le, hrR.le⟩ (θ i r)
      refine ⟨h1.1, mem_sphere.2 ?_⟩
      show dist (W.coord (f r)) W.centre = r
      rw [hf]
      simp only
      rw [h2, dist_polar, abs_of_pos hr]
    have hfc : ContinuousOn f (Icc r W.radius) :=
      W.continuousOn_symm_polar hoff continuous_id (hs.continuous i)
        fun σ hσ => (abs_of_nonneg (hr.le.trans hσ.1)).trans_le hσ.2
    refine ⟨U.rim \ S ∪ f '' Icc r W.radius, union_subset hrimsub ?_, Or.inl ⟨hjr, hjS⟩,
      Or.inr ⟨ρ, ⟨hyρ, hρ.2⟩, ?_⟩, hrim.union (f r) ⟨hfr, hfS r (left_mem_Icc.2 hrR.le)⟩
        (mem_image_of_mem f (left_mem_Icc.2 hrR.le)) (isPreconnected_Icc.image f hfc)⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨⟨Or.inl (Or.inl ⟨(hfm σ hσ).1, (hfm σ hσ).2.2⟩), (hfm σ hσ).2.1⟩, hfS σ hσ⟩
    · show W.coord.symm (polar W.centre ρ (θ i ρ)) = y
      have he' : polar W.centre ρ (θ i ρ) = W.coord y := he
      rw [he', W.coord.left_inv (by rw [W.coord_source]; exact hy.1.2.1)]
  · exact ⟨U.rim \ S, hrimsub, ⟨hjr, hjS⟩, ⟨hyr, hy.2⟩, hrim⟩
  · exact ⟨U.spoke a, fun z hz => ⟨⟨Or.inr hz, hUW ((mem_spoke_iff hUoff).1 hz).1⟩,
      fun h => disjoint_left.1 hS h (Or.inr hz)⟩, hjs, hys, U.isPreconnected_spoke hUoff⟩

/-- A stem in a star is connected. -/
theorem isPreconnected_stem_inter {n : ℕ} {G : Set X} {θ : Fin n → ℝ → ℝ} (hs : IsStar G W θ)
    (a : ℝ) : _root_.IsPreconnected ((W.shrink r hr hrR.le).stem a G ∩ W.carrier) := by
  simpa using isPreconnected_stem_sdiff hoff hr hrR hs (a := a) (S := ∅)
    (by simpa using (W.shrink r hr hrR.le).isPreconnected_rim) (empty_disjoint _)

/-- The circle without a short open arc around one of its points is connected. -/
theorem isPreconnected_rim_sdiff_sector {b η : ℝ} (hη : η ∈ Ioo 0 π) (hηr : η ≤ r) :
    _root_.IsPreconnected ((W.shrink r hr hrR.le).rim \ W.sector r b η) := by
  have hηI : η ∈ Ioc 0 π := Ioo_subset_Ioc_self hη
  have hrI : r ∈ Icc 0 W.radius := ⟨hr.le, hrR.le⟩
  suffices h : (W.shrink r hr hrR.le).rim \ W.sector r b η =
      (fun α => W.coord.symm (polar W.centre r α)) '' Icc (b + η) (b + 2 * π - η) by
    rw [h]
    exact isPreconnected_Icc.image _ (continuous_circlePoint hoff hrI).continuousOn
  ext y
  constructor
  · rintro ⟨hyr, hy⟩
    obtain ⟨α₀, hα₀⟩ := exists_polar_eq W.centre (W.coord y)
    rw [show dist (W.coord y) W.centre = r from mem_sphere.1 hyr.2] at hα₀
    set α := toIcoMod Real.two_pi_pos (b - η) α₀ with hαdef
    have hα := toIcoMod_mem_Ico Real.two_pi_pos (b - η) α₀
    have hk : α₀ = α + (toIcoDiv Real.two_pi_pos (b - η) α₀ : ℝ) * (2 * π) := by
      rw [hαdef, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    rw [hk, polar_add_int_mul] at hα₀
    have hy' : W.coord.symm (polar W.centre r α) = y := by
      rw [hα₀, W.coord.left_inv (by rw [W.coord_source]; exact hyr.1)]
    rw [← hαdef] at hα
    by_cases h : α ≤ b + 2 * π - η ∧ b + η ≤ α
    · exact ⟨α, ⟨h.2, h.1⟩, hy'⟩
    rcases hα.1.eq_or_lt with h' | h'
    · refine ⟨α + 2 * π, ⟨by linarith [hη.2], by linarith⟩, ?_⟩
      show W.coord.symm (polar W.centre r (α + 2 * π)) = y
      rw [show α + 2 * π = α + ((1 : ℤ) : ℝ) * (2 * π) by simp, polar_add_int_mul, hy']
    · refine absurd ((mem_sector_iff hoff hηI hηr).2
        ⟨r, α, ⟨hr, hrR⟩, by simpa using hη.1, abs_lt.2 ⟨by linarith, ?_⟩, hy'⟩) hy
      by_contra h''
      exact h ⟨by linarith [hα.2], by linarith⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨h1, h2⟩ := polar_point hoff hrI α
    refine ⟨⟨h1.1, mem_sphere.2 ?_⟩, fun h => ?_⟩
    · show dist (W.coord (W.coord.symm (polar W.centre r α))) W.centre = r
      rw [h2, dist_polar, abs_of_pos hr]
    · obtain ⟨ρ, α', hρ, -, hα', e⟩ := (mem_sector_iff hoff hηI hηr).1 h
      obtain ⟨-, h3⟩ := polar_point hoff (Ioo_subset_Icc_self hρ) α'
      have e' := congrArg W.coord e
      rw [h3, h2] at e'
      have hd := congrArg (fun z => dist z W.centre) e'
      simp only [dist_polar, abs_of_pos hρ.1, abs_of_pos hr] at hd
      subst hd
      obtain ⟨k, hk⟩ := dir_eq_dir_iff.1
        (smul_right_injective Plane hρ.1.ne' (add_left_cancel e'))
      obtain ⟨h4, h5⟩ := abs_lt.1 hα'
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        nlinarith [hα.1, Real.pi_pos]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith [hα.2, Real.pi_pos]

/-- **The crossing.** Near a point of the circle off the star and the radius the stem is the
circle, and without a short arc there it stays connected. -/
theorem stem_crossing [T2Space X] {n : ℕ} {G : Set X} {θ : Fin n → ℝ → ℝ} (hG : IsClosed G)
    (hs : IsStar G W θ) {a b : ℝ}
    (hb : W.coord.symm (polar W.centre r b) ∉ G ∪ (W.shrink r hr hrR.le).spoke a) :
    (∀ᶠ y in 𝓝 (W.coord.symm (polar W.centre r b)),
      y ∈ (W.shrink r hr hrR.le).stem a G ↔ dist (W.coord y) W.centre = r) ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 ∧
      (W.shrink r hr hrR.le).stem a G ∩ W.carrier ∩ W.sector r b η =
        (fun α => W.coord.symm (polar W.centre r α)) '' Ioo (b - η) (b + η) ∧
      _root_.IsPreconnected (((W.shrink r hr hrR.le).stem a G ∩ W.carrier) \ W.sector r b η) := by
  set U := W.shrink r hr hrR.le
  set x := W.coord.symm (polar W.centre r b)
  have hcl : IsClosed (G ∪ U.spoke a) :=
    hG.union ((W.shrink r hr hrR.le).isClosed_spoke (hrR.trans hoff))
  have hO : {y | (y ∈ U.stem a G ↔ dist (W.coord y) W.centre = r) ∧
      y ∉ G ∪ U.spoke a} ∈ 𝓝 x := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hb, W.chart.open_source.mem_nhds
      (polar_point hoff ⟨hr.le, hrR.le⟩ b).1.1] with y hy hys
    refine ⟨⟨fun h => ?_, fun h => Or.inl (Or.inr ⟨hys, mem_sphere.2 h⟩)⟩, hy⟩
    rcases h with (h | h) | h
    exacts [absurd (Or.inl h.1) hy, mem_sphere.1 h.2, absurd (Or.inr h) hy]
  refine ⟨mem_of_superset hO fun y hy => hy.1, ?_⟩
  filter_upwards [eventually_sector_subset hoff ⟨hr, hrR⟩ b hO,
    Ioo_mem_nhdsGT (lt_min one_pos hr)] with η hsub hη
  obtain ⟨hη1, hηr⟩ := lt_min_iff.1 hη.2
  have hηπ : η ∈ Ioo 0 π := ⟨hη.1, by linarith [Real.pi_gt_three]⟩
  refine ⟨hη1, ?_, isPreconnected_stem_sdiff hoff hr hrR hs
    (isPreconnected_rim_sdiff_sector hoff hr hrR hηπ hηr.le)
    (disjoint_left.2 fun y hy => (hsub hy).2)⟩
  ext y
  rw [mem_inter_iff, mem_sector_iff hoff (Ioo_subset_Ioc_self hηπ) hηr.le]
  constructor
  · rintro ⟨⟨hy, -⟩, ρ, α, hρ, h1, h2, rfl⟩
    obtain ⟨-, he⟩ := polar_point hoff (Ioo_subset_Icc_self hρ) α
    have hd := (hsub ((mem_sector_iff hoff (Ioo_subset_Ioc_self hηπ) hηr.le).2
      ⟨ρ, α, hρ, h1, h2, rfl⟩)).1.1 hy
    rw [he, dist_polar, abs_of_pos hρ.1] at hd
    subst hd
    exact ⟨α, ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨h1, h2⟩ := polar_point hoff ⟨hr.le, hrR.le⟩ α
    refine ⟨⟨Or.inl (Or.inr ⟨h1.1, mem_sphere.2 ?_⟩), h1⟩, r, α, ⟨hr, hrR⟩,
      by simpa using hη.1, abs_lt.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩, rfl⟩
    show dist (W.coord _) W.centre = r
    rw [h2, dist_polar, abs_of_pos hr]

end Disc

end

end DefectTQFT.Net
