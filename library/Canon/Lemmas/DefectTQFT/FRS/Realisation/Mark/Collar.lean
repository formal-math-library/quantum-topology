/-
Straightened discs around annuli and the networks in their collars.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Annulus
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Drawn
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart

/-!
# Collars of annuli and straightened discs

The coupons of a part in an annulus keep off the thin collars on its two sides, where drawn
networks are level.  A cut is continued into the collars off a given closed set.  A disc with
twisted coordinates has the twisted points and crossings, and the same arcs where the twist rests.

## Main definitions

* `DefectTQFT.Net.Disc.IsTwisted`: discs with twisted coordinates.

## Main results

* `DefectTQFT.Net.Disc.exists_cutExtension`: cuts continued into collars.
* `DefectTQFT.Net.Disc.exists_twisted`: discs in which such a cut is a radius.
* `DefectTQFT.Net.Disc.isPreconnected_collar`: connectedness across a collar.
* `DefectTQFT.Net.isSlitCrossing_twist`: crossings of circles under twists.
* `DefectTQFT.FRS.IsAnnulusPart.coupon_cases`: the places of coupons.
* `DefectTQFT.FRS.IsDrawnAlong.isLevelIn_deep`: drawn networks are level beyond the collar.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

/-- **A crossing of a circle, twisted**, crosses it. -/
theorem isSlitCrossing_twist {c p : Plane} {G G' : Set Plane} {α r R a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (h0 : ∀ ρ < a, f ρ = 0) (hR : 0 < R) (hp : dist p c = R)
    {γ : ℝ → Plane} (hγ : γ 0 = p) (hγs : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s)
    (hout : 0 < ⟪deriv γ 0, p - c⟫)
    (hgerm : ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z)
    (hG' : ∀ᶠ z in 𝓝 p, twist c f z ∈ G' ↔ z ∈ G) (hα : twist c f p ≠ polar c R α) :
    IsSlitCrossing G' c α r R (twist c f p) := by
  have hT : ContDiff ℝ ∞ (twist c f) := by
    have h := (contDiff_twist (c := c) hf ha h0).comp
      ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
    simpa [Function.comp_def, Real.smoothTransition.one_of_one_le] using h
  have hcont : Continuous (twist c fun ρ => -f ρ) := by
    have h := (contDiff_twist (c := c) hf.neg ha fun ρ hρ => by simp [h0 ρ hρ]).comp
      ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
    simpa [Function.comp_def, Real.smoothTransition.one_of_one_le] using h.continuous
  have hback : ∀ z, twist c f (twist c (fun ρ => -f ρ) z) = z := fun z => by
    simpa using twist_neg_twist (c := c) (fun ρ => -f ρ) z
  obtain ⟨η₀, hη₀, hev⟩ := hgerm
  refine ⟨fun s => twist c f (γ s), congrArg (twist c f) hγ, hγs.mono fun s hs =>
    hT.contDiffAt.comp s hs,
    ⟨η₀, hη₀, fun η hη => ?_⟩, Or.inl ⟨Or.inr (by rw [dist_twist, hp]), ?_, ?_⟩⟩
  · have ht : Tendsto (twist c fun ρ => -f ρ) (𝓝 (twist c f p)) (𝓝 p) := by
      have h := hcont.tendsto (twist c f p)
      rwa [twist_neg_twist] at h
    filter_upwards [ht.eventually hG', ht.eventually (hev η hη)] with z h1 h2
    rw [hback] at h1
    rw [h1, h2]
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, by rw [e, hback]⟩,
      fun ⟨s, hs, e⟩ => ⟨s, hs, by rw [← e, twist_neg_twist]⟩⟩
  · exact pos_dist_add_slitFrame fun e => hα (by rwa [dist_twist, hp] at e)
  · simp only [dist_twist]
    have hd := (hγs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hne : ‖γ 0 - c‖ ^ 2 ≠ 0 := by
      rw [hγ, ← dist_eq_norm, hp]
      positivity
    have h := ((hd.sub_const c).norm_sq.sqrt hne)
    have he : (fun s => dist (γ s) c) = fun s => Real.sqrt (‖γ s - c‖ ^ 2) :=
      funext fun s => by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    rw [he, h.deriv]
    refine div_ne_zero (mul_ne_zero two_ne_zero ?_) (by positivity)
    rw [hγ, real_inner_comm]
    exact hout.ne'

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- **A cut continued** smoothly beyond both circles, off a closed set which misses its ends. -/
theorem Disc.exists_cutExtension {W : Disc X} (hoff : W.radius < W.centre 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRW : R < W.radius) {t : ℝ → ℝ}
    (ht : ContDiffOn ℝ ∞ t (Icc r R)) {F : Set X} (hF : IsClosed F)
    (h₀ : W.coord.symm (polar W.centre r (t r)) ∉ F)
    (h₁ : W.coord.symm (polar W.centre R (t R)) ∉ F) {a : ℝ} (ha : 0 < a) :
    ∃ (T : ℝ → ℝ) (δ : ℝ), δ ∈ Ioo 0 a ∧ r + δ < R - δ ∧ R + δ < W.radius ∧
      ContDiff ℝ ∞ T ∧ (∀ ρ ≤ r, T ρ = t r) ∧ (∀ ρ ∈ Icc (r + δ) (R - δ), T ρ = t ρ) ∧
      ∀ ρ ∈ Icc r (R + δ), ρ ∉ Ioo (r + δ) (R - δ) →
        W.coord.symm (polar W.centre ρ (T ρ)) ∉ F ∧
          (ρ ≤ R → W.coord.symm (polar W.centre ρ (t ρ)) ∉ F) := by
  set g : ℝ × ℝ → X := fun q => W.coord.symm (polar W.centre q.1 (t q.2)) with hg
  have hgc : ContinuousOn g (Icc 0 W.radius ×ˢ Icc r R) := by
    refine W.continuousOn_coord_symm.comp ?_ fun q hq => ?_
    · refine continuousOn_const.add (continuousOn_fst.smul ?_)
      exact contDiff_dir.continuous.comp_continuousOn
        (ht.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    · exact FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl hq.1 _
  have hnear : ∀ q₀ ∈ Icc r R, g (q₀, q₀) ∉ F → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ s, |ρ - q₀| ≤ 2 * δ → |s - q₀| ≤ 2 * δ → ρ ∈ Icc 0 W.radius → s ∈ Icc r R →
        g (ρ, s) ∉ F := by
    intro q₀ hq₀ hn
    have hev : ∀ᶠ q in 𝓝[Icc 0 W.radius ×ˢ Icc r R] (q₀, q₀), g q ∉ F :=
      (hgc (q₀, q₀) ⟨⟨hr.le.trans hq₀.1, hq₀.2.trans hRW.le⟩, hq₀⟩).eventually
        (hF.isOpen_compl.eventually_mem hn)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with δ hδ ρ s h1 h2 h3 h4
    refine hball ⟨mem_ball.2 ?_, h3, h4⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> linarith [hδ.2]
  obtain ⟨δ, ⟨⟨hn₀, hn₁⟩, hδa, hδ'⟩, hδ0⟩ :=
    (((hnear r (left_mem_Icc.2 hrR.le) h₀).and (hnear R (right_mem_Icc.2 hrR.le) h₁)).and
      (((eventually_lt_nhds ha).and (eventually_lt_nhds
        (lt_min (show 0 < (R - r) / 4 by linarith) (sub_pos.2 hRW)))).filter_mono
          nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  obtain ⟨σ, hσs, hσI, hσa, hσb, hσid, hσn⟩ :=
    exists_clamp (a := r) (b := R) hδ0 (by linarith [hδ'.trans_le (min_le_left _ _)])
  have h1 := hδ'.trans_le (min_le_left _ _)
  have h2 := hδ'.trans_le (min_le_right _ _)
  refine ⟨t ∘ σ, δ, ⟨hδ0, hδa⟩, by linarith, by linarith, ht.comp_contDiff hσs hσI,
    fun ρ hρ => by simp [hσa ρ hρ], fun ρ hρ => by simp [hσid ρ hρ], fun ρ hρ hout => ?_⟩
  have hρI : ρ ∈ Icc 0 W.radius := ⟨hr.le.trans hρ.1, by linarith [hρ.2]⟩
  rcases le_or_gt ρ (r + δ) with h | h
  · refine ⟨?_, fun hR => hn₀ ρ ρ (abs_le.2 ⟨by linarith [hρ.1], by linarith⟩)
      (abs_le.2 ⟨by linarith [hρ.1], by linarith⟩) hρI ⟨hρ.1, hR⟩⟩
    have := abs_le.1 (hσn ρ ⟨hρ.1, by linarith⟩)
    refine hn₀ ρ (σ ρ) ?_ ?_ hρI (hσI ρ) <;> rw [abs_le] <;>
      constructor <;> linarith [hρ.1, (hσI ρ).1]
  · have h' : R - δ ≤ ρ := not_lt.1 fun h' => hout ⟨h, h'⟩
    refine ⟨?_, fun hR => hn₁ ρ ρ (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) hρI ⟨hρ.1, hR⟩⟩
    refine hn₁ ρ (σ ρ) ?_ ?_ hρI (hσI ρ) <;> rw [abs_le] <;> constructor
    · linarith
    · linarith [hρ.2]
    · rcases le_or_gt R ρ with hR | hR
      · rw [hσb ρ hR]
        linarith
      · linarith [(abs_le.1 (hσn ρ ⟨hρ.1, hR.le⟩)).1]
    · linarith [(hσI ρ).2]

/-- The disc `D` is concentric with `W`, in whose coordinates its own are twisted by `f`. -/
structure Disc.IsTwisted (D W : Disc X) (f : ℝ → ℝ) : Prop where
  centre : D.centre = W.centre
  le : D.radius ≤ W.radius
  off : D.radius < D.centre 0
  mem_iff : ∀ x, x ∈ D.carrier ↔ x ∈ W.chart.source ∧ dist (W.coord x) W.centre ≤ D.radius
  coord_eq : ∀ x ∈ D.carrier, D.coord x = twist W.centre f (W.coord x)

/-- **Discs in which a cut is a radius.** A smooth cut which has the angle of `t` at the circle of
radius `r` and within is, up to the radius `R`, a radius in twisted coordinates. -/
theorem Disc.exists_twisted [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X] (W : Disc X)
    (hW : W.radius < W.centre 0) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < W.radius)
    {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hT0 : ∀ ρ ≤ r, T ρ = T r) :
    ∃ (D : Disc X) (f : ℝ → ℝ), D.IsTwisted W f ∧ R < D.radius ∧ ContDiff ℝ ∞ f ∧
      (∀ ρ ≤ r, f ρ = 0) ∧ ∀ ρ ≤ R, f ρ = T r - T ρ := by
  set R' := (R + W.radius) / 2 with hR'
  set f : ℝ → ℝ := fun ρ => (T r - T ρ) * Real.smoothTransition ((R' - ρ) / (R' - R)) with hf
  have hd : 0 < R' - R := by rw [hR']; linarith
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.sub hT).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hf0 : ∀ ρ ≤ r, f ρ = 0 := fun ρ hρ => by simp [hf, hT0 ρ hρ]
  have hfout : ∀ ρ ∉ Icc r R', f ρ = 0 := fun ρ hρ => by
    rcases le_or_gt ρ r with h | h
    · exact hf0 ρ h
    · simp [hf, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show R' - ρ ≤ 0 by linarith [not_le.1 fun h' => hρ ⟨h.le, h'⟩]) hd.le)]
  have hR'W : R' < W.radius := by rw [hR']; linarith
  obtain ⟨D, hc, hr', hoff, hcar, hco⟩ :=
    W.exists_straight hW hr hR'W (by rw [hR']; linarith) hR'W hfs hfout
  refine ⟨D, f, ⟨hc, hr' ▸ hR'W.le, hoff, fun x => ?_, hco⟩, by rw [hr', hR']; linarith, hfs, hf0,
    fun ρ hρ => ?_⟩
  · rw [hcar]
    simp only [Disc.carrier, Disc.coord, Disc.shrink, mem_inter_iff, mem_preimage, mem_closedBall,
      hr']
  · simp [hf, Real.smoothTransition.one_of_one_le
      ((one_le_div hd).2 (show R' - R ≤ R' - ρ by linarith))]

variable {W D : Disc X} {f : ℝ → ℝ} (h : D.IsTwisted W f)

include h in
/-- The points of a set of coordinates in a disc with twisted coordinates. -/
theorem Disc.IsTwisted.mem_preimage_iff {x : X} {S : Set Plane}
    (hS : S ⊆ closedBall W.centre D.radius) :
    (x ∈ D.chart.source ∧ D.coord x ∈ S) ↔
      (x ∈ W.chart.source ∧ twist W.centre f (W.coord x) ∈ S) := by
  constructor
  · intro hx'
    have hx : x ∈ D.carrier := ⟨hx'.1, by rw [mem_preimage, h.centre]; exact hS hx'.2⟩
    exact ⟨((h.mem_iff x).1 hx).1, h.coord_eq x hx ▸ hx'.2⟩
  · intro hx'
    have hx : x ∈ D.carrier := (h.mem_iff x).2 ⟨hx'.1, by
      rw [← dist_twist (c := W.centre) f]
      exact mem_closedBall.1 (hS hx'.2)⟩
    exact ⟨hx.1, (h.coord_eq x hx).symm ▸ hx'.2⟩

include h in
/-- The distances from the centre are the same. -/
theorem Disc.IsTwisted.dist_coord {x : X} (hx : x ∈ D.carrier) :
    dist (D.coord x) D.centre = dist (W.coord x) W.centre := by
  rw [h.coord_eq x hx, h.centre, dist_twist]

include h in
/-- The rings are the same. -/
theorem Disc.IsTwisted.openRing_eq {a b : ℝ} (hb : b ≤ D.radius) :
    D.openRing a b = W.openRing a b := by
  ext x
  rw [Disc.openRing, Disc.openRing, h.centre]
  refine (h.mem_preimage_iff (S := {z | dist z W.centre ∈ Ioo a b})
    fun z hz => mem_closedBall.2 (hz.2.le.trans hb)).trans ?_
  simp only [mem_ofPred_eq, dist_twist, mem_inter_iff, mem_preimage]

include h in
/-- The point of twisted coordinates. -/
theorem Disc.IsTwisted.symm_twist {z : Plane} (hz : dist z W.centre ≤ D.radius) :
    D.coord.symm (twist W.centre f z) = W.coord.symm z := by
  have hu : z ∈ upper := by
    have h1 := (abs_le.1 ((Real.dist_eq _ _).ge.trans
      (PiLp.dist_apply_le (p := 2) z W.centre 0))).1
    show (0 : ℝ) ≤ z 0
    have := h.off
    rw [h.centre] at this
    linarith
  have ht := W.mem_target (mem_closedBall.2 (hz.trans h.le)) hu
  have hx : W.coord.symm z ∈ D.carrier := (h.mem_iff _).2 ⟨W.coord_source ▸ W.coord.map_target ht,
    by rwa [W.coord.right_inv ht]⟩
  have e := h.coord_eq _ hx
  rw [W.coord.right_inv ht] at e
  rw [← e, D.coord.left_inv (by rw [D.coord_source]; exact hx.1)]

include h in
/-- The points in polar coordinates. -/
theorem Disc.IsTwisted.symm_polar {ρ : ℝ} (hρ : ρ ∈ Icc 0 D.radius) (a : ℝ) :
    D.coord.symm (polar D.centre ρ a) = W.coord.symm (polar W.centre ρ (a - f ρ)) := by
  rw [← h.symm_twist (z := polar W.centre ρ (a - f ρ))
    (by rw [dist_polar, abs_of_nonneg hρ.1]; exact hρ.2), twist_polar _ hρ.1, sub_add_cancel,
    h.centre]

/-- **Connected across a collar.** If each point of a set in the ring outside a circle is joined
there to the circle and the set has no point on a cut there, the set without the cut is connected
as it is within the circle. -/
theorem Disc.isPreconnected_collar {W : Disc X} (hW : W.radius < W.centre 0) {H : Set X}
    {T : ℝ → ℝ}
    {r R R₁ : ℝ} (hrR : r ≤ R) (hR : R₁ < W.radius)
    (hj : ∀ z ∈ FRS.ring (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' H) W.centre R R₁ ∩
        ball W.centre R₁, ∃ p, dist p W.centre = R ∧ p ∈ connectedComponentIn
          (FRS.ring (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' H) W.centre R R₁ ∩
            ball W.centre R₁) z)
    (hmiss : ∀ ρ ∈ Ico R R₁, W.coord.symm (polar W.centre ρ (T ρ)) ∉ H)
    (hconn : _root_.IsPreconnected {x | x ∈ H ∧ x ∈ W.chart.source ∧
      dist (W.coord x) W.centre ∈ Icc r R ∧
        x ≠ W.coord.symm (polar W.centre (dist (W.coord x) W.centre)
          (T (dist (W.coord x) W.centre)))}) (hRR₁ : R < R₁) :
    _root_.IsPreconnected {x | x ∈ H ∧ x ∈ W.chart.source ∧
      dist (W.coord x) W.centre ∈ Ico r R₁ ∧
        x ≠ W.coord.symm (polar W.centre (dist (W.coord x) W.centre)
          (T (dist (W.coord x) W.centre)))} := by
  set c := W.centre with hc
  set G := FRS.ring (closedBall c W.radius ∩ W.coord.symm ⁻¹' H) c R R₁ ∩ ball c R₁ with hG
  set B := {x | x ∈ H ∧ x ∈ W.chart.source ∧ dist (W.coord x) c ∈ Icc r R ∧
    x ≠ W.coord.symm (polar c (dist (W.coord x) c) (T (dist (W.coord x) c)))} with hB
  set S := {x | x ∈ H ∧ x ∈ W.chart.source ∧ dist (W.coord x) c ∈ Ico r R₁ ∧
    x ≠ W.coord.symm (polar c (dist (W.coord x) c) (T (dist (W.coord x) c)))} with hS
  have hBS : B ⊆ S := fun x hx => ⟨hx.1, hx.2.1, ⟨hx.2.2.1.1, hx.2.2.1.2.trans_lt hRR₁⟩, hx.2.2.2⟩
  have hGI : ∀ p ∈ G, dist p c ∈ Ico R R₁ ∧ W.coord.symm p ∈ H :=
    fun p hp => ⟨⟨not_lt.1 fun h' => hp.1.2.2 (mem_ball.2 h'), mem_ball.1 hp.2⟩, hp.1.1.2⟩
  have hupper : ∀ {p : Plane}, dist p c ≤ W.radius → p ∈ upper := fun {p} hp => by
    have h := (abs_le.1 ((Real.dist_eq _ _).ge.trans (PiLp.dist_apply_le (p := 2) p c 0))).1
    show (0 : ℝ) ≤ p 0
    linarith
  have hpS : ∀ p ∈ G, W.coord.symm p ∈ S ∧ dist (W.coord (W.coord.symm p)) c = dist p c := by
    intro p hp
    obtain ⟨hI, hH⟩ := hGI p hp
    have hle : dist p c ≤ W.radius := (hI.2.trans hR).le
    have ht := W.mem_target (mem_closedBall.2 hle) (hupper hle)
    have he := W.coord.right_inv ht
    refine ⟨⟨hH, W.coord_source ▸ W.coord.map_target ht, ?_, fun e => ?_⟩, by rw [he]⟩
    · rw [he]; exact ⟨hrR.trans hI.1, hI.2⟩
    · rw [he] at e
      exact hmiss _ hI (e ▸ hH)
  have hout : ∀ x ∈ S, R < dist (W.coord x) c → W.coord x ∈ G := fun x hx h =>
    ⟨⟨⟨mem_closedBall.2 (hx.2.2.1.2.trans hR).le, by
      rw [mem_preimage, W.coord.left_inv (by rw [W.coord_source]; exact hx.2.1)]
      exact hx.1⟩, mem_closedBall.2 hx.2.2.1.2.le, fun h' => h.le.not_gt (mem_ball.1 h')⟩,
      mem_ball.2 hx.2.2.1.2⟩
  have hjoin : ∀ x ∈ S, R < dist (W.coord x) c → ∃ J, J ⊆ S ∧ x ∈ J ∧
      _root_.IsPreconnected J ∧ (J ∩ B).Nonempty := fun x hx h => by
    obtain ⟨p, hp, hpc⟩ := hj _ (hout x hx h)
    have hsub := connectedComponentIn_subset G (W.coord x)
    refine ⟨W.coord.symm '' connectedComponentIn G (W.coord x), ?_,
      ⟨_, mem_connectedComponentIn (hout x hx h), W.coord.left_inv
        (by rw [W.coord_source]; exact hx.2.1)⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hpS q (hsub hq)).1
    · refine isPreconnected_connectedComponentIn.image _ (W.continuousOn_coord_symm.mono
        fun q hq => ?_)
      have hle := ((hGI q (hsub hq)).1.2.trans hR).le
      exact ⟨mem_closedBall.2 hle, hupper hle⟩
    · obtain ⟨⟨h1, h2, -, h4⟩, hd⟩ := hpS p (hsub hpc)
      exact ⟨_, ⟨p, hpc, rfl⟩, h1, h2, by rw [hd, hp]; exact ⟨hrR, le_rfl⟩, h4⟩
  rcases B.eq_empty_or_nonempty with hBe | ⟨x₀, hx₀⟩
  · suffices hSe : S = ∅ by rw [hSe]; exact isPreconnected_empty
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases le_or_gt (dist (W.coord x) c) R with h | h
    · exact (eq_empty_iff_forall_notMem.1 hBe) x ⟨hx.1, hx.2.1, ⟨hx.2.2.1.1, h⟩, hx.2.2.2⟩
    · obtain ⟨J, -, -, -, y, -, hy⟩ := hjoin x hx h
      exact (eq_empty_iff_forall_notMem.1 hBe) y hy
  refine isPreconnected_of_forall x₀ fun x hx => ?_
  rcases le_or_gt (dist (W.coord x) c) R with h | h
  · exact ⟨B, hBS, hx₀, ⟨hx.1, hx.2.1, ⟨hx.2.2.1.1, h⟩, hx.2.2.2⟩, hconn⟩
  · obtain ⟨J, hJS, hxJ, hJc, y, hyJ, hyB⟩ := hjoin x hx h
    exact ⟨B ∪ J, union_subset hBS hJS, Or.inl hx₀, Or.inr hxJ, hconn.union y hyB hyJ hJc⟩

end Net

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- An arc stays one in coordinates equal near the point. -/
theorem Network.IsArcAt.congr_disc {N : Network X} {W W' : Net.Disc X.carrier} {x : X.carrier}
    (h : N.IsArcAt W x) (hmem : x ∈ W'.openPart) (hc : W'.centre = W.centre)
    (hev : ∀ᶠ y in 𝓝 x, W'.coord y = W.coord y) : N.IsArcAt W' x where
  mem := hmem
  ne_centre := by rw [hev.self_of_nhds, hc]; exact h.ne_centre
  planar := h.planar
  ends := h.ends
  coupon := h.coupon
  germ := by
    filter_upwards [hev, h.germ] with y hy hg
    rw [hg, hy, hev.self_of_nhds, hc]

/-- The sign of an arc is the same in coordinates equal near the point. -/
theorem Network.Heads.congr_disc {N : Network X} {W W' : Net.Disc X.carrier} {x : X.carrier}
    {σ : ℝ} (h : N.Heads W x σ) (hc : W'.centre = W.centre)
    (hev : ∀ᶠ y in 𝓝 x, W'.coord y = W.coord y) : N.Heads W' x σ := by
  obtain ⟨r, s, hs, e, hpos⟩ := h
  refine ⟨r, s, hs, e, ?_⟩
  have hcont : ContinuousAt (fun u => (N.strand r u).1) s :=
    (N.continuousOn_fst_strand r).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have he : (W'.coord ∘ fun u => (N.strand r u).1) =ᶠ[𝓝 s] W.coord ∘ fun u => (N.strand r u).1 :=
    hcont.eventually (e.symm ▸ hev : ∀ᶠ y in 𝓝 (N.strand r s).1, W'.coord y = W.coord y)
  rw [Net.Disc.heading, he.deriv_eq, hc]
  rwa [show W'.coord (N.strand r s).1 = W.coord (N.strand r s).1 from he.self_of_nhds]

variable {D : Double X} {P : Model D}

/-- **The places of coupons** with respect to an annulus. -/
theorem IsAnnulusPart.coupon_cases {N : Network X} {W : Net.Disc X.carrier} {r₀ : ℝ}
    {hr₀ : 0 < r₀} {hr : r₀ ≤ W.radius} (h : IsAnnulusPart N W r₀ hr₀ hr)
    (c : Fin N.graph.coupons) :
    N.plaque c '' RibbonGraphB.unitSquare ⊆ W.openPart \ (W.shrink r₀ hr₀ hr).carrier ∨
      N.plaque c '' RibbonGraphB.unitSquare ⊆ (W.shrink r₀ hr₀ hr).openPart ∨
      Disjoint (N.plaque c '' RibbonGraphB.unitSquare) W.carrier := by
  refine (h.coupon c).imp_right fun hd => ?_
  have hconn : _root_.IsPreconnected (N.plaque c '' RibbonGraphB.unitSquare) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (N.plaque_contMDiffOn c).continuousOn
  refine (hconn.subset_or_subset (W.shrink r₀ hr₀ hr).isOpen_openPart
    W.isClosed_carrier.isOpen_compl ?_ fun x hx => ?_).imp_right disjoint_left.2
  · refine disjoint_compl_right.mono_left ?_
    exact (Net.Disc.openPart_subset_carrier _).trans (Net.Disc.carrier_shrink_subset _ _ _)
  · by_cases hxW : x ∈ W.carrier
    · exact Or.inl (by_contra fun hn => disjoint_left.1 hd hx ⟨hxW, hn⟩)
    · exact Or.inr hxW

/-- **At a circle with finitely many points** of the network there is none on the cut. -/
theorem CrossesOnceAtMost.notMem_of_finite {N : Network X} {W : Net.Disc X.carrier} {r₀ : ℝ}
    {hr₀ : 0 < r₀} {hr : r₀ ≤ W.radius} {t : ℝ → ℝ} (h : CrossesOnceAtMost N W r₀ hr₀ hr t)
    (hoff : W.radius < W.centre 0) {ρ : ℝ} (hρ : ρ ∈ Icc r₀ W.radius)
    (hfin : (N.trace ∩
      (W.chart.source ∩ {y | dist (W.coord y) W.centre = ρ})).Finite) :
    W.coord.symm (Net.polar W.centre ρ (t ρ)) ∉ N.trace := fun hm => by
  have hρ0 : 0 < ρ := hr₀.trans_le hρ.1
  have hρI : ρ ∈ Icc 0 W.radius := ⟨hρ0.le, hρ.2⟩
  have hd : ∀ a, dist (W.coord (W.coord.symm (Net.polar W.centre ρ a))) W.centre = ρ := fun a => by
    rw [(Net.Disc.polar_point hoff hρI a).2, Net.dist_polar, abs_of_pos hρ0]
  have hgerm := h.arc _ ⟨hm, ⟨ρ, hρ, rfl⟩⟩
  rw [hd] at hgerm
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (((Net.Disc.continuous_circlePoint hoff hρI).tendsto (t ρ)).eventually hgerm)
  set e := min η 1 / 2
  have he : 0 < e := by positivity
  have he2 : 2 * e = min η 1 := by simp only [e]; ring
  refine (hfin.subset ?_).not_infinite ((Icc_infinite (show t ρ - e < t ρ + e by linarith)).image
    (Net.Disc.injOn_circlePoint hoff ⟨hρ0, hρ.2⟩ (p := t ρ - e) (q := t ρ + e) (by
      linarith [min_le_right η 1, Real.pi_gt_three])))
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(hball ?_).2 (hd a), (Net.Disc.polar_point hoff hρI a).1.1, hd a⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ha.1, ha.2, min_le_left η 1]

/-- **A drawn network is level** outside the zones beyond the collar. -/
theorem IsDrawnAlong.isLevelIn_deep {G V E : Set X.carrier}
    {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
    (hK : IsDrawnAlong P G V E disc K) : K.IsLevelIn {x | 1 < P.depth x ∧ x ∉ P.zones} := by
  have hm : ∀ {x}, 1 < P.depth x ∧ x ∉ P.zones → x ∈ P.reach P.zonesᶜ := fun h =>
    Model.mem_reach_compl_zones (by linarith [h.1]) h.2
  exact ⟨fun r s hs hx => hK.planar.slice r s hs (hm hx),
    fun r s hs hx => hK.planar.inner r s hs (hm hx) hx.1,
    fun r s hs hx => ⟨1, 0, one_pos, by
      rw [hK.planar.framing r s hs (hm hx), one_smul, zero_smul, add_zero]⟩⟩

end FRS

end DefectTQFT

end
