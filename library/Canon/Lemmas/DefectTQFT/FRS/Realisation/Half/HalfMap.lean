/-
A rectangle over a half disc and a band below it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfConstants
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfCovers
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfEdges

/-!
# A rectangle over a half disc

A closed set of the plane is nice in a half disc at the line.  An embedded rectangle is found in
which the line is a vertical, the half disc lies left of it in the unit square, the set leaves it
upwards along verticals, and below the line a band and the perpendicular through the centre lie in
it, the perpendicular leaving it downwards along a vertical.

## Main results

* `DefectTQFT.FRS.exists_halfMap`: the embedding.
-/

open Set Filter Metric RibbonGraphB Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir)

/-- **The rectangle over a half disc.** -/
theorem exists_halfMap {G : Set Plane} (hG : IsClosed G) {c : Plane} (hc : c 0 = 0)
    {rb r₀ r₁ R θ σ : ℝ} (hrb : 0 < rb) (hrb₁ : rb < r₁) (hr₀ : r₀ < r₁) (hR : r₁ < R)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hσ : σ ^ 2 = 1)
    (hfin : (G ∩ sphere c r₁ ∩ {z | 0 < z 0}).Finite)
    (hcross : ∀ p ∈ G ∩ sphere c r₁ ∩ {z | 0 < z 0}, ∃ γ : ℝ → Plane, γ 0 = p ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧ 0 < ⟪deriv γ 0, p - c⟫ ∧
      ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z)
    (hends : ∀ e ∈ sphere c r₁, e 0 = 0 → ∀ᶠ z in 𝓝 e, 0 ≤ z 0 → z ∈ G → z 0 = 0) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ (U : Set (ℝ × ℝ)) (Q : ℝ × ℝ → Plane) (n : ℕ) (a : Fin n → ℝ)
      (ℓ β u₁ ε : ℝ),
      IsOpen U ∧ columnRect ⊆ U ∧ ContDiffOn ℝ ∞ Q U ∧ InjOn Q U ∧
      (∀ q ∈ U, 0 < σ * area (fderiv ℝ Q q (1, 0)) (fderiv ℝ Q q (0, 1))) ∧
      MapsTo Q U (foldDomain c R τ) ∧
      ℓ ∈ Ioo (0 : ℝ) 1 ∧ β ∈ Ioo ℓ 1 ∧ StrictMono a ∧ (∀ i, a i ∈ Ioo (0 : ℝ) ℓ) ∧
      0 < ε ∧ u₁ < -(θ * τ) ∧
      -- the sides of the line
      (∀ q ∈ U, (q.1 < ℓ → 0 < Q q 0) ∧ (q.1 = ℓ → Q q 0 = 0) ∧ (ℓ < q.1 → Q q 0 < 0)) ∧
      -- the figure does not meet the sides of the rectangle
      (∀ q ∈ columnRect, ((0 ≤ Q q 0 ∧ Q q ∈ G) ∨ Q q ∈ foldBand c rb θ τ) →
        q.1 ∈ Ioo (0 : ℝ) 1) ∧
      -- near the top
      (∀ q ∈ columnRect, 1 - ε ≤ q.2 →
        (q.1 < ℓ → r₀ < dist (Q q) c ∧ (Q q ∈ G ↔ q.1 ∈ range a)) ∧
        (ℓ < q.1 → Q q ∉ foldBand c rb θ τ)) ∧
      -- near the bottom
      (∀ q ∈ columnRect, q.2 ≤ ε →
        (q.1 < ℓ → Q q ∉ G) ∧ (q.1 = β → Q q 1 = c 1 ∧ Q q 0 < -(θ * τ)) ∧
        (ℓ < q.1 → Q q ∈ foldBand c rb θ τ → q.1 = β)) ∧
      -- the half disc
      MapsTo Q {q ∈ unitSquare | q.1 ≤ ℓ} (closedBall c r₁) ∧
      (∀ q ∈ openSquare, q.1 ≤ ℓ → Q q ∈ ball c r₁) ∧
      (∀ i, Q (a i, 1) ∈ sphere c r₁) ∧ Q (ℓ, 1) ∈ sphere c r₁ ∧
      G ∩ closedBall c r₁ ∩ {z | 0 < z 0} ⊆ Q '' (Ioo 0 ℓ ×ˢ Ioc 0 1) ∧
      G ∩ ball c r₁ ∩ {z | 0 < z 0} ⊆ Q '' (Ioo 0 ℓ ×ˢ Ioo 0 1) ∧
      (∀ z : Plane, z 0 = 0 → |z 1 - c 1| ≤ rb → z ∈ Q '' ({ℓ} ×ˢ Ioo 0 1)) ∧
      -- the band and the leg
      (∀ z : Plane, z 0 ∈ Ico (-(θ * τ)) 0 → |z 1 - c 1| ≤ rb →
        z ∈ Q '' (Ioo ℓ 1 ×ˢ Ioo 0 1)) ∧
      Q (β, 0) 0 = u₁ ∧
      ∀ z : Plane, z 1 = c 1 → z 0 < 0 →
        (z ∈ Q '' unitSquare ↔ u₁ ≤ z 0) ∧ (u₁ < z 0 → z ∈ Q '' (Ioo ℓ 1 ×ˢ Ioo 0 1)) := by
  have hr : 0 < r₁ := hrb.trans hrb₁
  have hrr : 0 < r₁ - rb := sub_pos.2 hrb₁
  obtain ⟨L₀, n, b, h, δc, hL₀, hL₀B, hbmono, hb, hh, hh0, hδc, hbound, hgraphs⟩ :=
    exists_halfGraphs (σ := σ) hG hc hr hσ hfin hcross hends (2 * r₁ / (r₁ - rb))
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ > (0 : ℝ), ∀ i, ρ ≤ -b i := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ -b i := eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (neg_pos.2 (hb i).1))
    obtain ⟨ρ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  obtain ⟨S, κ, hκ0, hκle, hSs, hSd, hSfix, hSb⟩ := exists_straightShear hbmono.injective hh hh0
    (κ₀ := min (δc / 2) (1 / 4)) (lt_min (half_pos hδc) (by norm_num)) hρ
  have hκc : κ < δc := (hκle.trans (min_le_left _ _)).trans_lt (half_lt_self hδc)
  have hSnonneg : ∀ y t, 0 ≤ y → S y t = y := fun y t hy => hSfix y t fun i =>
    le_trans (by linarith [hρb i]) (le_abs_self _)
  have hSleft : ∀ t, S (-(4 * L₀ + 1 + ρ)) t = -(4 * L₀ + 1 + ρ) := fun t => hSfix _ t fun i =>
    le_trans (by linarith [(hb i).2]) (neg_le_abs _)
  obtain ⟨τ₀, hτ₀, hcharts⟩ := exists_forall_halfChart hc hrb hrb₁ hr₀ hR hθ hσ hL₀
    (L := 4 * L₀ + 1 + ρ) (by linarith) hκ0 hSs hSd hSnonneg
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨H, hHL, hHS, hkτ, hv₁τ, hslope, hδκ, hin, htop, hball, hup, hband⟩ := hcharts τ hτ
  have hδ := H.bend.δ_pos
  have hrect := H.columnRect_subset
  set a : Fin n → ℝ := fun i => (H.left + b i) / H.width with ha
  have hpa : ∀ i, H.place (a i) = b i := fun i => H.place_div (b i)
  have haI : ∀ i, a i ∈ Ioo 0 H.line := fun i =>
    ⟨div_pos (by linarith [(hb i).2]) H.width_pos,
      (H.place_sign _).1.1 (by rw [hpa]; exact (hb i).1)⟩
  -- the set above the line
  have hupG : ∀ q ∈ H.dom, q.1 < H.line → H.toFun q ∈ G → 1 - (H.coord q).2 ≤ L₀ ∧
      -S (H.place q.1) (H.coord q).2 * (1 - (H.coord q).2) ^ 2 ≤ L₀ := fun q hq hx hqG => by
    obtain ⟨-, hlt, he⟩ := H.apply_left hq hx.le
    rw [hHS] at hlt he
    exact hbound _ _ (hlt hx) (H.height_lt hq).2.1 (he ▸ hqG)
  have hlowT : ∀ q : ℝ × ℝ, q.2 ≤ 1 / 4 → H.place q.1 ≤ H.v₁ →
      (H.coord q).2 ≤ -(L₀ + 2) := fun q hq hv => by
    have h1 := (H.bend.snd_of_le (p := (H.place q.1, q.2)) hq).1
    have h2 : H.slope * (H.w - H.v₁) ≤ H.slope * (H.w - H.place q.1) :=
      mul_le_mul_of_nonneg_left (by linarith) H.bend.a_pos.le
    show (bendMap _ _ _ _ _ (H.place q.1, q.2)).2 ≤ _
    linarith
  have hcover : ∀ z ∈ G ∩ closedBall c r₁ ∩ {z | 0 < z 0}, ∃ q ∈ Ioo 0 H.line ×ˢ Ioc (0 : ℝ) 1,
      H.toFun q = z ∧ (dist z c < r₁ → q.2 < 1) := fun z hz =>
    H.exists_eq_upper hbound hslope (by linarith) (by rw [hHL, hHS]; exact hSleft)
      hz.1.1 hz.1.2 hz.2
  have hbelow : ∀ z : Plane, z 0 ≤ 0 → |z 1 - c 1| ≤ rb →
      (-(θ * τ) ≤ z 0 ∨ z 1 = c 1 ∧ -(2 * r₁ * (H.w + H.shift)) < z 0) →
      ∃ q, q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ H.toFun q = z ∧
        (z 0 = 0 → q.1 = H.line) ∧ (z 0 < 0 → H.line < q.1) := fun z hz hzw hcase =>
    H.exists_eq_below hrb₁ hθ.1 hτ.1 hv₁τ hslope hL₀B hup hband hz hzw hcase
  have hmemT : ∀ {z : Plane}, z 1 = c 1 → |z 1 - c 1| ≤ rb := fun e => by
    rw [e, sub_self, abs_zero]
    exact hrb.le
  refine ⟨H.dom, H.toFun, n, a, H.line, H.leg, -(2 * r₁ * (H.w + H.shift)), 1 / 4, H.isOpen_dom,
    hrect, H.contDiffOn, H.injOn, fun q hq => H.area_pos hq,
    H.mapsTo_foldDomain hτ.1 hkτ (by linarith) hball, H.line_mem, H.leg_mem,
    fun i j hij => by simp only [ha]; gcongr; exacts [H.width_pos, hbmono hij], haI, by norm_num,
    ?_, fun q hq => H.apply_sides hq, ?_, ?_, ?_,
    fun q hq => mem_closedBall.2
      ((H.dist_left (hrect (unitSquare_subset_columnRect hq.1)) hq.2).1 hq.1.2.2),
    fun q hq hx => mem_ball.2
      ((H.dist_left (hrect (openSquare_subset_columnRect hq)) hx).2.1 hq.2.2),
    fun i => mem_sphere.2 ((H.dist_left (hrect ⟨⟨(haI i).1.le,
      ((haI i).2.trans H.line_mem.2).le⟩, by norm_num, by norm_num⟩) (haI i).2.le).2.2 rfl),
    mem_sphere.2 ((H.dist_left (hrect ⟨⟨H.line_mem.1.le, H.line_mem.2.le⟩, by norm_num,
      by norm_num⟩) le_rfl).2.2 rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : H.v₁ < H.w := H.bend.v₁_lt.trans H.bend.v₂_lt
    linarith [mul_lt_mul_of_pos_left (show H.v₁ < H.w + H.shift by linarith) (mul_pos two_pos hr)]
  · exact fun q hq hfig => H.mem_Ioo_of_figure hbound (by linarith)
      (by rw [hHL, hHS]; exact hSleft) hv₁τ hq hfig
  · exact fun q hq hε => ⟨fun hx => H.mem_iff_top hgraphs (fun i t ht => hHS ▸ hSb i t ht) hpa
      hκc hδκ hin hq (by linarith) hx,
      fun hx => H.notMem_foldBand_top hq hx (by linarith) htop hrb⟩
  · -- near the bottom
    intro q hq hε
    refine ⟨fun hx hqG => ?_, fun hx => ?_, fun hx hmem =>
      H.eq_leg_of_mem_foldBand hq hx hε hv₁τ hrb₁ ?_ hmem⟩
    · linarith [(hupG q (hrect hq) hx hqG).1,
        hlowT q hε (by linarith [(H.place_sign q.1).1.2 hx, H.bend.v₁_pos])]
    · obtain ⟨h1, h2⟩ := H.apply_leg (t := q.2) ⟨hq.2.1, hε⟩
      rw [show q = (H.leg, q.2) from Prod.ext hx rfl]
      refine ⟨h1, h2.trans_lt ?_⟩
      have : H.v₁ ≤ H.w + H.shift * (1 - q.2) := by
        nlinarith [H.bend.v₁_lt, H.bend.v₂_lt]
      linarith [mul_le_mul_of_nonneg_left this (mul_pos two_pos hr).le]
    · rw [hslope]
      rw [div_le_iff₀ hrr] at hL₀B
      linarith
  · intro z hz
    obtain ⟨q, hq, hqz, -⟩ := hcover z hz
    exact ⟨q, hq, hqz⟩
  · intro z hz
    obtain ⟨q, hq, hqz, hlt⟩ := hcover z ⟨⟨hz.1.1, ball_subset_closedBall hz.1.2⟩, hz.2⟩
    exact ⟨q, ⟨hq.1, hq.2.1, hlt hz.1.2⟩, hqz⟩
  · intro z hz hzw
    obtain ⟨q, hq, hqz, h1, -⟩ := hbelow z hz.le hzw
      (.inl (by rw [hz]; nlinarith [hθ.1, hτ.1]))
    exact ⟨q, ⟨h1 hz, hq.2⟩, hqz⟩
  · intro z hz hzw
    obtain ⟨q, hq, hqz, -, h2⟩ := hbelow z hz.2.le hzw (.inl hz.1)
    exact ⟨q, ⟨⟨h2 hz.2, hq.1.2⟩, hq.2⟩, hqz⟩
  · have := (H.apply_leg (t := 0) ⟨by norm_num, by norm_num⟩).2
    rwa [sub_zero, mul_one] at this
  · intro z hz1 hz0
    have hint : -(2 * r₁ * (H.w + H.shift)) < z 0 →
        z ∈ H.toFun '' (Ioo H.line 1 ×ˢ Ioo (0 : ℝ) 1) := fun h => by
      obtain ⟨q, hq, hqz, -, h2⟩ := hbelow z hz0.le (hmemT hz1) (.inr ⟨hz1, h⟩)
      exact ⟨q, ⟨⟨h2 hz0, hq.1.2⟩, hq.2⟩, hqz⟩
    refine ⟨⟨?_, fun h => ?_⟩, hint⟩
    · rintro ⟨q, hq, rfl⟩
      have hqU := hrect (unitSquare_subset_columnRect hq)
      have hx : H.line < q.1 := not_le.1 fun hle => by
        rcases hle.lt_or_eq with h | h
        · linarith [(H.apply_sides hqU).1 h]
        · linarith [(H.apply_sides hqU).2.1 h]
      obtain ⟨-, hw⟩ := H.axis hqU hx (by linarith [hq.2.1]) hz1
      obtain ⟨h0, -, -⟩ := H.apply_right hqU hx.le
      have hV := (H.bend.fst_mem (p := (H.place q.1, q.2))
        ⟨hqU.1.2.1.le, hqU.1.2.2.le⟩).2.2 hq.2.1
      have hA : (halfShape H.v₁ (H.coord q)).1 ≤ H.w + H.shift :=
        (mul_le_of_le_one_right h0 (halfScale_mem _).2).trans
          (show (bendMap _ _ _ _ _ (H.place q.1, q.2)).1 ≤ _ by linarith)
      rw [H.apply_right_zero hqU hx.le]
      linarith [mul_le_mul_of_nonneg_left hA (mul_pos two_pos hr).le]
    · rcases h.lt_or_eq with h | h
      · obtain ⟨q, hq, hqz⟩ := hint h
        exact ⟨q, ⟨⟨(H.line_mem.1.trans hq.1.1).le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩, hqz⟩
      · obtain ⟨h1, h2⟩ := H.apply_leg (t := 0) ⟨by norm_num, by norm_num⟩
        refine ⟨(H.leg, 0), ⟨⟨(H.line_mem.1.trans H.leg_mem.1).le, H.leg_mem.2.le⟩, by norm_num,
          by norm_num⟩, PiLp.ext fun i => ?_⟩
        fin_cases i
        · show H.toFun (H.leg, 0) 0 = z 0
          rw [h2, ← h, sub_zero, mul_one]
        · show H.toFun (H.leg, 0) 1 = z 1
          rw [h1, hz1]

end DefectTQFT.FRS

end
