import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeCone

/-!
# A square across an edge on which both polygons are affine

Every edge has a point around which a small square of the surface is, on each of its two halves,
an affine image of a part of the polygon on that side, the middle line running along the edge.

## Main results

* `BordismPresentation.StringNets.exists_edgeDisc`: the square.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- Over a stretch on which the rim is straight the cone is one injective affine map. -/
theorem exists_rimCone_affine {q : ℂ} (hq : q ∈ openUnitSquare) {a b a' b' : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (ha' : a ≤ a') (hab' : a' < b') (hb' : b' ≤ b) {R : ℂ →ᵃ[ℝ] ℂ}
    (hR : ∀ x ∈ Icc a' b', R (x : ℝ) = rim x) :
    ∃ T : ℂ →ᵃ[ℝ] ℂ, Function.Injective T ∧
      ∀ z ∈ coneTriangle, a + (b - a) * coneTime z ∈ Icc a' b' → rimCone q a b z = T z := by
  set T := coneAffine q a b (R 0) (R.linear 1)
  have key : ∀ z ∈ coneTriangle, a + (b - a) * coneTime z ∈ Icc a' b' →
      rimCone q a b z = T z := by
    intro z hz hs
    have hd : 1 - 2 * z.im ≠ 0 := by linarith [hz.2.1, hz.2.2]
    set s := a + (b - a) * coneTime z with hsdef
    have hsz : (1 - 2 * z.im) * s = (1 - 2 * z.im) * a + (b - a) * (z.re - z.im) := by
      rw [hsdef, coneTime]; field_simp
    have hlin : rim s = R 0 + s • R.linear 1 := by
      rw [← hR s hs, ← map_smul, show s • (1 : ℂ) = (s : ℂ) by simp, add_comm, ← vadd_eq_add,
        ← R.map_vadd]
      simp
    show _ = coneAffine q a b (R 0) (R.linear 1) z
    rw [coneAffine_apply, rimCone, hlin, smul_sub, smul_add, smul_smul, hsz]
    module
  refine ⟨T, T.linear_injective_iff.1 ((injective_iff_map_eq_zero _).2 fun v hv => ?_), key⟩
  -- two nearby points of the open part with the same image are equal
  set t : ℝ := ((a' + b') / 2 - a) / (b - a) with ht
  have hab₀ : 0 < b - a := sub_pos.2 hab
  have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hab₀, (div_lt_one hab₀).2 (by linarith)⟩
  have htm : a + (b - a) * t = (a' + b') / 2 := by rw [ht]; field_simp; ring
  obtain ⟨h, hh, hh'⟩ : ∃ h : ℝ, 0 < h ∧ h < t ∧ h < 1 - t :=
    ⟨min t (1 - t) / 2, by have := lt_min ht01.1 (sub_pos.2 ht01.2); linarith,
      by have := min_le_left t (1 - t); linarith [ht01.1],
      by have := min_le_right t (1 - t); linarith [ht01.2]⟩
  -- a point on the ray at the middle time, above the interval
  set z : ℂ := ⟨t * (1 - 2 * h) + h, h⟩ with hz
  have hd : (1 - 2 * h) ≠ 0 := by linarith
  have hzT : coneTime z = t := by simp [coneTime, hz, hd]
  have hz0 : z ∈ {w : ℂ | 0 < w.im ∧ w.im < w.re ∧ w.im < 1 - w.re} := by
    refine ⟨hh, ?_, ?_⟩ <;> simp [hz] <;> nlinarith [ht01.1, ht01.2]
  have hop : IsOpen {w : ℂ | 0 < w.im ∧ w.im < w.re ∧ w.im < 1 - w.re} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_im Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im (continuous_const.sub Complex.continuous_re)))
  have hsub : {w : ℂ | 0 < w.im ∧ w.im < w.re ∧ w.im < 1 - w.re} ⊆ coneTriangle :=
    fun w hw => ⟨hw.1.le, hw.2.1, hw.2.2⟩
  have hev : ∀ᶠ w in 𝓝 z, w ∈ coneTriangle ∧ a + (b - a) * coneTime w ∈ Icc a' b' := by
    have hc : ContinuousAt coneTime z :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (show 1 - 2 * z.im ≠ 0 from hd)
    filter_upwards [hop.mem_nhds hz0,
      (continuousAt_const.add (continuousAt_const.mul hc)).eventually
      (Icc_mem_nhds (show a' < a + (b - a) * coneTime z by rw [hzT, htm]; linarith)
        (show a + (b - a) * coneTime z < b' by rw [hzT, htm]; linarith))] with w h1 h2
    exact ⟨hsub h1, h2⟩
  have hcont : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [hz])
  obtain ⟨r, ⟨hr, hrs⟩, hr0 : r ≠ 0⟩ :=
    (((hcont.eventually hev).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      self_mem_nhdsWithin).exists
  obtain ⟨hzC, hzs⟩ := hev.self_of_nhds
  have he : T (z + r • v) = T z := by
    rw [add_comm, ← vadd_eq_add, T.map_vadd, map_smul, hv, smul_zero, zero_vadd]
  rw [← key _ hr hrs, ← key z hzC hzs] at he
  have := injOn_rimCone hq ha hab hb hr hzC he
  exact (smul_eq_zero.1 (add_eq_left.1 this)).resolve_left hr0

/-- Two intervals have, at a common time, cones over straight stretches of the rim, so near the
point of that time on the middle line both are affine. -/
theorem exists_affine_time {q q' : ℂ} (hq : q ∈ openUnitSquare) (hq' : q' ∈ openUnitSquare)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' < b')
    (hb' : b' ≤ 1) :
    ∃ (u : ℝ) (T T' : ℂ →ᵃ[ℝ] ℂ), u ∈ Ioo (0 : ℝ) 1 ∧ Function.Injective T ∧
      Function.Injective T' ∧ ∀ᶠ w in 𝓝 (u : ℂ), w ∈ edgeRhombus ∧
        (0 ≤ w.im → rimCone q a b w = T w) ∧
          (w.im ≤ 0 → rimCone q' a' b' (similarity (-1) 1 w) = T' (similarity (-1) 1 w)) := by
  have hab₀ := sub_pos.2 hab
  have hab₁ := sub_pos.2 hab'
  obtain ⟨s₁, s₂, hs₁, hs, hs₂, R, -, hR, -, -⟩ := exists_rim_eq_affine ha hab hb
  set t₁ := (s₁ - a) / (b - a) with ht₁
  set t₂ := (s₂ - a) / (b - a) with ht₂
  have ht₀ : 0 ≤ t₁ := div_nonneg (by linarith) hab₀.le
  have ht : t₁ < t₂ := div_lt_div_of_pos_right (by linarith) hab₀
  have ht' : t₂ ≤ 1 := (div_le_one hab₀).2 (by linarith)
  obtain ⟨r₁, r₂, hr₁, hr, hr₂, R', -, hR', -, -⟩ :=
    exists_rim_eq_affine (a := a' + (b' - a') * (1 - t₂)) (b := a' + (b' - a') * (1 - t₁))
      (by nlinarith) (by nlinarith) (by nlinarith)
  obtain ⟨T, hT, hp⟩ := exists_rimCone_affine hq ha hab hb hs₁ hs hs₂ hR
  obtain ⟨T', hT', hm⟩ := exists_rimCone_affine hq' ha' hab' hb' (by nlinarith : a' ≤ r₁) hr
    (by nlinarith : r₂ ≤ b') hR'
  set u : ℝ := 1 - ((r₁ + r₂) / 2 - a') / (b' - a') with hu
  have hum : a' + (b' - a') * (1 - u) = (r₁ + r₂) / 2 := by rw [hu]; field_simp; ring
  have hu₁ : t₁ < u := by
    by_contra h'
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hab₁.le]
  have hu₂ : u < t₂ := by
    by_contra h'
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hab₁.le]
  have hus : a + (b - a) * u ∈ Ioo s₁ s₂ := by
    rw [ht₁, div_lt_iff₀ hab₀] at hu₁
    rw [ht₂, lt_div_iff₀ hab₀] at hu₂
    constructor <;> linarith [mul_comm u (b - a)]
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.trans_lt hu₁, hu₂.trans_le ht'⟩
  have hcont : ∀ t : ℝ, ContinuousAt coneTime (t : ℂ) := fun t =>
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hflip : Tendsto (similarity (-1) 1) (𝓝 (u : ℂ)) (𝓝 ((1 - u : ℝ) : ℂ)) := by
    refine (AffineMap.continuous_of_finiteDimensional _).tendsto' _ _ ?_
    simp; ring
  refine ⟨u, T, T', hu01, hT, hT', ?_⟩
  have hrh : ∀ᶠ w in 𝓝 (u : ℂ), w ∈ edgeRhombus :=
    isOpen_edgeRhombus.mem_nhds ⟨by simpa using hu01.1, by simpa using hu01.2⟩
  filter_upwards [hrh, (continuousAt_const.add (continuousAt_const.mul (hcont u))).eventually
      (Icc_mem_nhds (show s₁ < a + (b - a) * coneTime (u : ℂ) by simpa [coneTime] using hus.1)
        (show a + (b - a) * coneTime (u : ℂ) < s₂ by simpa [coneTime] using hus.2)),
    hflip.eventually ((continuousAt_const.add (continuousAt_const.mul (hcont (1 - u)))).eventually
      (Icc_mem_nhds (show r₁ < a' + (b' - a') * coneTime ((1 - u : ℝ) : ℂ) by
          simp [coneTime]; linarith)
        (show a' + (b' - a') * coneTime ((1 - u : ℝ) : ℂ) < r₂ by
          simp [coneTime]; linarith)))] with w h1 h2 h3
  exact ⟨h1, fun h => hp _ (mem_coneTriangle h1 h) h2,
    fun h => hm _ (similarity_mem_coneTriangle h1 h) h3⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **A square across an edge.**  Round the point of `d` at some time `u` a square of side `δ` has
its upper half in the polygon on the left, its lower half in that on the right, both affine in
the coordinates of the polygons. -/
theorem exists_edgeDisc (Δ : CellDecomposition σ M base) {f g : F} {d : D}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d)
    (j' : Fin (_root_.StringNet.walk M (base.1 g)).length)
    (hj' : (_root_.StringNet.walk M (base.1 g)).get j' = M.flip d) :
    ∃ (h : ℂ → S) (u δ : ℝ) (Lp Lm : ℂ →ᵃ[ℝ] ℂ),
      IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧ Function.Injective Lp ∧ Function.Injective Lm ∧
      0 < δ ∧ δ < u ∧ δ < 1 - u ∧
      (∀ z ∈ unitSquare, 1 / 2 ≤ z.im →
        Lp z ∈ unitSquare ∧ (1 / 2 < z.im → Lp z ∈ openUnitSquare) ∧ h z = Δ.cell f (Lp z)) ∧
      (∀ z ∈ unitSquare, z.im ≤ 1 / 2 →
        Lm z ∈ unitSquare ∧ (z.im < 1 / 2 → Lm z ∈ openUnitSquare) ∧ h z = Δ.cell g (Lm z)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        Lp ⟨x, 1 / 2⟩ =
            rim ((j + (u + δ * (x - 1 / 2))) / (_root_.StringNet.walk M (base.1 f)).length) ∧
          Lm ⟨x, 1 / 2⟩ =
            rim ((j' + (1 - (u + δ * (x - 1 / 2)))) / (_root_.StringNet.walk M (base.1 g)).length) ∧
          h ⟨x, 1 / 2⟩ = Δ.arc d (u + δ * (x - 1 / 2)) := by
  obtain ⟨a1, a2, a3⟩ := side_interval j
  obtain ⟨b1, b2, b3⟩ := side_interval j'
  set a := (j : ℝ) / (_root_.StringNet.walk M (base.1 f)).length with ha
  set b := ((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length with hb
  set a' := (j' : ℝ) / (_root_.StringNet.walk M (base.1 g)).length with ha'
  set b' := ((j' : ℝ) + 1) / (_root_.StringNet.walk M (base.1 g)).length with hb'
  have c1 : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare := by
    norm_num [openUnitSquare, Complex.mem_reProdIm]
  obtain ⟨u, Tp, Tm, hu01, hTp, hTm, hev⟩ :=
    exists_affine_time c1 c1 a1 a2 a3 b1 b2 b3
  set c : ℂ := ⟨1 / 2, 1 / 2⟩ with hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδε, hδu, hδu'⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ δ < u ∧ δ < 1 - u := by
    refine ⟨min ε (min u (1 - u)) / 2, ?_, ?_, ?_, ?_⟩
    all_goals
      have := min_le_left ε (min u (1 - u))
      have := min_le_right ε (min u (1 - u))
      have := min_le_left u (1 - u)
      have := min_le_right u (1 - u)
      have := lt_min hε (lt_min hu01.1 (sub_pos.2 hu01.2))
      linarith
  set A := similarity (δ : ℂ) ((u : ℂ) - (δ : ℂ) * c) with hA
  have hAz : ∀ z, A z = (δ : ℂ) * (z - c) + u := fun z => by simp [hA]; ring
  have hin : ∀ z ∈ unitSquare, A z ∈ edgeRhombus ∧
      (0 ≤ (A z).im → rimCone c a b (A z) = Tp (A z)) ∧ ((A z).im ≤ 0 →
        rimCone c a' b' (similarity (-1) 1 (A z)) = Tm (similarity (-1) 1 (A z))) := by
    intro z hz
    refine hball ?_
    rw [hAz, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
    have hn : ‖z - c‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hx : |(z - c).re| ≤ 1 / 2 := abs_le.2 (by constructor <;> simp [hc] <;> linarith)
      have hy : |(z - c).im| ≤ 1 / 2 := abs_le.2 (by constructor <;> simp [hc] <;> linarith)
      linarith
    nlinarith
  have him : ∀ z, (A z).im = δ * (z.im - 1 / 2) := fun z => by simp [hAz, hc]
  have hP := isPlaneChart_edgeMap Δ hj hj' c1 c1 fun _ => rfl
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ (edgeMap Δ j j' c c ∘ A) := by
    refine (hP.disc A (det_similarity_linear_pos (by exact_mod_cast hδ.ne') _)
      (image_subset_iff.2 fun z hz => (hin z hz).1)).mono ?_
    rintro _ ⟨w, hw, rfl⟩ hp
    rcases lt_trichotomy w.im 0 with h | h | h
    · obtain ⟨x, hx, hxe⟩ := edgeMap_mem_right (f := f) (j := j) (q := c) Δ c1 hw h
      exact Δ.cell_notMem g x hx (hxe.symm ▸ Or.inl hp)
    · have hwr : w.re ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨h1, h2⟩ := hw
        simp only [h, abs_zero] at h1 h2
        exact ⟨h1, by linarith⟩
      rw [show w = (w.re : ℂ) from Complex.ext (by simp) (by simp [h]),
        edgeMap_real Δ hj (Ioo_subset_Icc_self hwr)] at hp
      exact Δ.arc_notMem d _ hwr hp
    · obtain ⟨x, hx, hxe⟩ := edgeMap_mem_left (g := g) (j' := j') (q' := c) Δ c1 hw h
      exact Δ.cell_notMem f x hx (hxe.symm ▸ Or.inl hp)
  have hR2 : ∀ w, similarity (-1) 1 w = 1 - w := fun w => by simp; ring
  refine ⟨_, u, δ, Tp.comp A, Tm.comp ((similarity (-1) 1).comp A), hd, ?_, ?_, hδ, hδu, hδu',
    fun z hz hzi => ?_, fun z hz hzi => ?_, fun x hx => ?_⟩
  · refine hTp.comp fun x y h => ?_
    simpa [hAz, hδ.ne'] using h
  · refine hTm.comp fun x y h => ?_
    simpa [hR2, hAz, hδ.ne'] using h
  · obtain ⟨h1, h2, -⟩ := hin z hz
    have h0 : 0 ≤ (A z).im := by rw [him]; nlinarith
    have hT : rimCone c a b (A z) = (Tp.comp A) z := h2 h0
    obtain ⟨m1, m2⟩ := rimCone_mem c1 a1 a2 a3 (mem_coneTriangle h1 h0)
    rw [hT] at m1 m2
    refine ⟨m1, fun h => m2 (by rw [him]; nlinarith), ?_⟩
    rw [Function.comp_apply, edgeMap, if_pos h0, hT]
  · obtain ⟨h1, -, h3⟩ := hin z hz
    have h0 : (A z).im ≤ 0 := by rw [him]; nlinarith
    have hC := similarity_mem_coneTriangle h1 h0
    have hT : rimCone c a' b' (similarity (-1) 1 (A z)) =
        (Tm.comp ((similarity (-1) 1).comp A)) z := h3 h0
    obtain ⟨m1, m2⟩ := rimCone_mem c1 b1 b2 b3 hC
    rw [hT] at m1 m2
    refine ⟨m1, fun h => m2 ?_, ?_⟩
    · rw [hR2, Complex.sub_im, him]
      simp only [Complex.one_im]
      nlinarith
    · rw [Function.comp_apply, edgeMap_of_im_nonpos Δ hj hj' h1 h0, hT]
  · have hz : (⟨x, 1 / 2⟩ : ℂ) ∈ unitSquare := ⟨hx, by norm_num, by norm_num⟩
    obtain ⟨h1, h2, h3⟩ := hin _ hz
    set y := u + δ * (x - 1 / 2) with hy
    have hAx : A ⟨x, 1 / 2⟩ = (y : ℂ) := by
      (apply Complex.ext <;> simp [hAz, hc, hy]); ring
    rw [hAx] at h1 h2 h3
    have hy1 : y ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨g1, g2⟩ := h1
      simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re] at g1 g2
      exact ⟨g1.le, by linarith⟩
    have hs' : similarity (-1) 1 (y : ℂ) = ((1 - y : ℝ) : ℂ) := by simp; ring
    have hsum : ∀ (i m s : ℝ), i / m + ((i + 1) / m - i / m) * s = (i + s) / m := fun i m s => by
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [AffineMap.comp_apply, hAx, ← h2 (by simp), rimCone_real, ha,
        hb, hsum]
    · rw [AffineMap.comp_apply, AffineMap.comp_apply, hAx,
        ← h3 (by simp), hs', rimCone_real, ha', hb', hsum]
    · rw [Function.comp_apply, hAx, edgeMap_real Δ hj hy1]

end BordismPresentation.StringNets
