/-
Homeomorphisms between regions of the plane cut into layers by graphs.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Slice

/-!
# Maps that respect layers

A region of the plane between two graphs over an interval, cut into layers by further graphs, is
carried onto another one by moving the abscissae along the graphs by given increasing maps and
interpolating linearly in each layer, as soon as layers degenerate at corresponding abscissae.

## Main results

* `BordismPresentation.GenusZero.exists_layerMap`.
-/

open Set

noncomputable section

namespace BordismPresentation.GenusZero

/-- The points over the interval between the graphs of two functions. -/
def band (a b : ℝ) (lo hi : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ lo z.re ≤ z.im ∧ z.im ≤ hi z.re}

/-- The point at relative height `p.2` of the band over `p.1`. -/
def bandPoint (lo hi : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨p.1, (1 - p.2) * lo p.1 + p.2 * hi p.1⟩

theorem continuous_bandPoint {lo hi : ℝ → ℝ} (hlo : Continuous lo) (hhi : Continuous hi) :
    Continuous (bandPoint lo hi) := by
  have h : Continuous fun p : ℝ × ℝ =>
      (p.1 : ℂ) + (((1 - p.2) * lo p.1 + p.2 * hi p.1 : ℝ) : ℂ) * Complex.I := by fun_prop
  exact h.congr fun p => by apply Complex.ext <;> simp [bandPoint]

theorem isClosed_band {a b : ℝ} {lo hi : ℝ → ℝ} (hlo : Continuous lo) (hhi : Continuous hi) :
    IsClosed (band a b lo hi) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter
    ((isClosed_le (hlo.comp Complex.continuous_re) Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im (hhi.comp Complex.continuous_re)))

theorem bandPoint_image {a b : ℝ} {lo hi : ℝ → ℝ} (h : ∀ x ∈ Icc a b, lo x ≤ hi x) :
    bandPoint lo hi '' (Icc a b ×ˢ Icc (0 : ℝ) 1) = band a b lo hi := by
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have := h x hx
    refine ⟨hx, ?_, ?_⟩ <;> simp only [bandPoint] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨hx, hlo, hhi⟩
    rcases eq_or_lt_of_le (h _ hx) with he | he
    · refine ⟨(z.re, 0), ⟨hx, le_rfl, zero_le_one⟩, Complex.ext rfl ?_⟩
      simp only [bandPoint]
      linarith
    · refine ⟨(z.re, (z.im - lo z.re) / (hi z.re - lo z.re)),
        ⟨hx, div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩,
        Complex.ext rfl ?_⟩
      simp only [bandPoint]
      have : hi z.re - lo z.re ≠ 0 := by linarith
      field_simp
      ring

theorem bandPoint_eq_iff {lo hi : ℝ → ℝ} {p q : ℝ × ℝ} :
    bandPoint lo hi p = bandPoint lo hi q ↔ p.1 = q.1 ∧ (lo p.1 = hi p.1 ∨ p.2 = q.2) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Complex.ext_iff.1 h
    simp only [bandPoint] at e he
    refine ⟨e, ?_⟩
    rw [← e] at he
    have : (hi p.1 - lo p.1) * (p.2 - q.2) = 0 := by linarith
    exact (mul_eq_zero.1 this).imp (fun h => (sub_eq_zero.1 h).symm) sub_eq_zero.1
  · rintro ⟨e, h⟩
    apply Complex.ext
    · exact e
    · simp only [bandPoint, ← e]
      rcases h with h | h
      · rw [h]; ring
      · rw [h]

/-- The map of one layer. -/
theorem exists_oneLayerMap {a b a' b' : ℝ} (hab : a ≤ b) {lo hi Lo Hi u v : ℝ → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) (hLo : Continuous Lo) (hHi : Continuous Hi)
    (hle : ∀ x ∈ Icc a b, lo x ≤ hi x) (hle' : ∀ x ∈ Icc a' b', Lo x ≤ Hi x)
    (hu : Continuous u ∧ StrictMonoOn u (Icc a b) ∧ u a = a' ∧ u b = b')
    (hv : Continuous v ∧ StrictMonoOn v (Icc a b) ∧ v a = a' ∧ v b = b')
    (hdeg : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      (lo x = hi x ↔ Lo ((1 - t) * u x + t * v x) = Hi ((1 - t) * u x + t * v x)))
    (hconst : ∀ x ∈ Icc a b, lo x = hi x → u x = v x) :
    ∃ F : ℂ → ℂ, ContinuousOn F (band a b lo hi) ∧ InjOn F (band a b lo hi) ∧
      F '' band a b lo hi = band a' b' Lo Hi ∧
      ∀ x ∈ Icc a b, (F ⟨x, lo x⟩ = ⟨u x, Lo (u x)⟩ ∧ F ⟨x, hi x⟩ = ⟨v x, Hi (v x)⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          F (bandPoint lo hi (x, t)) = bandPoint Lo Hi ((1 - t) * u x + t * v x, t) := by
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  set T : ℝ × ℝ → ℝ × ℝ := fun p => ((1 - p.2) * u p.1 + p.2 * v p.1, p.2) with hT
  have hmono : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      StrictMonoOn (fun x => (1 - t) * u x + t * v x) (Icc a b) := by
    intro t ht x hx y hy h
    have h1 := hu.2.1 hx hy h
    have h2 := hv.2.1 hx hy h
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; linarith
    · show (1 - t) * u x + t * v x < (1 - t) * u y + t * v y
      nlinarith [ht.2]
  have hTK : T '' K = Icc a' b' ×ˢ Icc (0 : ℝ) 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have h1 := hu.2.1.monotoneOn ⟨le_rfl, hab⟩ hx hx.1
      have h2 := hu.2.1.monotoneOn hx ⟨hab, le_rfl⟩ hx.2
      have h3 := hv.2.1.monotoneOn ⟨le_rfl, hab⟩ hx hx.1
      have h4 := hv.2.1.monotoneOn hx ⟨hab, le_rfl⟩ hx.2
      rw [hu.2.2.1] at h1
      rw [hu.2.2.2] at h2
      rw [hv.2.2.1] at h3
      rw [hv.2.2.2] at h4
      refine ⟨⟨?_, ?_⟩, ht⟩ <;> simp only [hT] <;> nlinarith [ht.1, ht.2]
    · rintro ⟨w, t⟩ ⟨hw, ht⟩
      have hc : Continuous fun x => (1 - t) * u x + t * v x := by
        have := hu.1
        have := hv.1
        fun_prop
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hc.continuousOn
        (show w ∈ Icc ((1 - t) * u a + t * v a) ((1 - t) * u b + t * v b) by
          rw [hu.2.2.1, hu.2.2.2, hv.2.2.1, hv.2.2.2]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext he rfl⟩
  have hTc : Continuous T := by
    have := hu.1
    have := hv.1
    simp only [hT]
    fun_prop
  have hiff : ∀ p ∈ K, ∀ q ∈ K, bandPoint lo hi p = bandPoint lo hi q ↔
      bandPoint Lo Hi (T p) = bandPoint Lo Hi (T q) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, s⟩ ⟨hy, hs⟩
    rw [bandPoint_eq_iff, bandPoint_eq_iff]
    simp only [hT]
    constructor
    · rintro ⟨rfl, h | h⟩
      · have e := hconst x hx h
        exact ⟨by rw [e]; ring, Or.inl ((hdeg x hx t ht).1 h)⟩
      · subst h; exact ⟨rfl, Or.inr rfl⟩
    · rintro ⟨e, h | h⟩
      · have h1 := (hdeg x hx t ht).2 h
        have h2 := (hdeg y hy s hs).2 (e ▸ h)
        rw [hconst x hx h1, hconst y hy h2] at e
        exact ⟨hv.2.1.injOn hx hy (by linarith), Or.inl h1⟩
      · subst h
        exact ⟨(hmono ht).injOn hx hy e, Or.inr rfl⟩
  obtain ⟨F, hFc, hFi, hFim, hF⟩ := exists_map_of_fibres (isCompact_Icc.prod isCompact_Icc)
    (continuous_bandPoint hlo hhi).continuousOn
    ((continuous_bandPoint hLo hHi).comp hTc).continuousOn hiff
  rw [image_comp, hTK, bandPoint_image hle', bandPoint_image hle] at hFim
  rw [bandPoint_image hle] at hFc hFi
  refine ⟨F, hFc, hFi, hFim, fun x hx => ⟨⟨?_, ?_⟩, fun t ht => hF (x, t) ⟨hx, ht⟩⟩⟩
  · have h := hF (x, 0) ⟨hx, le_rfl, zero_le_one⟩
    simpa [bandPoint, hT] using h
  · have h := hF (x, 1) ⟨hx, zero_le_one, le_rfl⟩
    simpa [bandPoint, hT] using h

/-- **The map of layers.**  Between two regions cut into `n` layers by graphs there is a
homeomorphism which carries the `i`th graph to the `i`th one, moving abscissae by `X i`, provided
that layers degenerate at corresponding abscissae, at which the abscissae are moved alike. -/
theorem exists_layerMap {a b a' b' : ℝ} (hab : a ≤ b) {k K X : ℕ → ℝ → ℝ} {n : ℕ}
    (hk : ∀ i ≤ n, Continuous (k i)) (hK : ∀ i ≤ n, Continuous (K i))
    (hX : ∀ i ≤ n, Continuous (X i) ∧ StrictMonoOn (X i) (Icc a b) ∧ X i a = a' ∧ X i b = b')
    (hle : ∀ i < n, ∀ x ∈ Icc a b, k i x ≤ k (i + 1) x)
    (hle' : ∀ i < n, ∀ x ∈ Icc a' b', K i x ≤ K (i + 1) x)
    (hdeg : ∀ i < n, ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, (k i x = k (i + 1) x ↔
      K i ((1 - t) * X i x + t * X (i + 1) x) = K (i + 1) ((1 - t) * X i x + t * X (i + 1) x)))
    (hconst : ∀ i < n, ∀ x ∈ Icc a b, k i x = k (i + 1) x → X i x = X (i + 1) x) :
    ∃ F : ℂ → ℂ, ContinuousOn F (band a b (k 0) (k n)) ∧ InjOn F (band a b (k 0) (k n)) ∧
      F '' band a b (k 0) (k n) = band a' b' (K 0) (K n) ∧
      (∀ i ≤ n, ∀ x ∈ Icc a b, F ⟨x, k i x⟩ = ⟨X i x, K i (X i x)⟩) ∧
      ∀ i < n, ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, F (bandPoint (k i) (k (i + 1)) (x, t)) =
        bandPoint (K i) (K (i + 1)) ((1 - t) * X i x + t * X (i + 1) x, t) := by
  induction n with
  | zero =>
    obtain ⟨c, m, la, lb⟩ := hX 0 le_rfl
    have himg : X 0 '' Icc a b = Icc a' b' := by
      rw [c.continuousOn.image_Icc_of_monotoneOn hab m.monotoneOn, la, lb]
    have hk0 := hk 0 le_rfl
    have hK0 := hK 0 le_rfl
    refine ⟨fun z => ⟨X 0 z.re, K 0 (X 0 z.re)⟩, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
    · have h : Continuous fun z : ℂ =>
          (X 0 z.re : ℂ) + (K 0 (X 0 z.re) : ℂ) * Complex.I := by fun_prop
      exact (h.congr fun z => by apply Complex.ext <;> simp).continuousOn
    · rintro z ⟨hz, z1, z2⟩ w ⟨hw, w1, w2⟩ e
      have := m.injOn hz hw (congrArg Complex.re e)
      exact Complex.ext this (by rw [le_antisymm z2 z1, le_antisymm w2 w1, this])
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨himg.subset (mem_image_of_mem _ hw.1), le_rfl, le_rfl⟩
      · rintro ⟨hz, h1, h2⟩
        obtain ⟨x, hx, e⟩ := himg.symm.subset hz
        exact ⟨⟨x, k 0 x⟩, ⟨hx, le_rfl, le_rfl⟩,
          Complex.ext e (by simp only [e]; exact le_antisymm h1 h2)⟩
    · intro i hi x _
      obtain rfl := Nat.le_zero.1 hi
      rfl
  | succ n ih =>
    obtain ⟨F, hFc, hFi, hFim, hF, hFt⟩ :=
      ih (fun i hi => hk i (by omega)) (fun i hi => hK i (by omega))
      (fun i hi => hX i (by omega)) (fun i hi => hle i (by omega)) (fun i hi => hle' i (by omega))
      (fun i hi => hdeg i (by omega)) (fun i hi => hconst i (by omega))
    obtain ⟨L, hLc, hLi, hLim, hL⟩ := exists_oneLayerMap hab (hk n (by omega))
      (hk (n + 1) le_rfl) (hK n (by omega)) (hK (n + 1) le_rfl) (hle n (by omega))
      (hle' n (by omega)) (hX n (by omega)) (hX (n + 1) le_rfl) (hdeg n (by omega))
      (hconst n (by omega))
    have chain : ∀ {c d : ℝ} {j : ℕ → ℝ → ℝ} {m : ℕ},
        (∀ i < m, ∀ x ∈ Icc c d, j i x ≤ j (i + 1) x) → ∀ x ∈ Icc c d, j 0 x ≤ j m x := by
      intro c d j m h x hx
      induction m with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm fun i hi => h i (by omega)).trans (h m (by omega) x hx)
    have hlow := chain (j := k) fun i (hi : i < n) => hle i (by omega)
    have hlow' := chain (j := K) fun i (hi : i < n) => hle' i (by omega)
    have hcov : ∀ {c d : ℝ} {f g h : ℝ → ℝ}, (∀ x ∈ Icc c d, f x ≤ g x) →
        (∀ x ∈ Icc c d, g x ≤ h x) → band c d f h = band c d f g ∪ band c d g h := by
      intro c d f g h h1 h2
      ext z
      constructor
      · rintro ⟨hz, a1, a2⟩
        exact (le_total z.im (g z.re)).imp (fun e => ⟨hz, a1, e⟩) fun e => ⟨hz, e, a2⟩
      · rintro (⟨hz, a1, a2⟩ | ⟨hz, a1, a2⟩)
        · exact ⟨hz, a1, a2.trans (h2 _ hz)⟩
        · exact ⟨hz, (h1 _ hz).trans a1, a2⟩
    classical
    set G : ℂ → ℂ := fun z => if z.im ≤ k n z.re then F z else L z with hG
    have hGF : EqOn G F (band a b (k 0) (k n)) := fun z hz => if_pos hz.2.2
    have hGL : EqOn G L (band a b (k n) (k (n + 1))) := by
      intro z hz
      simp only [hG]
      split_ifs with h
      · have hze : z = ⟨z.re, k n z.re⟩ := Complex.ext rfl (le_antisymm h hz.2.1)
        rw [hze, hF n le_rfl _ hz.1, (hL _ hz.1).1.1]
      · rfl
    rw [hcov hlow (hle n (by omega))]
    refine ⟨G, (hFc.congr hGF).union_of_isClosed (hLc.congr hGL)
      (isClosed_band (hk 0 (by omega)) (hk n (by omega)))
      (isClosed_band (hk n (by omega)) (hk (n + 1) le_rfl)), ?_, ?_, ?_, ?_⟩
    · have mixed : ∀ {z w : ℂ}, z ∈ band a b (k 0) (k n) → w ∈ band a b (k n) (k (n + 1)) →
          G z = G w → z = w := by
        intro z w hz hw e
        rw [hGF hz, hGL hw] at e
        have h1 := hFim.subset (mem_image_of_mem F hz)
        have h2 := hLim.subset (mem_image_of_mem L hw)
        rw [← e] at h2
        have hedge : (F z).im = K n (F z).re := le_antisymm h1.2.2 h2.2.1
        obtain ⟨c, m, la, lb⟩ := hX n (by omega)
        obtain ⟨x, hx, hxe⟩ : (F z).re ∈ X n '' Icc a b := by
          rw [c.continuousOn.image_Icc_of_monotoneOn hab m.monotoneOn, la, lb]
          exact h1.1
        have hval : (⟨X n x, K n (X n x)⟩ : ℂ) = F z :=
          Complex.ext hxe (by rw [hedge]; exact congrArg (K n) hxe)
        have a1 : z = ⟨x, k n x⟩ := hFi hz ⟨hx, hlow x hx, le_rfl⟩
          (by rw [hF n le_rfl x hx]; exact hval.symm)
        have a2 : w = ⟨x, k n x⟩ := hLi hw ⟨hx, le_rfl, hle n (by omega) x hx⟩
          (by rw [(hL x hx).1.1, ← e]; exact hval.symm)
        exact a1.trans a2.symm
      rintro z (hz | hz) w (hw | hw) e
      · rw [hGF hz, hGF hw] at e; exact hFi hz hw e
      · exact mixed hz hw e
      · exact (mixed hw hz e.symm).symm
      · rw [hGL hz, hGL hw] at e; exact hLi hz hw e
    · rw [image_union, hGF.image_eq, hGL.image_eq, hFim, hLim,
        hcov hlow' (hle' n (by omega))]
    · intro i hi x hx
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · have hmem : (⟨x, k i x⟩ : ℂ) ∈ band a b (k 0) (k n) := by
          refine ⟨hx, chain (fun j hj => hle j (by omega)) x hx, ?_⟩
          have up : ∀ m, i ≤ m → m ≤ n → k i x ≤ k m x := by
            intro m him hmn
            induction m with
            | zero => rw [Nat.le_zero.1 him]
            | succ m ihm =>
              rcases eq_or_lt_of_le him with e | e
              · rw [e]
              · exact (ihm (by omega) (by omega)).trans (hle m (by omega) x hx)
          exact up n (by omega) le_rfl
        rw [hGF hmem]
        exact hF i (by omega) x hx
      · obtain rfl : i = n + 1 := by omega
        rw [hGL ⟨hx, hle n (by omega) x hx, le_rfl⟩]
        exact (hL x hx).1.2
    · intro i hi x hx t ht
      have hle1 := hle i (by omega) x hx
      rcases Nat.lt_or_ge i n with h | h
      · have hmem : bandPoint (k i) (k (i + 1)) (x, t) ∈ band a b (k 0) (k n) := by
          have below : ∀ m ≤ n, ∀ j ≤ m, k j x ≤ k m x := by
            intro m hm j hj
            induction m with
            | zero => rw [Nat.le_zero.1 hj]
            | succ m ihm =>
              rcases eq_or_lt_of_le hj with e | e
              · rw [e]
              · exact (ihm (by omega) (by omega)).trans (hle m (by omega) x hx)
          have h1 : k 0 x ≤ k i x := below i (by omega) 0 (by omega)
          have h2 : k (i + 1) x ≤ k n x := below n le_rfl (i + 1) (by omega)
          refine ⟨hx, ?_, ?_⟩ <;> simp only [bandPoint] <;> nlinarith [ht.1, ht.2]
        rw [hGF hmem]
        exact hFt i h x hx t ht
      · obtain rfl : i = n := by omega
        have hmem : bandPoint (k i) (k (i + 1)) (x, t) ∈ band a b (k i) (k (i + 1)) := by
          refine ⟨hx, ?_, ?_⟩ <;> simp only [bandPoint] <;> nlinarith [ht.1, ht.2]
        rw [hGL hmem]
        exact (hL x hx).2 t ht

end BordismPresentation.GenusZero
