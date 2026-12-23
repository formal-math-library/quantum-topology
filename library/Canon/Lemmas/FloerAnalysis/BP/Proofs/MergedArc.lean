/-
The upper arc made of an upper arc, a small lower arc and a small upper arc.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.PushedShadows
import Canon.Lemmas.FloerAnalysis.BP.SquareGlue

/-!
# The merged arc

At the pushed side the upper arc into `χ (-1)`, the small lower arc and the small upper arc are
one upper arc.  Its shadow follows that of the first, crosses the footprint on the real axis and
ends along the segment to `χ 1`: three squares, the middle one that of the finger.

## Main results

* `FloerAnalysis.BP.IsFingerPair.hasShadow_merged`: the shadow of the merged arc.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface}
  {χ : ℂ → E.Surface} {O : Set ℂ} {hf : IsFreeDisc E y q χ O} {K : Circle → M.carrier}
  {U : Set M.carrier} {e : E.Surface → M.carrier} {hp : IsPlacedPair hf K U e} {θ θ' r : ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier} {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- A real point outside the interval of the rectangle is off the footprint. -/
theorem IsFingerPair.notMem_footprint (hm : IsFingerPair hp θ θ' r ψ h) {x : ℝ}
    (hx : 1 + r / 2 ≤ |2 * x + 1|) (h5 : |x| ≤ 5) :
    χ (x : ℂ) ∉ χ '' footprint (r / 4) := by
  rintro ⟨z, hz, hze⟩
  obtain rfl := hp.injOn (footprint_bounds hm.thinChart.r_le hz).1
    (by rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]) hze
  have h1 := hz.1
  rw [Complex.ofReal_re] at h1
  linarith [hm.chart.r_pos]

/-- A real point within five is within the disc. -/
theorem ofReal_mem_closedBall {x : ℝ} (h5 : |x| ≤ 5) : (x : ℂ) ∈ closedBall (0 : ℂ) 5 := by
  rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]

/-- **The shadow of the merged arc**, over the angles of the three arcs in a row. -/
theorem IsFingerPair.hasShadow_merged (hm : IsFingerPair hp θ θ' r ψ h) {φ φ' : ℝ} (hlt : φ < φ')
    (hsh : HasShadow K Uᶜ e (⋃ j, range (hf.stabilised.upper j)) φ φ') {x₀ : E.Surface}
    (h0 : K (Circle.exp φ) = e x₀) (h1 : K (Circle.exp φ') = e (χ (-1)))
    (hx₀ : x₀ ∉ χ '' closedBall 0 5) {β β' : ℝ} (hβ : β < β')
    (hβ0 : K (Circle.exp β) = e (χ 0))
    (hseg : IsAvoidingHomotopic Uᶜ (range K) (fun s => e (χ s))
      (fun s => K (Circle.exp ((1 - s) * β + s * β')))) :
    HasShadow K (h '' U)ᶜ (h ∘ e) (⋃ j, range (E.upper j)) φ (φ' + (θ' - θ) + (β' - β)) := by
  obtain ⟨σ, hσ, hσav, hσG, m, hm', hhead, htail⟩ := hm.exists_shadow_into hsh h0 h1 hx₀
  have hr := hm.chart.r_pos
  have hr2 := hm.chart.r_le
  -- the left square
  set s₀ : ℝ := 1 - r / 4 * (1 - m) / 3 with hs₀
  have hs₀m : m < s₀ ∧ s₀ < 1 := by
    constructor <;> rw [hs₀] <;> nlinarith [hm'.2]
  obtain ⟨G₁, hG₁c, hG₁s, hG₁t, hG₁A, hG₁B⟩ :=
    hσG.exists_cut (s₀ := s₀) ⟨hm'.1.trans hs₀m.1, hs₀m.2⟩
  have hG₁edge : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (1, t) = e (χ (-1 - r / 4 * (1 - t) : ℝ)) := fun t ht => by
    have h1s : 0 ≤ t * (1 - s₀) ∧ t * (1 - s₀) ≤ 1 - s₀ :=
      ⟨mul_nonneg ht.1 (by linarith [hs₀m.2]), mul_le_of_le_one_left (by linarith [hs₀m.2]) ht.2⟩
    rw [(hG₁t t ht).2, comp_apply, htail _ ⟨by linarith [hs₀m.1, h1s.1], by linarith [h1s.2]⟩]
    congr 2
    push_cast
    rw [hs₀]
    push_cast
    field_simp [show (1 : ℂ) - m ≠ 0 from sub_ne_zero.2 (by exact_mod_cast hm'.2.ne')]
    ring
  -- the middle square
  obtain ⟨G₂, hG₂c, hG₂A, hG₂B, hG₂s, hG₂t⟩ :=
    hm.chart.exists_square hm.push hm.lt hm.left hm.right hm.isEmbedding.continuous
  -- the right square
  set s₁ : ℝ := 1 - r / 4 with hs₁
  obtain ⟨G₀, hG₀c, hG₀s, hG₀t, hG₀A, hG₀B⟩ :=
    hseg.reverse.exists_cut (s₀ := s₁) ⟨by linarith, by linarith⟩
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun {s} hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set G₃ : ℝ × ℝ → M.carrier := fun p => G₀ (1 - p.1, p.2)
  have hG₃c : ContinuousOn G₃ (Icc 0 1 ×ˢ Icc 0 1) :=
    hG₀c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (1 - p.1, p.2)).continuousOn
      fun p hp => ⟨hflip hp.1, hp.2⟩
  have hG₃edge : ∀ t ∈ Icc (0 : ℝ) 1, G₂ (1, t) = G₃ (0, t) := fun t ht => by
    simp only [G₃, sub_zero]
    rw [(hG₂t t ht).2, (hG₀t t ht).2]
    congr 2
    rw [hs₁]
    push_cast
    ring
  -- the proportions
  set a := φ' - φ with ha
  set b := θ' - θ with hb
  set c := β' - β with hc
  have hapos : 0 < a := sub_pos.2 hlt
  have hbpos : 0 < b := sub_pos.2 hm.lt
  have hcpos : 0 < c := sub_pos.2 hβ
  have hbc : 0 < b + c := add_pos hbpos hcpos
  have habc : 0 < a + (b + c) := add_pos hapos hbc
  set u₁ := a / (a + (b + c)) with hu₁
  set u₂ := b / (b + c) with hu₂
  have hu₁' : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hapos habc, (div_lt_one habc).2 (by linarith)⟩
  have hu₂' : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hbpos hbc, (div_lt_one hbc).2 (by linarith)⟩
  have hv : ∀ {u s : ℝ}, u ∈ Ioo (0 : ℝ) 1 → s ∈ Icc u 1 →
      (s - u) / (1 - u) ∈ Icc (0 : ℝ) 1 := fun {u s} hu hs =>
    ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hu.2.le),
      (div_le_one (sub_pos.2 hu.2)).2 (by linarith [hs.2])⟩
  have hw : ∀ {u s : ℝ}, u ∈ Ioo (0 : ℝ) 1 → s ∈ Icc 0 u → s / u ∈ Icc (0 : ℝ) 1 :=
    fun {u s} hu hs => ⟨div_nonneg hs.1 hu.1.le, (div_le_one hu.1).2 hs.2⟩
  obtain ⟨H, hHc, hH₁, hH₂⟩ := exists_glue_squares hu₂' hG₂c hG₃c hG₃edge
  obtain ⟨G, hGc, hGl, hGr⟩ := exists_glue_squares hu₁' hG₁c hHc fun t ht => by
    rw [hG₁edge t ht, hH₁ 0 (left_mem_Icc.2 hu₂'.1.le), zero_div, (hG₂t t ht).1]
  -- the path on the surface
  set τ₂ : ℝ × ℝ → E.Surface := fun p => χ (((1 + r / 2) * (2 * p.1 - 1) - 1) / 2 : ℝ)
  set τ₃ : ℝ × ℝ → E.Surface := fun p => χ (1 - (1 - p.1) * s₁ : ℝ)
  have hx₂ : ∀ v ∈ Icc (0 : ℝ) 1, |((1 + r / 2) * (2 * v - 1) - 1) / 2| ≤ 5 := fun v hv => by
    rw [abs_le]; constructor <;> nlinarith [hv.1, hv.2]
  have hx₃ : ∀ v ∈ Icc (0 : ℝ) 1, |1 - (1 - v) * s₁| ≤ 5 := fun v hv => by
    rw [hs₁, abs_le]; constructor <;> nlinarith [hv.1, hv.2]
  have hτc : ∀ f : ℝ → ℝ, Continuous f → (∀ v ∈ Icc (0 : ℝ) 1, |f v| ≤ 5) →
      ContinuousOn (fun p : ℝ × ℝ => χ (f p.1 : ℝ)) (Icc 0 1 ×ˢ Icc 0 1) := fun f hf' hb' =>
    hp.continuousOn.comp (Complex.continuous_ofReal.comp (hf'.comp continuous_fst)).continuousOn
      fun p hp => ofReal_mem_closedBall (hb' _ hp.1)
  obtain ⟨T₂, hT₂c, hT₂l, hT₂r⟩ := exists_glue_squares hu₂' (G₁ := τ₂) (G₂ := τ₃)
    (hτc _ (by fun_prop) hx₂) (hτc _ (by fun_prop) hx₃) fun t _ => by
      simp only [τ₂, τ₃, hs₁]
      congr 2
      ring
  obtain ⟨T, hTc, hTl, hTr⟩ := exists_glue_squares hu₁' (G₁ := fun p => σ (p.1 * s₀))
    (G₂ := T₂)
    (hσ.comp (continuous_fst.mul continuous_const).continuousOn fun p hp =>
      ⟨mul_nonneg hp.1.1 (hm'.1.trans hs₀m.1).le,
        mul_le_one₀ hp.1.2 (hm'.1.trans hs₀m.1).le hs₀m.2.le⟩)
    hT₂c fun t _ => by
      rw [hT₂l 0 (left_mem_Icc.2 hu₂'.1.le), zero_div, one_mul,
        htail s₀ ⟨hs₀m.1.le, hs₀m.2.le⟩]
      simp only [τ₂, hs₀]
      congr 1
      push_cast
      field_simp [show (1 : ℂ) - m ≠ 0 from sub_ne_zero.2 (by exact_mod_cast hm'.2.ne')]
      ring
  -- the bottom on the pushed surface
  have hbot₁ : ∀ v ∈ Icc (0 : ℝ) 1, h (e (σ (v * s₀))) = e (σ (v * s₀)) := fun v hv => by
    have hvs : v * s₀ ≤ s₀ := mul_le_of_le_one_left (hm'.1.trans hs₀m.1).le hv.2
    rcases le_total (v * s₀) m with hle | hle
    · refine hm.apply_eq fun ⟨z, hz, hze⟩ =>
        hhead _ ⟨mul_nonneg hv.1 (hm'.1.trans hs₀m.1).le, hle⟩
          ⟨z, (footprint_bounds hm.thinChart.r_le hz).2.1, hze⟩
    · refine hm.apply_eq ?_
      rw [htail _ ⟨hle, hvs.trans hs₀m.2.le⟩, show (-1 : ℂ) -
        (3 * (1 - v * s₀) / (1 - m) : ℝ) = ((-1 - 3 * (1 - v * s₀) / (1 - m) : ℝ) : ℂ) by
          push_cast; ring]
      have hlo : r / 4 ≤ 3 * (1 - v * s₀) / (1 - m) := by
        rw [le_div_iff₀ (by linarith [hm'.2])]
        rw [hs₀] at hvs ⊢
        linarith
      have hhi : 3 * (1 - v * s₀) / (1 - m) ≤ 3 := by
        rw [div_le_iff₀ (by linarith [hm'.2])]
        linarith
      refine hm.notMem_footprint ?_ (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hbot₃ : ∀ v ∈ Icc (0 : ℝ) 1,
      h (e (χ (1 - (1 - v) * s₁ : ℝ))) = e (χ (1 - (1 - v) * s₁ : ℝ)) := fun v hv => by
    refine hm.apply_eq (hm.notMem_footprint ?_ (hx₃ v hv))
    have : r / 4 ≤ 1 - (1 - v) * s₁ := by rw [hs₁]; nlinarith [hv.1, hv.2]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hbottom : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = h (e (T (s, 0))) := fun s hs => by
    rcases le_total s u₁ with hle | hle
    · rw [hGl s ⟨hs.1, hle⟩, hTl s ⟨hs.1, hle⟩, (hG₁s _ (hw hu₁' ⟨hs.1, hle⟩)).1,
        comp_apply, hbot₁ _ (hw hu₁' ⟨hs.1, hle⟩)]
    · have hv₁ := hv hu₁' ⟨hle, hs.2⟩
      rw [hGr s ⟨hle, hs.2⟩ 0 (left_mem_Icc.2 zero_le_one),
        hTr s ⟨hle, hs.2⟩ 0 (left_mem_Icc.2 zero_le_one)]
      set v := (s - u₁) / (1 - u₁)
      rcases le_total v u₂ with hle₂ | hle₂
      · rw [hH₁ v ⟨hv₁.1, hle₂⟩, hT₂l v ⟨hv₁.1, hle₂⟩, (hG₂s _ (hw hu₂' ⟨hv₁.1, hle₂⟩)).1]
      · rw [hH₂ v ⟨hle₂, hv₁.2⟩ 0 (left_mem_Icc.2 zero_le_one),
          hT₂r v ⟨hle₂, hv₁.2⟩ 0 (left_mem_Icc.2 zero_le_one)]
        simp only [G₃, τ₃]
        rw [(hG₀s _ (hflip (hv hu₂' ⟨hle₂, hv₁.2⟩))).1, hbot₃ _ (hv hu₂' ⟨hle₂, hv₁.2⟩)]
  -- the top, by whole turns
  obtain ⟨k, hk⟩ : ∃ k : ℤ, φ' = θ + k * (2 * π) :=
    Circle.exp_eq_exp.1 (hm.isEmbedding.injective (h1.trans hm.left.symm))
  obtain ⟨l, hl⟩ : ∃ l : ℤ, β = θ' + l * (2 * π) :=
    Circle.exp_eq_exp.1 (hm.isEmbedding.injective (hβ0.trans hm.right.symm))
  have htop : ∀ s ∈ Icc (0 : ℝ) 1,
      G (s, 1) = K (Circle.exp ((1 - s) * φ + s * (φ' + b + c))) := fun s hs => by
    rcases le_total s u₁ with hle | hle
    · rw [hGl s ⟨hs.1, hle⟩, (hG₁s _ (hw hu₁' ⟨hs.1, hle⟩)).2]
      congr 2
      rw [hu₁]
      field_simp
      rw [ha]
      ring
    · have hv₁ := hv hu₁' ⟨hle, hs.2⟩
      rw [hGr s ⟨hle, hs.2⟩ 1 (right_mem_Icc.2 zero_le_one)]
      set v := (s - u₁) / (1 - u₁) with hvdef
      have hs' : (1 - s) * φ + s * (φ' + b + c) = φ' + v * (b + c) := by
        have h1u : 1 - u₁ = (b + c) / (a + (b + c)) := by rw [hu₁]; field_simp; ring
        rw [hvdef, h1u, hu₁]
        field_simp
        rw [ha]
        ring
      rw [hs']
      rcases le_total v u₂ with hle₂ | hle₂
      · rw [hH₁ v ⟨hv₁.1, hle₂⟩, (hG₂s _ (hw hu₂' ⟨hv₁.1, hle₂⟩)).2]
        have : φ' + v * (b + c) = (1 - v / u₂) * θ + v / u₂ * θ' + k * (2 * π) := by
          rw [hu₂, hk]
          field_simp
          rw [hb]
          ring
        rw [this, IsArcIn.apply_add_turn K]
      · rw [hH₂ v ⟨hle₂, hv₁.2⟩ 1 (right_mem_Icc.2 zero_le_one)]
        simp only [G₃]
        rw [(hG₀s _ (hflip (hv hu₂' ⟨hle₂, hv₁.2⟩))).2]
        have : φ' + v * (b + c) = (1 - (1 - (1 - (v - u₂) / (1 - u₂)))) * β +
            (1 - (1 - (v - u₂) / (1 - u₂))) * β' + ((k : ℤ) - l : ℤ) * (2 * π) -
            (1 - (v - u₂) / (1 - u₂)) * 0 := by
          have h1u : 1 - u₂ = c / (b + c) := by rw [hu₂]; field_simp; ring
          rw [h1u, hu₂]
          push_cast
          field_simp
          rw [hk, hb, hc, hl]
          ring
        rw [this, mul_zero, sub_zero, IsArcIn.apply_add_turn K]
  -- the shadow
  refine ⟨fun s => T (s, 0), G, ?_, hGc, fun s hs => ?_, fun s hs => ⟨hbottom s hs, htop s hs⟩,
    fun t ht => ⟨?_, ?_⟩, fun p hp' => ?_, fun s hs t ht => ?_⟩
  · exact hTc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs, left_mem_Icc.2 zero_le_one⟩
  · dsimp only
    have hfree : ∀ x : ℝ, |x| ≤ 5 → χ (x : ℂ) ∉ ⋃ j, range (E.upper j) := fun x hx =>
      hp.notMem_upper_of_disc (mem_image_of_mem χ (ofReal_mem_closedBall hx))
    rcases le_total s u₁ with hle | hle
    · rw [hTl s ⟨hs.1, hle⟩]
      obtain ⟨w0, w1⟩ := hw hu₁' ⟨hs.1, hle⟩
      exact hσav _ ⟨mul_nonneg w0 (hm'.1.trans hs₀m.1).le,
        mul_le_one₀ w1 (hm'.1.trans hs₀m.1).le hs₀m.2.le⟩
    · have hv₁ := hv hu₁' ⟨hle, hs.2⟩
      rw [hTr s ⟨hle, hs.2⟩ 0 (left_mem_Icc.2 zero_le_one)]
      set v := (s - u₁) / (1 - u₁)
      rcases le_total v u₂ with hle₂ | hle₂
      · rw [hT₂l v ⟨hv₁.1, hle₂⟩]
        exact hfree _ (hx₂ _ (hw hu₂' ⟨hv₁.1, hle₂⟩))
      · rw [hT₂r v ⟨hle₂, hv₁.2⟩ 0 (left_mem_Icc.2 zero_le_one)]
        exact hfree _ (hx₃ _ (hv hu₂' ⟨hle₂, hv₁.2⟩))
  · rw [hGl 0 (left_mem_Icc.2 hu₁'.1.le), zero_div, (hG₁t t ht).1]
    have he := hσG.ends.1
    simp only [sub_zero, one_mul, zero_mul, add_zero] at he
    exact he.symm
  · rw [hGr 1 (right_mem_Icc.2 hu₁'.2.le) t ht, div_self (sub_pos.2 hu₁'.2).ne',
      hH₂ 1 (right_mem_Icc.2 hu₂'.2.le) t ht, div_self (sub_pos.2 hu₂'.2).ne']
    simp only [G₃, sub_self]
    rw [(hG₀t t ht).1]
    have he := hseg.ends.2
    simp only [sub_self, zero_mul, one_mul, zero_add] at he
    have ht' := htop 1 (right_mem_Icc.2 zero_le_one)
    rw [hGr 1 (right_mem_Icc.2 hu₁'.2.le) 1 (right_mem_Icc.2 zero_le_one),
      div_self (sub_pos.2 hu₁'.2).ne',
      hH₂ 1 (right_mem_Icc.2 hu₂'.2.le) 1 (right_mem_Icc.2 zero_le_one),
      div_self (sub_pos.2 hu₂'.2).ne'] at ht'
    simp only [G₃, sub_self, zero_mul, one_mul, zero_add] at ht'
    rw [(hG₀t 1 (right_mem_Icc.2 zero_le_one)).1] at ht'
    exact ht'
  · obtain ⟨s, t⟩ := p
    obtain ⟨hs, ht⟩ := hp'
    have hsub : Uᶜ ⊆ (h '' U)ᶜ := compl_subset_compl.2 hm.image_subset
    rcases le_total s u₁ with hle | hle
    · rw [hGl s ⟨hs.1, hle⟩]
      exact hsub (hG₁A _ ⟨hw hu₁' ⟨hs.1, hle⟩, ht⟩)
    · have hv₁ := hv hu₁' ⟨hle, hs.2⟩
      rw [hGr s ⟨hle, hs.2⟩ t ht]
      set v := (s - u₁) / (1 - u₁)
      rcases le_total v u₂ with hle₂ | hle₂
      · rw [hH₁ v ⟨hv₁.1, hle₂⟩]
        exact hG₂A _ ⟨hw hu₂' ⟨hv₁.1, hle₂⟩, ht⟩
      · rw [hH₂ v ⟨hle₂, hv₁.2⟩ t ht]
        exact hsub (hG₀A _ ⟨hflip (hv hu₂' ⟨hle₂, hv₁.2⟩), ht⟩)
  · have ht' := Ico_subset_Icc_self ht
    rcases le_total s u₁ with hle | hle
    · rw [hGl s ⟨hs.1.le, hle⟩]
      exact hG₁B _ ⟨div_pos hs.1 hu₁'.1, (div_le_one hu₁'.1).2 hle⟩ t ht
    · have hv₁ := hv hu₁' ⟨hle, hs.2.le⟩
      rw [hGr s ⟨hle, hs.2.le⟩ t ht']
      set v := (s - u₁) / (1 - u₁) with hvdef
      rcases le_total v u₂ with hle₂ | hle₂
      · rw [hH₁ v ⟨hv₁.1, hle₂⟩]
        exact hG₂B _ (hw hu₂' ⟨hv₁.1, hle₂⟩) t ht
      · rw [hH₂ v ⟨hle₂, hv₁.2⟩ t ht']
        have hv1 : v < 1 := by
          rw [hvdef, div_lt_one (sub_pos.2 hu₁'.2)]
          linarith [hs.2]
        refine hG₀B _ ⟨?_, (hflip (hv hu₂' ⟨hle₂, hv₁.2⟩)).2⟩ t ht
        rw [sub_pos, div_lt_one (sub_pos.2 hu₂'.2)]
        linarith

end FloerAnalysis.BP

end
