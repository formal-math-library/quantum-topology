/-
The disc between an arc with a normal chart and the surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart

/-!
# The disc under a profile

The profile of the arcs with a normal chart bounds a disc together with the segment between its
ends.  So an arc with a normal chart bounds a disc together with an arc of the surface.

## Main results

* `FloerAnalysis.MOV.exists_profileDisc`: the disc in space.
* `FloerAnalysis.MOV.IsNormalChart.exists_disc`: the disc of a normal chart.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The stretch near the centre makes the unit circle vertical. -/
theorem capStretch_of_le {z : ℝ} (hz : z ^ 2 ≤ 1 / 4) : capStretch z = 1 / √(1 - z ^ 2) := by
  rw [capStretch, Real.smoothTransition.one_of_one_le (by linarith), sub_self, add_zero,
    max_eq_left (by linarith)]

/-- The points of the profile, read from a half disc. -/
theorem mem_arcProfile_iff {a t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    !₂[capStretch t * a, 0, max (9 * t) (t - 4)] ∈ arcProfile ↔ a ^ 2 + t ^ 2 = 1 := by
  obtain ⟨h0, h1⟩ := ht
  simp only [arcProfile, mem_ofPred_eq]
  rcases le_or_gt t (-1 / 2) with h | h
  · have hm : max (9 * t) (t - 4) = t - 4 := max_eq_right (by linarith)
    have hc := (capStretch_pos t).ne'
    simp only [Matrix.cons_val, hm, sub_add_cancel, mul_div_cancel_left₀ _ hc]
    constructor
    · rintro ⟨-, ⟨-, h2, -⟩ | ⟨-, h2⟩⟩
      exacts [by linarith, h2]
    · exact fun h2 => ⟨trivial, Or.inr ⟨by linarith, h2⟩⟩
  · have hm : max (9 * t) (t - 4) = 9 * t := max_eq_left (by linarith)
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hs : 0 < 1 - t ^ 2 := by linarith
    have hq : (capStretch t * a) ^ 2 = 1 ↔ a ^ 2 + t ^ 2 = 1 := by
      rw [capStretch_of_le ht2, mul_pow, div_pow, Real.sq_sqrt hs.le, one_pow, one_div,
        inv_mul_eq_one₀ hs.ne']
      constructor <;> intro h <;> linarith
    rw [← hq]
    simp only [Matrix.cons_val, hm]
    constructor
    · rintro ⟨-, ⟨h2, -⟩ | ⟨h2, h3⟩⟩
      · rw [← sq_abs, h2, one_pow]
      · have hu : (9 * t + 4) ^ 2 ≤ 1 / 4 := by nlinarith
        have hu' : 0 < 1 - (9 * t + 4) ^ 2 := by linarith
        rw [capStretch_of_le hu, div_pow, div_pow, Real.sq_sqrt hu'.le, one_pow, div_div_eq_mul_div,
          div_one] at h3
        nlinarith
    · intro h2
      rcases le_or_gt (-4) (9 * t) with h3 | h3
      · exact ⟨trivial, Or.inl ⟨by rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow],
          h3, by linarith⟩⟩
      · have hu : (9 * t + 4) ^ 2 ≤ 1 / 4 := by nlinarith
        have hu' : 0 < 1 - (9 * t + 4) ^ 2 := by linarith
        refine ⟨trivial, Or.inr ⟨h3.le, ?_⟩⟩
        rw [capStretch_of_le hu, div_pow, div_pow, Real.sq_sqrt hu'.le, one_pow, div_div_eq_mul_div,
          div_one, h2]
        ring

/-- **The disc under the profile**: a disc in the plane of the profile, below the surface, whose
upper half circle is the segment between the ends and whose lower half circle is the profile. -/
theorem exists_profileDisc : ∃ f : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3),
    Continuous f ∧ Injective f ∧ (∀ z, |f z 0| ≤ 1 ∧ f z 1 = 0 ∧ f z 2 ≤ 0) ∧
      (∀ z, f z 2 = 0 ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) ∧
      (∀ z, f z ∈ arcProfile ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0) ∧ arcProfile ⊆ range f := by
  let r : ℂ → ℝ := fun z => √(1 - z.re ^ 2)
  let t : ℂ → ℝ := fun z => (z.im - r z) / 2
  have hsq (z : closedBall (0 : ℂ) 1) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.1 z.2
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at this
    linarith [sq (z : ℂ).re, sq (z : ℂ).im]
  have hnorm (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, one_pow, sq,
      sq]
  have hr (z : closedBall (0 : ℂ) 1) : r z ^ 2 = 1 - (z : ℂ).re ^ 2 ∧ 0 ≤ r z ∧ r z ≤ 1 ∧
      |(z : ℂ).im| ≤ r z := by
    have h := hsq z
    refine ⟨Real.sq_sqrt (by nlinarith [sq_nonneg (z : ℂ).im]), Real.sqrt_nonneg _,
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (z : ℂ).re]), Real.abs_le_sqrt (by linarith)⟩
  have ht (z : closedBall (0 : ℂ) 1) : t z ∈ Icc (-1 : ℝ) 0 := by
    obtain ⟨-, h1, h2, h3⟩ := hr z
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    constructor <;> simp only [t] <;> linarith
  have hprofile (z : closedBall (0 : ℂ) 1) :
      (z : ℂ).re ^ 2 + t z ^ 2 = 1 ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0 := by
    obtain ⟨h0, h1, h2, h3⟩ := hr z
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    rw [hnorm]
    constructor
    · intro h
      have : r z - (z : ℂ).im = 2 * r z := by
        rw [← sq_eq_sq₀ (by linarith) (by linarith)]
        simp only [t] at h
        linarith
      have h6 : (z : ℂ).im = -r z := by linarith
      exact ⟨by rw [h6, neg_sq, h0]; ring, by linarith⟩
    · rintro ⟨h6, h7⟩
      have : (z : ℂ).im = -r z := by
        rw [← neg_eq_iff_eq_neg, ← sq_eq_sq₀ (by linarith) h1, h0]
        linarith [neg_sq (z : ℂ).im]
      simp only [t, this]
      linarith
  refine ⟨fun z => !₂[capStretch (t z) * (z : ℂ).re, 0, max (9 * t z) (t z - 4)], ?_,
    fun z z' h => ?_, fun z => ⟨?_, rfl, ?_⟩, fun z => ?_,
    fun z => (mem_arcProfile_iff (ht z)).trans (hprofile z), fun q hq => ?_⟩
  · have hrc : Continuous r := by fun_prop
    have htc : Continuous t := by fun_prop
    have := continuous_capStretch
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    simp only [Matrix.cons_val] at h0 h2
    have hmono : StrictMono fun s : ℝ => max (9 * s) (s - 4) := fun s s' hs =>
      max_lt_max (by linarith) (by linarith)
    have ht' := hmono.injective h2
    rw [ht'] at h0
    have hre := mul_left_cancel₀ (capStretch_pos _).ne' h0
    refine Subtype.ext (Complex.ext hre ?_)
    have hrr : r z = r z' := congrArg (fun x : ℝ => √(1 - x ^ 2)) hre
    simp only [t, hrr] at ht'
    linarith
  · obtain ⟨h0, h1, h2, h3⟩ := hr z
    obtain ⟨h4, h5⟩ := ht z
    have hle : |(z : ℂ).re| ≤ √(1 - t z ^ 2) := Real.abs_le_sqrt (by
      obtain ⟨h6, h7⟩ := abs_le.1 h3
      have : t z ^ 2 ≤ r z ^ 2 := sq_le_sq' (by simp only [t]; linarith) (by linarith)
      linarith)
    simp only [Matrix.cons_val, abs_mul, abs_of_pos (capStretch_pos _)]
    exact (mul_le_mul_of_nonneg_left hle (capStretch_pos _).le).trans (capStretch_mul_sqrt_le _)
  · obtain ⟨h4, h5⟩ := ht z
    exact max_le (by linarith) (by linarith)
  · obtain ⟨h0, h1, h2, h3⟩ := hr z
    obtain ⟨h4, h5⟩ := ht z
    rw [hnorm]
    constructor
    · intro h
      have h6 : t z = 0 := by
        rcases max_choice (9 * t z) (t z - 4) with h7 | h7 <;>
          simp only [Matrix.cons_val, h7] at h <;> linarith
      have h7 : (z : ℂ).im = r z := by
        simp only [t] at h6
        linarith
      exact ⟨by rw [h7, h0]; ring, by linarith⟩
    · rintro ⟨h6, h7⟩
      have h8 : t z = 0 := by
        have : (z : ℂ).im = r z := by
          rw [← sq_eq_sq₀ h7 h1, h0]
          linarith
        simp only [t, this]
        ring
      simp [h8]
  · obtain ⟨-, h1, h2, h3⟩ := bounds_of_mem_arcProfile hq
    obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ ∈ Icc (-1 : ℝ) 0, max (9 * t₀) (t₀ - 4) = q 2 := by
      rcases le_or_gt (-9 / 2) (q 2) with h | h
      · exact ⟨q 2 / 9, ⟨by linarith, by linarith⟩, by rw [max_eq_left] <;> linarith⟩
      · exact ⟨q 2 + 4, ⟨by linarith, by linarith⟩, by rw [max_eq_right] <;> linarith⟩
    have hc := (capStretch_pos t₀).ne'
    have hq' : !₂[capStretch t₀ * (q 0 / capStretch t₀), 0, max (9 * t₀) (t₀ - 4)] = q := by
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ hc]
      · simp [h1]
      · simpa using ht₀'
    have h := (mem_arcProfile_iff ht₀).1 (hq'.symm ▸ hq)
    refine ⟨⟨⟨q 0 / capStretch t₀, t₀⟩, mem_closedBall_zero_iff.2 ((hnorm _).2 h).le⟩, ?_⟩
    have hr₀ : √(1 - (q 0 / capStretch t₀) ^ 2) = -t₀ := by
      rw [show 1 - (q 0 / capStretch t₀) ^ 2 = (-t₀) ^ 2 by linarith [neg_sq t₀]]
      exact Real.sqrt_sq (by linarith [ht₀.2])
    have ht₁ : t ⟨q 0 / capStretch t₀, t₀⟩ = t₀ := by
      simp only [t, r, hr₀]
      ring
    simp only [ht₁, hq']

/-- **The disc of a normal chart**: an arc with a normal chart bounds a disc together with the
segment of the surface between its ends.  Off the segment the disc is in the interior of the
side. -/
theorem IsNormalChart.exists_disc {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} {u : S × ℝ → M} {A a : Set M}
    {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNormalChart u A σ η a ψ) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im →
        ∃ s : ℝ, |s| ≤ 1 ∧ D z = u (σ !₂[s, 0], 0)) ∧
      (∀ z : closedBall (0 : ℂ) 1, ¬(‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) → D z ∈ interior A) ∧
      (∀ z, D z ∈ a ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0) ∧ a ⊆ range D := by
  obtain ⟨f, hfc, hfi, hf, h0, hp, hr⟩ := exists_profileDisc
  obtain ⟨g, hg, -⟩ := h.exists_leftInverse
  have hψ : Injective ψ := LeftInverse.injective hg
  refine ⟨ψ ∘ f, ((h.contMDiff.continuous.comp hfc).isClosedEmbedding (hψ.comp hfi)).isEmbedding,
    fun z hz => ⟨f z 0, (hf z).1, ?_⟩, fun z hz => ?_, fun z => ?_, ?_⟩
  · have h2 := (h0 z).2 hz
    have h1 := (hf z).2.1
    rw [comp_apply, h.eq_box (f z) (by linarith [(hf z).1, h.eta_pos]) (by simp [h1, h.eta_pos])
      (by simp [h2, h.eta_pos]), h2, horizontal, h1]
  · exact h.mem_interior (lt_of_le_of_ne (hf z).2.2 fun h2 => hz ((h0 z).1 h2))
  · rw [← h.image_eq, comp_apply, hψ.mem_set_image, hp]
  · rw [← h.image_eq, range_comp]
    exact image_mono hr

/-- The ends of the segment under an arc with a normal chart are on the arc. -/
theorem IsNormalChart.end_mem {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} {u : S × ℝ → M} {A a : Set M}
    {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNormalChart u A σ η a ψ) {s : ℝ} (hs : |s| = 1) : u (σ !₂[s, 0], 0) ∈ a := by
  rw [← h.image_eq]
  refine ⟨!₂[s, 0, 0], ⟨rfl, Or.inl ⟨hs, by simp⟩⟩, ?_⟩
  rw [h.eq_box _ (by simp [hs, h.eta_pos]) (by simp [h.eta_pos]) (by simp [h.eta_pos])]
  simp [horizontal]

/-- **The disc between an arc of a knot and the surface.**  Two sides `A` and `B` meet in the
surface, which `e` embeds, and the set `K` is an arc in `A` with a normal chart and an arc in `B`.
Then a disc in `A` off the sets `C` of the surface that miss the segment has the segment and the arc
as its two half circles. -/
theorem IsNormalChart.exists_arcDisc {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S T : Type*} {u : T × ℝ → M} {A B a a' K : Set M}
    {e : S → M} {C : Set S} {d : S → T} {τ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsNormalChart u A (d ∘ τ) η a ψ)
    (hAB : A ∩ B = frontier A) (hde : ∀ p, u (d p, 0) = e p) (he : Injective e)
    (hr : range e = frontier A) (hC : ∀ v, τ v ∉ C) (hK : K = a ∪ a') (ha' : a' ⊆ B)
    (hKA : K ∩ frontier A ⊆ a) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ A \ e '' C ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ B ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ K ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0) ∧
      K ∩ A ⊆ range D := by
  obtain ⟨D, hD, h1, h2, h3, h4⟩ := h.exists_disc
  have hfr : ∀ {z : closedBall (0 : ℂ) 1}, ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im →
      ∃ v, D z = e (τ v) ∧ D z ∈ frontier A := fun {z} hz => by
    obtain ⟨s, -, hs⟩ := h1 z hz
    have hs' : D z = e (τ !₂[s, 0]) := hs.trans (hde _)
    exact ⟨_, hs', hs' ▸ hr ▸ mem_range_self _⟩
  have hB : ∀ z : closedBall (0 : ℂ) 1, D z ∈ B ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im := fun z => by
    refine ⟨fun hz => by_contra fun hn => ?_, fun hz => ?_⟩
    · exact (hAB.le ⟨interior_subset (h2 z hn), hz⟩).2 (h2 z hn)
    · obtain ⟨-, -, hz⟩ := hfr hz
      exact (hAB.ge hz).2
  refine ⟨D, hD, ?_, hB, fun z => ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases hz : ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im
    · obtain ⟨v, hv, hz⟩ := hfr hz
      refine ⟨(hAB.ge hz).1, ?_⟩
      rintro ⟨c, hc, hcv⟩
      exact hC v (he (hcv.trans hv) ▸ hc)
    · refine ⟨interior_subset (h2 z hz), ?_⟩
      rintro ⟨c, -, hcv⟩
      have : D z ∈ frontier A := hcv ▸ hr ▸ mem_range_self c
      exact this.2 (h2 z hz)
  · rw [← h3 z, hK]
    refine ⟨fun hz => hz.elim id fun hz => ?_, Or.inl⟩
    obtain ⟨-, -, hz'⟩ := hfr ((hB z).1 (ha' hz))
    exact hKA ⟨hK ▸ Or.inr hz, hz'⟩
  · rintro x ⟨hx, hxA⟩
    refine h4 ?_
    rcases hK.le hx with h5 | h5
    exacts [h5, hKA ⟨hx, hAB.le ⟨hxA, ha' h5⟩⟩]

end FloerAnalysis.MOV
