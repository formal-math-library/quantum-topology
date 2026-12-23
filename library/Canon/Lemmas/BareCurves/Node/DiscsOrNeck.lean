/-
Lemmas only: a part of a curve near a node consists of discs, or it is a neck.
-/
import Canon.Lemmas.BareCurves.Node.NeckChart
import Canon.Lemmas.BareCurves.Node.SheetUnique
import Canon.Lemmas.BareCurves.Node.SheetedPart

/-!
# Discs or a neck

A part of a surface that over a ring, or half ring, consists of sheets near those of a node is a
union of discs, or half discs, or it is a neck: a band or an annulus.

## Main results

* `BareCurves.IsSheetedPart.exists_discs_or_neck`
-/

open Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves.IsSheetedPart

open Double

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {f : S → Fin 3 → ℂ} {N : Set S} {r R : ℝ}

/-- **The hyperbolic case**: two half discs or a band. -/
theorem exists_discs_or_neck_two {e : Fin 2 → ℂ → S} (h : IsSheetedPart f N r R (halfDisc 2) e)
    (hr : 0 < r) (hr1 : 2 * r < 1) (hR : 1 < R) (hR2 : R ≤ 2)
    (hg : ∀ a ∈ halfDisc 2, ‖a‖ = 1 → ‖(f (e 0 a) 1 - f (e 1 a) 1) / 2 - a‖ < 1) :
    (∃ s A B, HasDiscs f N R (halfDisc 2) ![1, -1] s A B ∧
      ∀ k, ∀ a ∈ halfDisc 2, r < ‖a‖ → ‖a‖ < R → s k a = e k a) ∨
    ∃ m ρ A V, HasNeck f N r R (halfDisc 2) ![1, -1] e m ρ A V := by
  classical
  have hrR : r < R := by linarith
  have hΩ {z : ℂ} (hz : 0 ≤ z.im) (hzR : ‖z‖ < R) : z ∈ halfDisc 2 := ⟨hz, hzR.trans_le hR2⟩
  have hcn {z : ℂ} (hz : z.im ≤ 0) : 0 ≤ (conj z).im := by simpa using hz
  have hnc (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  -- the sheets of the double
  let E (k : Fin 2) (z : ℂ) : Double S := if 0 ≤ z.im then upper (e k z) else lower (e k (conj z))
  have hE1 (k : Fin 2) {z : ℂ} (hz : 0 ≤ z.im) : E k z = upper (e k z) := if_pos hz
  have hE2 (k : Fin 2) {z : ℂ} (hz : z.im ≤ 0) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) :
      E k z = lower (e k (conj z)) := by
    rcases hz.lt_or_eq with h0 | h0
    · exact if_neg h0.not_ge
    · rw [hE1 k h0.ge, Complex.conj_eq_iff_im.2 h0, upper_eq_lower_iff]
      refine ⟨rfl, (h.apply_sheet k z (hΩ h0.ge hzR) hzr hzR).2.2.2 fun h1 => ?_⟩
      rw [Series.interior_halfDisc] at h1
      exact h1.1.ne' h0
  have hEN (k : Fin 2) (z : ℂ) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) :
      E k z ∈ fold ⁻¹' N ∧ extend (fun y => f y 0) (E k z) = z := by
    rcases le_total 0 z.im with h0 | h0
    · have h1 := h.apply_sheet k z (hΩ h0 hzR) hzr hzR
      rw [hE1 k h0, extend_upper]
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := h.apply_sheet k (conj z) (hΩ (hcn h0) (by rwa [hnc])) (by rwa [hnc])
        (by rwa [hnc])
      rw [hE2 k h0 hzr hzR, extend_lower fun hb => h.im_eq_zero _ h1.1 hb 0, h1.2.1,
        Complex.conj_conj]
      exact ⟨h1.1, rfl⟩
  have hEs (k : Fin 2) (z : ℂ) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) : swap (E k z) = E k (conj z) := by
    rcases le_total 0 z.im with h0 | h0
    · rw [hE1 k h0, hE2 k (by simpa using h0) (by rwa [hnc]) (by rwa [hnc]), swap_upper,
        Complex.conj_conj]
    · rw [hE2 k h0 hzr hzR, hE1 k (hcn h0), swap_lower]
  have hEc (k : Fin 2) : ContinuousOn (E k) {z | r < ‖z‖ ∧ ‖z‖ < R} := by
    refine continuousOn_of_isClosed (isClosed_le continuous_const Complex.continuous_im)
      (isClosed_le Complex.continuous_im continuous_const)
      (eq_univ_of_forall fun z => le_total 0 z.im) ?_ ?_
    · exact (isClosedEmbedding_upper.continuous.comp_continuousOn ((h.continuousOn k).mono
        fun z hz => ⟨hΩ hz.2 hz.1.2, hz.1⟩)).congr fun z hz => hE1 k hz.2
    · refine (isClosedEmbedding_lower.continuous.comp_continuousOn ((h.continuousOn k).comp
        Complex.continuous_conj.continuousOn fun z hz => ?_)).congr
          fun z hz => hE2 k hz.2 hz.1.1 hz.1.2
      rw [mem_ofPred_eq, hnc]
      exact ⟨hΩ (hcn hz.2) (by rw [hnc]; exact hz.1.2), hz.1⟩
  have hE0 (z : ℂ) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) : E 0 z ≠ E 1 z := fun h0 => by
    rcases le_total 0 z.im with h1 | h1
    · rw [hE1 0 h1, hE1 1 h1] at h0
      exact zero_ne_one (h.eq_of_eq 0 1 z (hΩ h1 hzR) hzr hzR
        (isClosedEmbedding_upper.injective h0))
    · rw [hE2 0 h1 hzr hzR, hE2 1 h1 hzr hzR] at h0
      exact zero_ne_one (h.eq_of_eq 0 1 (conj z) (hΩ (hcn h1) (by rwa [hnc])) (by rwa [hnc])
        (by rwa [hnc]) (isClosedEmbedding_lower.injective h0))
  have hEall (x : Double S) (hx : x ∈ fold ⁻¹' N) (hxr : r < ‖extend (fun y => f y 0) x‖) :
      ∃ k, x = E k (extend (fun y => f y 0) x) := by
    rw [h.norm_extend hx] at hxr
    obtain ⟨h1, k, h2⟩ := h.exists_eq _ hx hxr
    refine ⟨k, ?_⟩
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower x
    · have h3 : 0 ≤ (f s 0).im := h1.1
      rw [extend_upper, hE1 k h3]
      exact congrArg upper h2
    · have h3 : (conj (f s 0)).im ≤ 0 := by simpa using (show 0 ≤ (f s 0).im from h1.1)
      rw [extend_lower (s := s) fun hb => h.im_eq_zero s hx hb 0, hE2 k h3 (by rwa [hnc])
        (by rw [hnc]; exact h.norm_lt s hx), Complex.conj_conj]
      exact congrArg lower h2
  have hgE (k : Fin 2) {z : ℂ} (hz : z.im ≤ 0) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) (j : Fin 3) :
      extend (fun y => f y j) (E k z) = conj (f (e k (conj z)) j) := by
    rw [hE2 k hz hzr hzR, extend_lower fun hb => h.im_eq_zero _ (h.apply_sheet k (conj z)
      (hΩ (hcn hz) (by rwa [hnc])) (by rwa [hnc]) (by rwa [hnc])).1 hb j]
  have hgc (z : ℂ) (hz : ‖z‖ = 1) : ‖(extend (fun y => f y 1) (E 0 z) -
      extend (fun y => f y 1) (E 1 z)) / 2 - 1 * z‖ < ‖(1 : ℂ)‖ := by
    rw [one_mul, norm_one]
    rcases le_total 0 z.im with h0 | h0
    · rw [hE1 0 h0, hE1 1 h0, extend_upper, extend_upper]
      exact hg z (hΩ h0 (by linarith)) hz
    · rw [hgE 0 h0 (by linarith) (by linarith), hgE 1 h0 (by linarith) (by linarith)]
      refine lt_of_eq_of_lt ?_ (hg (conj z) (hΩ (hcn h0) (by rw [hnc]; linarith)) (by rwa [hnc]))
      rw [← Complex.norm_conj]
      congr 1
      simp [Complex.conj_ofNat]
  have hFc (K : Set ℂ) (hKR : K ⊆ ball 0 R) (hK : IsCompact K) := h.isCompact_extend hKR hK
  have hFn (x : Double S) (hx : x ∈ fold ⁻¹' N) := h.not_eventually_eq (.inl rfl) hrR hx
  have hN : IsOpen (fold ⁻¹' N) := h.isOpen.preimage continuous_fold
  have hsN (x : Double S) (hx : x ∈ fold ⁻¹' N) : swap x ∈ fold ⁻¹' N := by
    rwa [mem_preimage, fold_swap]
  have hFm : MapsTo (extend fun y => f y 0) (fold ⁻¹' N) (ball 0 R) := fun x hx => by
    rw [mem_ball_zero_iff, h.norm_extend hx]
    exact h.norm_lt _ hx
  -- the surface lies over the upper half plane
  have hhalf {x : Double S} (hx : x ∈ fold ⁻¹' N) :
      (x ∈ range upper ↔ 0 ≤ (extend (fun y => f y 0) x).im) ∧
        (swap x = x ↔ (extend (fun y => f y 0) x).im = 0) := by
    refine mem_half_iff_im_nonneg Double.continuous_swap swap_swap
      isClosedEmbedding_upper.isClosed_range isHalf_upper.mem_or_mem ?_ hN hsN
        (hFc _ (closedBall_subset_ball hrR)
        (isCompact_closedBall 0 r)) inter_subset_left (h.mdifferentiableOn_extend 0) hFn
          (fun x hx => h.extend_swap hx 0) ?_ hx
    · rintro _ ⟨s, rfl⟩ h1
      exact isHalf_upper.apply_eq s h1
    · rintro _ hx ⟨s, rfl⟩ h1
      rw [extend_upper]
      refine (h.exists_eq s hx ?_).1.1
      by_contra! h2
      refine h1 ⟨hx, mem_closedBall_zero_iff.2 ?_⟩
      rwa [extend_upper]
  rcases exists_discs_or_real_annulus swap_swap hr hr1 hR hN (h.mdifferentiableOn_extend 0) hFm hFc
    hFn hEc hEN hE0 (fun x hx hxr => by
      obtain ⟨k, hk⟩ := hEall x hx hxr
      fin_cases k
      exacts [.inl hk, .inr hk]) (h.mdifferentiableOn_extend 1) hgc hsN
        (fun x hx => h.extend_swap hx 0) (fun x hx => h.extend_swap hx 1) (.inl ⟨rfl, hEs⟩) with
    ⟨E', hE', hE'0, hE'all, hE'f⟩ | ⟨m, ρ, a, hρ, hmr, hρr, had, hab, haF, hae, haw, haτ, hf, A₁,
      V₁, hA₁, hV₁, hAV₁, hV0, hg₁⟩
  · left
    have h1 : ∃ A B, HasDiscs f N R (halfDisc 2) ![1, -1] (fun k z => fold (E' k z)) A B := by
      refine h.exists_hasDiscs (fun k => (hE' k).1) (fun k => (hE' k).2.2)
        (fun k l z hz hkl => ?_) (fun k z hz hzR => ?_) (fun y hy => ?_) fun g hg hg' => ?_
      · fin_cases k <;> fin_cases l
        exacts [rfl, absurd hkl (hE'0 z hz), absurd hkl.symm (hE'0 z hz), rfl]
      · have h1 := (hE' k).2.2 z (mem_ball_zero_iff.2 hzR)
        exact (hhalf h1.1).1.2 (h1.2.symm ▸ hz.1)
      · have h1 := (hhalf (x := upper y) hy).1.1 (mem_range_self y)
        have h2 := hE'all (upper y) hy
        rw [extend_upper] at h1 h2
        exact ⟨hΩ h1 (h.norm_lt y hy), h2.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
      · obtain ⟨A, B, hA, hB, h1⟩ := hE'f g hg hg'
        refine ⟨A, B, hA, hB, fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1, Fin.forall_fin_two.2
          ⟨?_, ?_⟩⟩⟩
        · exact (h1 z hz).2.2.1
        · exact (h1 z hz).2.2.2.trans (by simp [sub_eq_add_neg])
    obtain ⟨A, B, hAB⟩ := h1
    refine ⟨_, A, B, hAB, fun k z hz hzr hzR => ?_⟩
    rw [(hE' k).2.1 ⟨hzr, hzR⟩, hE1 k hz.1]
    rfl
  · right
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    have ha0 (x : Double S) (hx : x ∈ fold ⁻¹' N) : a x ≠ 0 := (hab.mapsTo hx).1
    have hpos : 0 < ρ := by
      by_contra! hneg
      have h1 : 0 < √(-ρ) := Real.sqrt_pos.2 (neg_pos.2 (hneg.lt_of_ne hρ))
      have h2 : (√(-ρ) : ℂ) ^ 2 = -ρ := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_neg]
      have h3 : (√(-ρ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
      have h4 : (√(-ρ) : ℂ) * Complex.I - ρ / (√(-ρ) * Complex.I) = 0 := by
        field_simp
        rw [h2, Complex.I_sq]
        ring
      obtain ⟨x, hx, hxa⟩ := hab.surjOn (show (√(-ρ) : ℂ) * Complex.I ∈
          {ζ : ℂ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} from ⟨mul_ne_zero h3 Complex.I_ne_zero, by
        rw [add_sub_assoc, h4, add_zero, Complex.norm_real, Real.norm_eq_abs]
        linarith⟩)
      have h5 := haF x hx
      rw [hxa, add_sub_assoc, h4, add_zero] at h5
      have h6 := (haτ x hx (by
        rw [h5, Complex.norm_real, Real.norm_eq_abs]
        linarith)).1 rfl
      rw [(hhalf hx).2.2 (by rw [h5, Complex.ofReal_im]), eq_comm, Complex.conj_eq_iff_im,
        hxa] at h6
      simp at h6
      exact h1.ne' h6
    have hn (b : ℂ) : 0 < 1 + ρ / Complex.normSq b :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg hpos.le (Complex.normSq_nonneg b))
    have hroots (k : Fin 2) {b : ℂ} (hb : b ≠ 0) : ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ - ρ / ζ = b - ρ / b ∧
        1 * (ζ + ρ / ζ) = (![1, -1] : Fin 2 → ℂ) k * (b + ρ / b) := by
      fin_cases k
      · exact ⟨b, hb, rfl, rfl⟩
      · have h1 := neg_div_sub_div hρ' hb
        exact ⟨-ρ / b, div_ne_zero (neg_ne_zero.2 hρ') hb, h1.1, by simpa using h1.2⟩
    refine ⟨m, ρ, h.exists_hasNeck one_ne_zero hR hmr hρr (fun _ => hpos) (fun h => ?_) had
      hab.injOn haF (fun k z hz hzr hzR => ?_) hf ⟨A₁, V₁, hA₁, hV₁, hAV₁, hV0, hg₁⟩
      (fun y hy hy1 => ?_) fun k b hb hbρ hb1 => ?_⟩
    · have h1 : -Complex.I ∈ ball (0 : ℂ) 2 := by simp
      rw [← h] at h1
      exact absurd h1.1 (by simp)
    · have h1 : r < ‖z‖ := by linarith
      have h2 := haw z hzr hzR
      rw [← hE1 k hz.1]
      fin_cases k
      · exact congrArg (1 * ·) h2
      · have h3 := neg_div_sub_div hρ' (ha0 _ (hEN 0 z h1 hzR).1)
        have h4 : a (E 1 z) + ρ / a (E 1 z) = -neckRoot m ρ z := by
          rw [(hae z h1 hzR).2, h3.2, h2]
        simpa using h4
    · have h0 := ha0 (upper y) hy
      have h1 := haF (upper y) hy
      have h2 : 0 ≤ (a (upper y)).im := by
        have h3 := (hhalf (x := upper y) hy).1.1 (mem_range_self y)
        rw [h1, add_sub_assoc, Complex.add_im, Complex.ofReal_im, zero_add, im_sub_div] at h3
        exact nonneg_of_mul_nonneg_left h3 (hn _)
      rw [extend_upper] at h1
      have hb {b : ℂ} (h3 : b - ρ / b = a (upper y) - ρ / a (upper y)) (h4 : |ρ| ≤ ‖b‖ ^ 2) :
          ‖b‖ < 2 := by
        have h5 := norm_lt_of_neck hmr hρr (c := 1)
          (by rwa [add_sub_assoc, h3, ← add_sub_assoc, ← h1]) h4
        linarith
      rcases le_total |ρ| (‖a (upper y)‖ ^ 2) with h3 | h3
      · exact ⟨0, a (upper y), ⟨h2, hb rfl h3⟩, h3, rfl, rfl⟩
      · have h4 := neg_div_sub_div hρ' h0
        have h5 : |ρ| ≤ ‖-ρ / a (upper y)‖ ^ 2 := by
          rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow,
            le_div_iff₀ (pow_pos (norm_pos_iff.2 h0) 2), sq |ρ|]
          exact mul_le_mul_of_nonneg_left h3 (abs_nonneg ρ)
        refine ⟨1, -ρ / a (upper y), ⟨?_, hb h4.1 h5⟩, h5, h4.1.symm, ?_⟩
        · rw [neg_div, Complex.neg_im, Complex.div_im]
          simp only [Complex.ofReal_im, zero_mul, zero_div, Complex.ofReal_re, zero_sub, neg_neg]
          exact div_nonneg (mul_nonneg hpos.le h2) (Complex.normSq_nonneg _)
        · rw [h4.2]
          simp
    · have hb0 : b ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hbρ
        simp at hbρ
        exact hρ hbρ
      obtain ⟨ζ, hζ, h1, h2⟩ := hroots k hb0
      obtain ⟨x, hx, rfl⟩ := hab.surjOn (show ζ ∈ {ζ : ℂ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} from
        ⟨hζ, by rw [add_sub_assoc, h1, ← add_sub_assoc]; linarith⟩)
      obtain ⟨y, rfl⟩ := (hhalf hx).1.2 (by
        rw [haF x hx, add_sub_assoc, h1, Complex.add_im, Complex.ofReal_im, zero_add, im_sub_div]
        exact mul_nonneg hb.1 (hn b).le)
      exact ⟨y, hx, h1, h2⟩

/-- **The elliptic case**: a disc or an annulus. -/
theorem exists_discs_or_neck_one {e : Fin 1 → ℂ → S} (h : IsSheetedPart f N r R (ball 0 2) e)
    (hr : 0 < r) (hr1 : 2 * r < 1) (hR : 1 < R) (hR2 : R ≤ 2) (hg : ∀ a, ‖a‖ = 1 →
      ‖(f (e 0 a) 1 - conj (f (e 0 (conj a)) 1)) / 2 - Complex.I * a‖ < 1) :
    (∃ s A B, HasDiscs f N R (ball 0 2) ![Complex.I] s A B ∧
      ∀ k, ∀ a ∈ ball (0 : ℂ) 2, r < ‖a‖ → ‖a‖ < R → s k a = e k a) ∨
    ∃ m ρ A V, HasNeck f N r R (ball 0 2) ![Complex.I] e m ρ A V := by
  have hrR : r < R := by linarith
  have hΩ {z : ℂ} (hzR : ‖z‖ < R) : z ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (hzR.trans_le hR2)
  have hnc (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  have hs {z : ℂ} (hzr : r < ‖z‖) (hzR : ‖z‖ < R) :=
    h.apply_sheet 0 z (hΩ hzR) hzr hzR
  have hs' {z : ℂ} (hzr : r < ‖z‖) (hzR : ‖z‖ < R) : e 0 z ∉ (𝓡∂ 2).boundary S := fun hb =>
    (hs hzr hzR).2.2.1 hb (by rw [isOpen_ball.interior_eq]; exact hΩ hzR)
  have hlow {y : S} (hy : y ∈ N) (j : Fin 3) :
      extend (fun y => f y j) (lower y) = conj (f y j) :=
    extend_lower fun hb => h.im_eq_zero y hy hb j
  -- the sheets of the double
  let E : Fin 2 → ℂ → Double S := ![fun z => upper (e 0 z), fun z => lower (e 0 (conj z))]
  have hE0 (z : ℂ) : E 0 z = upper (e 0 z) := rfl
  have hE1 (z : ℂ) : E 1 z = lower (e 0 (conj z)) := rfl
  have hEN (k : Fin 2) (z : ℂ) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) :
      E k z ∈ fold ⁻¹' N ∧ extend (fun y => f y 0) (E k z) = z := by
    fin_cases k
    · exact ⟨(hs hzr hzR).1, (extend_upper _ _).trans (hs hzr hzR).2.1⟩
    · have h1 := hs (z := conj z) (by rwa [hnc]) (by rwa [hnc])
      exact ⟨h1.1, (hlow h1.1 0).trans (by rw [h1.2.1, Complex.conj_conj])⟩
  have hEs (z : ℂ) : swap (E 0 z) = E 1 (conj z) := by
    rw [hE0, hE1, swap_upper, Complex.conj_conj]
  have hEall (x : Double S) (hx : x ∈ fold ⁻¹' N) (hxr : r < ‖extend (fun y => f y 0) x‖) :
      x = E 0 (extend (fun y => f y 0) x) ∨ x = E 1 (extend (fun y => f y 0) x) := by
    rw [h.norm_extend hx] at hxr
    obtain ⟨-, k, h2⟩ := h.exists_eq _ hx hxr
    rw [Subsingleton.elim k 0] at h2
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower x
    · rw [extend_upper]
      exact .inl (congrArg upper h2)
    · rw [hlow (y := s) hx 0, hE1, Complex.conj_conj]
      exact .inr (congrArg lower h2)
  have hEc (k : Fin 2) : ContinuousOn (E k) {z | r < ‖z‖ ∧ ‖z‖ < R} := by
    have h1 : ContinuousOn (e 0) {z | r < ‖z‖ ∧ ‖z‖ < R} :=
      (h.continuousOn 0).mono fun z hz => ⟨hΩ hz.2, hz⟩
    fin_cases k
    · exact isClosedEmbedding_upper.continuous.comp_continuousOn h1
    · refine isClosedEmbedding_lower.continuous.comp_continuousOn
        (h1.comp Complex.continuous_conj.continuousOn fun z hz => ?_)
      rwa [mem_ofPred_eq, hnc]
  have hne (z : ℂ) (hzr : r < ‖z‖) (hzR : ‖z‖ < R) : E 0 z ≠ E 1 z := fun h0 => by
    rw [hE0, hE1, upper_eq_lower_iff] at h0
    exact hs' hzr hzR h0.2
  have hgc (z : ℂ) (hz : ‖z‖ = 1) : ‖(extend (fun y => f y 1) (E 0 z) -
      extend (fun y => f y 1) (E 1 z)) / 2 - Complex.I * z‖ < ‖Complex.I‖ := by
    rw [hE0, hE1, extend_upper, hlow (hs (z := conj z) (by rw [hnc]; linarith)
      (by rw [hnc]; linarith)).1, Complex.norm_I]
    exact hg z hz
  have hFc (K : Set ℂ) (hKR : K ⊆ ball 0 R) (hK : IsCompact K) := h.isCompact_extend hKR hK
  have hFn (x : Double S) (hx : x ∈ fold ⁻¹' N) := h.not_eventually_eq (.inr rfl) hrR hx
  have hN : IsOpen (fold ⁻¹' N) := h.isOpen.preimage continuous_fold
  have hsN (x : Double S) (hx : x ∈ fold ⁻¹' N) : swap x ∈ fold ⁻¹' N := by
    rwa [mem_preimage, fold_swap]
  have hFm : MapsTo (extend fun y => f y 0) (fold ⁻¹' N) (ball 0 R) := fun x hx => by
    rw [mem_ball_zero_iff, h.norm_extend hx]
    exact h.norm_lt _ hx
  obtain ⟨E', hE', hE'0, hE'all, hE'f⟩ | ⟨m, ρ, a, hρ, hmr, hρr, had, hab, haF, hae, haw, haτ, hf,
    A₁, V₁, hA₁, hV₁, hAV₁, hV0, hg₁⟩ := exists_discs_or_real_annulus swap_swap hr hr1 hR hN
      (h.mdifferentiableOn_extend 0) hFm hFc hFn hEc hEN hne hEall (h.mdifferentiableOn_extend 1)
        hgc hsN (fun x hx => h.extend_swap hx 0) (fun x hx => h.extend_swap hx 1)
          (.inr ⟨rfl, fun z _ _ => hEs z⟩)
  · left
    have hB : PreconnectedSpace (ball (0 : ℂ) R) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball 0 R).isPreconnected
    have hconj {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : conj z ∈ ball (0 : ℂ) R := by simpa using hz
    have hc (k : Fin 2) : Continuous fun z : ball (0 : ℂ) R => E' k z :=
      (hE' k).1.continuousOn.domRestrict
    have hcc (k : Fin 2) : Continuous fun z : ball (0 : ℂ) R => E' k (conj z) :=
      ((hE' k).1.continuousOn.comp Complex.continuous_conj.continuousOn
        fun z hz => hconj hz).domRestrict
    have hring (k : Fin 2) {z : ℂ} (hzr : r < ‖z‖) (hzR : ‖z‖ < R) : E' k z = E k z :=
      (hE' k).2.1 ⟨hzr, hzR⟩
    obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z : ℂ, r < ‖z‖ ∧ ‖z‖ < R :=
      ⟨1, by rw [norm_one]; constructor <;> linarith⟩
    -- the two discs are exchanged
    have hT {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : swap (E' 0 z) = E' 1 (conj z) := by
      have h1 : {z : ball (0 : ℂ) R | swap (E' 0 z) = E' 1 (conj z)}ᶜ =
          {z : ball (0 : ℂ) R | swap (E' 0 z) = E' 0 (conj z)} := by
        ext z
        have h2 := (hE' 0).2.2 z z.2
        have h3 := hE'all _ (hsN _ h2.1)
        rw [h.extend_swap h2.1, h2.2] at h3
        rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq]
        exact ⟨h3.resolve_right, fun h4 h5 => hE'0 _ (hconj z.2) (h4.symm.trans h5)⟩
      have h2 : IsClopen {z : ball (0 : ℂ) R | swap (E' 0 z) = E' 1 (conj z)} :=
        ⟨isClosed_eq (Double.continuous_swap.comp (hc 0)) (hcc 1), isClosed_compl_iff.1 (by
          rw [h1]
          exact isClosed_eq (Double.continuous_swap.comp (hc 0)) (hcc 0))⟩
      have h3 := h2.eq_univ ⟨⟨z₀, mem_ball_zero_iff.2 hz₀'⟩, by
        rw [mem_ofPred_eq, hring 0 hz₀ hz₀', hring 1 (by rwa [hnc]) (by rwa [hnc]), hEs]⟩
      exact eq_univ_iff_forall.1 h3 ⟨z, hz⟩
    have hfix {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : swap (E' 0 z) ≠ E' 0 z := fun h0 => by
      rw [hT hz] at h0
      have h1 := congrArg (extend fun y => f y 0) h0
      rw [((hE' 1).2.2 _ (hconj hz)).2, ((hE' 0).2.2 z hz).2] at h1
      rw [h1] at h0
      exact hE'0 z hz h0.symm
    have hA {x : Double S} (h1 : x ∈ range upper) (h2 : swap x ∈ range upper) : swap x = x := by
      obtain ⟨s, rfl⟩ := h1
      exact isHalf_upper.apply_eq s h2
    have hup {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : E' 0 z ∈ range upper := by
      have h1 : {z : ball (0 : ℂ) R | E' 0 z ∈ range upper}ᶜ =
          {z : ball (0 : ℂ) R | swap (E' 0 z) ∈ range upper} := by
        ext z
        exact ⟨(isHalf_upper.mem_or_mem _).resolve_left, fun h2 h1 => hfix z.2 (hA h1 h2)⟩
      have h2 : IsClopen {z : ball (0 : ℂ) R | E' 0 z ∈ range upper} :=
        ⟨isClosedEmbedding_upper.isClosed_range.preimage (hc 0), isClosed_compl_iff.1 (by
          rw [h1]
          exact isClosedEmbedding_upper.isClosed_range.preimage
            (Double.continuous_swap.comp (hc 0)))⟩
      have h3 := h2.eq_univ ⟨⟨z₀, mem_ball_zero_iff.2 hz₀'⟩, by
        rw [mem_ofPred_eq, hring 0 hz₀ hz₀']
        exact mem_range_self _⟩
      exact eq_univ_iff_forall.1 h3 ⟨z, hz⟩
    have h1 : ∃ A B, HasDiscs f N R (ball 0 2) ![Complex.I] (fun _ z => fold (E' 0 z)) A B := by
      refine h.exists_hasDiscs (s := fun _ => E' 0) (fun _ => (hE' 0).1)
        (fun _ => (hE' 0).2.2) (fun k l _ _ _ => Subsingleton.elim k l)
        (fun _ z _ hzR => hup (mem_ball_zero_iff.2 hzR)) (fun y hy => ⟨hΩ (h.norm_lt y hy), 0, ?_⟩)
        fun g hg hg' => ?_
      · have h1 := hE'all (upper y) hy
        rw [extend_upper] at h1
        refine h1.resolve_right fun h2 => ?_
        have h3 : f y 0 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (h.norm_lt y hy)
        have h4 := hT (hconj h3)
        rw [Complex.conj_conj, ← h2] at h4
        exact hfix (hconj h3) (hA (hup (hconj h3)) (h4 ▸ mem_range_self y))
      · obtain ⟨A, B, hA, hB, h1⟩ := hE'f g hg hg'
        exact ⟨A, B, hA, hB, fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1, fun k => by
          rw [Subsingleton.elim k 0]
          exact (h1 z hz).2.2.1⟩⟩
    obtain ⟨A, B, hAB⟩ := h1
    refine ⟨_, A, B, hAB, fun k z hz hzr hzR => ?_⟩
    rw [hring 0 hzr hzR, Subsingleton.elim k 0]
    rfl
  · right
    have ha0 (x : Double S) (hx : x ∈ fold ⁻¹' N) : a x ≠ 0 := (hab.mapsTo hx).1
    have hF {x : Double S} {b : ℂ} (hx : x ∈ fold ⁻¹' N) (hxb : a x = b)
        (hb : ‖m + b - ρ / b‖ ≤ 1) : ‖extend (fun y => f y 0) x‖ ≤ 1 := by rwa [haF x hx, hxb]
    obtain ⟨h1, h2⟩ := mem_half_iff_le_norm Double.continuous_swap
      isClosedEmbedding_upper.isClosed_range isHalf_upper.mem_or_mem
      (fun x hx h1 => by
        obtain ⟨s, rfl⟩ := hx
        exact isHalf_upper.apply_eq s h1) hN (hFc _ (closedBall_subset_ball hrR)
          (isCompact_closedBall 0 r)) inter_subset_left had hab.injOn ha0
      (L := {x ∈ fold ⁻¹' N | ‖extend (fun y => f y 0) x‖ ≤ 1}) (fun x hx => hx.1)
      (fun x hx => ⟨hx.1, (mem_closedBall_zero_iff.1 hx.2).trans (by linarith)⟩)
      (fun x hx => ⟨⟨hsN x hx.1, by rw [h.extend_swap hx.1, hnc]; exact hx.2⟩,
        (haτ x hx.1 hx.2).2 rfl⟩) fun x hx hxK hxa => by
          have h1 : r < ‖extend (fun y => f y 0) x‖ := by
            by_contra! h1
            exact hxK ⟨hx, mem_closedBall_zero_iff.2 h1⟩
          rcases hEall x hx h1 with h2 | h2
          · rw [h2]
            exact mem_range_self _
          · have h3 := hae _ h1 (mem_ball_zero_iff.1 (hFm hx))
            rw [← h2] at h3
            rw [h3.2, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow,
              lt_div_iff₀ ((abs_nonneg ρ).trans_lt h3.1), sq |ρ|] at hxa
            exact absurd (le_of_mul_le_mul_left hxa.le (abs_pos.2 hρ)) h3.1.not_ge
    have hneg : ρ < 0 := by
      have h3 : √|ρ| ^ 2 = |ρ| := Real.sq_sqrt (abs_nonneg ρ)
      have h4 : 0 < √|ρ| := Real.sqrt_pos.2 (abs_pos.2 hρ)
      have h5 : ‖(m : ℂ) + √|ρ| - ρ / √|ρ|‖ ≤ 1 := by
        have h6 : ‖(ρ : ℂ) / √|ρ|‖ = √|ρ| := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg h4.le, div_eq_iff h4.ne', ← sq, h3]
        have h7 : √|ρ| ≤ r / 2 := by nlinarith
        have h8 := norm_sub_le ((m : ℂ) + √|ρ|) (ρ / √|ρ|)
        have h9 := norm_add_le (m : ℂ) √|ρ|
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg h4.le] at h9
        linarith
      obtain ⟨x, hx, hxa⟩ := hab.surjOn (show (√|ρ| : ℂ) ∈
        {ζ : ℂ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} from
          ⟨Complex.ofReal_ne_zero.2 h4.ne', h5.trans_lt hR⟩)
      refine h2 x ⟨hx, hF hx hxa h5⟩ ?_
      rw [hxa, Complex.norm_real, Real.norm_of_nonneg h4.le, h3]
    refine ⟨m, ρ, h.exists_hasNeck Complex.I_ne_zero hR hmr hρr (fun h => ?_) (fun _ => hneg) had
      hab.injOn haF (fun k z hz hzr hzR => ?_) hf ⟨A₁, V₁, hA₁, hV₁, hAV₁, hV0, hg₁⟩
      (fun y hy hy1 => ?_) fun k b hb hbρ hb1 => ?_⟩
    · have h1 : -Complex.I ∈ ball (0 : ℂ) 2 := by simp
      rw [h] at h1
      exact absurd h1.1 (by simp)
    · rw [Subsingleton.elim k 0, ← hE0]
      exact congrArg (Complex.I * ·) (haw z hzr hzR)
    · have h3 := haF (upper y) hy
      have h4 := (h1 (upper y) ⟨hy, by rwa [extend_upper]⟩).1 (mem_range_self y)
      rw [extend_upper] at h3
      have h5 := norm_lt_of_neck hmr hρr (c := 1) (by rwa [← h3]) h4
      exact ⟨0, a (upper y), mem_ball_zero_iff.2 (by linarith), h4, rfl, rfl⟩
    · have hb0 : b ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hbρ
        simp at hbρ
        exact hρ hbρ
      obtain ⟨x, hx, hxa⟩ := hab.surjOn (show b ∈ {ζ : ℂ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} from
        ⟨hb0, hb1.trans_lt hR⟩)
      obtain ⟨y, rfl⟩ := (h1 x ⟨hx, hF hx hxa hb1⟩).2 (by rwa [hxa])
      refine ⟨y, hx, by rw [hxa], ?_⟩
      rw [hxa, Subsingleton.elim k 0]
      rfl

/-- **Discs or a neck**: a part of a surface that consists of sheets over a ring, near those of a
node. -/
theorem exists_discs_or_neck {n : ℕ} {Ω : Set ℂ} {e : Fin n → ℂ → S} {ε : Fin n → ℂ}
    (hε : IsNodeKind Ω ε) (h : IsSheetedPart f N r R Ω e) (hr : 0 < r) (hr1 : 2 * r < 1)
    (hR : 1 < R) (hR2 : R ≤ 2) {x y : Series} (hy : ‖y - Series.monomial 1‖ ≤ 1 / 8)
    (hf : ∀ k, ∀ a ∈ Ω, ‖a‖ = 1 → ‖f (e k a) 1 - (x.inner a + ε k * y.inner a)‖ ≤ 1 / 2) :
    (∃ s A B, HasDiscs f N R Ω ε s A B ∧ ∀ k, ∀ a ∈ Ω, r < ‖a‖ → ‖a‖ < R → s k a = e k a) ∨
      ∃ m ρ A V, HasNeck f N r R Ω ε e m ρ A V := by
  have hy1 {a : ℂ} (ha : ‖a‖ = 1) : ‖y.inner a - a‖ ≤ 1 / 8 := by
    have h1 := (Series.norm_inner_le ha.le (y - Series.monomial 1)).trans hy
    rwa [Series.inner_eq_sum ha.le, map_sub, ← Series.inner_eq_sum ha.le,
      Series.sum_monomial, pow_one] at h1
  have hn {p q s : ℂ} (h1 : ‖p‖ ≤ 1 / 2) (h2 : ‖q‖ ≤ 1 / 2) (h3 : ‖s‖ ≤ 1 / 8) :
      ‖(p - q) / 2 + s‖ < 1 := by
    have h4 := norm_add_le ((p - q) / 2) s
    have h5 := norm_sub_le p q
    rw [norm_div, Complex.norm_ofNat] at h4
    linarith
  obtain ⟨rfl, hε⟩ | ⟨rfl, hε⟩ := hε
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain ⟨h0, h1⟩ : ε 0 = 1 ∧ ε 1 = -1 := by simpa using hε
    obtain rfl : ε = ![1, -1] := by
      ext k
      fin_cases k
      exacts [h0, h1]
    refine h.exists_discs_or_neck_two hr hr1 hR hR2 fun a ha ha1 => ?_
    refine lt_of_eq_of_lt (congrArg norm ?_) (hn (hf 0 a ha ha1) (hf 1 a ha ha1) (hy1 ha1))
    rw [h0, h1]
    ring
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain h0 : ε 0 = Complex.I := by simpa using hε
    obtain rfl : ε = ![Complex.I] := by
      ext k
      rwa [Subsingleton.elim k 0]
    refine h.exists_discs_or_neck_one hr hr1 hR hR2 fun a ha1 => ?_
    have hΩ {a : ℂ} (ha : ‖a‖ = 1) : a ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, ha]
      exact one_lt_two
    have ha2 : ‖conj a‖ = 1 := by rwa [Complex.norm_conj]
    have h1 := hf 0 (conj a) (hΩ ha2) ha2
    rw [← Complex.norm_conj] at h1
    refine lt_of_eq_of_lt (congrArg norm ?_) (hn (hf 0 a (hΩ ha1) ha1) h1
      (s := Complex.I * (y.inner a - a)) (by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hy1 ha1))
    rw [h0, map_sub, map_add, map_mul, Series.inner_conj, Series.inner_conj, Complex.conj_conj,
      Complex.conj_conj, Complex.conj_I]
    ring

end BareCurves.IsSheetedPart
