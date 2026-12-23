import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Whitney move and the finger move in dimension four

Two sheets in `ℂ × ℂ` cross in two points joined by the standard Whitney disc. Near any
neighbourhood of the disc there is a compactly supported one-parameter group of diffeomorphisms
after which the second sheet misses the first: the Whitney move. Run backwards it is the finger
move, which creates the two crossings. Read through an embedding of the neighbourhood it gives
both moves as ambient isotopies of a manifold, whatever else meets the neighbourhood.
-/

open Set Metric Function Manifold HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The two sheets meet exactly in the two corners of the disc. -/
theorem sheet_inter_sheet' : sheet ∩ sheet' = {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} := by
  ext ⟨x, y⟩
  simp only [sheet, sheet', mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq, Complex.ext_iff, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im, Complex.zero_re, Complex.zero_im, neg_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [h1] at h3
    rcases mul_self_eq_one_iff.mp (by linarith : x.re * x.re = 1) with h | h
    exacts [Or.inr ⟨⟨h, h1⟩, h4, h2⟩, Or.inl ⟨⟨h, h1⟩, h4, h2⟩]
  · rintro (⟨⟨h, h1⟩, h4, h2⟩ | ⟨⟨h, h1⟩, h4, h2⟩) <;>
      exact ⟨⟨h1, h2⟩, by rw [h1, h]; norm_num, h4⟩

/-- The Whitney disc is compact. -/
theorem isCompact_whitneyDisc : IsCompact whitneyDisc := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im
        (continuous_const.sub (Complex.continuous_re.pow 2))))
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
  obtain ⟨h0, h1⟩ := hz
  rw [mem_closedBall_zero_iff]
  have hre : |z.re| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
  have him : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [sq_nonneg z.re]⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- Points of a thin box about the disc are close to it. -/
theorem exists_disc_dist_le {c a u s : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ 1 + c) (hu : -c ≤ u)
    (hu' : u ≤ 1 - a ^ 2) (hs : |s| ≤ c) :
    ∃ q ∈ whitneyDisc ×ˢ ({0} : Set ℂ), dist ((⟨a, u⟩, ⟨0, s⟩) : ℂ × ℂ) q ≤ 2 * c := by
  set a₀ := max (-1) (min 1 a) with ha₀
  set u₀ := max 0 u with hu₀
  obtain ⟨hlo, hhi⟩ := abs_le.1 ha
  have hd : |a - a₀| ≤ c ∧ a₀ ^ 2 ≤ a ^ 2 ∧ a₀ ^ 2 ≤ 1 := by
    rcases le_total a (-1) with h | h
    · rw [show a₀ = -1 by simp [a₀, h]]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith, by norm_num⟩
    rcases le_total a 1 with h' | h'
    · rw [show a₀ = a by simp [a₀, h, h']]
      exact ⟨by simp [hc], le_rfl, by nlinarith⟩
    · rw [show a₀ = 1 by simp [a₀, h']]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith, by norm_num⟩
  have hdu : |u - u₀| ≤ c := by
    rcases le_total 0 u with h | h
    · simp [hu₀, h, hc]
    · rw [hu₀, max_eq_left h, sub_zero, abs_of_nonpos h]; linarith
  refine ⟨(⟨a₀, u₀⟩, 0), ⟨⟨le_max_left _ _, max_le (by dsimp only; linarith [hd.2.2])
    (by dsimp only; linarith [hd.2.1])⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Prod.fst_sub, Complex.sub_re, Complex.sub_im]
    linarith [hd.1]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Prod.snd_sub, sub_zero, abs_zero, zero_add]
    linarith

/-- **The Whitney move** in the model: in any open neighbourhood `N` of the Whitney disc some
compactly supported one-parameter group of diffeomorphisms takes the second sheet off the first
at time one. Its inverse performs the finger move. -/
theorem exists_whitneyMove {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (hD : whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ N) :
    ∃ (C : Set (ℂ × ℂ)) (Θ : ℝ → ℂ × ℂ → ℂ × ℂ), IsCompact C ∧ C ⊆ N ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      Disjoint (Θ 1 '' sheet') sheet := by
  obtain ⟨ε, hε, hεN⟩ :=
    (isCompact_whitneyDisc.prod isCompact_singleton).exists_thickening_subset_open hN hD
  set c := min (ε / 4) (1 / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  have hcε : 2 * c < ε := by linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 1 + c / 3, one_pos, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨c / 2, c, by positivity, by linarith⟩
  -- the drop of the parabola over the point `a` at height `s`
  set f : ℝ → ℝ → ℝ := fun a s => χ a * β s * (1 - a ^ 2 + c) with hf
  have hχ : ∀ a, χ a ≠ 0 → |a| < 1 + c / 3 := fun a h => by
    have h' : a ∈ Function.support χ := h
    rwa [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h'
  have hβ : ∀ s, β s ≠ 0 → |s| < c := fun s h => by
    have h' : s ∈ Function.support β := h
    rwa [β.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h'
  have hbox : ∀ a s, f a s ≠ 0 → |a| < 1 + c / 3 ∧ |s| < c := fun a s h =>
    ⟨hχ a (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
      hβ s (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩
  have hpos : ∀ a, |a| ≤ 1 + c / 3 → 0 ≤ 1 - a ^ 2 + c := fun a h => by
    have : a ^ 2 ≤ (1 + c / 3) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    nlinarith
  have hflow : ∀ a s, |a| ≤ 1 + c / 3 → 0 ≤ f a s ∧ f a s ≤ 1 - a ^ 2 + c := fun a s h =>
    ⟨mul_nonneg (mul_nonneg χ.nonneg β.nonneg) (hpos a h),
      mul_le_of_le_one_left (hpos a h) (mul_le_one₀ χ.le_one β.nonneg β.le_one)⟩
  set w : ℂ × ℂ → ℂ × ℂ := fun z => (-(f z.1.re z.2.im : ℂ) * Complex.I, 0) with hw
  have hre : Continuous fun z : ℂ × ℂ => z.1.re := Complex.continuous_re.comp continuous_fst
  have him : Continuous fun z : ℂ × ℂ => z.2.im := Complex.continuous_im.comp continuous_snd
  have hwsmooth : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun z : ℂ × ℂ => f z.1.re z.2.im :=
      ((χ.contDiff.comp h1).mul (β.contDiff.comp h2)).mul
        ((contDiff_const.sub (h1.pow 2)).add contDiff_const)
    exact (((Complex.ofRealCLM.contDiff.comp h3).neg).mul contDiff_const).prodMk contDiff_const
  set P : Set (ℂ × ℂ) := sheet' ∩ {z | |z.1.re| ≤ 1 + c / 3 ∧ |z.2.im| ≤ c} with hPdef
  have hP : IsCompact P := by
    refine Metric.isCompact_of_isClosed_isBounded
      (IsClosed.inter
        (IsClosed.inter (isClosed_eq (Complex.continuous_im.comp continuous_fst)
            (continuous_const.sub (hre.pow 2)))
          (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const))
        (IsClosed.inter (isClosed_le hre.abs continuous_const)
          (isClosed_le him.abs continuous_const)))
      ((isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 5)).subset fun z hz => ?_)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨h3a, h3b⟩ := abs_le.1 h3
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    · have : |z.1.im| ≤ 3 := abs_le.2 ⟨by rw [h1]; nlinarith, by rw [h1]; nlinarith⟩
      linarith
    · rw [h2, abs_zero]; linarith
  have hcoord : ∀ (z : ℂ × ℂ) (r : ℝ), (z + r • w z).1.re = z.1.re ∧ (z + r • w z).2 = z.2 ∧
      (z + r • w z).1.im = z.1.im - r * f z.1.re z.2.im := fun z r => by
    simp [hw]; ring
  obtain ⟨C, Θ, hC, hCN, hΘ, h0, hadd, hfix, hmove, hzero⟩ :=
    exists_translationFlow hwsmooth hP hN
      (fun z hz r hr => hεN (show z + r • w z ∈ thickening ε _ from mem_thickening_iff.2 (by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
        obtain ⟨hf0, hf1⟩ := hflow z.1.re z.2.im h3
        obtain ⟨q, hq, hqd⟩ := exists_disc_dist_le (c := c) (a := z.1.re)
          (u := z.1.im - r * f z.1.re z.2.im) (s := z.2.im) hc0.le (by linarith)
          (by nlinarith [hr.1, hr.2]) (by rw [h1]; nlinarith [hr.1]) h4
        refine ⟨q, hq, lt_of_le_of_lt ?_ hcε⟩
        obtain ⟨e1, e2, e3⟩ := hcoord z r
        have heq : z + r • w z = ((⟨z.1.re, z.1.im - r * f z.1.re z.2.im⟩ : ℂ),
            (⟨0, z.2.im⟩ : ℂ)) := by
          refine Prod.ext (Complex.ext e1 e3) (Complex.ext ?_ ?_)
          · show (z + r • w z).2.re = 0
            rw [e2, h2]
          · show (z + r • w z).2.im = z.2.im
            rw [e2]
        rw [heq]
        exact hqd)))
      (fun z _ r _ => by
        obtain ⟨e1, e2, -⟩ := hcoord z r
        simp only [hw] at e1 e2 ⊢
        rw [e1, e2])
  refine ⟨C, Θ, hC, hCN, hΘ, h0, hadd, hfix, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzs
  have heq : Θ 1 z = z + (1 : ℝ) • w z := by
    by_cases hzP : z ∈ P
    · exact hmove z hzP 1 ⟨zero_le_one, le_rfl⟩
    · have hwz : w z = 0 := by
        by_contra hne
        have hfne : f z.1.re z.2.im ≠ 0 := fun h => hne (by simp [hw, h])
        obtain ⟨h1, h2⟩ := hbox _ _ hfne
        exact hzP ⟨hz, h1.le, h2.le⟩
      simp [hzero 1 z hwz, hwz]
  rw [heq] at hzs
  obtain ⟨e1, e2, e3⟩ := hcoord z 1
  obtain ⟨h1, h2⟩ := hzs
  rw [e3, one_mul, hz.1] at h1
  rw [e2] at h2
  have hβ0 : β z.2.im = 1 :=
    β.one_of_mem_closedBall (by rw [h2]; exact mem_closedBall_self (by positivity))
  have hfz : 1 - z.1.re ^ 2 = χ z.1.re * (1 - z.1.re ^ 2 + c) := by
    simp only [hf, hβ0, mul_one] at h1
    linarith
  rcases le_or_gt |z.1.re| 1 with h | h
  · rw [χ.one_of_mem_closedBall (by simpa using h)] at hfz
    linarith
  · have hsq : 1 < z.1.re ^ 2 := by rw [← sq_abs]; nlinarith
    rcases le_or_gt |z.1.re| (1 + c / 3) with h' | h'
    · nlinarith [χ.nonneg (x := z.1.re), hpos _ h']
    · rw [show χ z.1.re = 0 from by_contra fun hne => (hχ _ hne).not_ge h'.le] at hfz
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

end DiscEmbedding
