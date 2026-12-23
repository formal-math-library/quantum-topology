/-
Non-degenerate zeros persist, class by class, when the equations vary.
-/
import Canon.Lemmas.Analysis.LongNeck.QuadraticZero
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Persistence of non-degenerate zeros

When the data of quadratic equations converge and the derivative at a zero of the limit is
invertible, there is eventually one zero near it, which tends to it.  If the zeros modulo a
symmetry of the varying equations are covered, class by class in a set of low classes, by such
zeros near finitely many representatives, then the weighted count of every low class is that of
the limit.  For monopoles on a manifold with cylindrical ends the covering is compactness below
a level, so a regular datum keeps its series below each level for all nearby data.

## Main results

* `LongNeck.eventually_exists_unique_zero_near`: the zero near a non-degenerate one.
* `LongNeck.eventually_finsum_class_eq`: the counts of the low classes persist.
-/

open Filter Topology

namespace LongNeck

variable {α E F : Type*} {l : Filter α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A non-degenerate zero persists**: for some radius there is eventually exactly one zero in
the ball, and it tends to the centre. -/
theorem eventually_exists_unique_zero_near {a : α → F} {L : α → E →L[ℝ] F}
    {B : α → E →L[ℝ] E →L[ℝ] F} {L₀ : E ≃L[ℝ] F} {b : ℝ} (ha : Tendsto a l (𝓝 0))
    (hL : Tendsto L l (𝓝 (L₀ : E →L[ℝ] F))) (hB : ∀ᶠ n in l, ‖B n‖ ≤ b) :
    ∃ r > 0, ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧ a n + L n y + B n y y = 0 ∧
      ∀ z, ‖z‖ ≤ r → a n + L n z + B n z z = 0 → z = y := by
  set c := ‖(L₀.symm : F →L[ℝ] E)‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set r := 1 / (4 * (c * |b|) + 1) with hr
  have hr0 : 0 < r := by positivity
  have hsmall : 4 * (c * |b| * r) ≤ 1 := by
    rw [hr, ← mul_assoc 4, mul_one_div, div_le_one (by positivity)]
    linarith
  refine ⟨r, hr0, fun r' hr' hle => ?_⟩
  have hinv : Tendsto (fun n => ‖(L n).inverse‖) l (𝓝 ‖(L₀.symm : F →L[ℝ] E)‖) := by
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) L₀).continuousAt.tendsto.comp hL
    rw [ContinuousLinearMap.inverse_equiv] at h
    exact h.norm
  have hsmalla : ∀ᶠ n in l, 2 * (c * ‖a n‖) ≤ r' := by
    have h : Tendsto (fun n => 2 * (c * ‖a n‖)) l (𝓝 0) := by
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 ha).const_mul c).const_mul 2
    exact h.eventually (ge_mem_nhds hr')
  filter_upwards [hL.eventually (ContinuousLinearEquiv.nhds L₀),
    hinv.eventually (eventually_le_nhds (lt_add_one _)), hsmalla, hB] with n ⟨e, he⟩ hn han hBn
  have he' : ∀ w, ‖e.symm w‖ ≤ c * ‖w‖ := fun w => by
    rw [← he, ContinuousLinearMap.inverse_equiv] at hn
    exact ((e.symm : F →L[ℝ] E).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hB' : ∀ x y, ‖B n x y‖ ≤ |b| * ‖x‖ * ‖y‖ := fun x y =>
    ((B n).le_opNorm₂ x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hBn.trans (le_abs_self b)) (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨y, hy, hy0, huniq⟩ := existsUnique_zero_of_quadratic (a n) e (B n) hc0.le hr0.le he' hB'
    (abs_nonneg b) hsmall (han.trans hle)
  exact ⟨y, hy.trans han, by rw [← he]; exact hy0,
    fun z hz hz0 => huniq z hz (by rw [← he] at hz0; exact hz0)⟩

variable {S : α → Type*} {C R ι : Type*} [AddCommMonoid R] [Finite ι] {cls : ∀ n, S n → C}
  {wt : ∀ n, S n → R} {low : α → Set C} {cls₀ : ι → C} {wt₀ : ι → R} {proj : ∀ n, ι → E → S n}
  {a : α → ι → F} {L : α → ι → E →L[ℝ] F} {B : α → ι → E →L[ℝ] E →L[ℝ] F} {L₀ : ι → E ≃L[ℝ] F}
  {b δ : ℝ}

/-- **The counts of the low classes persist**: the zeros of low class are eventually exactly the
small zeros at the representatives, which have their classes and weights. -/
theorem eventually_finsum_class_eq (ha : ∀ i, Tendsto (fun n => a n i) l (𝓝 0))
    (hL : ∀ i, Tendsto (fun n => L n i) l (𝓝 (L₀ i : E →L[ℝ] F)))
    (hB : ∀ i, ∀ᶠ n in l, ‖B n i‖ ≤ b) (hδ : 0 < δ)
    (hval : ∀ᶠ n in l, ∀ i y, ‖y‖ ≤ δ → a n i + L n i y + B n i y y = 0 →
      cls n (proj n i y) = cls₀ i ∧ wt n (proj n i y) = wt₀ i)
    (hsep : ∀ᶠ n in l, ∀ i j y z, ‖y‖ ≤ δ → a n i + L n i y + B n i y y = 0 → ‖z‖ ≤ δ →
      a n j + L n j z + B n j z z = 0 → proj n i y = proj n j z → i = j)
    (hcover : ∀ r > 0, ∀ᶠ n in l, ∀ s, cls n s ∈ low n →
      ∃ i y, ‖y‖ ≤ r ∧ a n i + L n i y + B n i y y = 0 ∧ proj n i y = s) :
    ∀ᶠ n in l, ∀ h ∈ low n, {s | cls n s = h}.Finite ∧
      ∑ᶠ (s : S n) (_ : cls n s = h), wt n s = ∑ᶠ (i : ι) (_ : cls₀ i = h), wt₀ i := by
  choose r hr hzero using fun i => eventually_exists_unique_zero_near (ha i) (hL i) (hB i)
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ i, ρ ≤ r i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
      exact ⟨r i₀, hr i₀, hi₀⟩
  set σ := min ρ δ
  have hσ : 0 < σ := lt_min hρ hδ
  have hσr : ∀ i, σ ≤ r i := fun i => (min_le_left _ _).trans (hρr i)
  filter_upwards [eventually_all.2 fun i => hzero i σ hσ (hσr i), hval, hsep, hcover σ hσ]
    with n hn hval hsep hcover h hh
  choose y hy hy0 huniq using hn
  have hyδ : ∀ i, ‖y i‖ ≤ δ := fun i => (hy i).trans (min_le_right _ _)
  have hinj : Function.Injective fun i => proj n i (y i) := fun i j hij =>
    hsep i j _ _ (hyδ i) (hy0 i) (hyδ j) (hy0 j) hij
  have himage : {s | cls n s = h} = (fun i => proj n i (y i)) '' {i | cls₀ i = h} := by
    refine Set.Subset.antisymm (fun s hs => ?_) ?_
    · obtain ⟨i, z, hz, hz0, rfl⟩ := hcover s (by rw [show cls n s = h from hs]; exact hh)
      obtain rfl := huniq i z (hz.trans (hσr i)) hz0
      exact ⟨i, (hval i _ (hyδ i) (hy0 i)).1.symm.trans hs, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact (hval i _ (hyδ i) (hy0 i)).1.trans hi
  refine ⟨himage ▸ Set.toFinite _, ?_⟩
  show ∑ᶠ s ∈ {s | cls n s = h}, wt n s = ∑ᶠ i ∈ {i | cls₀ i = h}, wt₀ i
  rw [himage, finsum_mem_image hinj.injOn]
  exact finsum_mem_congr rfl fun i _ => (hval i _ (hyδ i) (hy0 i)).2

end LongNeck
