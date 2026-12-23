/-
The cores and a thin family have at most two common points in every place.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSpan

/-!
# The generators of the cores and a thin family

A circle before the slide meets only the thin circle of its index, at two points at most: on the
pants the two are round where they meet, with centres apart, and off the pants they meet at the
zeros of a sine.  So there are at most `2 ^ d` generators.

## Main results

* `FarFloer.Signs.ncard_core_inter_thinFamily_le`: the crossings.
* `FarFloer.Signs.natCard_generator_thin_le`: the generators.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- Points of the plane with one abscissa and one square of the ordinate are at most two. -/
theorem exists_pair_subset_of_re_eq {s : Set ℂ} {c x : ℝ}
    (hs : ∀ z ∈ s, z.re = x ∧ z.im ^ 2 = c) : ∃ p q : ℂ, s ⊆ {p, q} := by
  refine ⟨⟨x, √c⟩, ⟨x, -√c⟩, fun z hz => ?_⟩
  obtain ⟨hx, hy⟩ := hs z hz
  have hc : 0 ≤ c := hy ▸ sq_nonneg z.im
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans (Real.sq_sqrt hc).symm) with h | h
  exacts [Or.inl (Complex.ext hx h), Or.inr (Complex.ext hx h)]

/-- The common points of two round circles with centres apart have one abscissa. -/
theorem re_eq_of_roundForm_eq_zero {l r l' r' : ℝ} (h : l + r ≠ l' + r') {z : ℂ}
    (h₁ : roundForm l r z = 0) (h₂ : (z.re - l') * (z.re - r') + z.im ^ 2 = 0) :
    z.re = (l * r - l' * r') / (l + r - (l' + r')) := by
  rw [roundForm_eq] at h₁
  rw [eq_div_iff (sub_ne_zero.2 h)]
  linear_combination h₂ - h₁

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- **A core meets its thin circle at two points at most.** -/
theorem ncard_core_inter_thinFamily_le (l : Fin d) :
    (range (B.coreCurve l) ∩ range (thinFamily B ν η l)).Finite ∧
      (range (B.coreCurve l) ∩ range (thinFamily B ν η l)).ncard ≤ 2 := by
  suffices h : ∃ p q, range (B.coreCurve l) ∩ range (thinFamily B ν η l) ⊆ {p, q} by
    obtain ⟨p, q, h⟩ := h
    exact ⟨(toFinite _).subset h,
      (ncard_le_ncard h (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))⟩
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hνη : 0 ≤ ν * η := mul_nonneg P.ν_pos.le hη.le
  obtain ⟨⟨hS, hSP⟩, hKt⟩ := profileSet_subset_pants P
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.domain := fun hab ha hb => range_roundCurve hab ▸
        (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  have chart : ∀ {s : Set ℂ} {t : Set ℂ}, s ⊆ B.domain → t ⊆ B.domain →
      (∃ p q : ℂ, s ∩ t ⊆ {p, q}) →
      ∃ p q, B.chart '' s ∩ B.chart '' t ⊆ {p, q} := fun {s t} hs ht ⟨p, q, h⟩ => by
    refine ⟨B.chart p, B.chart q, ?_⟩
    rw [← B.isDisc.injOn.image_inter hs ht, ← image_pair]
    exact image_mono h
  by_cases hs : l = B.slid
  · subst hs
    rw [range_coreCurve_round.1, hS]
    refine chart (hround B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
      (hSP.trans (B.enlarge_subset.trans B.window_subset))
      (exists_pair_subset_of_re_eq
        (x := (B.shape.oldLeft * B.shape.oldRight -
          (B.shape.oldLeft + η) * (B.shape.oldRight + ν * η)) /
          (B.shape.oldLeft + B.shape.oldRight - (B.shape.oldLeft + η + (B.shape.oldRight + ν * η))))
        (c := -((((B.shape.oldLeft * B.shape.oldRight -
          (B.shape.oldLeft + η) * (B.shape.oldRight + ν * η)) /
          (B.shape.oldLeft + B.shape.oldRight - (B.shape.oldLeft + η + (B.shape.oldRight + ν * η))))
            - B.shape.oldLeft) * (((B.shape.oldLeft * B.shape.oldRight -
          (B.shape.oldLeft + η) * (B.shape.oldRight + ν * η)) /
          (B.shape.oldLeft + B.shape.oldRight - (B.shape.oldLeft + η + (B.shape.oldRight + ν * η))))
            - B.shape.oldRight))) fun z hz => ?_)
    have hI := mem_Icc_of_form_nonpos B.shape.old_lt.le ((roundForm_eq _ _ z).symm.trans hz.1).le
    have h0 := (roundForm_eq _ _ z).symm.trans hz.1
    have hleft : z.re < B.shape.oldRight + ν * η - 2 * thinSigma B ν := by
      by_contra! hle
      linarith [lt_slid_of_ge P hI hle, hz.2.2]
    have hmul : (z.re - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - z.re) *
        slidProfile B ν η z.re =
          (z.re - (B.shape.oldLeft + η)) * (B.shape.oldRight + ν * η - z.re) :=
      P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hleft.le
    have hre := re_eq_of_roundForm_eq_zero (l' := B.shape.oldLeft + η)
      (r' := B.shape.oldRight + ν * η) (by linarith) hz.1 (by linarith [hz.2.2])
    exact ⟨hre, by rw [← hre]; linarith⟩
  by_cases hk : l = B.kept
  · subst hk
    rw [range_coreCurve_round.2, thinFamily_kept, range_comp, range_roundCurve (by linarith)]
    refine chart (hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩))
      (hround (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩))
      (exists_pair_subset_of_re_eq
        (x := (B.shape.keptLeft * B.shape.keptRight -
          (B.shape.keptLeft + η / 2) * (B.shape.keptRight + η / 2)) /
          (B.shape.keptLeft + B.shape.keptRight -
            (B.shape.keptLeft + η / 2 + (B.shape.keptRight + η / 2))))
        (c := -(((B.shape.keptLeft * B.shape.keptRight -
          (B.shape.keptLeft + η / 2) * (B.shape.keptRight + η / 2)) /
          (B.shape.keptLeft + B.shape.keptRight -
            (B.shape.keptLeft + η / 2 + (B.shape.keptRight + η / 2))) - B.shape.keptLeft) *
          ((B.shape.keptLeft * B.shape.keptRight -
          (B.shape.keptLeft + η / 2) * (B.shape.keptRight + η / 2)) /
          (B.shape.keptLeft + B.shape.keptRight -
            (B.shape.keptLeft + η / 2 + (B.shape.keptRight + η / 2))) - B.shape.keptRight)))
        fun z hz => ?_)
    have h0 := (roundForm_eq _ _ z).symm.trans hz.1
    have hre := re_eq_of_roundForm_eq_zero (l' := B.shape.keptLeft + η / 2)
      (r' := B.shape.keptRight + η / 2) (by linarith) hz.1
      ((roundForm_eq _ _ z).symm.trans hz.2)
    exact ⟨hre, by rw [← hre]; linarith⟩
  · refine ⟨B.shell l (0, 0), B.shell l (π, 0), ?_⟩
    rw [range_coreCurve_band, thinFamily_other B ν η hs hk]
    rintro x ⟨hx, hx'⟩
    rw [B.isBandFamily_shell.range_bandCurve] at hx hx'
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', ht'⟩ := hx'
    have hband := B.isBandFamily_shell.isBand l
    obtain ⟨h2, k, hk'⟩ := hband.injective _ _
      ((abs_wave_le ((η, 0) : ℝ × ℝ) t').trans_lt (by simp [abs_of_pos hη, P.η_lt]))
      ((abs_wave_le (0 : ℝ × ℝ) t).trans_lt (by simp)) ht'
    simp only [wave, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h2 hk' ⊢
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left hη.ne')
    have hper : Periodic (fun s => B.shell l (s, (0 : ℝ))) (2 * π) := fun s => hband.periodic s 0
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine Or.inl ?_
      have := hper.int_mul (m - k) 0
      simp only [zero_add] at this
      rw [← this]
      push_cast at hn ⊢
      congr 2
      linear_combination -hn - hk'
    · refine Or.inr ?_
      have := hper.int_mul (m - k) π
      show _ = B.shell l (π, 0)
      rw [← this]
      push_cast at hn ⊢
      congr 2
      linear_combination -hn - hk'

/-- **The generators** of the cores and a thin family are at most `2 ^ d`. -/
theorem natCard_generator_thin_le :
    Nat.card ↥(torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η)) ≤ 2 ^ d := by
  have := fun l => (ncard_core_inter_thinFamily_le P l).1.to_subtype
  let F : (∀ i, ↥(range (B.coreCurve i) ∩ range (thinFamily B ν η i))) →
      ↥(torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η)) := fun t =>
    ⟨SymmetricProductSpace.mk fun i => (t i : S),
      ⟨fun i => (t i : S), fun i => (t i).2.1, rfl⟩, ⟨fun i => (t i : S), fun i => (t i).2.2, rfl⟩⟩
  have hF : Surjective F := by
    rintro ⟨_, ⟨Q, hQ, rfl⟩, Q', hQ', hQQ⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQQ
    have hmem : ∀ i, Q i ∈ range (B.coreCurve i) ∩ range (thinFamily B ν η i) := fun i => by
      have hi : Q' (τ i) = Q i := (congrFun hτ i).symm
      have hj : Q i ∈ range (thinFamily B ν η (τ i)) := hi ▸ hQ' (τ i)
      exact ⟨hQ i, by simpa [← eq_of_mem_thinFamily P (hQ i) hj] using hj⟩
    exact ⟨fun i => ⟨Q i, hmem i⟩, rfl⟩
  refine (Nat.card_le_card_of_surjective F hF).trans ?_
  rw [Nat.card_pi]
  exact (Finset.prod_le_pow_card _ _ 2 fun i _ => (Nat.card_coe_set_eq _).trans_le
    (ncard_core_inter_thinFamily_le P i).2).trans (by simp)

end FarFloer.Signs

end
