/-
Ribbon concordances: no local maxima, and as many births as saddles.
-/
import Canon.Knot.RibbonDistance
import Canon.Lemmas.Checks.AnnulusHeightCount
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RadialMorse
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# Ribbon concordances, in terms of local maxima

The source calls a knot concordance without local maxima a ribbon concordance, and counts its
saddles.  This file shows that `Knot.IsRibbonConcordanceWith` says this: the height, a Morse
function, has no local maximum on the annulus, and the number is that of the critical points which
are no local minima.  The births of such a concordance are as many as its saddles.

## Main results

* `Checks.RibbonConcordance.isRibbonConcordanceWith_iff`: the form in terms of local extrema.
* `Checks.RibbonConcordance.encard_minima`: a ribbon concordance with `b` saddles has `b` minima.
-/

open Set Filter Topology Knot
open scoped ContDiff Manifold

noncomputable section

namespace Checks.RibbonConcordance

section Plane

variable {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- A non-degenerate minimum is a local minimum. -/
theorem isLocalMin_of_isMinAt (hg : ContDiff ℝ ∞ g) (h : IsMinAt g p) : IsLocalMin g p := by
  set e := Complex.equivRealProdCLM with he
  have hp : e (e.symm p) = p := e.apply_symm_apply p
  have h0 : fderiv ℝ g (e (e.symm p)) = 0 := by rw [hp]; exact h.1
  have h1 : IsLocalMin (g ∘ e) (e.symm p) := by
    refine Kirby.ExoticTrace.isLocalMin_of_pos
      ((hg.comp e.contDiff).contDiffAt.of_le (by norm_cast)) ?_ fun v hv => ?_
    · rw [e.comp_right_fderiv, h0]
      simp
    · rw [SecondDerivative.fderiv_fderiv_comp (e.contDiff.contDiffAt)
        (hg.contDiffAt.of_le (by norm_cast)) h0, hp]
      refine h.2 _ fun h' => hv ?_
      rw [e.fderiv] at h'
      exact e.injective (h'.trans (map_zero e).symm)
  have h2 := h1.comp_continuous (g := e.symm) (b := p) e.symm.continuous.continuousAt
  simpa [Function.comp_def] using h2

/-- A non-degenerate maximum is a local maximum. -/
theorem isLocalMax_of_isMaxAt (hg : ContDiff ℝ ∞ g) (h : IsMaxAt g p) : IsLocalMax g p := by
  have h1 : fderiv ℝ (fun x => -g x) = fun x => -fderiv ℝ g x := funext fun x => fderiv_fun_neg
  have h2 : IsMinAt (fun x => -g x) p := by
    refine ⟨by rw [h1]; simp [h.1], fun v hv => ?_⟩
    rw [h1, fderiv_fun_neg]
    simpa using h.2 v hv
  simpa using (isLocalMin_of_isMinAt hg.neg h2).neg

/-- A non-degenerate critical point is a minimum exactly when it is a local minimum, and a maximum
exactly when it is a local maximum. -/
theorem isMinAt_iff_and_isMaxAt_iff (hg : ContDiff ℝ ∞ g) (h0 : fderiv ℝ g p = 0)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ g) p)) :
    (IsMinAt g p ↔ IsLocalMin g p) ∧ (IsMaxAt g p ↔ IsLocalMax g p) := by
  have hg2 : ContDiffAt ℝ 2 g p := hg.contDiffAt.of_le (by norm_cast)
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  have hmax (h : IsLocalMax g p) (v : ℝ × ℝ) : fderiv ℝ (fderiv ℝ g) p v v ≤ 0 := by
    have h1 := h.neg.fderiv_fderiv_nonneg hg2.neg v
    rw [show fderiv ℝ (fun x => -g x) = fun x => -fderiv ℝ g x from funext fun x => fderiv_fun_neg,
      fderiv_fun_neg] at h1
    simpa using h1
  refine ⟨⟨isLocalMin_of_isMinAt hg, fun h => ?_⟩, isLocalMax_of_isMaxAt hg, fun h => ?_⟩ <;>
    rcases isMinAt_or_isMaxAt_or_isSaddleAt hg h0 hnd with h' | h' | h'
  · exact h'
  · exact absurd (h'.2 _ hne) (h.fderiv_fderiv_nonneg hg2 _).not_gt
  · exact absurd h'.2.1.choose_spec (h.fderiv_fderiv_nonneg hg2 _).not_gt
  · exact absurd (h'.2 _ hne) (hmax h _).not_gt
  · exact h'
  · exact absurd h'.2.2.choose_spec (hmax h _).not_gt

end Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K₀ K₁ : Link I M 1} {F : ℝ × ℝ → M × ℝ}

/-- The height of a concordance in a manifold is a height function on the periodic strip. -/
theorem isAnnulusHeight (h : IsConcordance K₀ K₁ F) : IsAnnulusHeight fun q => (F q).2 := by
  obtain ⟨h1, h2, ⟨ε₀, hε₀, h3⟩, ⟨ε₁, hε₁, h4⟩, h5, -, -⟩ := h
  exact ⟨Link.contMDiff_prod_iff_contDiff.1 (contMDiff_snd.comp h1), fun t u => by rw [h2],
    ⟨ε₀, hε₀, fun t u hu => by rw [h3 t u hu]⟩, ⟨ε₁, hε₁, fun t u hu => by rw [h4 t u hu]⟩, h5⟩

/-- Points of the annulus with a property of the parameters that does not depend on the period are
counted by the parameters in one period. -/
theorem encard_image_eq (h : IsConcordance K₀ K₁ F) {T : ℝ × ℝ → Prop}
    (hT : ∀ p (m : ℤ), T p → T (p + deck m)) :
    (F '' {r | T r}).encard = {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ T r}.encard := by
  have hper : ∀ p (m : ℤ), F (p + deck m) = F p := fun p m => by
    have hp : Function.Periodic (fun t : ℝ => F (t, p.2)) (2 * Real.pi) := fun t => h.2.1 t p.2
    have e : p + deck m = (p.1 + m * (2 * Real.pi), p.2) := by ext <;> simp [deck]
    rw [e]
    exact hp.int_mul m p.1
  rw [← InjOn.encard_image (f := F)]
  · congr 1
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨m, hm⟩ := exists_add_deck_mem_Ico r
      exact ⟨r + deck m, ⟨hm, hT r m hr⟩, hper r m⟩
    · rintro ⟨r, ⟨-, hr⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
  · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ hpq
    obtain ⟨h2, m, hm⟩ := h.2.2.2.2.2.1 p.1 q.1 p.2 q.2 hpq
    have h3 : (m : ℝ) < 1 := by
      by_contra hm'
      rw [not_lt] at hm'
      nlinarith [hp.2, hq.1, Real.pi_pos]
    have h4 : (-1 : ℝ) < m := by
      by_contra hm'
      rw [not_lt] at hm'
      nlinarith [hp.1, hq.2, Real.pi_pos]
    have h5 : m = 0 := by
      have h6 : m < 1 := by exact_mod_cast h3
      have h7 : -1 < m := by exact_mod_cast h4
      omega
    refine Prod.ext ?_ h2
    rw [h5] at hm
    simp only [Int.cast_zero, zero_mul] at hm
    linarith

/-- A deck translate of a critical point is a critical point of the same kind. -/
theorem isSaddleAt_add_deck {g : ℝ × ℝ → ℝ} (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (m : ℤ) :
    (IsSaddleAt g p → IsSaddleAt g (p + deck m)) ∧ (IsMinAt g p → IsMinAt g (p + deck m)) := by
  unfold IsSaddleAt IsMinAt
  rw [hg.fderiv_add_deck, fderiv_add_deck_of_forall fun p => hg.fderiv_add_deck p 1]
  exact ⟨id, id⟩

/-- **Ribbon concordances have no local maxima.**  The map `F` is a ribbon concordance with `b`
saddles exactly when it is a concordance, its height is a Morse function without local maxima,
and exactly `b` points of the annulus are critical points of the height that are no local minima. -/
theorem isRibbonConcordanceWith_iff {b : ℕ} :
    IsRibbonConcordanceWith K₀ K₁ F b ↔ IsConcordance K₀ K₁ F ∧
      (∀ r, fderiv ℝ (fun q => (F q).2) r = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) r)) ∧
      (∀ r, ¬ IsLocalMax (fun q => (F q).2) r) ∧
      (F '' {r | fderiv ℝ (fun q => (F q).2) r = 0 ∧
        ¬ IsLocalMin (fun q => (F q).2) r}).encard = b := by
  have key : IsConcordance K₀ K₁ F →
      (∀ r, fderiv ℝ (fun q => (F q).2) r = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) r)) →
      (∀ r, ¬ IsLocalMax (fun q => (F q).2) r) →
      (F '' {r | fderiv ℝ (fun q => (F q).2) r = 0 ∧ ¬ IsLocalMin (fun q => (F q).2) r}).encard =
        {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsSaddleAt (fun q => (F q).2) r}.encard := by
    intro hc hnd hmax
    have hg := isAnnulusHeight hc
    rw [← encard_image_eq hc fun p m => (isSaddleAt_add_deck hg p m).1]
    congr 2
    ext r
    constructor
    · rintro ⟨h0, hmin⟩
      obtain ⟨h1, h2⟩ := isMinAt_iff_and_isMaxAt_iff hg.contDiff h0 (hnd r h0)
      rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff h0 (hnd r h0) with h | h | h
      · exact absurd (h1.1 h) hmin
      · exact absurd (h2.1 h) (hmax r)
      · exact h
    · intro h
      exact ⟨h.1, fun h' =>
        h.not_isMinAt ((isMinAt_iff_and_isMaxAt_iff hg.contDiff h.1 (hnd r h.1)).1.2 h')⟩
  constructor
  · rintro ⟨hc, hcrit, hk⟩
    have hg := isAnnulusHeight hc
    have hmax : ∀ r, ¬ IsLocalMax (fun q => (F q).2) r := fun r hr =>
      (hcrit r hr.fderiv_eq_zero).2 ((isMinAt_iff_and_isMaxAt_iff hg.contDiff hr.fderiv_eq_zero
        (hcrit r hr.fderiv_eq_zero).1).2.2 hr)
    exact ⟨hc, fun r hr => (hcrit r hr).1, hmax,
      (key hc (fun r hr => (hcrit r hr).1) hmax).trans hk⟩
  · rintro ⟨hc, hnd, hmax, hk⟩
    exact ⟨hc, fun r hr => ⟨hnd r hr, fun h =>
      hmax r (isLocalMax_of_isMaxAt (isAnnulusHeight hc).contDiff h)⟩,
      (key hc hnd hmax).symm.trans hk⟩

/-- **As many births as saddles.**  The height of a ribbon concordance with `b` saddles has exactly
`b` local minima on the annulus. -/
theorem encard_minima {b : ℕ} (h : IsRibbonConcordanceWith K₀ K₁ F b) :
    (F '' {r | IsLocalMin (fun q => (F q).2) r}).encard = b := by
  obtain ⟨hc, hcrit, hk⟩ := h
  have hg := isAnnulusHeight hc
  have hset : {r | IsLocalMin (fun q => (F q).2) r} = {r | IsMinAt (fun q => (F q).2) r} := by
    ext r
    exact ⟨fun hr : IsLocalMin _ r => (isMinAt_iff_and_isMaxAt_iff hg.contDiff hr.fderiv_eq_zero
      (hcrit r hr.fderiv_eq_zero).1).1.2 hr, isLocalMin_of_isMinAt hg.contDiff⟩
  have hno : {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsMaxAt (fun q => (F q).2) r} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun r hr => (hcrit r hr.2.1).2 hr.2
  have hcount := AnnulusHeightCount.encard_isMinAt_add_encard_isMaxAt hg fun r hr => (hcrit r hr).1
  rw [hno, encard_empty, add_zero, hk] at hcount
  rw [hset, encard_image_eq hc fun p m => (isSaddleAt_add_deck hg p m).2, hcount]

end Checks.RibbonConcordance
