import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreStrata
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingValues
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smoothing moves the doubles

The maps of a smoothing, taken at the folded point and with the signs of the radial coordinates,
move the doubles of the fibres.  Near the hyperplane of a radial coordinate this is the move along
that coordinate, so locally it is a smooth family of maps: one composes the smooth maps of the
smoothing with an even positive copy of the absolute value and corrects the sign.

## Main definitions

* `CobordismSingularities.StrataSmoothing.valueMove`: the move of the doubles of a smoothing.

## Main results

* `IsSmoothingValue.isMove`: it is a move.
* `IsSmoothingValue.moveGraph_eq`: its graph is the smoothing.
-/

open Set Filter Function Bundle HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- A positive smooth copy of the absolute value outside a quarter of `δ`, below `δ` within a
half. -/
theorem exists_smoothAbs {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, 0 < h x) ∧ (∀ x, δ / 4 ≤ |x| → h x = |x|) ∧
      ∀ x, |x| < δ / 2 → h x < δ := by
  let f : ℝ → ℝ := fun x ↦
    x ^ 2 + δ ^ 2 / 16 * Real.smoothTransition (δ ^ 2 / 16 - x ^ 2)
  have hpos : ∀ x, 0 < f x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · have := Real.smoothTransition.pos_of_pos
        (show 0 < δ ^ 2 / 16 - (0 : ℝ) ^ 2 by simp only [ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero]; positivity)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) this)
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
  have hf : ContDiff ℝ ∞ f := (contDiff_id.pow 2).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2))))
  refine ⟨fun x ↦ Real.sqrt (f x), hf.sqrt fun x ↦ (hpos x).ne', fun x ↦ Real.sqrt_pos.2 (hpos x),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h : δ ^ 2 / 16 - x ^ 2 ≤ 0 := by
      have := mul_self_le_mul_self (by linarith) hx
      rw [abs_mul_abs_self] at this
      nlinarith
    simp only [f, Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero,
      Real.sqrt_sq_eq_abs]
  · rw [Real.sqrt_lt' hδ]
    have h1 : x ^ 2 < δ ^ 2 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have h2 := Real.smoothTransition.le_one (δ ^ 2 / 16 - x ^ 2)
    simp only [f]
    nlinarith

/-- The move of the doubles that the maps `mv` of a smoothing give: the image of the folded point,
with the signs of the radial coordinates of the point. -/
noncomputable def valueMove (mv : Fin (k + 1) → ExtSimplex l × PointVector → PointVector) :
    Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ :=
  fun j s e p ↦ if p < k - (j : ℕ) ∧ e p < 0
    then -((mv j (s, (foldSeq (k - (j : ℕ)) e, 0))).1 p)
    else (mv j (s, (foldSeq (k - (j : ℕ)) e, 0))).1 p

variable {X} {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} {N : ℕ}
  {ε : ExtSimplex l → ℝ} {mv : Fin (k + 1) → ExtSimplex l × PointVector → PointVector}
  {j : Fin (k + 1)} {s : ExtSimplex l} {q : PointVector}

/-- Values and a bound stay ones for a larger bound. -/
theorem IsSmoothingValue.mono (h : IsSmoothingValue X β S N ε mv) {N' : ℕ} (hN : N ≤ N') :
    IsSmoothingValue X β S N' ε mv :=
  { h with
    le := h.le.trans hN
    support := fun j s q hq p hp ↦ h.support j s q hq p (hp.imp_right hN.trans)
    smooth := fun j s₀ ↦ by
      obtain ⟨U, hU, hsU, M, Ψ, hk, hΨ, hspec⟩ := h.smooth j s₀
      refine ⟨U, hU, hsU, M, _, hk, hΨ.comp_left (padTo N N'), fun s hs q hq ↦ ?_⟩
      obtain ⟨e, v, he, hv⟩ := hspec s hs q hq
      refine ⟨e, v, he, ?_⟩
      have hd : HasFDerivAt (fun f ↦ padTo N N' (Ψ s f))
          ((padTo N N').comp (fderiv ℝ (Ψ s) e)) e :=
        (padTo N N').hasFDerivAt.comp e ((hΨ.1 s hs).differentiable (by simp) _).hasFDerivAt
      rw [hv, hd.fderiv, ContinuousLinearMap.comp_apply, extendZero_padTo_of_le hN,
        extendZero_padTo_of_le hN] }

section Values

variable (h : IsSmoothingValue X β S N ε mv)
include h

/-- The moved point depends only on the point, and the zero vector goes to zero. -/
theorem IsSmoothingValue.apply_zero
    (hq : ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) :
    (mv j (s, (q.1, 0))).1 = (mv j (s, q)).1 ∧ (mv j (s, (q.1, 0))).2 = 0 := by
  obtain ⟨U, -, hs, M, Ψ, -, -, hspec⟩ := h.smooth j s
  obtain ⟨e, v, he, hv⟩ := hspec s hs q hq
  obtain ⟨e', v', he', hv'⟩ := hspec s hs (q.1, 0) ((isRegularLink_last X j).zero_mem
    (u := q.2) hq)
  obtain rfl : e' = e := extendZero_injective M
    ((congrArg Prod.fst he').symm.trans (congrArg Prod.fst he))
  obtain rfl : v' = 0 := extendZero_injective M
    ((congrArg Prod.snd he').symm.trans (extendZero_zero_vector M).symm)
  rw [hv, hv', map_zero, extendZero_zero_vector]
  exact ⟨rfl, rfl⟩

/-- Where a radial coordinate of a point vanishes, so does that of the moved point. -/
theorem IsSmoothingValue.apply_eq_zero
    (hq : ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) {p : ℕ}
    (hp : p < k - (j : ℕ)) (h0 : q.1 p = 0) : (mv j (s, q)).1 p = 0 := by
  obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hp
  rw [(h.slide s i j hij q hq (h0 ▸ h.pos s)).1.1, h0]

/-- Radial coordinates inside the bands move all at once. -/
theorem IsSmoothingValue.slide_finset
    (hq : ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p < k - (j : ℕ) ∧ q.1 p < ε s) {a b : ℕ → ℝ}
    (ha : ∀ p ∈ T, 0 ≤ a p ∧ a p < ε s) :
    ((β s).proj, (T.piecewise a q.1, T.piecewise b q.2)) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j ∧
      mv j (s, (T.piecewise a q.1, T.piecewise b q.2)) =
        (T.piecewise a (mv j (s, q)).1, T.piecewise b (mv j (s, q)).2) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hq
  | insert p T hpT ih =>
    obtain ⟨hmem, hval⟩ := ih (fun p' hp' ↦ hT p' (Finset.mem_insert_of_mem hp'))
      fun p' hp' ↦ ha p' (Finset.mem_insert_of_mem hp')
    obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq (hT p (Finset.mem_insert_self _ _)).1
    obtain ⟨-, -, hs⟩ := h.slide s i j hij _ hmem (by
      show T.piecewise a q.1 (radialCoord k i) < ε s
      rw [Finset.piecewise_eq_of_notMem _ _ _ hpT]
      exact (hT _ (Finset.mem_insert_self _ _)).2)
    obtain ⟨h1, h2⟩ := hs (a (radialCoord k i)) (b (radialCoord k i))
      (ha _ (Finset.mem_insert_self _ _)).1 (ha _ (Finset.mem_insert_self _ _)).2
    simp only [hval] at h2
    simp only [Finset.piecewise_insert]
    exact ⟨h1, h2⟩

variable {e : ℕ → ℝ}

/-- The size of an entry of the moved point of a double. -/
theorem IsSmoothingValue.abs_valueMove (he : e ∈ doublePoints X j (β s).proj) (p : ℕ) :
    (p < k - (j : ℕ) → |valueMove mv j s e p| = (mv j (s, (foldSeq (k - (j : ℕ)) e, 0))).1 p) ∧
      (k - (j : ℕ) ≤ p → valueMove mv j s e p = (mv j (s, (foldSeq (k - (j : ℕ)) e, 0))).1 p) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ if_neg fun h' ↦ h'.1.not_ge hp⟩
  have h0 := h.nonneg j s _ he p hp
  simp only [valueMove]
  split_ifs <;> simp [abs_of_nonneg h0]

/-- The move is odd in every radial coordinate. -/
theorem IsSmoothingValue.valueMove_flip (he : e ∈ doublePoints X j (β s).proj) {p : ℕ}
    (hp : p < k - (j : ℕ)) :
    valueMove mv j s (update e p (-(e p))) =
      update (valueMove mv j s e) p (-(valueMove mv j s e p)) := by
  have hf : foldSeq (k - (j : ℕ)) (update e p (-(e p))) = foldSeq (k - (j : ℕ)) e := by
    rw [foldSeq_update hp, abs_neg, show |e p| = foldSeq (k - (j : ℕ)) e p from (if_pos hp).symm,
      update_eq_self]
  funext p'
  rcases eq_or_ne p' p with rfl | hne
  · simp only [valueMove, hf, update_self, hp, true_and]
    rcases lt_trichotomy (e p') 0 with hlt | heq | hgt
    · rw [if_neg (by linarith), if_pos hlt, neg_neg]
    · rw [h.apply_eq_zero he hp (by simp [foldSeq, hp, heq])]
      simp
    · rw [if_pos (by linarith), if_neg (by linarith)]
  · rw [update_of_ne hne]
    simp only [valueMove, hf, update_of_ne hne]

/-- Within the bands the move commutes with the moves of a radial coordinate. -/
theorem IsSmoothingValue.valueMove_update {i : Fin k} (hij : j ≤ i.castSucc)
    (he : e ∈ doublePoints X j (β s).proj) (hr : |e (radialCoord k i)| < ε s) {a : ℝ}
    (ha : |a| < ε s) :
    update e (radialCoord k i) a ∈ doublePoints X j (β s).proj ∧
      valueMove mv j s (update e (radialCoord k i) a) =
        update (valueMove mv j s e) (radialCoord k i) a := by
  have hp : radialCoord k (i : ℕ) < k - (j : ℕ) := radialCoord_lt hij
  have hr' : foldSeq (k - (j : ℕ)) e (radialCoord k i) < ε s := by simpa [foldSeq, hp] using hr
  obtain ⟨-, -, hs⟩ := h.slide s i j hij (_, 0) he hr'
  obtain ⟨h1, h2⟩ := hs |a| 0 (abs_nonneg a) ha
  have h0 : update (0 : ℕ → ℝ) (radialCoord k i) 0 = 0 := by simp
  simp only [h0] at h1 h2
  refine ⟨by rw [mem_doublePoints_iff, foldSeq_update hp]; exact h1, funext fun p ↦ ?_⟩
  simp only [valueMove, foldSeq_update hp, h2]
  rcases eq_or_ne p (radialCoord k i) with rfl | hne
  · simp only [update_self, hp, true_and]
    split_ifs with hlt
    · simp [abs_of_neg hlt]
    · exact abs_of_nonneg (not_lt.1 hlt)
  · simp only [update_of_ne hne, valueMove]

/-- Outside the coordinates of a stratum off the slots, and from the bound on, the moved points of
its double vanish. -/
theorem IsSmoothingValue.valueMove_eq_zero (he : e ∈ doublePoints X j (β s).proj) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ) \ freeSlots k ∨ N ≤ p) : valueMove mv j s e p = 0 := by
  have h0 := (h.support j s _ he p hp).1
  simp only [valueMove, h0]
  simp

/-- The move is injective on every double. -/
theorem IsSmoothingValue.valueMove_injOn :
    InjOn (valueMove mv j s) (doublePoints X j (β s).proj) := by
  intro e he e' he' heq
  set c := k - (j : ℕ)
  have hval : ∀ p, (mv j (s, (foldSeq c e, 0))).1 p = (mv j (s, (foldSeq c e', 0))).1 p := by
    intro p
    rcases lt_or_ge p c with hp | hp
    · rw [← (h.abs_valueMove he p).1 hp, ← (h.abs_valueMove he' p).1 hp, heq]
    · rw [← (h.abs_valueMove he p).2 hp, ← (h.abs_valueMove he' p).2 hp, heq]
  have hf : foldSeq c e = foldSeq c e' := congrArg Prod.fst (h.injOn j s (show ((β s).proj,
      ((foldSeq c e, 0) : PointVector)) ∈ X.toStructuredShape.linkVectors (Fin.last k) j from he)
    (show ((β s).proj, ((foldSeq c e', 0) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j from he')
    (Prod.ext (funext hval) (by
      show (mv j (s, (foldSeq c e, 0))).2 = (mv j (s, (foldSeq c e', 0))).2
      rw [(h.apply_zero he).2, (h.apply_zero he').2])))
  funext p
  have hfp := congrFun hf p
  simp only [foldSeq] at hfp
  by_cases hp : p < c
  · rw [if_pos hp, if_pos hp] at hfp
    rcases abs_eq_abs.1 hfp with h1 | h1
    · exact h1
    by_cases h0 : e p = 0
    · linarith
    -- the signs are those of the moved point
    have hne : (mv j (s, (foldSeq c e, 0))).1 p ≠ 0 := fun hz ↦ h0 (by
      obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hp
      have := h.radial_lt s i j hij _ he (by rw [hz]; exact h.pos s)
      rw [hz] at this
      simpa [foldSeq, c, radialCoord_lt hij] using this)
    have hs := congrFun heq p
    simp only [valueMove, hp, true_and, ← hf, c] at hs
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · rw [if_pos hlt, if_neg (by linarith)] at hs
      exact absurd (neg_eq_self.1 hs) hne
    · rw [if_neg (by linarith), if_pos (by linarith)] at hs
      exact absurd (self_eq_neg.1 hs) hne
  · rwa [if_neg hp, if_neg hp] at hfp

/-- The bands of the move. -/
theorem IsSmoothingValue.valueMove_bands {i : Fin k} (hij : j ≤ i.castSucc)
    (he : e ∈ doublePoints X j (β s).proj) :
    (|e (radialCoord k i)| < ε s →
      ((stratumCoords k ((i : ℕ) + 1)).indicator e ∈ doublePoints X i.succ (β s).proj ∧
        valueMove mv i.succ s ((stratumCoords k ((i : ℕ) + 1)).indicator e) =
          (stratumCoords k ((i : ℕ) + 1)).indicator (valueMove mv j s e)) ∧
      ∀ a, |a| < ε s → update e (radialCoord k i) a ∈ doublePoints X j (β s).proj ∧
        valueMove mv j s (update e (radialCoord k i) a) =
          update (valueMove mv j s e) (radialCoord k i) a) ∧
    (ε s ≤ |e (radialCoord k i)| → ε s ≤ |valueMove mv j s e (radialCoord k i)|) := by
  have hp : radialCoord k (i : ℕ) < k - (j : ℕ) := radialCoord_lt hij
  refine ⟨fun hr ↦ ⟨?_, fun a ha ↦ h.valueMove_update hij he hr ha⟩, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.slide s i j hij (_, 0) he
      (show foldSeq (k - (j : ℕ)) e (radialCoord k i) < ε s by simpa [foldSeq, hp] using hr)
    simp only [indicator_zero', ← foldSeq_indicator hij] at h1 h2
    refine ⟨h1, funext fun p ↦ ?_⟩
    have hji : (j : ℕ) ≤ i := hij
    by_cases hS : p ∈ stratumCoords k ((i : ℕ) + 1)
    · simp only [valueMove, indicator_of_mem hS, h2]
      refine if_congr ?_ rfl rfl
      refine and_congr_left fun _ ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rw [Fin.val_succ] at h'
        omega
      · rw [Fin.val_succ]
        rcases hS with hS | ⟨hS, -⟩
        · exact hS
        · omega
    · simp only [valueMove, h2, indicator_of_notMem hS]
      simp
  · rw [(h.abs_valueMove he _).1 hp]
    by_contra hlt
    have := h.radial_lt s i j hij _ he (not_le.1 hlt)
    simp only [foldSeq, hp, if_true] at this
    exact hlt (this ▸ hr)

/-- Near every parameter the move is a smooth family of maps, immersive on the doubles, and at
the points with nonnegative radial coordinates its derivative moves the vectors as the smoothing
does. -/
theorem IsSmoothingValue.exists_localFamily (j : Fin (k + 1)) (s₀ : ExtSimplex l) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
      ∃ (M : ℕ) (Φ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ)), k ≤ M ∧ IsSmoothFamily U Φ ∧
        ∀ s ∈ U, (∀ e ∈ doublePoints X j (β s).proj, ∃ f : Fin M → ℝ, e = extendZero M f) ∧
          ∀ e, extendZero M e ∈ doublePoints X j (β s).proj →
            valueMove mv j s (extendZero M e) = extendZero N (Φ s e) ∧
            ∀ v ∈ doubleTangent X j (β s).proj e, (fderiv ℝ (Φ s) e v = 0 → v = 0) ∧
              ((∀ p < k - (j : ℕ), 0 ≤ extendZero M e p) →
                (mv j (s, (extendZero M e, extendZero M v))).2 =
                  extendZero N (fderiv ℝ (Φ s) e v)) := by
  classical
  obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hspec⟩ := h.smooth j s₀
  set δ := ε s₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos (h.pos s₀)
  obtain ⟨ha, hhs, hhpos, hhabs, hhlt⟩ := exists_smoothAbs hδ
  set g : ℝ → ℝ := fun x ↦ x / ha x with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_id.div hhs fun x ↦ (hhpos x).ne'
  set c := k - (j : ℕ) with hc
  have hcM : c ≤ M := (Nat.sub_le k j).trans hkM
  let H : (Fin M → ℝ) → (Fin M → ℝ) := fun e p ↦ if (p : ℕ) < c then ha (e p) else e p
  have hH : ContDiff ℝ ∞ H := contDiff_pi.2 fun p ↦ by
    by_cases hp : (p : ℕ) < c
    · simp only [H, hp, if_true]
      exact hhs.comp (contDiff_apply ℝ ℝ p)
    · simpa [H, hp] using contDiff_apply ℝ ℝ p
  let P : (Fin M → ℝ) × (Fin N → ℝ) → Fin N → ℝ := fun z p ↦
    (if hp : (p : ℕ) < c then g (z.1 ⟨p, hp.trans_le hcM⟩) else 1) * z.2 p
  have hP : ContDiff ℝ ∞ P := contDiff_pi.2 fun p ↦ by
    by_cases hp : (p : ℕ) < c
    · simp only [P, dif_pos hp]
      exact (hgs.comp ((contDiff_apply ℝ ℝ _).comp contDiff_fst)).mul
        ((contDiff_apply ℝ ℝ p).comp contDiff_snd)
    · simp only [P, dif_neg hp, one_mul]
      exact (contDiff_apply ℝ ℝ p).comp contDiff_snd
  let Φ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ) := fun s e ↦ P (e, Ψ s (H e))
  have hΦ : IsSmoothFamily U Φ := by
    have h1 : IsSmoothFamily U fun (_ : ExtSimplex l) e ↦ (e : Fin M → ℝ) :=
      IsSmoothFamily.of_contDiff contDiff_id
    have h2 : IsSmoothFamily U fun s e ↦ Ψ s (H e) := hΨ.comp (IsSmoothFamily.of_contDiff hH)
    rw [isSmoothFamily_iff_subtype, isSmoothAlongFibres_iff_forall] at h1 h2
    exact isSmoothFamily_iff_subtype.2
      ((IsSmoothAlongFibres.of_contDiff_param (P := U)
        (g := fun x : ((Fin M → ℝ) × (Fin N → ℝ)) × ℝ ↦ P x.1) (hP.comp contDiff_fst)
        (φ := fun _ ↦ (0 : ℝ)) continuous_const univ).comp
        (isSmoothAlongFibres_iff_forall.2 fun i ↦ (h1 i).prodMk (h2 i))
        isOpen_univ isOpen_univ (mapsTo_univ _ _))
  refine ⟨U ∩ {s | δ < ε s}, hU.inter (isOpen_lt continuous_const h.continuous),
    ⟨hsU, by show ε s₀ / 2 < ε s₀; linarith [h.pos s₀]⟩, M, Φ, hkM, hΦ.mono inter_subset_left,
    fun s ⟨hs, hsδ⟩ ↦ ?_⟩
  have hdom : ∀ e ∈ doublePoints X j (β s).proj, ∃ f : Fin M → ℝ, e = extendZero M f := by
    intro e he
    obtain ⟨f, u, hf, -⟩ := hspec s hs _ he
    refine ⟨fun p ↦ e p, eq_extendZero_restrict fun p hp ↦ ?_⟩
    have h0 : foldSeq c e p = 0 :=
      (congrFun (congrArg Prod.fst hf) p).trans (dif_neg hp.not_gt)
    simpa [foldSeq, show ¬ p < c by omega] using h0
  have hΨd := fun x ↦ ((hΨ.1 s hs).differentiable (by simp) x).hasFDerivAt
  have hval : ∀ q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ∀ e v : Fin M → ℝ, q = (extendZero M e, extendZero M v) →
        mv j (s, q) = (extendZero N (Ψ s e), extendZero N (fderiv ℝ (Ψ s) e v)) := by
    intro q hq e v hqe
    obtain ⟨e', v', hqe', hv⟩ := hspec s hs q hq
    rw [hqe] at hqe'
    obtain rfl := extendZero_injective M (congrArg Prod.fst hqe')
    obtain rfl := extendZero_injective M (congrArg Prod.snd hqe')
    exact hv
  have hext : ∀ (e : Fin M → ℝ) (p : Fin M), extendZero M e p = e p := fun e p ↦ dif_pos p.2
  -- the point where the maps of the smoothing are read, and its value
  let T : (Fin M → ℝ) → Finset ℕ := fun e ↦
    (Finset.range c).filter fun p ↦ |extendZero M e p| < δ / 2
  have hgH : ∀ e : Fin M → ℝ, extendZero M (H e) =
      (T e).piecewise (fun p ↦ ha (extendZero M e p)) (foldSeq c (extendZero M e)) := by
    intro e
    funext p
    by_cases hpT : p ∈ T e
    · rw [Finset.piecewise_eq_of_mem _ _ _ hpT]
      obtain ⟨hpc, -⟩ := Finset.mem_filter.1 hpT
      have hpM : p < M := (Finset.mem_range.1 hpc).trans_le hcM
      simp [extendZero, hpM, H, Finset.mem_range.1 hpc]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hpT]
      by_cases hpM : p < M
      · by_cases hpc : p < c
        · have : δ / 2 ≤ |extendZero M e p| := not_lt.1 fun hlt ↦
            hpT (Finset.mem_filter.2 ⟨Finset.mem_range.2 hpc, hlt⟩)
          simp only [foldSeq, if_pos hpc]
          rw [← hhabs _ (by linarith)]
          simp [extendZero, hpM, H, hpc]
        · simp [foldSeq, extendZero, hpM, H, hpc]
      · simp [foldSeq, extendZero, hpM]
  refine ⟨hdom, fun e he ↦ ?_⟩
  set f := foldSeq c (extendZero M e) with hf
  have hTlt : ∀ p ∈ T e, p < c ∧ f p < ε s := fun p hp ↦ by
    obtain ⟨hpc, hlt⟩ := Finset.mem_filter.1 hp
    refine ⟨Finset.mem_range.1 hpc, ?_⟩
    rw [hf, show foldSeq c (extendZero M e) p = |extendZero M e p| from
      if_pos (Finset.mem_range.1 hpc)]
    linarith [show δ < ε s from hsδ]
  have hTa : ∀ p ∈ T e, 0 ≤ ha (extendZero M e p) ∧ ha (extendZero M e p) < ε s := fun p hp ↦
    ⟨(hhpos _).le, (hhlt _ (Finset.mem_filter.1 hp).2).trans hsδ⟩
  obtain ⟨hmem₀, hval₀⟩ := h.slide_finset (q := (f, 0)) he (T e) hTlt (b := 0) hTa
  rw [← hgH e, show (T e).piecewise (0 : ℕ → ℝ) 0 = extendZero M (0 : Fin M → ℝ) from
    funext fun p ↦ by simp [Finset.piecewise, extendZero]] at hmem₀ hval₀
  rw [hval _ hmem₀ (H e) 0 rfl] at hval₀
  have hG : ∀ p, extendZero N (Ψ s (H e)) p = (T e).piecewise
      (fun p ↦ ha (extendZero M e p)) (mv j (s, (f, 0))).1 p :=
    fun p ↦ congrFun (congrArg Prod.fst hval₀) p
  have hsgn : ∀ p, p < c → p ∉ T e → δ / 2 ≤ |extendZero M e p| := fun p hp hpT ↦
    not_lt.1 fun hlt ↦ hpT (Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, hlt⟩)
  refine ⟨funext fun p ↦ ?_, fun v hv ↦ ?_⟩
  · rcases lt_or_ge p N with hpN | hpN
    swap
    · rw [h.valueMove_eq_zero he (Or.inr hpN)]
      simp [extendZero, hpN.not_gt]
    have hG' : Ψ s (H e) ⟨p, hpN⟩ = (T e).piecewise (fun p ↦ ha (extendZero M e p))
        (mv j (s, (f, 0))).1 p := by
      rw [← hG p, extendZero, dif_pos hpN]
    rw [extendZero, dif_pos hpN]
    show valueMove mv j s (extendZero M e) p = P (e, Ψ s (H e)) ⟨p, hpN⟩
    simp only [P, hG', valueMove, ← hc, ← hf]
    by_cases hpc : p < c
    · have hpM : p < M := hpc.trans_le hcM
      simp only [dif_pos hpc, show e ⟨p, hpc.trans_le hcM⟩ = extendZero M e p from
        (hext e ⟨p, hpM⟩).symm, hg]
      simp only [hpc, true_and]
      set x := extendZero M e p with hx
      by_cases hpT : p ∈ T e
      · rw [Finset.piecewise_eq_of_mem _ _ _ hpT, ← hx, div_mul_cancel₀ _ (hhpos x).ne']
        obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hpc
        rw [(h.slide s i j hij _ he (hTlt _ hpT).2).1.1]
        show (if x < 0 then -foldSeq c _ _ else foldSeq c _ _) = x
        simp only [foldSeq, if_pos hpc, ← hx]
        split_ifs with h0
        · simp [abs_of_neg h0]
        · exact abs_of_nonneg (not_lt.1 h0)
      · have := hsgn p hpc hpT
        rw [Finset.piecewise_eq_of_notMem _ _ _ hpT, hhabs x (by linarith)]
        rcases lt_or_gt_of_ne (show x ≠ 0 from fun h0 ↦ by
          rw [hx] at h0
          rw [h0, abs_zero] at this; linarith) with h0 | h0
        · rw [if_pos h0, abs_of_neg h0, div_neg, div_self h0.ne, neg_one_mul]
        · rw [if_neg (not_lt.2 h0.le), abs_of_pos h0, div_self h0.ne', one_mul]
    · simp only [dif_neg hpc, one_mul]
      simp only [hpc, false_and, if_false]
      rw [Finset.piecewise_eq_of_notMem _ _ _ fun hpT ↦ hpc (hTlt p hpT).1]
  -- the derivative
  have hHd := (hH.differentiable (by simp) e).hasFDerivAt
  set w := fderiv ℝ H e v with hw
  have hwval : ∀ p : Fin M, w p = if (p : ℕ) < c then deriv ha (e p) * v p else v p := by
    intro p
    rw [hw, show fderiv ℝ H e v p = fderiv ℝ (fun f ↦ H f p) e v from congrArg (fun L ↦ L v)
      ((hasFDerivAt_pi'.1 hHd p).fderiv).symm]
    by_cases hp : (p : ℕ) < c
    · simp only [H, hp, if_true]
      rw [show fderiv ℝ (fun f : Fin M → ℝ ↦ ha (f p)) e = _ from
        (((hhs.differentiable (by simp)) (e p)).hasDerivAt.comp_hasFDerivAt e
          (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin M ↦ ℝ) p e)).fderiv]
      simp
    · simp only [H, hp, if_false]
      rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin M ↦ ℝ) p e).fderiv]
      rfl
  have hd₁ : ∀ x : ℝ, δ / 2 ≤ |x| → deriv g x = 0 ∧ (0 ≤ x → deriv ha x = 1) ∧
      (g x = 1 ∨ g x = -1) ∧ deriv ha x ≠ 0 ∧ (0 ≤ x → g x = 1) := by
    intro x hx
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      have hev : ∀ᶠ y in 𝓝 x, δ / 4 < y := lt_mem_nhds (by linarith)
      have hid : ha =ᶠ[𝓝 x] id := hev.mono fun y hy ↦ by
        rw [hhabs y (hy.le.trans (le_abs_self y)), abs_of_pos (by linarith)]
        rfl
      have hone : g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := hid.and hev |>.mono fun y hy ↦ by
        simp only [hg, hy.1, id]
        exact div_self (by linarith [hy.2])
      rw [hone.deriv_eq, deriv_const, hid.deriv_eq, deriv_id]
      exact ⟨rfl, fun _ ↦ rfl, Or.inl hone.eq_of_nhds, one_ne_zero, fun _ ↦ hone.eq_of_nhds⟩
    · rw [abs_of_neg h0] at hx
      have hev : ∀ᶠ y in 𝓝 x, y < -(δ / 4) := gt_mem_nhds (by linarith)
      have hid : ha =ᶠ[𝓝 x] fun y ↦ -y := hev.mono fun y hy ↦ by
        rw [hhabs y (by linarith [neg_le_abs y]), abs_of_neg (by linarith)]
      have hone : g =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := hid.and hev |>.mono fun y hy ↦ by
        simp only [hg, hy.1]
        rw [div_neg, div_self (by linarith [hy.2] : y ≠ 0)]
      rw [hone.deriv_eq, deriv_const, hid.deriv_eq, deriv_neg]
      exact ⟨rfl, fun h1 ↦ absurd h1 h0.not_ge, Or.inr hone.eq_of_nhds, by norm_num,
        fun h1 ↦ absurd h1 h0.not_ge⟩
  have hHmaps : ∀ f : Fin M → ℝ, extendZero M f ∈ doublePoints X j (β s).proj →
      extendZero M (H f) ∈ doublePoints X j (β s).proj := fun f hf' ↦ by
    obtain ⟨hm, -⟩ := h.slide_finset (q := (foldSeq c (extendZero M f), 0)) hf' (T f)
      (fun p hp ↦ by
        obtain ⟨hpc, hlt⟩ := Finset.mem_filter.1 hp
        refine ⟨Finset.mem_range.1 hpc, ?_⟩
        show foldSeq c (extendZero M f) p < ε s
        rw [foldSeq, if_pos (Finset.mem_range.1 hpc)]
        linarith [show δ < ε s from hsδ])
      (b := 0) (fun p hp ↦ ⟨(hhpos _).le, (hhlt _ (Finset.mem_filter.1 hp).2).trans hsδ⟩)
    rw [hgH f]
    exact fst_mem_doublePoints hm
  have hwmem : ((β s).proj, ((extendZero M (H e), extendZero M w) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j :=
    (mem_linkVectors_iff hdom).2 ⟨H e, w, rfl, hHmaps e he,
      fun p hp ↦ nonneg_of_mem_linkVectors hmem₀ hp,
      apply_mem_tangent_of_mapsTo hHd (Eventually.of_forall hHmaps) hv⟩
  have hvalw := hval _ hwmem (H e) w rfl
  set m := mv j (s, (extendZero M (H e), extendZero M w)) with hm
  have hGd : HasFDerivAt (fun f ↦ Ψ s (H f)) ((fderiv ℝ (Ψ s) (H e)).comp (fderiv ℝ H e)) e :=
    (hΨd (H e)).comp e hHd
  have hΦd : HasFDerivAt (Φ s) (fderiv ℝ (Φ s) e) e :=
    (((hΦ.1 s hs).differentiable (by simp)) e).hasFDerivAt
  have hcomp : ∀ p : Fin N, fderiv ℝ (Φ s) e v p =
      if hp : (p : ℕ) < c then deriv g (e ⟨p, hp.trans_le hcM⟩) * v ⟨p, hp.trans_le hcM⟩ *
          extendZero N (Ψ s (H e)) p + g (e ⟨p, hp.trans_le hcM⟩) * m.2 p
      else m.2 p := by
    intro p
    have hL : fderiv ℝ (Φ s) e v p = fderiv ℝ (fun f ↦ Φ s f p) e v := congrArg (fun L ↦ L v)
      ((hasFDerivAt_pi'.1 hΦd p).fderiv).symm
    rw [hL, hvalw]
    dsimp only
    rw [show extendZero N (fderiv ℝ (Ψ s) (H e) w) p =
      fderiv ℝ (Ψ s) (H e) w p from dif_pos p.2, show extendZero N (Ψ s (H e)) p = Ψ s (H e) p from
      dif_pos p.2]
    by_cases hp : (p : ℕ) < c
    · simp only [dif_pos hp, Φ, P]
      have hgd : HasDerivAt g (deriv g (e ⟨p, hp.trans_le hcM⟩)) (e ⟨p, hp.trans_le hcM⟩) :=
        ((hgs.differentiable (by simp)) _).hasDerivAt
      have hx : HasFDerivAt (fun f : Fin M → ℝ ↦ f ⟨p, hp.trans_le hcM⟩)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) ⟨p, hp.trans_le hcM⟩) e :=
        hasFDerivAt_apply (⟨p, hp.trans_le hcM⟩ : Fin M) e
      have hgx : HasFDerivAt (fun f : Fin M → ℝ ↦ g (f ⟨p, hp.trans_le hcM⟩))
          (deriv g (e ⟨p, hp.trans_le hcM⟩) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) ⟨p, hp.trans_le hcM⟩) e :=
        HasDerivAt.comp_hasFDerivAt (h₂ := g) e hgd hx
      rw [(hgx.fun_mul (hasFDerivAt_pi'.1 hGd p)).fderiv]
      simp [hw]
      ring
    · simp only [dif_neg hp, Φ, P, one_mul]
      rw [(hasFDerivAt_pi'.1 hGd p).fderiv]
      simp [hw]
  have hzero : ∀ p, N ≤ p → m.2 p = 0 := fun p hp ↦
    (h.support j s _ hwmem p (Or.inr hp)).2
  have hgh : ∀ x : ℝ, deriv g x * ha x + g x * deriv ha x = 1 := fun x ↦ by
    have h1 := ((hgs.differentiable (by simp) x).hasDerivAt.mul
      ((hhs.differentiable (by simp)) x).hasDerivAt)
    have h2 : (g * ha) = id := funext fun y ↦ div_mul_cancel₀ y (hhpos y).ne'
    rw [h2] at h1
    exact h1.unique (hasDerivAt_id x)
  -- in the bands the derivative keeps the radial component
  have hTd : ∀ p : Fin M, (p : ℕ) ∈ T e → m.2 p = w p ∧
      deriv g (e p) * v p * extendZero N (Ψ s (H e)) p + g (e p) * m.2 p = v p := by
    intro p hpT
    obtain ⟨hpc, -⟩ := hTlt _ hpT
    obtain ⟨i, hij, hip⟩ := exists_radialCoord_eq hpc
    have hHp : H e p = ha (e p) := if_pos hpc
    have hlt : extendZero M (H e) (p : ℕ) < ε s := by
      rw [hext, hHp, ← hext e p]
      exact (hTa _ hpT).2
    have h1 := (h.slide s i j hij _ hwmem (hip.symm ▸ hlt)).1.2
    rw [hip] at h1
    have hmw : m.2 p = w p := h1.trans (hext w p)
    refine ⟨hmw, ?_⟩
    rw [hG, Finset.piecewise_eq_of_mem _ _ _ hpT, hext, hmw, hwval, if_pos hpc]
    linear_combination (v p) * hgh (e p)
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have hm0 : ∀ p, m.2 p = 0 := fun p ↦ by
      rcases lt_or_ge p N with hpN | hpN
      swap
      · exact hzero p hpN
      have h1 := congrFun h0 ⟨p, hpN⟩
      rw [hcomp] at h1
      by_cases hpc : p < c
      · rw [dif_pos hpc] at h1
        let pM : Fin M := ⟨p, hpc.trans_le hcM⟩
        by_cases hpT : p ∈ T e
        · obtain ⟨hmw, hd⟩ := hTd pM hpT
          have hv0 : v pM = 0 := hd.symm.trans h1
          rw [hmw, hwval, hv0]
          simp
        · obtain ⟨hd0, -, hpm, -⟩ := hd₁ (e pM) (by rw [← hext e pM]; exact hsgn p hpc hpT)
          rw [hd0] at h1
          rcases hpm with hpm | hpm <;> simp only [pM] at hpm <;> simpa [hpm] using h1
      · rwa [dif_neg hpc] at h1
    have hw0 : w = 0 := extendZero_injective M (congrArg Prod.snd (h.injOn j s
      (show ((β s).proj, ((extendZero M (H e), extendZero M w) : PointVector)) ∈ _ from hwmem)
      (show ((β s).proj, ((extendZero M (H e), extendZero M (0 : Fin M → ℝ)) : PointVector)) ∈ _
        from hmem₀)
      (Prod.ext (by
          show m.1 = (mv j (s, (extendZero M (H e), extendZero M (0 : Fin M → ℝ)))).1
          rw [hvalw, hval _ hmem₀ (H e) 0 rfl])
        (by
          show m.2 = (mv j (s, (extendZero M (H e), extendZero M (0 : Fin M → ℝ)))).2
          rw [hval _ hmem₀ (H e) 0 rfl, map_zero, extendZero_zero_vector]
          exact funext hm0))))
    funext p
    have hwp := congrFun hw0 p
    rw [hwval] at hwp
    by_cases hpc : (p : ℕ) < c
    · rw [if_pos hpc] at hwp
      by_cases hpT : (p : ℕ) ∈ T e
      · have hpN : (p : ℕ) < N := (hpc.trans_le (Nat.sub_le k j)).trans_le h.le
        have h1 := congrFun h0 ⟨p, hpN⟩
        rw [hcomp, dif_pos hpc] at h1
        exact (hTd p hpT).2.symm.trans h1
      · obtain ⟨-, -, -, hne, -⟩ := hd₁ (e p) (by rw [← hext e p]; exact hsgn _ hpc hpT)
        exact (mul_eq_zero.1 hwp).resolve_left hne
    · rwa [if_neg hpc] at hwp
  · -- at a point with nonnegative radial coordinates
    have hfe : f = extendZero M e := foldSeq_of_nonneg hpos
    have hq₀ : ((β s).proj, ((extendZero M e, extendZero M v) : PointVector)) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j :=
      (mem_linkVectors_iff hdom).2 ⟨e, v, rfl, he, hpos, hv⟩
    obtain ⟨-, hs2⟩ := h.slide_finset hq₀ (T e) (fun p hp ↦ hfe ▸ hTlt p hp)
      (b := fun p ↦ extendZero M w p) hTa
    have hgH' := hgH e
    rw [← hf, hfe] at hgH'
    have hwpw : (T e).piecewise (fun p ↦ extendZero M w p) (extendZero M v) = extendZero M w := by
      funext p
      by_cases hpT : p ∈ T e
      · exact Finset.piecewise_eq_of_mem _ _ _ hpT
      rw [Finset.piecewise_eq_of_notMem _ _ _ hpT]
      by_cases hpM : p < M
      · simp only [extendZero, dif_pos hpM]
        rw [hwval]
        by_cases hpc : p < c
        · have h1 := hsgn p hpc hpT
          rw [hext e ⟨p, hpM⟩] at h1
          obtain ⟨-, h2, -⟩ := hd₁ _ h1
          rw [if_pos (show ((⟨p, hpM⟩ : Fin M) : ℕ) < c from hpc),
            h2 (by rw [← hext e ⟨p, hpM⟩]; exact hpos p hpc), one_mul]
        · rw [if_neg hpc]
      · simp [extendZero, hpM]
    rw [← hgH', hwpw, ← hm] at hs2
    set m₀ := mv j (s, (extendZero M e, extendZero M v)) with hm₀
    funext p
    rcases lt_or_ge p N with hpN | hpN
    swap
    · rw [(h.support j s _ hq₀ p (Or.inr hpN)).2]
      simp [extendZero, hpN.not_gt]
    rw [extendZero, dif_pos hpN, hcomp]
    by_cases hpc : p < c
    · rw [dif_pos hpc]
      let pM : Fin M := ⟨p, hpc.trans_le hcM⟩
      by_cases hpT : p ∈ T e
      · obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hpc
        rw [(hTd pM hpT).2, (h.slide s i j hij _ hq₀ (hfe ▸ (hTlt _ hpT).2)).1.2]
        exact hext v pM
      · obtain ⟨hd0, -, -, -, hg1⟩ := hd₁ (e pM) (by rw [← hext e pM]; exact hsgn p hpc hpT)
        rw [hd0, hg1 (by rw [← hext e pM]; exact hpos p hpc), zero_mul, zero_mul, zero_add,
          one_mul, hs2]
        exact (Finset.piecewise_eq_of_notMem _ _ _ hpT).symm
    · rw [dif_neg hpc, hs2]
      exact (Finset.piecewise_eq_of_notMem _ _ _ fun hpT ↦ hpc (hTlt p hpT).1).symm

/-- **The values of a smoothing give a move of the doubles.** -/
theorem IsSmoothingValue.isMove :
    IsMove X (fun s ↦ (β s).proj) univ N (valueMove mv) where
  le := h.le
  smooth j s₀ _ := by
    obtain ⟨U, hU, hsU, M, Φ, hkM, hΦ, hspec⟩ := h.exists_localFamily j s₀
    refine ⟨U, hU, hsU, M, Φ, hkM, hΦ.mono inter_subset_left, fun s hs ↦
      ⟨(hspec s hs.1).1, fun e he ↦ ⟨((hspec s hs.1).2 e he).1, fun v hv ↦
        (((hspec s hs.1).2 e he).2 v hv).1⟩⟩⟩
  injOn j s _ := h.valueMove_injOn
  support j s _ e he p hp := h.valueMove_eq_zero he hp
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    refine ⟨R, fun j s _ e he p ↦ ?_⟩
    have := hR j s _ he p
    simp only [valueMove]
    split_ifs <;> simpa using this
  flip j s _ e he p hp := h.valueMove_flip he hp
  sign j s _ e he p hp h0 := by
    rw [valueMove, if_neg fun h' ↦ h'.2.not_ge h0]
    exact h.nonneg j s _ he p hp
  bands := ⟨ε, h.continuous.continuousOn, fun s _ ↦ h.pos s, fun s _ i j hij e he ↦
    h.valueMove_bands hij he⟩

/-- **The graph of the move is the smoothing.** -/
theorem IsSmoothingValue.moveGraph_eq :
    moveGraph X (fun s ↦ (β s).proj) N (valueMove mv) = S := by
  funext j
  rw [h.eq j]
  ext ⟨⟨s, q⟩, y⟩
  obtain ⟨U, -, hsU, M, Φ, -, hΦ, hspec⟩ := h.exists_localFamily j s
  obtain ⟨hdom, hspec⟩ := hspec s hsU
  rw [mem_moveGraph_iff (hΦ.1 s hsU) hdom fun e he ↦ (hspec e he).1]
  have hcorner : ∀ e v : Fin M → ℝ, ((β s).proj, ((extendZero M e, extendZero M v) :
      PointVector)) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      mv j (s, (extendZero M e, extendZero M v)) =
        (extendZero N (Φ s e), extendZero N (fderiv ℝ (Φ s) e v)) := by
    intro e v hq
    obtain ⟨e', v', he', hd, hn, hv⟩ := (mem_linkVectors_iff hdom).1 hq
    obtain rfl := extendZero_injective M (congrArg Prod.fst he')
    obtain rfl := extendZero_injective M (congrArg Prod.snd he')
    refine Prod.ext ?_ (((hspec e hd).2 v hv).2 hn)
    show (mv j (s, (extendZero M e, extendZero M v))).1 = extendZero N (Φ s e)
    rw [← (hspec e hd).1, ← (h.apply_zero hq).1]
    funext p
    simp only [valueMove, foldSeq_of_nonneg hn]
    rw [if_neg fun h' ↦ h'.2.not_ge (hn p h'.1)]
  constructor
  · rintro ⟨e, v, rfl, hq, rfl⟩
    exact ⟨_, hq, Prod.ext rfl (hcorner e v hq)⟩
  · rintro ⟨p, hp, he⟩
    obtain rfl : p = (s, q) := congrArg Prod.fst he
    obtain ⟨e, v, rfl, -⟩ := (mem_linkVectors_iff hdom).1 hp
    exact ⟨e, v, rfl, hp, (congrArg Prod.snd he).symm.trans (hcorner e v hp)⟩

end Values

end CobordismSingularities.StrataSmoothing
