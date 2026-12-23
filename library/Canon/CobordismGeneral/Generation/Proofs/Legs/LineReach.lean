import Canon.CobordismGeneral.Generation.Proofs.Legs.LinePaths

/-!
# How far the intervals of line data must be stretched

The intervals of a row keep a gap from zero.  Data moving over a time with the fold and intervals
of line data ask of each such interval a distance from zero; the greatest quotient of this by the
gap, over the time and the rows, is how far the intervals must be stretched, continuously.

## Main definitions

* `CobordismGeneral.Generation.LineData.rowGap`: the gap of the intervals of a direction.
* `CobordismGeneral.Generation.IsLineData.reachRate`: the stretch that suffices.

## Main results

* `CobordismGeneral.Generation.continuous_lineBound`: the distance asked is continuous.
* `CobordismGeneral.Generation.IsLineData.lineBound_le_reachRate`: the stretch suffices.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- The distance asked of the intervals of a row is continuous in the parameters. -/
theorem continuous_lineBound {q : ℕ} {B : C(P, FramingSpace (q + 1) (j + 2))}
    {T : Rows P (j + 1)} {H : Forms P (j + 1)} {L : P → Fin (j + 2) → Coord (j + 2)}
    {D : MovingGrid P k} {μ : ℝ × P → ℝ} (hμ : Continuous μ)
    (h : ∀ s, IsAxisShape (B s) (T s) (H s) (L s)) (e : Fin (j + 1)) :
    Continuous fun s ↦ lineBound B T H D μ e s := by
  have hb : Continuous fun s ↦ (B s).1 (Fin.last q) :=
    (continuous_apply _).comp (continuous_subtype_val.comp B.continuous)
  have hτ : Continuous fun s ↦ rowTilt (B s) (T s) e :=
    ((continuous_apply e).comp (T.continuous.clm_apply hb)).div (hb.dotProduct hb) fun s ↦
      (dotProduct_self_framing_pos (B s) _).ne'
  have hdepth := continuous_rowDepth B.continuous T.continuous H.continuous
    (fun s ↦ (h s).isUnit_completedForm) e
  have hexc := continuous_valueExcess (lastTwoGrid D) hμ
  unfold lineBound
  exact ((hτ.abs.mul (((D.lo _ _).continuous.abs).max (D.hi _ _).continuous.abs)).add
    (Real.continuous_sqrt.comp ((continuous_const.max hdepth).mul
      (continuous_const.max hexc)))).add continuous_const

namespace LineData

variable (X : LineData P k m p)

/-- The gap between zero and the intervals of a direction. -/
def rowGap (e : Fin (j + 1)) : C(P, ℝ) :=
  ⟨fun s ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (X.grid.lo e.castSucc i s) (-X.grid.hi e.castSucc i s),
    Continuous.finset_inf'_apply _ fun i _ ↦ (X.grid.lo e.castSucc i).continuous.max
      (X.grid.hi e.castSucc i).continuous.neg⟩

/-- An interval is at least the gap from zero. -/
theorem rowGap_le {e : Fin (j + 1)} {i : Fin (k e.castSucc + 1)} {s : P} {t : ℝ}
    (ht : t ∈ Icc (X.grid.lo e.castSucc i s) (X.grid.hi e.castSucc i s)) :
    X.rowGap e s ≤ |t| :=
  (Finset.inf'_le _ (Finset.mem_univ i)).trans
    (max_le (ht.1.trans (le_abs_self t)) ((neg_le_neg ht.2).trans (neg_le_abs t)))

end LineData

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)
include h

/-- The gap of a row is positive. -/
theorem rowGap_pos {e : Fin (j + 1)} (he : (e : ℕ) < j) (he' : j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1))
    (s : P) : 0 < X.rowGap e s := by
  change 0 < Finset.univ.inf' Finset.univ_nonempty fun i ↦
    max (X.grid.lo e.castSucc i s) (-X.grid.hi e.castSucc i s)
  refine (Finset.lt_inf'_iff _).2 fun i _ ↦ ?_
  have h0 := h.line.avoid e he he' i s 0 (h.line.origin s)
  rw [zero_mul, mem_Icc, not_and_or, not_le, not_le] at h0
  exact lt_max_iff.2 (h0.imp id neg_pos.2)

variable (T : Rows (P × I) (j + 1)) (H : Forms (P × I) (j + 1))
  (L : C(P × I, Fin (j + 2) → Coord (j + 2)))
  (hshape : ∀ z, IsAxisShape (X.framing z.1) (T z) (H z) (L z))

/-- The stretch that suffices for data over a time. -/
def reachRate : C(P, ℝ) :=
  pathMax ⟨fun z ↦ ∑ e : Fin (j + 1),
      if (e : ℕ) < j ∧ j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1) then
        |lineBound (X.framing.comp ContinuousMap.fst) T H (X.grid.comap ContinuousMap.fst)
          (fun x ↦ X.profile (x.1, x.2.1)) e z| / X.rowGap e z.1 else 0,
    continuous_finsetSum _ fun e _ ↦ by
      split_ifs with he
      · exact ((continuous_lineBound (B := X.framing.comp ContinuousMap.fst) (L := L)
          ((continuousOn_univ.1 h.line.fold.smooth.continuousOn).comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))) hshape e).abs).div
          ((X.rowGap e).continuous.comp continuous_fst) fun z ↦ (h.rowGap_pos he.1 he.2 z.1).ne'
      · exact continuous_const⟩

/-- It is not negative. -/
theorem reachRate_nonneg (s : P) : 0 ≤ h.reachRate T H L hshape s := by
  refine le_trans ?_ (le_pathMax _ (s, (0 : I)))
  simp only [ContinuousMap.coe_mk]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs with he
  · exact div_nonneg (abs_nonneg _) (h.rowGap_pos he.1 he.2 s).le
  · exact le_rfl

/-- **The stretch suffices**: intervals stretched at least so far reach the distance asked. -/
theorem lineBound_le_reachRate {e : Fin (j + 1)} (he : (e : ℕ) < j)
    (he' : j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1)) {i : Fin (k e.castSucc + 1)} {z : P × I} {c t : ℝ}
    (hc : h.reachRate T H L hshape z.1 ≤ c) (hc' : 0 < c)
    (ht : t ∈ Icc (c * X.grid.lo e.castSucc i z.1) (c * X.grid.hi e.castSucc i z.1)) :
    lineBound (X.framing.comp ContinuousMap.fst) T H (X.grid.comap ContinuousMap.fst)
      (fun x ↦ X.profile (x.1, x.2.1)) e z ≤ |t| := by
  set g := X.rowGap e z.1
  have hg := h.rowGap_pos he he' z.1
  have hle : |lineBound (X.framing.comp ContinuousMap.fst) T H (X.grid.comap ContinuousMap.fst)
      (fun x ↦ X.profile (x.1, x.2.1)) e z| / g ≤ c := by
    refine le_trans ?_ ((le_pathMax _ z).trans hc)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun e _ ↦ ?_) (Finset.mem_univ e))
    · rw [if_pos ⟨he, he'⟩]
    · split_ifs with he₀
      · exact div_nonneg (abs_nonneg _) (h.rowGap_pos he₀.1 he₀.2 z.1).le
      · exact le_rfl
  have hgt : g ≤ |t / c| := X.rowGap_le (e := e) (i := i)
    ⟨(le_div_iff₀' hc').2 ht.1, (div_le_iff₀' hc').2 ht.2⟩
  rw [abs_div, abs_of_pos hc', le_div_iff₀ hc'] at hgt
  exact (le_abs_self _).trans (((div_le_iff₀ hg).1 hle).trans (by linarith))

end IsLineData

end CobordismGeneral.Generation
