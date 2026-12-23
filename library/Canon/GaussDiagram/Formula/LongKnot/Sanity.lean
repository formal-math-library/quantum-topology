import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.GaussDiagram.Formula.KinkKnot
import Canon.GaussDiagram.Formula.Witnesses.SShape
import Canon.GaussDiagram.Formula.Witnesses.SecondOrder
import Canon.GaussDiagram.Formula.Witnesses.Trefoil
import Canon.Lemmas.GaussDiagram.Long.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for long knots, their isotopy and regular projections

The straight line and the line with one kink, curves that are not long knots, the properties of
isotopy, the comparison with ambient isotopies fixed outside a compact set, and a knot whose
projection has a cusp.
-/

namespace Knot.LongKnot.Sanity

open scoped ContDiff

open Kink

/-- The straight line, as a long knot. -/
noncomputable def straight : LongKnot := knot 0 1 0 one_ne_zero (Or.inl rfl)

/-- The line with one positive kink, crossed over by its second passage. -/
noncomputable def kink : LongKnot := knot 1 1 1 one_ne_zero (Or.inr one_ne_zero)

/-- The straight line is the fixed line, parametrised by the first coordinate. -/
theorem straight_apply (t : ℝ) : straight t = !₂[t, 0, 0] := by
  simp [straight, knot, curve]

/-- The straight line carries no bend: it agrees with the fixed line at every parameter. -/
theorem straight_eq_line (t : ℝ) : straight t = line t := straight_apply t

/-- The kink is another long knot than the straight line. -/
theorem kink_ne_straight : kink ≠ straight := by
  intro h
  have h1 : kink (1 / 2) 1 = straight (1 / 2) 1 := by rw [h]
  simp only [kink, straight, knot, curve, Matrix.cons_val_one, Matrix.cons_val_zero,
    PiLp.toLp_apply] at h1
  rw [bump_half] at h1
  norm_num at h1

/-- The points of a long knot far out are on the first axis, at the position of the parameter. -/
theorem exists_bound (K : LongKnot) :
    ∃ R : ℝ, ∀ t, R ≤ |t| → K t 0 = t ∧ K t 1 = 0 ∧ K t 2 = 0 := by
  obtain ⟨R, hR⟩ := K.eq_line'
  exact ⟨R, fun t ht => by simp [hR t ht, line]⟩

/-- The condition at infinity is agreement with the line outside a compact set. -/
theorem exists_iff_eqOn_compl_compact (f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : LongKnot, ∀ t, K t = f t) ↔
      ContDiff ℝ ∞ f ∧ (∀ t, deriv f t ≠ 0) ∧ Function.Injective f ∧
        ∃ C : Set ℝ, IsCompact C ∧ ∀ t, t ∉ C → f t = !₂[t, 0, 0] := by
  constructor
  · rintro ⟨K, hK⟩
    obtain rfl : K.toFun = f := funext hK
    obtain ⟨R, hR⟩ := K.eq_line'
    exact ⟨K.contDiff', K.deriv_ne_zero', K.injective', Set.Icc (-R) R, isCompact_Icc,
      fun t ht => hR t (not_lt.1 fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)⟩
  · rintro ⟨h1, h2, h3, C, hC, h4⟩
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    refine ⟨⟨f, h1, h2, h3, R + 1, fun t ht => h4 t fun hm => ?_⟩, fun _ => rfl⟩
    have := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith

/-- A translated line is not a long knot. -/
theorem not_exists_translated : ¬ ∃ K : LongKnot, ∀ t, K t = !₂[t, 0, 1] := by
  rintro ⟨K, hK⟩
  obtain ⟨R, hR⟩ := exists_bound K
  have := (hR |R| (by rw [abs_abs]; exact le_abs_self R)).2.2
  rw [hK] at this
  simp at this

/-- The reversed line is not a long knot: long knots are oriented. -/
theorem not_exists_reversed : ¬ ∃ K : LongKnot, ∀ t, K t = !₂[-t, 0, 0] := by
  rintro ⟨K, hK⟩
  obtain ⟨R, hR⟩ := exists_bound K
  have := (hR (|R| + 1) (le_abs.2 (Or.inl (by linarith [le_abs_self R])))).1
  rw [hK] at this
  simp at this
  linarith [abs_nonneg R]

/-- A flat kink crosses itself in space, so it is not a long knot. -/
theorem not_exists_flat_kink : ¬ ∃ K : LongKnot, ∀ t, K t = curve 1 1 0 t := by
  rintro ⟨K, hK⟩
  have h : K (1 / 2) = K (-(1 / 2)) := by
    rw [hK, hK]
    ext i
    fin_cases i <;> simp [curve, bump_neg] <;>
      (rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, bump_half]; ring)
  have := K.injective' h
  norm_num at this

/-- A curve that stops is not a long knot, even if it is injective. -/
theorem not_exists_cubic : ¬ ∃ K : LongKnot, ∀ t, K t = !₂[t ^ 3, 0, 0] := by
  rintro ⟨K, hK⟩
  obtain ⟨R, hR⟩ := exists_bound K
  have := (hR (|R| + 2) (le_abs.2 (Or.inl (by linarith [le_abs_self R])))).1
  rw [hK] at this
  simp at this
  nlinarith [abs_nonneg R, mul_nonneg (abs_nonneg R) (abs_nonneg R)]

/-- A curve that stops for a moment at a cusp is not a long knot, even if it is injective. -/
theorem not_exists_stopped : ¬ ∃ K : LongKnot, ∀ t, K t = curve (1 / bump 0) 1 0 t := by
  rintro ⟨K, hK⟩
  have hd := K.deriv_ne_zero' 0
  rw [show K.toFun = curve (1 / bump 0) 1 0 from funext hK, (hasDerivAt_curve _ _ _ _).deriv] at hd
  refine hd ?_
  have h0 : bump 0 ≠ 0 := (bump_pos (by simp)).ne'
  have hb : deriv bump 0 = 0 := by rw [deriv_bump (by simp)]; simp
  ext i
  fin_cases i <;> simp [velocity, hb, h0]

/-! ### Isotopy -/

/-- Every long knot is isotopic to itself. -/
theorem isotopic_refl (K : LongKnot) : K.Isotopic K := by
  obtain ⟨R, hR⟩ := K.eq_line'
  exact ⟨fun _ => K, K.contDiff'.comp contDiff_snd, ⟨R, fun _ => hR⟩, rfl, rfl⟩

/-- Isotopy of long knots is symmetric. -/
theorem isotopic_symm {K K' : LongKnot} (h : K.Isotopic K') : K'.Isotopic K := by
  obtain ⟨F, hF, ⟨R, hR⟩, h0, h1⟩ := h
  exact ⟨fun u => F (1 - u), hF.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    ⟨R, fun u => hR _⟩, by simp [h1], by simp [h0]⟩

/-- Isotopy of long knots is transitive. -/
theorem isotopic_trans {K K' K'' : LongKnot} (h : K.Isotopic K') (h' : K'.Isotopic K'') :
    K.Isotopic K'' := by
  obtain ⟨F, hF, ⟨R, hR⟩, hF0, hF1⟩ := h
  obtain ⟨G, hG, ⟨S, hS⟩, hG0, hG1⟩ := h'
  let σ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let τ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl : ∀ u, u ≤ 2 / 3 → τ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr : ∀ u, 1 / 3 ≤ u → σ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun u => if u ≤ 1 / 2 then F (σ u) else G (τ u), ?_, ⟨max R S, fun u t ht => ?_⟩,
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u, t⟩
    have hP := hF.comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    have hQ := hG.comp ((hτ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    rcases lt_or_ge u (2 / 3) with hu | hu
    · refine hP.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hu)] with p hp
      have hp' : p.1 < 2 / 3 := hp
      simp only [Function.comp]
      split_ifs with h
      · rfl
      · rw [hl p.1 hp'.le, hr p.1 (by linarith), hG0, hF1]
    · refine hQ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 / 2 < u by linarith))] with p hp
      have hp' : 1 / 2 < p.1 := hp
      simp only [Function.comp, if_neg (not_le.2 hp')]
  · dsimp only
    split_ifs
    · exact hR _ t (le_of_max_le_left ht)
    · exact hS _ t (le_of_max_le_right ht)
  · simp [σ, Real.smoothTransition.zero_of_nonpos, hF0]
  · have : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    norm_num [this, hG1]

/-- The kink is isotopic to the straight line: the loop is shrunk while its two branches stay at
different heights. -/
theorem isotopic_straight_kink : straight.Isotopic kink := by
  refine ⟨fun u => knot u 1 u one_ne_zero (em (u = 0)), ?_, ⟨1, fun u t ht => ?_⟩, ?_, ?_⟩
  · exact contDiff_curve contDiff_fst contDiff_const contDiff_fst contDiff_snd
  · exact curve_eq_line u 1 u ht
  · exact LongKnot.ext fun t => rfl
  · exact LongKnot.ext fun t => rfl

/-- An ambient isotopy of `ℝ³` fixed outside a compact set moves a long knot through isotopic
long knots. -/
theorem isotopic_of_ambient (K K' : LongKnot)
    (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hH : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H p.1 p.2)
    (hinj : ∀ u, Function.Injective (H u)) (himm : ∀ u x, Function.Injective (fderiv ℝ (H u) x))
    (hfix : ∃ r : ℝ, ∀ u x, r ≤ ‖x‖ → H u x = x)
    (h0 : ∀ t, H 0 (K t) = K t) (h1 : ∀ t, H 1 (K t) = K' t) : K.Isotopic K' := by
  obtain ⟨r, hr⟩ := hfix
  obtain ⟨R, hR⟩ := K.eq_line'
  have hline : ∀ t : ℝ, |t| ≤ ‖line t‖ := fun t => by
    simpa [line] using PiLp.norm_apply_le (line t) 0
  have hu : ∀ u, ContDiff ℝ ∞ (H u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
  have heq : ∀ u t, max R r ≤ |t| → H u (K t) = line t := fun u t ht => by
    rw [hR t (le_of_max_le_left ht)]
    exact hr u _ ((le_of_max_le_right ht).trans (hline t))
  refine ⟨fun u => ⟨fun t => H u (K t), (hu u).comp K.contDiff', fun t hd => ?_,
    (hinj u).comp K.injective', max R r, heq u⟩, ?_, ⟨max R r, heq⟩, LongKnot.ext h0,
    LongKnot.ext h1⟩
  · apply K.deriv_ne_zero' t
    apply himm u (K t)
    rw [map_zero, ← hd]
    exact (fderiv_comp_deriv t ((hu u).differentiable (by simp) _)
      (K.contDiff'.differentiable (by simp) _)).symm
  · exact hH.comp (contDiff_fst.prodMk (K.contDiff'.comp contDiff_snd))

/-! ### A knotted long knot -/

/-- The long trefoil is not isotopic to the straight line: their numbers of crossed pairs
differ. -/
theorem not_isotopic_trefoil_straight : ¬ Trefoil.knot.Isotopic straight := fun h => by
  have hs : straight.HasGaussDiagram BasedGaussDiagram.Tests.empty := by
    refine ⟨?_, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun s t hst e => absurd ?_ hst⟩
    · have hp : straight.proj = fun t => !₂[t, 0] := by
        funext t
        ext i
        fin_cases i <;> simp [proj, Diagram.vertProj, straight_apply]
      have hd : ∀ t, deriv straight.proj t = !₂[1, 0] := fun t => by
        have h : HasDerivAt (fun x : ℝ => ![x, 0]) ![1, 0] t := by
          refine hasDerivAt_pi.2 fun i => ?_
          fin_cases i
          · exact hasDerivAt_id t
          · exact hasDerivAt_const _ _
        rw [hp]
        exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h).deriv
      refine ⟨fun t e => ?_, fun s t hst e => absurd ?_ hst, fun s t u e _ => Or.inl ?_⟩
      · rw [hd] at e
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      · simpa [hp] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      · simpa [hp] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    · simpa [proj, Diagram.vertProj, straight_apply] using congrArg (fun p => p 0) e
  have h1 := congrArg Virtual.VirtualLongKnot.crossedInvariant
    (ofDiagram_eq_of_isotopic h Trefoil.hasGaussDiagram_knot hs)
  rw [Virtual.VirtualLongKnot.crossedInvariant_ofDiagram,
    Virtual.VirtualLongKnot.crossedInvariant_ofDiagram] at h1
  have h2 : Trefoil.diagram.crossedSum = 1 ∧ BasedGaussDiagram.Tests.empty.crossedSum = 0 := by
    decide
  omega

/-- Not all long knots are isotopic. -/
theorem exists_not_isotopic : ∃ K K' : LongKnot, ¬ K.Isotopic K' :=
  ⟨_, _, not_isotopic_trefoil_straight⟩

/-! ### Regular projections -/

/-- The straight line has a regular projection. -/
theorem isRegular_straight : straight.IsRegular :=
  isRegular_knot _ _ _ _ _ (by simp)

/-- The kink has a regular projection. -/
theorem isRegular_kink : kink.IsRegular :=
  isRegular_knot _ _ _ _ _ (by simpa using one_lt_bump_zero.ne')

/-- The two points of a long knot over a crossing have different heights. -/
theorem height_ne (K : LongKnot) {s t : ℝ} (hst : s ≠ t) (h : K.proj s = K.proj t) :
    K s 2 ≠ K t 2 := by
  intro h2
  refine hst (K.injective' ?_)
  ext i
  fin_cases i
  · simpa [proj, Diagram.vertProj] using congrArg (fun p => p 0) h
  · simpa [proj, Diagram.vertProj] using congrArg (fun p => p 1) h
  · exact h2

/-- A kink whose loop is shrunk to a cusp has irregular projection. -/
theorem not_isRegular_cusp :
    ¬ (knot (1 / bump 0) 1 1 one_ne_zero (Or.inr one_ne_zero)).IsRegular := fun h => by
  have h0 : bump 0 ≠ 0 := (bump_pos (by simp)).ne'
  refine h.1 0 ?_
  have hd : deriv bump 0 = 0 := by rw [deriv_bump (by simp)]; simp
  rw [deriv_proj_knot, hd]
  ext i
  fin_cases i <;> simp [h0]

/-- A kink whose loop is shrunk to a cusp is a long knot with irregular projection. -/
theorem exists_not_isRegular : ∃ K : LongKnot, ¬ K.IsRegular :=
  ⟨_, not_isRegular_cusp⟩

/-- A self-tangency alone makes the projection irregular. -/
theorem exists_tangency_not_isRegular : ∃ K : LongKnot, (∀ t, deriv K.proj t ≠ 0) ∧
    (∀ s t u, K.proj s = K.proj t → K.proj t = K.proj u → s = t ∨ t = u ∨ s = u) ∧
    ¬ K.IsRegular :=
  SShape.exists_tangency

/-- A transversal triple point alone makes the projection irregular. -/
theorem exists_triplePoint_not_isRegular : ∃ K : LongKnot, (∀ t, deriv K.proj t ≠ 0) ∧
    (∀ s t, s ≠ t → K.proj s = K.proj t →
      LinearIndependent ℝ ![deriv K.proj s, deriv K.proj t]) ∧
    ¬ K.IsRegular :=
  SShape.exists_triplePoint

end Knot.LongKnot.Sanity
