/-
Points in the avoided set filter the quadruple of a base as they filter its first pair.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.HS.SlideModelFiltering

/-!
# Filtering the quadruple of a base

In the quadruple built from a base the holes shrunk by a quarter of the unit lie inside all the
translates, and the avoided set misses the window and the bands.  Points of this set off the first
family that filter the first pair therefore filter the quadruple.

## Main results

* `FloerAnalysis.HS.SlideBase.sum_eq_zero`: the filtering.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

namespace PantsShape

/-- The smaller of two distances is small. -/
theorem IsSmall.of_le {p : PantsShape} {s t : ℝ} (h : p.IsSmall t) (hs : 0 < s) (hst : s ≤ t) :
    p.IsSmall s := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hs, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A larger enlargement contains a smaller one. -/
theorem enlarge_subset_enlarge (p : PantsShape) {s t : ℝ} (hs : p.IsSmall s) (ht : p.IsSmall t)
    (hst : s ≤ t) : (p.enlarge hs).pants ⊆ (p.enlarge ht).pants := by
  obtain ⟨-, -, h2, -, h4, -⟩ := ht
  have := p.outLeft_lt; have := p.oldRight_lt; have := p.keptRight_lt
  have := hs.1; have := p.old_lt; have := p.kept_lt
  rintro z ⟨z1, z2, z3⟩
  simp only [enlarge, roundForm_eq] at z1 z2 z3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [enlarge, roundForm_eq] <;> nlinarith

end PantsShape

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)
  {a : Fin D.d → Circle → D.Surface} {η : ℝ}

/-- The holes shrunk by a quarter of the unit lie inside all the translates, the first one inside
the slid circle too, and the enlarged outer circle is round all circles. -/
theorem exists_nested_shape (hη : η ∈ Ioc 0 (1 / 16)) :
    ∃ p : PantsShape, p.pants ⊆ B.window ∧
      (∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
        p.outLeft ≤ B.modelLeft η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2 ∧
        B.modelRight η (pantsIndex B.kept B.slid c).1 (pantsIndex B.kept B.slid c).2 ≤
          p.outRight) ∧
      (∀ a, a = 1 ∨ a = 3 →
        B.modelLeft η a B.slid ≤ p.oldLeft ∧ p.oldRight ≤ B.modelRight η a B.slid) ∧
      B.modelLeft η 2 B.slid ≤ p.oldLeft ∧
      ∀ a, a ≠ 0 →
        B.modelLeft η a B.kept ≤ p.keptLeft ∧ p.keptRight ≤ B.modelRight η a B.kept := by
  obtain ⟨-, h1, h2, h3', h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 hδ)
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
    ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 hδ)
  have := mul_le_mul_of_nonneg_right hη.2 hδ.le
  have := mul_pos hη.1 hδ
  have ht : B.shape.IsSmall (B.δ / 4) := B.small.of_le (by linarith) (by linarith)
  refine ⟨B.shape.enlarge ht,
    (B.shape.enlarge_subset_enlarge ht B.small (by linarith)).trans B.enlarge_subset,
    fun c => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · rcases c with k | k | ⟨⟩
    · fin_cases k <;>
        simp [pantsIndex, modelLeft, modelRight, PantsShape.enlarge] <;>
        first | linarith | exact ⟨by linarith, by linarith⟩
    · fin_cases k <;>
        simp [pantsIndex, modelLeft, modelRight, PantsShape.enlarge, B.kept_ne.symm] <;>
        first | linarith | exact ⟨by linarith, by linarith⟩
    · simp [pantsIndex, modelLeft, modelRight, PantsShape.enlarge, B.kept_ne.symm]
      first | linarith | exact ⟨by linarith, by linarith⟩
  · rcases hi with rfl | rfl <;>
      simp [modelLeft, modelRight, PantsShape.enlarge, B.kept_ne.symm] <;>
      first | linarith | exact ⟨by linarith, by linarith⟩
  · simp [modelLeft, PantsShape.enlarge, B.kept_ne.symm]
    linarith
  · fin_cases i
    · exact absurd rfl hi
    all_goals
      simp [modelLeft, modelRight, PantsShape.enlarge]
      first | linarith | exact ⟨by linarith, by linarith⟩

/-- **Filtering.**  Points of the avoided set off the first family that filter the first two
families filter the quadruple of a base. -/
theorem sum_eq_zero (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    (hc : ∀ i, Isotopy.IsDiagramFamily D (B.families a η i))
    (hx : ∀ i j, i ≠ j →
      HeegaardFloer.CurveFamily.Crosses (B.families a η i) (B.families a η j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (B.families a η i m) ∩ range (B.families a η j m') ∩
        range (B.families a η l m'') = ∅)
    {u : Finset D.Surface} (hu : ∀ x ∈ u, x ∈ K ∧ x ∉ ⋃ c, range (a c))
    (hv : ((familiesQuadruple D (B.families a η) hc hx h3).pair 0 1
      (by decide)).VanishesOnPeriodic u) {φ : D.Surface → ℤ}
    (hφ : (familiesQuadruple D (B.families a η) hc hx h3).IsMultiPeriodicDomain φ) :
    ∑ x ∈ u, φ x = 0 := by
  obtain ⟨p, hp, hout, hold, hslid, hkept⟩ := B.exists_nested_shape hη
  refine (B.slideModel hη hw hc hx h3).sum_eq_zero hp hout hold hslid hkept
    (fun x hx => (hu x hx).2) (fun x hx => ?_) hv hφ
  have hK : x ∈ K := hx.elim (fun h => hw h) fun h => (hu x h).1
  refine ⟨fun h => disjoint_left.1 B.disjoint_avoid h hK, fun l => ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact B.isBandFamily.notMem _ q (abs_lt.2 hq.2) hK

end SlideBase

end FloerAnalysis.HS
