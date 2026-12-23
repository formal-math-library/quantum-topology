/-
Embeddings of intervals of one colour into bicoloured intervals.
-/
import Canon.Lemmas.Checks.ConformalNet.BicolouredCategory

/-!
# Intervals of one colour in bicoloured intervals

A white interval, whose black part is empty, is embedded in a bicoloured interval, colours
preserved, when the white points are those which go to white ones and no point goes to a black one.
For segments these embeddings are `ConformalNet.BiInterval.WhiteEmb`; likewise for black intervals.

## Main results

* `Checks.ConformalIntervals.existsUnique_whiteEmb_iff`,
  `Checks.ConformalIntervals.existsUnique_blackEmb_iff`.
-/

open Set CategoryTheory ConformalNet
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ConformalIntervals

attribute [local instance] intervalCategory

variable {K : Interval} {I : BiInterval} (f : toSmooth.obj K ⟶ (bicolouredSegment I).interval)

/-- A smooth embedding of a segment in a bicoloured one is one of segments. -/
theorem exists_emb_eq : ∃ g : Interval.Emb K I.toInterval, g.toFun = f.toFun :=
  have := isEquivalence_toSmooth
  ⟨toSmooth.preimage (X := K) (Y := I.toInterval)
    ⟨f.toFun, f.contMDiff, f.injective, f.injective_mfderiv⟩,
    congrArg SmoothInterval.Emb.toFun (toSmooth.map_preimage _)⟩

/-- **White intervals.**  A smooth embedding of a segment in a bicoloured one is an embedding in the
white part exactly when it preserves the colours, the segment being white. -/
theorem existsUnique_whiteEmb_iff : (∃! g : BiInterval.WhiteEmb K I, g.toFun = f.toFun) ↔
    f.toFun ⁻¹' (bicolouredSegment I).white = univ ∧
      f.toFun ⁻¹' (bicolouredSegment I).black = ∅ := by
  obtain ⟨g, hg⟩ := exists_emb_eq f
  constructor
  · rintro ⟨h, hh, -⟩
    have hn : ∀ x, (f.toFun x : Icc I.lo I.hi).1 < 0 := hh ▸ h.neg
    exact ⟨eq_univ_of_forall fun x => (hn x).le, eq_empty_of_forall_notMem fun x => (hn x).not_ge⟩
  · rintro ⟨-, h⟩
    have hn : ∀ x, ¬ 0 ≤ (f.toFun x : Icc I.lo I.hi).1 := eq_empty_iff_forall_notMem.1 h
    exact ⟨⟨g, fun x => not_le.1 (hg ▸ hn x)⟩, hg, fun h' e =>
      BiInterval.WhiteEmb.ext (e.trans hg.symm)⟩

/-- **Black intervals.**  A smooth embedding of a segment in a bicoloured one is an embedding in the
black part exactly when it preserves the colours, the segment being black. -/
theorem existsUnique_blackEmb_iff : (∃! g : BiInterval.BlackEmb K I, g.toFun = f.toFun) ↔
    f.toFun ⁻¹' (bicolouredSegment I).white = ∅ ∧
      f.toFun ⁻¹' (bicolouredSegment I).black = univ := by
  obtain ⟨g, hg⟩ := exists_emb_eq f
  constructor
  · rintro ⟨h, hh, -⟩
    have hn : ∀ x, 0 < (f.toFun x : Icc I.lo I.hi).1 := hh ▸ h.pos
    exact ⟨eq_empty_of_forall_notMem fun x => (hn x).not_ge, eq_univ_of_forall fun x => (hn x).le⟩
  · rintro ⟨h, -⟩
    have hn : ∀ x, ¬ (f.toFun x : Icc I.lo I.hi).1 ≤ 0 := eq_empty_iff_forall_notMem.1 h
    exact ⟨⟨g, fun x => not_le.1 (hg ▸ hn x)⟩, hg, fun h' e =>
      BiInterval.BlackEmb.ext (e.trans hg.symm)⟩

end Checks.ConformalIntervals
