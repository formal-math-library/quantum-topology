import Canon.Manifold.IBundle
import Canon.Lemmas.Manifold.IntervalBundle

/-!
# The level of the zero section of an interval bundle

The definition of a smooth interval bundle with zero section puts the section at the level `1/2`
of the fibre.  Any other level strictly between `0` and `1` would give the same notion.

## Main statement

* `Checks.ZeroSectionLevel.isIBundleWithZeroSection_iff`: the definition with the level `c` in
  place of `1/2`.
-/

open Bundle
open scoped Manifold ContDiff

namespace Checks.ZeroSectionLevel

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- For every `c` strictly between `0` and `1`, the pair `(p, s)` is a smooth interval bundle with
zero section exactly when near every point of the base there is a smooth local trivialisation of
`p` in which `s` is the constant level `c`. -/
theorem isIBundleWithZeroSection_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Manifold.IsIBundleWithZeroSection I J p s ↔
      ∀ b : F, ∃ e : Trivialization unitInterval p, b ∈ e.baseSet ∧
        ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source ∧
        ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target ∧
        ∀ y ∈ e.baseSet, p (s y) = y ∧ ((e (s y)).2 : ℝ) = c := by
  constructor
  · intro h b
    obtain ⟨e, hb, he, he', hs⟩ := h b
    obtain ⟨e', hbase, h1, h2, h3⟩ := e.exists_level_of_level he he'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hc0 hc1 hs
    exact ⟨e', hbase ▸ hb, h1, h2, h3⟩
  · intro h b
    obtain ⟨e, hb, he, he', hs⟩ := h b
    obtain ⟨e', hbase, h1, h2, h3⟩ := e.exists_level_of_level he he' hc0 hc1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hs
    exact ⟨e', hbase ▸ hb, h1, h2, h3⟩

end Checks.ZeroSectionLevel
