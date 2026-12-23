import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Regular paths in a normed space

A path `g` in a normed space is regular on `[a, b]` if and only if it is smooth there and its
derivative has no zero. The statements spell out `PathSegment.IsRegular 𝓘(ℝ, F) ⟨a, b, g⟩`.
-/

open Set Manifold
open scoped ContDiff

namespace ComplementaryLemmas.PathSegment

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {g g' : ℝ → F}

/-- A path in a normed space is regular if and only if it is smooth and its derivative has no
zero. -/
theorem isRegular_iff : (ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, F) ∞ g (Icc a b) ∧
      (a < b → ∀ t ∈ Icc a b, mfderivWithin 𝓘(ℝ) 𝓘(ℝ, F) g (Icc a b) t ≠ 0)) ↔
    ContDiffOn ℝ ∞ g (Icc a b) ∧ (a < b → ∀ t ∈ Icc a b, derivWithin g (Icc a b) t ≠ 0) := by
  refine and_congr contMDiffOn_iff_contDiffOn (forall₃_congr fun _ t _ ↦ not_congr ?_)
  rw [mfderivWithin_eq_fderivWithin]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (fderivWithin_derivWithin.symm.trans (congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) h) :)
  · rw [← toSpanSingleton_derivWithin, h, ContinuousLinearMap.toSpanSingleton_zero]
    rfl

/-- A smooth path in a normed space whose derivative has no zero is regular. -/
theorem isRegular_of_hasDerivAt (hg : ContDiff ℝ ∞ g) (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h0 : a < b → ∀ t ∈ Icc a b, g' t ≠ 0) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, F) ∞ g (Icc a b) ∧
      (a < b → ∀ t ∈ Icc a b, mfderivWithin 𝓘(ℝ) 𝓘(ℝ, F) g (Icc a b) t ≠ 0) := by
  refine isRegular_iff.2 ⟨hg.contDiffOn, fun hab t ht ↦ ?_⟩
  rw [(hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact h0 hab t ht

/-- A path on an interval that is a point is regular. -/
theorem isRegular_point (c : ℝ) (g : ℝ → F) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, F) ∞ g (Icc c c) ∧
    (c < c → ∀ t ∈ Icc c c, mfderivWithin 𝓘(ℝ) 𝓘(ℝ, F) g (Icc c c) t ≠ 0) := by
  refine isRegular_iff.2 ⟨?_, fun h ↦ absurd h (lt_irrefl c)⟩
  rw [Icc_self]
  rintro _ rfl
  exact contDiffWithinAt_singleton

/-- A part of a regular path is regular. -/
theorem isRegular_subset {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, F) ∞ g (Icc a b) ∧
      (a < b → ∀ t ∈ Icc a b, mfderivWithin 𝓘(ℝ) 𝓘(ℝ, F) g (Icc a b) t ≠ 0)) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, F) ∞ g (Icc a' b') ∧
      (a' < b' → ∀ t ∈ Icc a' b', mfderivWithin 𝓘(ℝ) 𝓘(ℝ, F) g (Icc a' b') t ≠ 0) := by
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨h1, h2⟩ := isRegular_iff.1 h
  refine isRegular_iff.2 ⟨h1.mono hsub, fun hab t ht ↦ ?_⟩
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab t ht)
    (h1.differentiableOn (by norm_num) t (hsub ht))]
  exact h2 (ha.trans_lt (hab.trans_le hb)) t (hsub ht)

end ComplementaryLemmas.PathSegment
