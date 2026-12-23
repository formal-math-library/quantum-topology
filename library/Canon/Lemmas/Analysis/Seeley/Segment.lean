/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Seeley's extension on a segment

A function on the line which is smooth on a segment extends from it to a smooth function.

## Main results

* `Skein.KRel.exists_contDiff_extension_Icc`.
-/

open scoped ContDiff
open Set

namespace Skein.KRel

/-- **Seeley's extension theorem on a segment.**  A function on the line which is smooth on the
segment `[a, b]` agrees there with a smooth function. -/
theorem exists_contDiff_extension_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t ∈ Icc a b, g t = f t := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := PUnit.{1}) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ hab (f := fun x => f x.2)
    (hf.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  exact ⟨fun t => g (PUnit.unit, t), hg.comp (by fun_prop),
    fun t ht => hgf PUnit.unit (mem_univ _) t ht⟩

end Skein.KRel
