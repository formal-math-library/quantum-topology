/-
Smooth maps that undo the squeezes and the bends on the disk-leaves of the hairpin edge.
-/
import Canon.Lemmas.Clasper.BentDisk

/-!
# Undoing the squeezes and the bends on a disk-leaf

The two disk-leaves of the hairpin edge have constant heights.  So smooth maps undo the squeezes of
the heights on them, and also the bends, although these make a disk-leaf tangent to the axis at one
time.

## Main results

* `ComplementaryLemmas.Clasper.exists_leftInverse_hairpinSqueeze`: on a disk-leaf of the hairpin edge a
  smooth map undoes the squeeze at a given time.
* `ComplementaryLemmas.Clasper.exists_leftInverse_bendFamily`: the same for the bends.
-/

open _root_.Clasper
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Clasper

/-- Each disk-leaf of the hairpin edge has a constant height. -/
theorem exists_height_diskLeaf_hairpinEdge (d : Fin 2) :
    ∃ c : ℝ, ∀ y ∈ hairpinEdge.diskLeaf d, y.1 = c := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact ⟨0, fst_eq_of_mem_diskLeaf_hairpinEdge.1⟩
  · exact ⟨6, fst_eq_of_mem_diskLeaf_hairpinEdge.2⟩

/-- On a disk-leaf of the hairpin edge the squeeze at the time `t` is undone by a smooth map. -/
theorem exists_leftInverse_hairpinSqueeze (t : ℝ) (d : Fin 2) :
    ∃ g : ℝ × ℂ → ℝ × ℂ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ g ∧
      ∀ y ∈ hairpinEdge.diskLeaf d, g (hairpinSqueeze t y) = y := by
  obtain ⟨c, hc⟩ := exists_height_diskLeaf_hairpinEdge d
  refine ⟨fun p => (c, p.2), (contDiff_const.prodMk contDiff_snd).contMDiff, fun y hy => ?_⟩
  exact Prod.ext (hc y hy).symm rfl

/-- On a disk-leaf of the hairpin edge the bend at the time `t` is undone by a smooth map, also
at the time at which it makes the disk-leaf tangent to the axis. -/
theorem exists_leftInverse_bendFamily (t : ℝ) (d : Fin 2) :
    ∃ g : ℝ × ℂ → ℝ × ℂ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ g ∧
      ∀ y ∈ hairpinEdge.diskLeaf d, g (bendFamily t y) = y := by
  obtain ⟨c, hc⟩ := exists_height_diskLeaf_hairpinEdge d
  obtain hs | hs := eq_or_ne (Real.sin (Real.pi * t) ^ 2) 0
  · exact ⟨id, contMDiff_id, fun y _ => by
      rw [id, bendFamily, hs, bendMap_zero]⟩
  · generalize hst : Real.sin (Real.pi * t) ^ 2 = s at hs
    refine ⟨fun p => (c, (((p.1 - c) / s : ℝ) : ℂ) + (p.2.im : ℂ) * Complex.I),
      (contDiff_const.prodMk ?_).contMDiff, fun y hy => ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const s)).add
        ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
          contDiff_const)
    · have h1 : ((bendFamily t y).1 - c) / s = y.2.re := by
        rw [bendFamily, hst]
        show (y.1 + s * y.2.re - c) / s = y.2.re
        rw [hc y hy]
        field_simp
        ring
      have h2 : (bendFamily t y).2.im = y.2.im := by
        show (y.2 - ((Real.sin (Real.pi * t) ^ 2 * (y.2.re - y.2.re ^ 3) : ℝ) : ℂ)).im = y.2.im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      refine Prod.ext (hc y hy).symm ?_
      show (((((bendFamily t y).1 - c) / s : ℝ) : ℂ) + ((bendFamily t y).2.im : ℂ) * Complex.I) = y.2
      rw [h1, h2, Complex.re_add_im]

end ComplementaryLemmas.Clasper
