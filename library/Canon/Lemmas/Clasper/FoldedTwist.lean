/-
A family of maps that turns the edge between two disk-leaves into its half-twist and folds a
disk-leaf over a line.
-/
import Canon.Lemmas.Clasper.PlanarCrossing

/-!
# Folding a disk-leaf over a line

The maps `foldedTwist t`, for `t` from `0` to `1`, start at the identity and end at the half twist
of space, which maps the edge between two disk-leaves to the edge with a half-twist in its band.
They fix the first disk-leaf.  On the second disk-leaf, in the plane of height `0`, they are the
maps `x + i y ↦ x + i (cos (π t) y + π sin (π t) y ^ 3)`, which turn the disk-leaf over within its
plane: at some times they fold it, so that three points of the disk-leaf go to the same point.

At every time the image of each disk-leaf crosses the periodic lines transversely in one point,
although the map of the disk-leaf does not do so at every time.

## Main definitions and results

* `ComplementaryLemmas.Clasper.foldedTwist`: the family.
* `ComplementaryLemmas.Clasper.exists_crossing_foldedTwist`: at every time the image of a disk-leaf of
  the edge crosses the periodic lines transversely in one point.
-/

open _root_.Clasper _root_.Clasper.TreeClasper Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clasper

/-- The family of maps from the identity to the half twist of space which folds the plane of
height `0` over the line through `26/5`. -/
def foldedTwist (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 * Real.cos (t * edgeTwistAngle p.2.re) + t * p.2.im * Real.sin (edgeTwistAngle p.2.re),
    ⟨p.2.re, p.2.im * Real.cos (t * edgeTwistAngle p.2.re) +
      edgeTwistAngle p.2.re * Real.sin (Real.pi * t) * p.2.im ^ 3 -
      t * p.1 * Real.sin (edgeTwistAngle p.2.re)⟩)

/-- The family starts at the identity. -/
theorem foldedTwist_zero (p : ℝ × ℂ) : foldedTwist 0 p = p := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [foldedTwist]

/-- The family ends at the half twist of space. -/
theorem foldedTwist_one : foldedTwist 1 = twistMap := by
  funext p
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [foldedTwist, twistMap, turnMap]

/-- The family is smooth in the time and the point together. -/
theorem contMDiff_foldedTwist :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => foldedTwist q.1 q.2) := by
  have ht : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.1 := contDiff_fst
  have hh : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have ha : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => edgeTwistAngle q.2.2.re :=
    contDiff_edgeTwistAngle.comp hre
  have hπ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => Real.sin (Real.pi * q.1) :=
    (contDiff_const.mul ht).sin
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => foldedTwist q.1 q.2 :=
    ((hh.mul (ht.mul ha).cos).add ((ht.mul him).mul ha.sin)).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk
        (((him.mul (ht.mul ha).cos).add ((ha.mul hπ).mul (him.pow 3))).sub
          ((ht.mul hh).mul ha.sin))))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => foldedTwist q.1 q.2) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The family fixes the first disk-leaf of the edge. -/
theorem foldedTwist_of_mem_diskLeaf_zero (t : ℝ) {p : ℝ × ℂ}
    (hp : p ∈ periodicEdge.diskLeaf (0 : Fin 2)) : foldedTwist t p = p := by
  have h := edgeTwistAngle_of_le (show p.2.re ≤ 47 / 20 by
    linarith [re_diskLeaf_periodicEdge.1 p hp])
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [foldedTwist, h]

/-- On the second disk-leaf of the edge the family keeps the height `0` and the real part. -/
theorem foldedTwist_of_mem_diskLeaf_one (t : ℝ) {p : ℝ × ℂ}
    (hp : p ∈ periodicEdge.diskLeaf (1 : Fin 2)) : foldedTwist t p =
      (0, ⟨p.2.re, Real.cos (Real.pi * t) * p.2.im +
        Real.pi * Real.sin (Real.pi * t) * p.2.im ^ 3⟩) := by
  have h := edgeTwistAngle_of_ge (show 57 / 20 ≤ p.2.re by
    linarith [re_diskLeaf_periodicEdge.2 p hp])
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [foldedTwist, h, fst_of_mem_diskLeaf hp, mul_comm]

/-- At every time the image of each disk-leaf of the edge meets the periodic lines in one point,
the image of a point around which the disk-leaf is homeomorphic to an open subset of the plane,
and around this point there are coordinates in which the image of the disk-leaf is the plane of
height `0` and the lines are the vertical axis. -/
theorem exists_crossing_foldedTwist (t : ℝ) (d : Fin 2) :
    ∃ x, (∃ hx : x ∈ periodicEdge.diskLeaf d,
        ∃ e : OpenPartialHomeomorph (periodicEdge.diskLeaf d) ℂ,
          (⟨x, hx⟩ : periodicEdge.diskLeaf d) ∈ e.source) ∧
      foldedTwist t '' periodicEdge.diskLeaf d ∩ periodicLines = {foldedTwist t x} ∧
      ∃ κ : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ κ (Metric.ball 0 1) ∧
        InjOn κ (Metric.ball 0 1) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) κ q)) ∧
        κ 0 = foldedTwist t x ∧
        ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          (κ q ∈ foldedTwist t '' periodicEdge.diskLeaf d ↔ q.1 = 0) ∧
            (κ q ∈ periodicLines ↔ q.2 = 0) := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · refine exists_crossing_of_forall_eq (g := id) (fun p hp => ?_) rfl one_pos le_rfl
      fun c hc => ⟨c, hc, rfl⟩
    rw [foldedTwist_of_mem_diskLeaf_zero t hp]
    exact Prod.ext (fst_of_mem_diskLeaf hp) rfl
  · obtain ⟨ε, hε, hε1, hεb⟩ := exists_cubic_eq (α := Real.cos (Real.pi * t))
      (β := Real.pi * Real.sin (Real.pi * t)) (by
        by_contra! h
        have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [h.1, (mul_eq_zero.1 h.2).resolve_left Real.pi_ne_zero] at h1
        norm_num at h1)
    exact exists_crossing_of_forall_eq (fun p hp => foldedTwist_of_mem_diskLeaf_one t hp)
      (by simp) hε hε1 hεb

end ComplementaryLemmas.Clasper

end
