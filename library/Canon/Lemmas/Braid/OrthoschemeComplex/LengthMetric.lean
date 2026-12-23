/-
The orthoscheme metric of the braid group as the length metric of the orthoschemes.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.StarChart
import Canon.Lemmas.Geometry.OrthoschemeComplex.LengthMetric

/-!
# The orthoscheme metric of the complex of the braid group

In the complex of the dual structure of the braid group the simplex of a chain with the bottom
vertex `a` is a standard orthoscheme, with the vertex `g` at the corner numbered by the length of
`a⁻¹ * g` in band generators.  The orthoscheme metric is the largest metric with these simplices.

## Main results

* `Braid.OrthoschemeComplex.eq_instPseudoEMetricSpace_iff`
-/

namespace Braid.OrthoschemeComplex

open Geometry

variable {n : ℕ}

/-- **The orthoscheme metric is the length metric whose simplices are standard orthoschemes.**  A
metric on the points of the complex is `Braid.OrthoschemeComplex.instPseudoEMetricSpace` exactly
when two conditions hold.  The simplex of a chain with the bottom vertex `a` is isometric to the
simplex of the corners of the standard orthoscheme, `g` corresponding to the corner numbered by the
length of `a⁻¹ * g` in band generators.  And no metric that is nowhere larger on the simplices is
larger elsewhere. -/
theorem eq_instPseudoEMetricSpace_iff {m : PseudoEMetricSpace (OrthoschemeComplex n)} :
    m = instPseudoEMetricSpace ↔
      (∀ t ∈ (dualComplex n).faces, ∀ a ∈ t, (∀ g ∈ t, dualPrefixLE a g) →
        ∀ p q : OrthoschemeComplex n, p.weight.support ⊆ t → q.weight.support ⊆ t →
          m.edist p q =
            edist (∑ g ∈ t, p.weight g • orthoschemeCorner (n - 1) (dualRank (a⁻¹ * g)))
              (∑ g ∈ t, q.weight g • orthoschemeCorner (n - 1) (dualRank (a⁻¹ * g)))) ∧
      ∀ m' : PseudoEMetricSpace (OrthoschemeComplex n),
        (∀ t ∈ (dualComplex n).faces, ∀ p q : OrthoschemeComplex n,
          p.weight.support ⊆ t → q.weight.support ⊆ t → m'.edist p q ≤ m.edist p q) →
        ∀ p q, m'.edist p q ≤ m.edist p q := by
  have h1 {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) {a : BraidGroup n}
      (ha : a ∈ t) (hle : ∀ g ∈ t, dualPrefixLE a g) {p q : OrthoschemeComplex n}
      (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
      ENNReal.ofReal (Geometry.OrthoschemeComplex.coordDist p q) =
        edist (∑ g ∈ t, p.weight g • orthoschemeCorner (n - 1) (dualRank (a⁻¹ * g)))
          (∑ g ∈ t, q.weight g • orthoschemeCorner (n - 1) (dualRank (a⁻¹ * g))) := by
    have h2 (g : BraidGroup n) : dualRank (a⁻¹ * g) = dualRank g - dualRank a := by
      have h3 := dualRank_mul a (a⁻¹ * g)
      rw [mul_inv_cancel_left] at h3
      omega
    simp only [h2]
    exact Geometry.OrthoschemeComplex.ofReal_coordDist_eq_edist (fun g hg =>
      ⟨dualRank_le_of_dualPrefixLE (hle g hg), DualChart.dualRank_le_add ht ha hg⟩) hp hq
  refine Geometry.OrthoschemeComplex.eq_orthoschemeMetric_iff_coordDist.trans
    (and_congr_left' ?_)
  constructor
  · exact fun h t ht a ha hle p q hp hq => (h t ht p q hp hq).trans (h1 ht ha hle hp hq)
  · intro h t ht p q hp hq
    obtain ⟨-, a, ha, b, -, hab, -⟩ := id ht
    exact (h t ht a ha (fun g hg => (hab g hg).1) p q hp hq).trans
      (h1 ht ha (fun g hg => (hab g hg).1) hp hq).symm

end Braid.OrthoschemeComplex
