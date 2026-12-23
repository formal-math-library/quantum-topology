/-
Invariance of sutured annular Khovanov homology: statement.
-/
import Canon.Diagram.AnnularPresents
import Canon.Khovanov.AnnularHomology
import Mathlib.Algebra.DirectSum.Module

/-!
# Invariance of sutured annular Khovanov homology

The trigraded groups `SKh^{i,j,k}` computed from a diagram on the annulus depend only on the
annular isotopy class of the oriented link.
-/

open scoped Manifold

namespace KhovanovB

/-- **Sutured annular Khovanov homology is an invariant of oriented annular links.**  Every
oriented annular link has a diagram on the annulus.  For a diagram the Khovanov differential
raises `i` by one, keeps `j` and does not raise `k`, so that the annular filtration is one by
subcomplexes; the differential of the associated graded complex squares to zero, and its homology
is the direct sum of the groups `SKh^{i,j,k}`.  If `(A, o)` and `(A', o')` are diagrams of
oriented annular links that are annularly isotopic, then for all integers `i`, `j`, `k` the
abelian groups `SKh^{i,j,k}` of the two are isomorphic.

Catalogue: qt-thm-w-invariance-of-sutured-annular-khovanov-homology

First proved or stated (we believe): Asaeda, Przytycki, Sikora (2004), Categorification of the Kauffman bracket skein module of I-bundles over surfaces (invariance for links in thickened surfaces); Roberts (2013), On knot Floer homology in double branched covers (form for oriented links with three gradings).
See more: aps-categorification-kauffman-bracket p.8

Convention: the catalogued text's case of the source: the annulus, oriented links, Khovanov's gradings i, j and the annular grading k; an ambient isotopy of A × I preserving directions gives an annular isotopy, which is what the hypothesis asks. -/
theorem nonempty_skhPiece_addEquiv_of_annularIsotopic {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ i j k : ℤ, ∀ f ∈ annularPiece ℤ A o i j k,
          differential ℤ A.toPD f ∈ ⨆ k' ≤ k, annularPiece ℤ A o (i + 1) j k') ∧
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℤ A p,
          differential ℤ A.toPD f ∈ annularFiltration ℤ A p) ∧
        annularDifferential ℤ A ∘ₗ annularDifferential ℤ A = 0 ∧
        DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => skhPiece ℤ A o t.1 t.2.1 t.2.2) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∀ i j k : ℤ, Nonempty (skhPiece ℤ A o i j k ≃+ skhPiece ℤ A' o' i j k) :=
  sorry

end KhovanovB
