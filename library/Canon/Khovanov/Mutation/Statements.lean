/-
Mutation invariance of mod 2 and of odd Khovanov homology: statements.
-/
import Canon.BarNatan.LinkCode
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Mutation
import Canon.Khovanov.Mutation.ComponentPreserving
import Canon.Khovanov.Odd.SignAssignment
import Canon.Khovanov.RankTwoComplex
import Canon.Knot.ConwayMutation
import Mathlib.Algebra.Field.ZMod

/-!
# Khovanov homology and Conway mutation

Khovanov homology over the field with two elements does not change under Conway mutation of
knots (Wehrli, Bloom), Wehrli's formal bracket and the Lee homology over the same field do not
change under component-preserving mutation of links, and odd Khovanov homology over the integers
does not change under Conway mutation of links (Bloom).  Homology is taken from any diagram of
each link.
-/

open scoped Manifold

namespace KhovanovB

/-- **Wehrli's mutation theorem.**

1. The Khovanov homology over `𝔽₂` of an oriented link is finite-dimensional in every bidegree
   and does not depend, up to dimension, on the diagram of the link or of an isotopic one.
2. Two knots in the 3-sphere related by Conway mutation, the mutant with either orientation, have
   Khovanov homology over `𝔽₂` of the same dimension in every bidegree, equivalently isomorphic
   bidegree by bidegree.
3. If the oriented link `L'` is a component-preserving mutant of the oriented link `L`, with any
   number of components, then, for any diagrams of the two links, the formal Khovanov brackets
   `Kh` over dotted cobordisms modulo the sphere, dot and neck-cutting relations over `𝔽₂` are
   homotopy equivalent by maps of degree zero, so the graded homotopy type of `Kh` is invariant;
   the Khovanov homologies over `𝔽₂` have the same dimension in every bidegree; and the Lee
   homologies over `𝔽₂`, those of the algebra `𝔽₂[X]/(X² - 1)`, are isomorphic in every degree.

Catalogue: qt-thm-w-wehrli-f-2-khovanov-homology-of-knots-is-unchang

First proved or stated (we believe): Wehrli (2009), Mutation invariance of Khovanov homology over 𝔽₂ [presented 2007]; Bloom (2009), Odd Khovanov homology is mutation invariant [independently, mutation invariance]; Khovanov (1999), A categorification of the Jones polynomial [independence of the diagram].
See more: wehrli-mutation-invariance-khovanov p.1
Convention: homology of any oriented diagram of each link, bidegrees Khovanov's; for knots the mutant with either orientation; diagrams for the bracket are closed tangle diagrams, read as link diagrams by `toCode`; any sign assignments, which are immaterial over `𝔽₂`. -/
theorem finrank_homology_eq_of_isMutant :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
      D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L → ∀ i j : ℤ,
        Module.Finite (ZMod 2) (homology (ZMod 2) D o i j) ∧
          Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
            Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) ∧
    (∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      K.IsMutant K' ∨ K.IsMutant K'.reverse ∨ K'.IsMutant K ∨ K'.IsMutant K.reverse →
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K' → ∀ i j : ℤ,
          Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
              Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) ∧
            Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Wehrli.IsComponentPreservingMutant L L' →
      (∀ X X' : BarNatan.OrientedTangleDiagram [],
        X.toCode.1.IsDiagramOfSphere X.toCode.2 L → X'.toCode.1.IsDiagramOfSphere X'.toCode.2 L' →
          Nonempty (HomotopyEquiv (Wehrli.formalBracket X) (Wehrli.formalBracket X'))) ∧
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          (∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
            Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) ∧
          ∀ (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (hσ : IsSignAssignment D σ)
            (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ)
            (hσ' : IsSignAssignment D' σ') (i : ℤ),
            Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
              (rankTwoComplex (0 : ZMod 2) 1 D' o' σ' hσ').homology i) :=
  sorry

/-- **Bloom's corollary for knots.**  A knot in the 3-sphere and any Conway mutant of it, with
either orientation, have isomorphic unreduced Khovanov homology over `𝔽₂` in every bidegree.

Catalogue: qt-thm-w-bloom-s-theorem-mod-2-khovanov-homology-of-a-kno

First proved or stated (we believe): Wehrli (2009), Mutation invariance of Khovanov homology over 𝔽₂ [presented 2007]; Bloom (2009), Odd Khovanov homology is mutation invariant [independently].
See more: bloom-odd-khovanov-homology p.1
Convention: smooth category; homology of any oriented diagram of each knot, bidegrees Khovanov's. -/
theorem nonempty_homology_linearEquiv_of_isMutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse)
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') (i j : ℤ) :
    Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) :=
  sorry

end KhovanovB

namespace OddKhovanov

/-- **Odd Khovanov homology is mutation invariant.**  An oriented link in the 3-sphere and any
Conway mutant of it have isomorphic unreduced odd Khovanov homology over `ℤ` in every bidegree.

Catalogue: qt-thm-w-bloom-odd-khovanov-homology-is-unchanged-by-conw

First proved or stated (we believe): Bloom (2009), Odd Khovanov homology is mutation invariant; Beier (2012), An integral lift, starting in odd Khovanov homology, of Szabó's spectral sequence [equivalence of types X and Y].
See more: bloom-odd-khovanov-homology p.1
Convention: homology of any oriented diagram of each link, any arrows, any sign assignment of type X or Y; arcs of different components may be exchanged. -/
theorem nonempty_homology_addEquiv_of_isMutant {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.IsMutant L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ)
    (hε : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε)
    (hε' : IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε') (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃+ homology ℤ D' o' a' ε' i j) :=
  sorry

end OddKhovanov
