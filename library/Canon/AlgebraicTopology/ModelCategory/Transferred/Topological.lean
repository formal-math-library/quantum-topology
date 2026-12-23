import Canon.AlgebraicTopology.ModelCategory.Transferred

universe w v u v' u'

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra unitInterval Topology

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- A *topological model category*: a model category enriched over (Delta-generated, compactly
generated) spaces, complete, cocomplete, tensored and cotensored (`Enriched.IsTensor`,
`Enriched.IsCotensor`), such that for a cofibration `i` and a fibration `p` the map `A(i*, p*)` is
a Serre fibration, which is moreover acyclic (a weak homotopy equivalence) if `i` or `p` is
acyclic.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 4.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Appendix B, before Proposition B.5.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 19, unnumbered.
See more: Schwede, Global homotopy theory, p. 743, prose.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 5.12.
Catalogue: ht-def-topological-model-category. -/
class TopologicalModelCategory [ModelCategory C] [EnrichedOrdinaryCategory DeltaGenerated.{w} C] :
    Prop where
  /-- `C` is complete. -/
  hasLimits : HasLimits C
  /-- `C` is cocomplete. -/
  hasColimits : HasColimits C
  /-- Every space `K` and object `X` have a tensor `K ⊗ X` (`Enriched.IsTensor`). -/
  tensored (K : DeltaGenerated.{w}) (X : C) :
    ∃ (t : C) (e : K ⟶ (X ⟶[DeltaGenerated.{w}] t)), Enriched.IsTensor K X t e
  /-- Every object `X` and space `K` have a cotensor `X^K` (`Enriched.IsCotensor`). -/
  cotensored (K : DeltaGenerated.{w}) (X : C) :
    ∃ (c : C) (e : K ⟶ (c ⟶[DeltaGenerated.{w}] X)), Enriched.IsCotensor K X c e
  /-- `A(i*, p*)` is a Serre fibration for a cofibration `i` and a fibration `p`. -/
  isSerreFibration ⦃A X E B : C⦄ (i : A ⟶ X) (p : E ⟶ B) [Cofibration i] [Fibration p] :
    DeltaGenerated.serreFibrations (liftingComparison DeltaGenerated.{w} i p)
  /-- `A(i*, p*)` is an acyclic Serre fibration (a Serre fibration and a weak homotopy
  equivalence) if moreover `i` or `p` is acyclic. -/
  isTrivialSerreFibration ⦃A X E B : C⦄ (i : A ⟶ X) (p : E ⟶ B) [Cofibration i]
    [Fibration p] : WeakEquivalence i ∨ WeakEquivalence p →
      DeltaGenerated.serreFibrations (liftingComparison DeltaGenerated.{w} i p) ∧
        DeltaGenerated.weakHomotopyEquivalences (liftingComparison DeltaGenerated.{w} i p)

end HomotopicalAlgebra
