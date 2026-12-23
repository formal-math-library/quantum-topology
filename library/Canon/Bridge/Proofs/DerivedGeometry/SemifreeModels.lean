import Canon.Bridge.Proofs.DerivedGeometry.PointsTotalColimit
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialSifted
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialSmallDiagram
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.DiagramEquivalence
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion

/-!
# Semifree models of animated algebras

An animated algebra is the colimit of a small sifted diagram of polynomial algebras, and so is
the image of the cell algebra of that diagram, whose points compute the diagram.  Hence every
animated algebra has a semifree model.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.exists_semifreeModel`: existence of semifree models.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every animated algebra is joined by an invertible edge to the image of a semifree algebra. -/
theorem exists_semifreeModel [Quasicategory (animatedAlgebras k)] (F : (animatedAlgebras k) _⦋0⦌) :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) F,
        SSet.IsInvertibleEdge _ e.edge := by
  obtain ⟨K, hK, p, h, h₀, hh⟩ :=
    exists_sifted_polynomialDiagram F (isSifted_comma_polynomial k F)
  let R : SemifreeObj k := ⟨cellAlgebra p, isSemifree_cellAlgebra⟩
  let c : PointsFamily p (cycleAlgebra R.1) := cellPoints p
  have hT := isColimitCocone_pointsCocone_comp_toAnimated_of_isSifted c hK (isMooreEquivalence_cellPoints p)
  have hc₀ : ι₀ ≫ pointsCocone c ≫ toAnimated k = polynomialDiagram p ≫ toAnimated k := by
    rw [← Category.assoc, ι₀_pointsCocone]
  obtain ⟨i⟩ := hT.nonempty_iso_of_isIso hh hc₀ h₀ (Iso.refl _)
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨R, e, ⟨I.ofEq rfl⟩⟩

end DerivedGeometry

end
