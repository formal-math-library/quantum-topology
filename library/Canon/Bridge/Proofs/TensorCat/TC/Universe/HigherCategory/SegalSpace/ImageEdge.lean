import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.SegalSpace.HomotopyCategory

/-!
# The morphism of an edge

An edge of a simplicial space mapped to a Segal space gives a morphism of the homotopy category of
the latter, from the image of its source to the image of its target.

A prime marks the version in every universe of a notion of universe `0`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

variable {X Y : SimplicialSpace}

namespace HomotopyCategory'

/-- The morphism given by the image of an edge under a map to a Segal space: its class, from the
image of the source to the image of the target. The source of the map need not be a Segal space. -/
noncomputable def imageEdge (hY : Y.IsSegalSpace) (F : X ⟶ Y) (σ : (X _⦋1⦌) _⦋0⦌) :
    ({ pt := (F.app (op ⦋0⦌)).app _ ((X.vertexMap' ⦋1⦌ 0).app _ σ) } : HomotopyCategory' Y hY) ⟶
      { pt := (F.app (op ⦋0⦌)).app _ ((X.vertexMap' ⦋1⦌ 1).app _ σ) } :=
  SSet.π₀.mk (vertexFibre'.ofSimplex (X := Y) (b := ⦋1⦌) ((F.app (op ⦋1⦌)).app _ σ)
    (Fin.forall_fin_two.2
      ⟨ConcreteCategory.congr_hom (NatTrans.congr_app
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _) σ,
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _) σ⟩))

end HomotopyCategory'

end SimplicialSpace

end Canon
