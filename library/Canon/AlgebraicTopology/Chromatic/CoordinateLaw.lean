import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Coordinates of formal groups

A formal group over `R` is read as a functor from commutative `R`-algebras to abelian groups. A
coordinate turns it into the nilpotent elements of the algebras under a formal group law.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas

/-- Restriction of scalars along a map of commutative rings `φ : R ⟶ S`, from commutative
`S`-algebras to commutative `R`-algebras. -/
def restrictCommAlg {R S : CommRingCat.{u}} (φ : R ⟶ S) : CommAlgCat.{u} S ⥤ CommAlgCat.{u} R :=
  (commAlgCatEquivUnder S).functor ⋙ Under.map φ ⋙ (commAlgCatEquivUnder R).inverse

/-- The formal group `G` over `R`, a functor from `R`-algebras to abelian groups, has over `S` a
coordinate with the formal group law `F`: on `S`-algebras `B` it is the group `(Nil(B), +_F)`.
See more: Lurie, A survey of elliptic cohomology, Remark 1.4. -/
def HasCoordinateLaw {R S : CommRingCat.{u}} (φ : R ⟶ S) (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})
    (F : FormalGroup.FGL S) : Prop :=
  Nonempty (restrictCommAlg φ ⋙ G ⋙ forget₂ AddCommGrpCat AddGrpCat ⋙ forget₂ AddGrpCat AddMonCat ≅
    F.toFormalGroup.nilpotentPointFunctor)

end ComplementaryLemmas
