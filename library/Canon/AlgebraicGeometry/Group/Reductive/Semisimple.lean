import Canon.AlgebraicGeometry.Group.Unipotent
import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover
import Mathlib.AlgebraicGeometry.Group.Affine

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGroup

variable {K : Type u} [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

def IsSemisimple (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  AffineGroupScheme.IsSmooth G ∧
    ∀ N : AffineGroupScheme.SmoothConnectedNormalSubgroup
        (AffineGroupScheme.restrictBase (AlgebraicClosure K) G),
      AffineGroupScheme.IsSolvable N.group → ∀ R, (N.ι.app R).hom.range = ⊥

def IsPseudoSemisimple (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  AffineGroupScheme.IsSmooth G ∧ AffineGroupScheme.IsConnected G ∧
    (∀ N : AffineGroupScheme.SmoothConnectedNormalSubgroup G,
      AffineGroupScheme.IsSolvable N.group → ∀ R, (N.ι.app R).hom.range = ⊥) ∧
    commutator (G.obj K̄) = ⊤

def IsSimplyConnected (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  IsSemisimple G ∧ AffineGroupScheme.IsConnected G ∧
    ∀ (H : CommAlgCat.{u} K ⥤ GrpCat.{u}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
      (φ : H ⟶ G), AffineGroupScheme.IsSmooth H → AffineGroupScheme.IsConnected H →
      AffineGroupScheme.IsCentralIsogeny φ → IsIso φ

end AlgebraicGroup

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

def pointsFunctor (G : Over (Spec (.of k))) [GrpObj G] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (algSpec (.of k)).rightOp ⋙ yonedaGrpObj G

end AlgebraicGeometry.GroupScheme
