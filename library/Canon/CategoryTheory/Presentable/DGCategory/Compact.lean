import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.CategoryTheory.Presentable.DGCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Op


open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

def IsZeroObject.{u} (X : SSet.{u}) (z : X _⦋0⦌) : Prop :=
  IsHomInitial X z ∧ ∀ w : X _⦋0⦌, trivialFibrations (toUnit (homSpace X w z))

def IsSuspension.{u} (X : SSet.{u}) (x y : X _⦋0⦌) : Prop :=
  ∃ (p : (Λ[2, 0] : SSet.{u}) ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    p.app _ (horn.const 0 0 0 _) = x ∧ IsZeroObject X (p.app _ (horn.const 0 0 1 _)) ∧
      IsZeroObject X (p.app _ (horn.const 0 0 2 _)) ∧ IsColimitCocone c ∧ coconeApex c = y

def IsLoop.{u} (X : SSet.{u}) (x y : X _⦋0⦌) : Prop :=
  IsSuspension X.op (opObjEquiv.symm x) (opObjEquiv.symm y)

def IsExact.{u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  IsLeftExact F

def IsCompactObject.{w, u} {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  IsCardinalCompact.{w} Cardinal.aleph0 x

def compactObjects.{w, u} (X : SSet.{u}) : X.Subcomplex :=
  fullSubcomplex X IsCompactObject.{w}

def IsCompactlyGenerated.{w, u} (X : SSet.{u}) : Prop :=
  IsStable X ∧ IsCocomplete.{w} X ∧
    ∃ S : Set (X _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCompactObject.{w} s) ∧
      ∀ c : X _⦋0⦌, (∀ s ∈ S, ∀ t : X _⦋0⦌, Relation.ReflTransGen (IsLoop X) s t →
        trivialFibrations (toUnit (homSpace X t c))) → IsZeroObject X c

end SSet
