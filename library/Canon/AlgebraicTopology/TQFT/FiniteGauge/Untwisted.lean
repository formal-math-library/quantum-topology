import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Basic
import Canon.AlgebraicTopology.TQFT.Morse
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
import Mathlib.MeasureTheory.Function.L2Space


open CategoryTheory MeasureTheory PrincipalBundle
open scoped ENNReal InnerProductSpace

universe u v w

noncomputable section

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

def isoClassMeasure : @Measure (_root_.Quotient (isIsomorphicSetoid C)) ⊤ :=
  letI : MeasurableSpace (_root_.Quotient (isIsomorphicSetoid C)) := ⊤
  Measure.sum fun c => isoClassMass c • Measure.dirac c

def IsoClassL2 : Type u :=
  letI : MeasurableSpace (_root_.Quotient (isIsomorphicSetoid C)) := ⊤
  Lp ℂ 2 (isoClassMeasure C)

namespace IsoClassL2

instance : NormedAddCommGroup (IsoClassL2 C) :=
  letI : MeasurableSpace (_root_.Quotient (isIsomorphicSetoid C)) := ⊤
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 2 (isoClassMeasure C)))

instance : InnerProductSpace ℂ (IsoClassL2 C) :=
  letI : MeasurableSpace (_root_.Quotient (isIsomorphicSetoid C)) := ⊤
  inferInstanceAs (InnerProductSpace ℂ (Lp ℂ 2 (isoClassMeasure C)))

instance : CompleteSpace (IsoClassL2 C) :=
  letI : MeasurableSpace (_root_.Quotient (isIsomorphicSetoid C)) := ⊤
  inferInstanceAs (CompleteSpace (Lp ℂ 2 (isoClassMeasure C)))

end IsoClassL2

end CategoryTheory

section ConjAction

variable {Γ : Type v} [Group Γ] {π : Type w} [Monoid π]

instance MonoidHom.conjActMulAction : MulAction (ConjAct Γ) (π →* Γ) where
  smul g ρ := (MulDistribMulAction.toMonoidHom Γ g).comp ρ
  one_smul ρ := MonoidHom.ext fun x => one_smul (ConjAct Γ) (ρ x)
  mul_smul g h ρ := MonoidHom.ext fun x => mul_smul g h (ρ x)

end ConjAction

namespace DijkgraafWitten

section Representations

variable (Γ : Type v) [Group Γ]

abbrev RepresentationStateSpace (Y : Type u) [TopologicalSpace Y] (y : Y) : Type _ :=
  IsoClassL2 (ActionCategory (ConjAct Γ) (FundamentalGroup.Concat Y y →* Γ))

end Representations

variable (Γ : Type v) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

def relPartitionFunction {X : Type u} [TopologicalSpace X] (S : Set X) (Q : Bun Γ S) : ℝ≥0∞ :=
  ∑' c : Quotient (isIsomorphicSetoid (BunRel Γ S Q)), isoClassMass c

variable {Γ}

def twistedRelPartitionFunction {X : Type u} [TopologicalSpace X] {S : Set X}
    (L : Bun Γ S ⥤ MetrizedLine.{w})
    (e : ∀ P : Bun Γ X, L.obj ((restrictFunctor (F := Γ) S).core.obj P)) (Q : Bun Γ S) :
    L.obj Q :=
  ∑' c : Quotient (isIsomorphicSetoid (BunRel Γ S Q)), ((isoClassMass c).toReal : ℂ) •
    (show L.obj _ ≃ₗᵢ[ℂ] L.obj Q from L.map c.out.hom) (e c.out.left)

def naturalTwistedRelPartitionFunction {X : Type u} [TopologicalSpace X] {S : Set X}
    (L : Bun Γ S ⥤ MetrizedLine.{w})
    (e : ∀ P : Bun Γ X, L.obj ((restrictFunctor (F := Γ) S).core.obj P))
    (_hnat : ∀ (P P' : Bun Γ X) (φ : P ⟶ P'),
      (show L.obj _ ≃ₗᵢ[ℂ] L.obj _ from L.map ((restrictFunctor (F := Γ) S).core.map φ)) (e P) =
        e P')
    (_hnorm : ∀ P, ‖e P‖ = 1) (Q : Bun Γ S) : L.obj Q :=
  twistedRelPartitionFunction L e Q

end DijkgraafWitten
