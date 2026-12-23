import Canon.Logic.Relation.Rewriting
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Span.Defs

structure LinearReductionRule (R V : Type*) [Zero R] where
  lhs : V
  rhs : V →₀ R

namespace LinearReductionRule

variable {R V I : Type*} [Ring R]

def Rewrites (S : LinearReductionRule R V) (X Y : V →₀ R) : Prop :=
  X S.lhs ≠ 0 ∧ Y = X.erase S.lhs + X S.lhs • S.rhs

def Reduces (S : I → LinearReductionRule R V) (X Y : V →₀ R) : Prop :=
  ∃ i, (S i).Rewrites X Y

noncomputable def submodule (S : I → LinearReductionRule R V) : Submodule R (V →₀ R) :=
  Submodule.span R {Z | ∃ X Y, Reduces S X Y ∧ X - Y = Z}

def Equivalent (S : I → LinearReductionRule R V) (X₁ X₂ : V →₀ R) : Prop :=
  X₁ - X₂ ∈ submodule S

def Confluent (S : I → LinearReductionRule R V) : Prop :=
  ∀ X₁ X₂, Equivalent S X₁ X₂ → Relation.Join (Relation.ReflTransGen (Reduces S)) X₁ X₂

def LocallyConfluent (S : I → LinearReductionRule R V) : Prop :=
  Relation.LocallyConfluent (Reduces S)

def LocallyConfluentOnBasis (S : I → LinearReductionRule R V) : Prop :=
  ∀ v Y₁ Y₂, Reduces S (Finsupp.single v 1) Y₁ → Reduces S (Finsupp.single v 1) Y₂ →
    Relation.Join (Relation.ReflTransGen (Reduces S)) Y₁ Y₂

end LinearReductionRule
