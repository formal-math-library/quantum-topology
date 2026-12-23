import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic


universe w v u

namespace CategoryTheory

open Limits

open MonoidalCategory

def tensorPow {D : Type u} [Category.{v} D] [MonoidalCategory D] (V : D) : ℕ → D
  | 0 => 𝟙_ D
  | n + 1 => V ⊗ tensorPow V n

def tensorPowSuccIso {D : Type u} [Category.{v} D] [MonoidalCategory D] (V : D) :
    ∀ n : ℕ, tensorPow V n ⊗ V ≅ tensorPow V (n + 1)
  | 0 => λ_ V ≪≫ (ρ_ V).symm
  | n + 1 => α_ V (tensorPow V n) V ≪≫ whiskerLeftIso V (tensorPowSuccIso V n)

abbrev PartitionDiagram (n m : ℕ) : Type := Setoid (Fin n ⊕ Fin m)

namespace PartitionDiagram

variable {n m l : ℕ}

@[instance_reducible]
def stack (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    Setoid (Fin n ⊕ Fin m ⊕ Fin l) :=
  Relation.EqvGen.setoid fun x y =>
    (∃ a b, Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) a = x ∧
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) b = y ∧ p.r a b) ∨
    ∃ a b, Sum.inr a = x ∧ Sum.inr b = y ∧ q.r a b

@[instance_reducible]
def comp (p : PartitionDiagram n m) (q : PartitionDiagram m l) : PartitionDiagram n l :=
  (p.stack q).comap (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))

noncomputable def loops (p : PartitionDiagram n m) (q : PartitionDiagram m l) : ℕ :=
  Nat.card {c : _root_.Quotient (p.stack q) //
    ∀ x, _root_.Quotient.mk _ x = c → ∃ b, x = Sum.inr (Sum.inl b)}

@[instance_reducible]
def whiskerLeft (p : PartitionDiagram n m) : PartitionDiagram (n + 1) (m + 1) :=
  Relation.EqvGen.setoid fun x y => (x = Sum.inl 0 ∧ y = Sum.inr 0) ∨
    ∃ a b, Sum.map Fin.succ Fin.succ a = x ∧ Sum.map Fin.succ Fin.succ b = y ∧ p.r a b

@[instance_reducible]
def whiskerRight (p : PartitionDiagram n m) : PartitionDiagram (n + 1) (m + 1) :=
  Relation.EqvGen.setoid fun x y => (x = Sum.inl (Fin.last n) ∧ y = Sum.inr (Fin.last m)) ∨
    ∃ a b, Sum.map Fin.castSucc Fin.castSucc a = x ∧ Sum.map Fin.castSucc Fin.castSucc b = y ∧
      p.r a b

@[instance_reducible]
def swap : PartitionDiagram 2 2 := Setoid.ker (Sum.elim id Fin.rev)

end PartitionDiagram

end CategoryTheory

namespace Matrix.GeneralLinearGroup

variable (k : Type w) [Field k]

noncomputable def exteriorTwoPowRep (n m : ℕ) :
    Representation k (GL (Fin n) k) (⋀[k]^(2 ^ m) (Fin n → k)) :=
  Representation.exteriorPower (2 ^ m) ((Units.coeHom _).comp (toLin (n := Fin n) (R := k)))

def tiltGeneratorIndices (n : ℕ) : List ℕ := n.bitIndices

end Matrix.GeneralLinearGroup
