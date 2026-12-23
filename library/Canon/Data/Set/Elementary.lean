import Mathlib.Data.Setoid.Partition
import Mathlib.Data.EReal.Operations

open scoped Function

namespace Set

variable {α ι : Type*}

def IsIndexedPartition (S : Set α) (s : ι → Set α) : Prop :=
  (∀ i : ι, (s i).Nonempty) ∧ Pairwise (Disjoint on s) ∧ ⋃ i : ι, s i = S

end Set

def FiniteSequence (α : Type*) (m n : ℤ) : Type _ :=
  Set.Icc m n → α

def InfiniteSequence (α : Type*) (m : ℤ) : Type _ :=
  Set.Ici m → α

namespace EReal

def AddDefined (x y : EReal) : Prop :=
  ¬(x = ⊤ ∧ y = ⊥) ∧ ¬(x = ⊥ ∧ y = ⊤)

def SubDefined (x y : EReal) : Prop :=
  AddDefined x (-y)

def MulDefined (x y : EReal) : Prop :=
  ¬(x = 0 ∧ (y = ⊤ ∨ y = ⊥)) ∧ ¬((x = ⊤ ∨ x = ⊥) ∧ y = 0)

end EReal

namespace Setoid

variable {α : Type*}

def eqvClass (r : Setoid α) (a : α) : Set α :=
  {x | r x a}

def IsRepresentative (r : Setoid α) (C : Set α) (x : α) : Prop :=
  C ∈ r.classes ∧ x ∈ C

@[simp]
theorem mem_eqvClass (r : Setoid α) (a x : α) : x ∈ r.eqvClass a ↔ r x a :=
  Iff.rfl

end Setoid
