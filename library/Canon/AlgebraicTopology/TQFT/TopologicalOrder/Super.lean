import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Basic
import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RepresentationTheory.Basic

/-!
# Fermionic, time-reversal invariant and symmetry-enriched topological orders

In the lowest dimension a topological order is an algebra over a field. The file has the version for
superalgebras (`FermionicTopologicalOrder`) with the equivalence of two of them, time-reversal
symmetries of an algebra over `ℂ`, and topological orders with an action of a group
(`SymmetryEnhancedTopologicalOrder`). It also defines categories with even and odd morphisms
(`CategoryTheory.SuperCategory`).
-/

universe u v w

open CategoryTheory

namespace CategoryTheory
variable (k : Type u) [Field k] (C : Type v) [Category.{w} C] [Preadditive C] [Linear k C]

/-- A structure of even and odd morphisms on a `k`-linear category. Every space of morphisms is the
direct sum of its even and its odd part, identities are even, and the parity of a composite is the
sum of the parities. -/
structure SuperCategory where
  /-- The morphisms of a given parity. -/
  parity : ∀ X Y : C, ZMod 2 → Submodule k (X ⟶ Y)
  isInternal : ∀ X Y : C, DirectSum.IsInternal (parity X Y)
  id_mem : ∀ X : C, 𝟙 X ∈ parity X X 0
  comp_mem : ∀ {X Y Z : C} {i j : ZMod 2} {f : X ⟶ Y} {g : Y ⟶ Z},
    f ∈ parity X Y i → g ∈ parity Y Z j → f ≫ g ∈ parity X Z (i + j)

variable {k C}

/-- A parity shift of an object `X`: an object with an odd isomorphism from `X`. -/
structure SuperCategory.ParityShift (S : SuperCategory k C) (X : C) where
  /-- The shifted object. -/
  obj : C
  /-- The odd isomorphism from `X` to the shifted object. -/
  iso : X ≅ obj
  iso_hom_mem : iso.hom ∈ S.parity X obj 1

end CategoryTheory

namespace Algebra
variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The element `z` of parity `i` commutes with every homogeneous element `a` up to the sign given
by the two parities. -/
def IsSupercentral (i : ZMod 2) (z : A) : Prop :=
  z ∈ 𝒜 i ∧ ∀ (j : ZMod 2), ∀ a ∈ 𝒜 j, z * a = ((-1 : k) ^ (i.val * j.val)) • (a * z)

/-- The supercentral elements of the algebra are the elements of the ground field `k`, which embeds
into the algebra. -/
def HasTrivialSupercenter : Prop :=
  Function.Injective (algebraMap k A) ∧
    ∀ (i : ZMod 2) (z : A), IsSupercentral 𝒜 i z → z ∈ Set.range (algebraMap k A)

variable (k) in
/-- The superalgebra is separable as an ungraded algebra and its supercentre is `k`. -/
def IsFermionicTopologicalOrder : Prop :=
  IsMultifusion k A ∧ HasTrivialSupercenter 𝒜

end Algebra

/-- A fermionic topological order in one spacetime dimension: a superalgebra over `k` that is
separable as an ungraded algebra and whose supercentre is `k`.

This is the lowest case, `n = 0`, alone. For `n ≥ 1` a fermionic order is a multifusion
`n`-category enriched in super vector spaces, of which the structure says nothing. It is meant for
`k = ℂ`: over a field of characteristic two every Koszul sign is `1`, and supercentral means no
more than homogeneous and central. -/
structure FermionicTopologicalOrder (k : Type u) [Field k] where
  /-- The algebra. -/
  carrier : Type v
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The even and the odd elements. -/
  grading : ZMod 2 → Submodule k carrier
  [gradedAlgebra : GradedAlgebra grading]
  isFermionicTopologicalOrder : Algebra.IsFermionicTopologicalOrder k grading
attribute [instance] FermionicTopologicalOrder.ring FermionicTopologicalOrder.algebra
  FermionicTopologicalOrder.gradedAlgebra

namespace FermionicTopologicalOrder
variable {k : Type u} [Field k]

/-- Two fermionic topological orders are equivalent if matrix algebras of positive size over them,
with parities on the rows, are isomorphic by a map that preserves parity. -/
def IsSuperBrauerEquivalent (A B : FermionicTopologicalOrder.{u, v} k) : Prop :=
  ∃ (n m : ℕ) (ε : Fin n → ZMod 2) (δ : Fin m → ZMod 2)
    (e : Matrix (Fin n) (Fin n) A.carrier ≃ₐ[k] Matrix (Fin m) (Fin m) B.carrier),
    n ≠ 0 ∧ m ≠ 0 ∧ ∀ (d : ZMod 2) (M : Matrix (Fin n) (Fin n) A.carrier),
      (∀ i j, M i j ∈ A.grading (d + ε i + ε j)) → ∀ i j, e M i j ∈ B.grading (d + δ i + δ j)

end FermionicTopologicalOrder

/-- A time-reversal symmetry of an algebra over `ℂ`: a conjugate-linear ring automorphism that is
its own inverse. -/
structure TimeReversalSymmetry (A : Type v) [Ring A] [Algebra ℂ A] where
  /-- The automorphism. -/
  toRingEquiv : A ≃+* A
  map_smul : ∀ (c : ℂ) (a : A), toRingEquiv (c • a) = starRingEnd ℂ c • toRingEquiv a
  involutive : ∀ a : A, toRingEquiv (toRingEquiv a) = a

/-- The elements that a time-reversal symmetry fixes, a real subalgebra. -/
def TimeReversalSymmetry.realForm {A : Type v} [Ring A] [Algebra ℂ A]
    (σ : TimeReversalSymmetry A) : Subalgebra ℝ A where
  carrier := {a | σ.toRingEquiv a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb]
  algebraMap_mem' r := by
    change σ.toRingEquiv (algebraMap ℂ A (r : ℂ)) = algebraMap ℂ A (r : ℂ)
    simp only [Algebra.algebraMap_eq_smul_one, σ.map_smul, map_one, Complex.conj_ofReal]

/-- A topological order with an action of a group `G` by automorphisms of its algebra. -/
structure SymmetryEnhancedTopologicalOrder (k : Type u) [Field k] (G : Type w) [Group G]
    extends TopologicalOrder.{u, v} k where
  /-- The action of the group. -/
  action : G →* (carrier ≃ₐ[k] carrier)

/-- The algebra with its action is the algebra of endomorphisms of a representation of `G`, on which
`G` acts by conjugation. -/
def SymmetryEnhancedTopologicalOrder.IsAbsolute {k : Type u} [Field k] {G : Type w} [Group G]
    (T : SymmetryEnhancedTopologicalOrder.{u, v, w} k G) : Prop :=
  ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V) (ρ : Representation k G V)
    (e : T.carrier ≃ₐ[k] Module.End k V), ∀ g a, e (T.action g a) = ρ g * e a * ρ g⁻¹
