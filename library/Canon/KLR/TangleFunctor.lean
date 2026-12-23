/-
The functor of a sliced tangle diagram between the derived categories of tensor product algebras,
after Webster, Knot invariants and higher representation theory, §8.
-/
import Canon.KLR.BraidingFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Categories and pieces for sliced tangle diagrams

A tangle diagram with one crossing, cup or cap at each height is the list of its pieces from the
bottom. The categories are the bounded above derived categories of modules graded by the complex
numbers.

## Main definitions

* `KLR.TangleFunctor.Cat D Q lam`: the product over all blocks of the bounded above derived
  categories of the graded modules over `T^lam`.
* `KLR.TangleFunctor.CupCapFunctors D Q dual`: functors for the cups and caps.
* `KLR.TangleFunctor.Piece`: a crossing, cup or cap.

## See more

* B. Webster, *Knot invariants and higher representation theory*, §8.
-/

universe u v w

open CategoryTheory

namespace KLR

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} {k : Type v} [Field k] (D : QuantumGroup.CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (KLRAlgebra.IsHomogeneous D.pairing Q)]

namespace TangleFunctor

/-- The bounded above derived category of the complex-graded right modules over `T^lam`, block by
block. -/
abbrev Cat {n : ℕ} (lam : Fin n → I → ℕ) : Type (max u v + 1) :=
  ∀ ν : Multiset I, DerivedCategory.Minus (ComplexGradedModules D Q lam ν)

/-- The labels with the pair `a, dual a` inserted from the place `j`. -/
def insertPair {n : ℕ} (dual : (I → ℕ) → I → ℕ) (j : Fin (n + 1)) (a : I → ℕ)
    (lam : Fin n → I → ℕ) : Fin (n + 2) → I → ℕ :=
  Fin.insertNth j.castSucc a (Fin.insertNth j (dual a) lam)

/-- Functors for the cups and caps: for each place, first label and sense (`true` for clockwise)
one across a cup and one across a cap. -/
structure CupCapFunctors (dual : (I → ℕ) → I → ℕ) where
  /-- The functor of a cup. -/
  cup {n : ℕ} (lam : Fin n → I → ℕ) (j : Fin (n + 1)) (a : I → ℕ) (clockwise : Bool) :
    Cat D Q lam ⥤ Cat D Q (insertPair dual j a lam)
  /-- The functor of a cap. -/
  cap {n : ℕ} (lam : Fin n → I → ℕ) (j : Fin (n + 1)) (a : I → ℕ) (clockwise : Bool) :
    Cat D Q (insertPair dual j a lam) ⥤ Cat D Q lam

/-- An elementary piece: a crossing of the strands `i` and `i + 1`, or a cup or cap at the
place `j` with first label `a`. -/
inductive Piece (I : Type u) where
  | cross (i : ℕ) (positive : Bool)
  | cup (j : ℕ) (clockwise : Bool) (a : I → ℕ)
  | cap (j : ℕ) (clockwise : Bool) (a : I → ℕ)

variable {D} [Fintype I] {H : Type w} [AddCommGroup H] [Module ℂ H]
  {Rz : QuantumGroup.Realization D H} (B₀ : Rz.InvariantForm)
  (L : {L : (I → ℕ) → Module.Dual ℂ H // ∀ a i, L a (Rz.coroot i) = a i})

/-- A functor is, block by block, the braiding functor of the permutation `w`, the red strand
with the label `a` having the weight `L a`. -/
def IsBraiding {n : ℕ} (lam : Fin n → I → ℕ) (w : Equiv.Perm (Fin n))
    (B : Cat D Q lam ⥤ Cat D Q (lam ∘ ⇑w⁻¹)) : Prop :=
  ∀ ν, Nonempty (B ⋙ Pi.eval _ ν ≅ Pi.eval _ ν ⋙
    (BraidingBimodule.gradedBimodule B₀ Q lam ⟨fun m => L.1 (lam m), fun m => L.2 (lam m)⟩ w
      ν).tensor.leftDerivedMinus)

end TangleFunctor

open TangleFunctor

variable {D} [Fintype I] {H : Type w} [AddCommGroup H] [Module ℂ H]
  {Rz : QuantumGroup.Realization D H} (B₀ : Rz.InvariantForm)
  (L : {L : (I → ℕ) → Module.Dual ℂ H // ∀ a i, L a (Rz.coroot i) = a i})

end KLR
