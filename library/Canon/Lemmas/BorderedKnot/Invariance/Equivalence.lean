/-
Cones and null homotopies of bimodules, and equivalence of products of rows.
-/
import Canon.BorderedKnot.Complex
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Equivalence of bimodules through a null homotopy of a cone

A family of operations `F` from `P` to `Q` has a cone on the generators of both.  A family `H` is
a null homotopy of the cone exactly when three copies of the cone, joined by two identities and
by `H`, form a bimodule again: the relation from the first copy to the last says that the
differential of `H` is the identity.  In this form equivalences go through box products by the
laws of box products.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DAOperations.coneOf`, `BorderedKnot.DAOperations.threeCopies`: the two carriers.
* `BorderedKnot.DAOperations.IsEquivalentAlong`: an equivalence graded by a one-manifold.
* `BorderedKnot.DAOperations.IsRelabelledTo`: the same bimodule with renamed generators.
* `BorderedKnot.PartialProduct.EquivalentAlong`: equivalence of products of rows.
-/

namespace BorderedKnot

open SliceAlgebra

namespace DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The generators of `P`, one Maslov degree higher, and of `Q`, with the operations of both and
`F` from the first to the second. -/
noncomputable def coneOf (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (F : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := P.Gen ⊕ Q.Gen
  fintype := inferInstance
  left := Sum.elim P.left Q.left
  right := Sum.elim P.right Q.right
  maslov := Sum.elim (fun x => P.maslov x + 1) Q.maslov
  alexander := Sum.elim P.alexander Q.alexander
  op g as h :=
    match g, h with
    | .inl x, .inl y => P.op x as y
    | .inl x, .inr y => F x as y
    | .inr x, .inr y => Q.op x as y
    | .inr _, .inl _ => 0

open Classical in
/-- Three copies of `C`, each one Maslov degree above the next, with an identity from each to the
next and `H` from the first to the last. -/
noncomputable def threeCopies (C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (H : C.Gen → List (PureElement m₁ k₁ S₁) → C.Gen → SliceAlgebra m₂ k₂ S₂) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := C.Gen × Fin 3
  fintype := inferInstance
  left g := C.left g.1
  right g := C.right g.1
  maslov g := C.maslov g.1 + (2 - ((g.2 : ℕ) : ℤ))
  alexander g := C.alexander g.1
  op g as h :=
    if g.2 = h.2 then C.op g.1 as h.1
    else if (g.2 : ℕ) + 1 = h.2 then
      if as = [] ∧ g.1 = h.1 then basisElem (PureElement.idem (C.left g.1)) else 0
    else if g.2 = 0 ∧ h.2 = 2 then H g.1 as h.1
    else 0

/-- There is a map from `P` to `Q` whose cone has a null homotopy, the whole graded by the
one-manifold of the matching `W`. -/
def IsEquivalentAlong (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  ∃ F H, (threeCopies (coneOf P Q F) H).IsDABimodule ∧
    (threeCopies (coneOf P Q F) H).IsGradedBy W

/-- The generators correspond, with equal states, gradings and operations. -/
structure IsRelabelling (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (e : P.Gen ≃ Q.Gen) : Prop where
  left : ∀ g, Q.left (e g) = P.left g
  right : ∀ g, Q.right (e g) = P.right g
  maslov : ∀ g, Q.maslov (e g) = P.maslov g
  alexander : ∀ g, Q.alexander (e g) = P.alexander g
  op : ∀ g as h, Q.op (e g) as (e h) = P.op g as h

/-- The two bimodules differ only in the names of their generators. -/
def IsRelabelledTo (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  ∃ e, IsRelabelling P Q e

/-- Equivalence of type D structures graded by the pairing `f`: a chain of null homotopic cones
and renamings, either way round. -/
def IsEquivalentD {m k : ℕ} {S : Finset ℕ} (f : ℕ → ℕ) :
    DAOperations m k S 0 0 ∅ → DAOperations m k S 0 0 ∅ → Prop :=
  Relation.EqvGen fun P Q => P.IsEquivalentAlong (Sum.map f id) Q ∨ P.IsRelabelledTo Q

variable {C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {H : C.Gen → List (PureElement m₁ k₁ S₁) → C.Gen → SliceAlgebra m₂ k₂ S₂}

/-- The operations within one copy. -/
theorem threeCopies_op_self (x y : C.Gen) (as : List (PureElement m₁ k₁ S₁)) (i : Fin 3) :
    (threeCopies C H).op (x, i) as (y, i) = C.op x as y :=
  if_pos rfl

/-- The operations from the first copy to the last. -/
theorem threeCopies_op_far (x y : C.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    (threeCopies C H).op (x, 0) as (y, 2) = H x as y := by
  simp [threeCopies]

/-- No operation goes back to an earlier copy. -/
theorem threeCopies_op_back {g h : (threeCopies C H).Gen} (hlt : (h.2 : ℕ) < g.2)
    (as : List (PureElement m₁ k₁ S₁)) : (threeCopies C H).op g as h = 0 := by
  have h1 : g.2 ≠ h.2 := fun e => by rw [e] at hlt; omega
  have h2 : ¬ (g.2 = 0 ∧ h.2 = 2) := fun e => by rw [e.1, e.2] at hlt; simp at hlt
  exact (if_neg h1).trans ((if_neg (by omega)).trans (if_neg h2))

open Classical in
/-- The operations from a copy to the next are identities. -/
theorem threeCopies_op_next {g h : (threeCopies C H).Gen} (hgh : (g.2 : ℕ) + 1 = h.2)
    (as : List (PureElement m₁ k₁ S₁)) :
    (threeCopies C H).op g as h =
      if as = [] ∧ g.1 = h.1 then basisElem (PureElement.idem (C.left g.1)) else 0 := by
  have h1 : g.2 ≠ h.2 := fun e => by rw [e] at hgh; omega
  exact (if_neg h1).trans (if_pos hgh)

end DAOperations

/-- Two products of rows on the same line, with equivalent type D structures. -/
inductive PartialProduct.EquivalentAlong (f : ℕ → ℕ) : PartialProduct → PartialProduct → Prop
  /-- equivalent structures on one line -/
  | mk {m k : ℕ} {S : Finset ℕ} (X Y : DAOperations m k S 0 0 ∅) (cX : X.Gen → List Corner)
      (cY : Y.Gen → List Corner) (dX dY : Prop) (h : DAOperations.IsEquivalentD f X Y)
      {lX : ∀ g g', (cX g).length = (cX g').length} {tX : IsIteratedProduct X cX dX}
      {lY : ∀ g g', (cY g).length = (cY g').length} {tY : IsIteratedProduct Y cY dY} :
      PartialProduct.EquivalentAlong f ⟨m, k, S, X, cX, dX, lX, tX⟩
        ⟨m, k, S, Y, cY, dY, lY, tY⟩

/-- A product of rows whose type D structure is equivalent to the given one on its line. -/
inductive PartialProduct.EquivalentTo (f : ℕ → ℕ) :
    PartialProduct → {m k : ℕ} → {S : Finset ℕ} → DAOperations m k S 0 0 ∅ → Prop
  /-- equivalent structures on one line -/
  | mk {m k : ℕ} {S : Finset ℕ} (X Y : DAOperations m k S 0 0 ∅) (cX : X.Gen → List Corner)
      (dX : Prop) (h : DAOperations.IsEquivalentD f X Y)
      {lX : ∀ g g', (cX g).length = (cX g').length} {tX : IsIteratedProduct X cX dX} :
      PartialProduct.EquivalentTo f ⟨m, k, S, X, cX, dX, lX, tX⟩ Y

/-- An equivalent structure may be replaced by an equivalent one. -/
theorem PartialProduct.EquivalentTo.trans {f : ℕ → ℕ} {A : PartialProduct} {m k : ℕ}
    {S : Finset ℕ} {Y Z : DAOperations m k S 0 0 ∅} (h : PartialProduct.EquivalentTo f A Y)
    (h' : DAOperations.IsEquivalentD f Y Z) : PartialProduct.EquivalentTo f A Z := by
  cases h with
  | mk X Y cX dX h => exact .mk X Z cX dX (Relation.EqvGen.trans _ _ _ h h')

/-- Two products of rows equivalent to one structure are equivalent. -/
theorem PartialProduct.EquivalentTo.along {f : ℕ → ℕ} {A B : PartialProduct} {m k : ℕ}
    {S : Finset ℕ} {Y : DAOperations m k S 0 0 ∅} (h : PartialProduct.EquivalentTo f A Y)
    (h' : PartialProduct.EquivalentTo f B Y) : PartialProduct.EquivalentAlong f A B := by
  cases h with
  | mk X Y cX dX h =>
    cases h' with
    | mk Z _ cZ dZ h' =>
      exact .mk X Z cX cZ dX dZ (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h'))

namespace PartialProduct.EquivalentAlong

variable {f : ℕ → ℕ} {A B C : PartialProduct}

/-- Equivalence is reflexive. -/
theorem refl (f : ℕ → ℕ) (A : PartialProduct) : EquivalentAlong f A A :=
  mk A.module A.module A.corners A.corners A.defined A.defined (Relation.EqvGen.refl _)

/-- Equivalence is symmetric. -/
theorem symm (h : EquivalentAlong f A B) : EquivalentAlong f B A := by
  cases h with
  | mk X Y cX cY dX dY h => exact mk Y X cY cX dY dX (Relation.EqvGen.symm _ _ h)

/-- Equivalence is transitive. -/
theorem trans (h : EquivalentAlong f A B) (h' : EquivalentAlong f B C) :
    EquivalentAlong f A C := by
  cases h with
  | mk X Y cX cY dX dY h =>
    cases h' with
    | mk _ Z _ cZ _ dZ h' => exact mk X Z cX cZ dX dZ (Relation.EqvGen.trans _ _ _ h h')

end PartialProduct.EquivalentAlong

end BorderedKnot
