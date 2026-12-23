/-
The signature of the 2-handlebody presented by a diagram of a Kirby tangle.
-/
import Canon.Kirby.TangleCategory
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of a Kirby diagram

The second real homology of the 2-handlebody of a Kirby tangle consists of the real combinations of
the closed undotted components whose linking with every dotted unknot vanishes; its intersection
form is given there by the linking numbers, the self-linking of a component being its framing.
On a sliced diagram this is read piece by piece: a combination gives every piece of strand a
charge, counted upwards, constant along each component and vanishing on the open arcs, and each
crossing contributes, with sign, the product of the charges of the two bundles crossing there.

## Main definitions

* `Kirby.KirbyDiagram.chargeSpace D`: the charges on the pieces of the diagram `D` that are
  constant along components and sum to zero through every dotted unknot.
* `Kirby.KirbyDiagram.linkingForm D`: the signed products of charges at the crossings of `D`.
* `Kirby.KirbyDiagram.signature D`: the signature of this form on the charges vanishing at the
  ends, that is, the signature of the 2-handlebody.
-/

noncomputable section

namespace Kirby.KirbyDiagram

/-- The pieces of strand that carry the charges of a diagram. -/
def Piece : {a b : ℕ} → KirbyDiagram a b → Type
  | _, _, KirbyDiagram.id a => Fin a
  | _, _, comp f g => Piece f ⊕ Piece g
  | _, _, tensor f g => Piece f ⊕ Piece g
  | _, _, crossing a b => Fin (a + b)
  | _, _, crossingInv a b => Fin (b + a)
  | _, _, cup => Unit
  | _, _, cap => Unit
  | _, _, ring n => Fin n

/-- A diagram has finitely many pieces. -/
instance instFinitePiece : {a b : ℕ} → (D : KirbyDiagram a b) → Finite (Piece D)
  | _, _, KirbyDiagram.id a => inferInstanceAs (Finite (Fin a))
  | _, _, comp f g =>
    have := instFinitePiece f; have := instFinitePiece g
    inferInstanceAs (Finite (Piece f ⊕ Piece g))
  | _, _, tensor f g =>
    have := instFinitePiece f; have := instFinitePiece g
    inferInstanceAs (Finite (Piece f ⊕ Piece g))
  | _, _, crossing a b => inferInstanceAs (Finite (Fin (a + b)))
  | _, _, crossingInv a b => inferInstanceAs (Finite (Fin (b + a)))
  | _, _, cup => inferInstanceAs (Finite Unit)
  | _, _, cap => inferInstanceAs (Finite Unit)
  | _, _, ring n => inferInstanceAs (Finite (Fin n))

/-- The exchange of a row of `a + b` places into one of `b + a` places. -/
def exchange (a b : ℕ) : (Fin (a + b) → ℝ) →ₗ[ℝ] (Fin (b + a) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.addCases (Fin.natAdd a) (Fin.castAdd b))

/-- Two rows of values side by side. -/
def beside {V : Type*} [AddCommGroup V] [Module ℝ V] {a c : ℕ} (f : V →ₗ[ℝ] (Fin a → ℝ))
    (g : V →ₗ[ℝ] (Fin c → ℝ)) : V →ₗ[ℝ] (Fin (a + c) → ℝ) :=
  LinearMap.pi (Fin.addCases (fun i => LinearMap.proj i ∘ₗ f) fun j => LinearMap.proj j ∘ₗ g)

/-- The charges on the bottom ends, counted upwards. -/
def bottomCharge : {a b : ℕ} → (D : KirbyDiagram a b) → (Piece D → ℝ) →ₗ[ℝ] (Fin a → ℝ)
  | _, _, KirbyDiagram.id _ => LinearMap.id
  | _, _, comp f g => bottomCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g)
  | _, _, tensor f g =>
    beside (bottomCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
      (bottomCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
  | _, _, crossing _ _ => LinearMap.id
  | _, _, crossingInv _ _ => LinearMap.id
  | _, _, cup => 0
  | _, _, cap => LinearMap.pi ![LinearMap.proj (), -LinearMap.proj ()]
  | _, _, ring _ => LinearMap.id

/-- The charges on the top ends, counted upwards. -/
def topCharge : {a b : ℕ} → (D : KirbyDiagram a b) → (Piece D → ℝ) →ₗ[ℝ] (Fin b → ℝ)
  | _, _, KirbyDiagram.id _ => LinearMap.id
  | _, _, comp f g => topCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g)
  | _, _, tensor f g =>
    beside (topCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
      (topCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
  | _, _, crossing a b => exchange a b
  | _, _, crossingInv a b => exchange b a
  | _, _, cup => LinearMap.pi ![LinearMap.proj (), -LinearMap.proj ()]
  | _, _, cap => 0
  | _, _, ring _ => LinearMap.id

/-- The charges that are constant along the components and whose sum through the disk of each
dotted unknot vanishes. -/
def chargeSpace : {a b : ℕ} → (D : KirbyDiagram a b) → Submodule ℝ (Piece D → ℝ)
  | _, _, KirbyDiagram.id _ => ⊤
  | _, _, comp f g =>
    (chargeSpace f).comap (LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g)) ⊓
      (chargeSpace g).comap (LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g)) ⊓
      LinearMap.eqLocus (topCharge f ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl)
        (bottomCharge g ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr)
  | _, _, tensor f g =>
    (chargeSpace f).comap (LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g)) ⊓
      (chargeSpace g).comap (LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
  | _, _, crossing _ _ => ⊤
  | _, _, crossingInv _ _ => ⊤
  | _, _, cup => ⊤
  | _, _, cap => ⊤
  | _, _, ring n => LinearMap.ker (∑ i : Fin n, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ))

/-- The sum over the crossings of the product of the charges of the upper and of the lower
bundle, with the sign of the crossing: positive when the upper bundle runs from the bottom left to
the top right.  On closed components its symmetrization is the linking matrix, doubled. -/
def linkingBilin : {a b : ℕ} → (D : KirbyDiagram a b) → LinearMap.BilinForm ℝ (Piece D → ℝ)
  | _, _, KirbyDiagram.id _ => 0
  | _, _, comp f g =>
    (linkingBilin f).compl₁₂ (LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
        (LinearMap.funLeft ℝ ℝ Sum.inl) +
      (linkingBilin g).compl₁₂ (LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
        (LinearMap.funLeft ℝ ℝ Sum.inr)
  | _, _, tensor f g =>
    (linkingBilin f).compl₁₂ (LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
        (LinearMap.funLeft ℝ ℝ Sum.inl) +
      (linkingBilin g).compl₁₂ (LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
        (LinearMap.funLeft ℝ ℝ Sum.inr)
  | _, _, crossing a b =>
    (∑ i : Fin a, (LinearMap.proj (Fin.castAdd b i) : (Fin (a + b) → ℝ) →ₗ[ℝ] ℝ)).smulRight
      (∑ j : Fin b, (LinearMap.proj (Fin.natAdd a j) : (Fin (a + b) → ℝ) →ₗ[ℝ] ℝ))
  | _, _, crossingInv a b =>
    -(∑ i : Fin a, (LinearMap.proj (Fin.natAdd b i) : (Fin (b + a) → ℝ) →ₗ[ℝ] ℝ)).smulRight
      (∑ j : Fin b, (LinearMap.proj (Fin.castAdd a j) : (Fin (b + a) → ℝ) →ₗ[ℝ] ℝ))
  | _, _, cup => 0
  | _, _, cap => 0
  | _, _, ring _ => 0

/-- The self-linking of a charge, the quadratic form of the linking pairing. -/
def linkingForm {a b : ℕ} (D : KirbyDiagram a b) : QuadraticForm ℝ (Piece D → ℝ) :=
  (linkingBilin D).toQuadraticMap

/-- The charges of the closed components: those of the charge space vanishing at all ends. -/
def cycleSpace {a b : ℕ} (D : KirbyDiagram a b) : Submodule ℝ (Piece D → ℝ) :=
  chargeSpace D ⊓ LinearMap.ker (bottomCharge D) ⊓ LinearMap.ker (topCharge D)

/-- The signature of the 4-dimensional 2-handlebody presented by a Kirby diagram: the signature of
the intersection form on the second homology of this 4-manifold.
`Kirby.KirbyDiagram.exists_signature_eq_sigPos_sub_sigNeg` proves this for every 4-manifold built of
1-handles and 2-handles as the diagram says.  On the diagram it is the signature of the linking form
on the real combinations of the closed undotted components that have linking zero with every dotted
unknot.

See more: bbrp-algebraic-presentation-4 p.41
See more: bbrp-algebraic-presentation-4 p.37
Convention: homology is computed by the handles: closed undotted components are 2-handles, dotted unknots 1-handles, open arcs halves of handles cancelling those of the ends, so they get coefficient zero; crossings are signed with strands oriented upwards, which gives linking numbers and blackboard framings. -/
def signature {a b : ℕ} (D : KirbyDiagram a b) : ℤ :=
  (sigPos ((linkingForm D).restrict (cycleSpace D)) : ℤ) -
    (sigNeg ((linkingForm D).restrict (cycleSpace D)) : ℤ)

end Kirby.KirbyDiagram

end
