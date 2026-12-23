/-
The degree of Khovanov–Lauda diagrams and the grading of the free 2-category `Ũ`.
-/
import Canon.Bicategory.Presented.Graded
import Canon.KacMoody.TwoCategory
import Canon.QuantumGroup.CartanDatum

/-!
# The degree of Khovanov–Lauda diagrams

Fix a Cartan datum with Cartan matrix `a` and symmetrizers `d_i`, an abelian group `X` of
weights with simple roots `α_i` and simple coroots `h_i`, and a commutative ring `k`. The free
version `Ũ` of the 2-category of Khovanov, Lauda and Rouquier (Webster, *Knot invariants and
higher representation theory*, 2.1) has the weights as objects, the words in the letters
`E_i = (1, i)` and `F_i = (-1, i)` as 1-morphisms, and the `k`-linear combinations of
Khovanov–Lauda diagrams as 2-morphisms. Here it is `KacMoody.UTilde k α`, the 2-category
presented by the elementary diagrams `KacMoody.KLPiece` without relations: dots on a strand of
either orientation, crossings of two strands each of which may point up or down, cups and caps.
A diagram is a vertical composite of elementary diagrams with identity strands on both sides, up
to the interchange law. `KLR.UTilde` is the same 2-category with the diagrams reflected in a
vertical line, so that words are read from the first letter that acts to the last.

Every diagram has a degree, the sum of the degrees `KacMoody.KLPiece.deg` of its elementary
pieces, and `KacMoody.UTilde.grading` is the resulting grading of `Ũ`. The degrees are written
with the pairing `⟨α_i, λ⟩ = d_i ⟨h_i, λ⟩`, which is `KacMoody.rootPairing`.

## Conventions

As in `Canon/KacMoody/TwoCategory.lean`, a word `[l₁, …, lₙ]` with source `λ` is the 1-morphism
`l₁ ⋯ lₙ 1_λ`: the last letter acts first, `E_i` adds `α_i` and `F_i` subtracts it. So in
`E_i F_i 1_μ` the region between the two strands has weight `μ - α_i`, and in `F_i E_i 1_μ` it
has weight `μ + α_i`. A dot or a crossing is labelled by the weight of the region on its right,
a cup or a cap by the weight of the region that it encloses.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The dots: `(s, i, μ)` is the dot on the strand `(s, i)`, with the region of weight `μ` on
its right. The sign `s` is `1` for a strand oriented upward, the letter `E_i`, and `-1` for a
strand oriented downward, the letter `F_i`. -/
abbrev KLDot (I : Type u) (X : Type v) : Type (max u v) := ℤˣ × I × X

/-- The crossings of two strands: `(a, b, μ)` is the crossing of the strands `a` and `b`, which
enter it from below, `a` on the left, with the region of weight `μ` on its right. Each of the two
strands may be oriented upward or downward. -/
abbrev KLCrossing (I : Type u) (X : Type v) : Type (max u v) := Letter I × Letter I × X

/-- The cups: `(s, i, λ)` is the cup from the empty word to the word `(s, i) (-s, i)` that
encloses the region of weight `λ`; for `s = 1` it is the cup `∅ → E_i F_i`, for `s = -1` the cup
`∅ → F_i E_i`. -/
abbrev KLCup (I : Type u) (X : Type v) : Type (max u v) := ℤˣ × I × X

/-- The caps: `(s, i, λ)` is the cap from the word `(s, i) (-s, i)` to the empty word that
encloses the region of weight `λ`; for `s = 1` it is the cap `E_i F_i → ∅`, for `s = -1` the cap
`F_i E_i → ∅`. -/
abbrev KLCap (I : Type u) (X : Type v) : Type (max u v) := ℤˣ × I × X

/-- The elementary Khovanov–Lauda diagrams: dots, crossings of two strands, cups and caps. -/
abbrev KLPiece (I : Type u) (X : Type v) : Type (max u v) :=
  KLDot I X ⊕ KLCrossing I X ⊕ KLCup I X ⊕ KLCap I X

/-- The pairing `⟨α_i, λ⟩ = d_i ⟨h_i, λ⟩` of the simple root `α_i` with the weight `λ`, for the
symmetrizers `d_i` of a Cartan datum and the simple coroots `h_i`. -/
def rootPairing (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (i : I) (lam : X) : ℤ :=
  (C.d i : ℤ) * h i lam

namespace KLPiece

/-- The weight of the region on the right of an elementary diagram. For a cup or a cap of the
strands `(s, i) (-s, i)` that encloses the weight `λ` this is the weight `λ + s α_i` of the
region outside. -/
def reg (α : I → X) : KLPiece I X → X
  | Sum.inl (_, _, right) => right
  | Sum.inr (Sum.inl (_, _, right)) => right
  | Sum.inr (Sum.inr (Sum.inl (s, i, inside))) => act α (s, i) inside
  | Sum.inr (Sum.inr (Sum.inr (s, i, inside))) => act α (s, i) inside

/-- The word at which an elementary diagram starts, its bottom. -/
def dom : KLPiece I X → List (Letter I)
  | Sum.inl (s, i, _) => [(s, i)]
  | Sum.inr (Sum.inl (a, b, _)) => [a, b]
  | Sum.inr (Sum.inr (Sum.inl _)) => []
  | Sum.inr (Sum.inr (Sum.inr (s, i, _))) => [(s, i), (-s, i)]

/-- The word at which an elementary diagram ends, its top. -/
def cod : KLPiece I X → List (Letter I)
  | Sum.inl (s, i, _) => [(s, i)]
  | Sum.inr (Sum.inl (a, b, _)) => [b, a]
  | Sum.inr (Sum.inr (Sum.inl (s, i, _))) => [(s, i), (-s, i)]
  | Sum.inr (Sum.inr (Sum.inr _)) => []

/-- The degree of an elementary diagram: a dot on a strand labelled `i` has degree `⟨α_i, α_i⟩`;
a crossing of strands labelled `i` and `j` has degree `-⟨α_i, α_j⟩` if both point up or both
point down, and degree `0` if one points up and the other down; a cup or a cap of the strands
`(s, i) (-s, i)` that encloses the weight `λ` has degree `-s ⟨α_i, λ⟩ - d_i`. -/
def deg (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ) : KLPiece I X → ℤ
  | Sum.inl (_, i, _) => rootPairing C h i (α i)
  | Sum.inr (Sum.inl ((s, i), (t, j), _)) => if s = t then -rootPairing C h i (α j) else 0
  | Sum.inr (Sum.inr (Sum.inl (s, i, inside))) =>
      -(((s : ℤˣ) : ℤ) * rootPairing C h i inside) - (C.d i : ℤ)
  | Sum.inr (Sum.inr (Sum.inr (s, i, inside))) =>
      -(((s : ℤˣ) : ℤ) * rootPairing C h i inside) - (C.d i : ℤ)

end KLPiece

/-- The free version `Ũ` of the 2-category of Khovanov, Lauda and Rouquier, over the ring `k`
and for the simple roots `α`: the strict `k`-linear 2-category generated, without relations, by
the elementary diagrams. Its objects are the weights; a 1-morphism from `μ` to `ν` is a word
in the letters `E_i`, `F_i` that carries `μ` to `ν`; a 2-morphism is a `k`-linear combination of
diagrams, the vertical composites of elementary diagrams with words on both sides, two of
which are equal when they differ by the interchange law. -/
abbrev UTilde (k : Type w) [CommRing k] (α : I → X) : Type v :=
  PresentedBicategory k (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod fun _ _ _ => ∅

variable (k : Type w) [CommRing k] (α : I → X)

/-- The grading of the free 2-category `Ũ` by the degree of Khovanov–Lauda diagrams, for a
Cartan datum with Cartan matrix `a` and symmetrizers `d_i`, and weights with simple roots `α_i`
and simple coroots `h_i` that pair to the Cartan matrix. The bilinear form of the source enters
through `⟨α_i, λ⟩ = d_i ⟨h_i, λ⟩` only, so that `⟨α_i, α_j⟩ = d_i a_ij` and `⟨α_i, α_i⟩ = 2 d_i`.
The elementary diagrams have the following degrees.

* A crossing of two strands labelled `i` and `j`, both upward or both downward: `-⟨α_i, α_j⟩`.
* A crossing of an upward and a downward strand: `0`.
* A dot on a strand labelled `i`, upward or downward: `⟨α_i, α_i⟩`.
* The cup `∅ → E_i F_i` and the cap `E_i F_i → ∅` that enclose the region of weight `λ`, the
  region outside having weight `λ + α_i`: `-⟨λ, α_i⟩ - d_i`.
* The cup `∅ → F_i E_i` and the cap `F_i E_i → ∅` that enclose the region of weight `λ`, the
  region outside having weight `λ - α_i`: `⟨λ, α_i⟩ - d_i`.

The degree of a diagram is the sum of the degrees of its elementary pieces. A 2-morphism is
homogeneous of degree `n` when it is a combination of diagrams of degree `n`; every space of
2-morphisms is the direct sum of its homogeneous parts, identities have degree zero, and
vertical and horizontal composition add degrees.

See more: webster-knot-invariants-higher-rep p.8
Convention: a diagram is a vertical composite of elementary diagrams with identity strands on both sides, up to the interchange law; a crossing of an upward and a downward strand, for which the source prints no degree, has degree `0`, which is the degree of the rotated crossing, the composite of a cup, a crossing of parallel strands and a cap; the form is recorded by the symmetrizers `d i = ⟨α_i, α_i⟩ / 2` and the coroots `h i = 2 ⟨α_i, ·⟩ / ⟨α_i, α_i⟩`; weights form any abelian group and `k` is any commutative ring. -/
@[instance_reducible]
def UTilde.grading (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)
    (_hα : ∀ i j, h i (α j) = C.cartan i j) : Bicategory.Grading (UTilde k α) :=
  PresentedBicategory.grading (KLPiece.deg C α h) fun _ _ _ _ hρ _ => hρ.elim

end KacMoody
