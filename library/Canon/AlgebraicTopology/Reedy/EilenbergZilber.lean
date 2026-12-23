import Mathlib.AlgebraicTopology.SimplicialObject.Basic

universe u v w

open CategoryTheory Simplicial

namespace CategoryTheory.CosimplicialObject

section CosimplicialSet

variable (X : CosimplicialObject (Type u))

/-- The degenerate elements of `Xⁿ` for a cosimplicial set `X`: those in the image of
`X(f) : Xᵐ → Xⁿ` for some monomorphism `f : [m] ↪ [n]` with `m < n`, i.e. a non-identity
monomorphism of the simplex category.
Original citation: Riehl, Categorical Homotopy Theory, p. 197.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Lemma 4.3.8 and its proof.
Catalogue: ht-def-non-degenerate-element-of-a-cosimplicial-set. -/
def degenerate (n : ℕ) : Set (X.obj ⦋n⦌) :=
  {x | ∃ (m : ℕ) (_ : m < n) (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), x ∈ Set.range (X.map f)}

/-- The non-degenerate elements of `Xⁿ` for a cosimplicial set `X`: those not in the image of any
map `Xᵐ → Xⁿ` induced by a suitable map of the simplex category. In the code this is the
complement of `X.degenerate n`.
Original citation: Riehl, Categorical Homotopy Theory, p. 197.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Lemma 4.3.8 and its proof.
Catalogue: ht-def-non-degenerate-element-of-a-cosimplicial-set. -/
def nonDegenerate (n : ℕ) : Set (X.obj ⦋n⦌) := (X.degenerate n)ᶜ

/-- A cosimplicial set `X` has the Eilenberg–Zilber property (`IsEilenbergZilber`) when every
element `x ∈ Xⁿ` is uniquely expressible as `X(f)(y)` for a monomorphism `f : [m] ↪ [n]` of the
simplex category and a non-degenerate element `y ∈ Xᵐ`: the triple `(m, f, y)` is unique.
Original citation: Riehl, Categorical Homotopy Theory, p. 197.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Lemma 4.3.8 and its proof.
Catalogue: ht-def-eilenberg-zilber-property. -/
def IsEilenbergZilber : Prop :=
  ∀ (n : ℕ) (x : X.obj ⦋n⦌),
    ∃! p : Σ m : ℕ, {f : ⦋m⦌ ⟶ ⦋n⦌ // Mono f} × X.nonDegenerate m, X.map p.2.1.1 p.2.2.1 = x

end CosimplicialSet

variable {C : Type v} [Category.{w} C] (X : CosimplicialObject (C ⥤ Type u))

/-- A cosimplicial object `X` in the functor category `C ⥤ Set` has the *Eilenberg–Zilber
property* if every element `x ∈ Xⁿ(c)`, for every object `c` of `C`, is uniquely expressible as
`X(f)_c(y)` for a monomorphism `f : [m] ↪ [n]` and a non-degenerate `y ∈ Xᵐ(c)`; that is, each
cosimplicial set `X(-)(c)` has the Eilenberg–Zilber property.
Original citation: Riehl, Categorical Homotopy Theory, p. 197.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Lemma 4.3.8 and its proof.
Catalogue: ht-def-eilenberg-zilber-property. -/
def IsEilenbergZilberFunctor : Prop :=
  ∀ c : C, IsEilenbergZilber (X ⋙ (evaluation C (Type u)).obj c)

end CategoryTheory.CosimplicialObject
