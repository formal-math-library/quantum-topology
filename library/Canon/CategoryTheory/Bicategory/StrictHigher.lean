import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section InternalHom

variable {𝒞 : Type u} [Category.{v} 𝒞] [CartesianMonoidalCategory 𝒞]

/-- `(F, ev)` is an internal hom `Fun(X, Y)` from `X` to `Y` in a category `𝒞` with chosen finite
products: for every object `Z`, the map sending `g : Z ⟶ F` to `g ▷ X ≫ ev : Z ⊗ X ⟶ Y`, that is
`(g × X) ≫ ev : Z × X ⟶ Y`, is a bijection. The product is `Z × X`, with the test object on the
left, as the source writes `C_k × X`; Mathlib's `ihom X` is right adjoint to `X ⊗ -`.

The source defines `Fun(X, Y)` for strict `n`-categories `X`, `Y`, as the value at `Y` of the
right adjoint to `- × X`. This predicate is wider: it is stated in any
`CartesianMonoidalCategory`, for one pair `X`, `Y`, and it is a property of a pair `(F, ev)`, not
a chosen object.

Not claimed: that an internal hom exists or is unique up to isomorphism; a functor `Fun(X, -)` or
an adjunction with `- × X` (these need an internal hom for every `Y`); the comparison with
Mathlib's `ihom` through the braiding; that strict `n`-categories have finite products (the
library's `StrictNCat n` carries no chosen products); and the source's description of the
`k`-morphisms of `Fun(X, Y)` as the functors `C_k × X → Y`, which is this bijection at `Z = C_k`
combined with Example 1.5 (a functor `C_k → A` is a `k`-morphism of `A`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §1, p. 5,
unnumbered.
Catalogue: qt-def-internal-hom-of-strict-n-categories. -/
def IsInternalHom {X Y : 𝒞} (F : 𝒞) (ev : F ⊗ X ⟶ Y) : Prop :=
  ∀ Z : 𝒞, Function.Bijective fun g : Z ⟶ F => g ▷ X ≫ ev

end InternalHom

namespace Bicategory

/-- A 2-groupoid is a bicategory in which every 2-morphism is invertible and every 1-morphism
`f : a ⟶ b` is weakly invertible: there is `g : b ⟶ a` with `f ≫ g ≅ 𝟙 a` and `g ≫ f ≅ 𝟙 b`.
It is a property of the bicategory `B`, in any three universes.

Not claimed: a choice of the weak inverse `g` or of the two 2-isomorphisms (only their existence
is asserted), or a triangle identity between them, so no adjoint equivalence (Mathlib's
`Bicategory.Equivalence`) is given; strict invertibility `f ≫ g = 𝟙 a` is not required. The empty
bicategory is a 2-groupoid. The field `isLocallyGroupoid` is not an instance: from
`[IsTwoGroupoid B]` alone, instance search does not find `IsGroupoid (a ⟶ b)`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §2, p. 7,
unnumbered (within discussion of Example 2.4).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. xxiii, prose,
unnumbered.
See more: schommer-pries-dualizability-low-dimensional p.7
See more: schommer-pries-thesis-2d-extended-tqft p.23
Catalogue: qt-def-2-groupoid. -/
class IsTwoGroupoid (B : Type u) [Bicategory.{w, v} B] : Prop where
  /-- Every 2-morphism is invertible. -/
  isLocallyGroupoid : IsLocallyGroupoid B
  /-- Every 1-morphism is invertible up to 2-isomorphism. -/
  exists_weakInverse : ∀ {a b : B} (f : a ⟶ b),
    ∃ g : b ⟶ a, Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

end Bicategory

/-- A carrier for the source's informal ∞-category, a structure with `l`-morphisms in every
dimension `l`. The source gives no definition (it passes to Segal
`n`-categories); the fields are this library's reading of the gloss. There is a type `cell l` of
`l`-morphisms for every `l : ℕ`, all in one universe `u`, with globular sources and targets,
identities, and composition `comp l f g` of `(l+1)`-cells `f`, `g` along an `l`-cell
(`tgt l f = src l g`, diagrammatic order). The unit and associativity laws hold only up to higher
cells: each side is joined to the other by an `(l+2)`-cell in both directions.

Not claimed: this is weaker than any formal notion of higher category and is not a model of
∞-categories. It is not the ∞-category of the library's conventions (a quasi-category), and
nothing about (∞, n)-categories is to be stated over it. The type carries no composition of
`(l+1)`-cells along cells of dimension below `l` (no whiskering, no horizontal composition, no
interchange), no invertibility of the cells witnessing the unit and associativity laws, and no
coherence between them. Cell types may be empty: the structure with every `cell l` empty is
admitted.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §3.3, p. 11,
prose.
Catalogue: qt-def-category. -/
structure InfinityCategory where
  /-- The `l`-morphisms. -/
  cell : ℕ → Type u
  /-- The source `l`-cell of an `(l+1)`-cell. -/
  src : ∀ l, cell (l + 1) → cell l
  /-- The target `l`-cell of an `(l+1)`-cell. -/
  tgt : ∀ l, cell (l + 1) → cell l
  /-- Globularity: the two `l`-sources of an `(l+2)`-cell agree. -/
  src_src : ∀ l (x : cell (l + 2)), src l (src (l + 1) x) = src l (tgt (l + 1) x)
  /-- Globularity: the two `l`-targets of an `(l+2)`-cell agree. -/
  tgt_tgt : ∀ l (x : cell (l + 2)), tgt l (src (l + 1) x) = tgt l (tgt (l + 1) x)
  /-- The identity `(l+1)`-cell of an `l`-cell. -/
  id : ∀ l, cell l → cell (l + 1)
  /-- The source of an identity. -/
  src_id : ∀ l (x : cell l), src l (id l x) = x
  /-- The target of an identity. -/
  tgt_id : ∀ l (x : cell l), tgt l (id l x) = x
  /-- Composition of `(l+1)`-cells along an `l`-cell, `f` first. -/
  comp : ∀ l (f g : cell (l + 1)), tgt l f = src l g → cell (l + 1)
  /-- The source of a composite is the source of the first factor. -/
  src_comp : ∀ l f g (h : tgt l f = src l g), src l (comp l f g h) = src l f
  /-- The target of a composite is the target of the second factor. -/
  tgt_comp : ∀ l f g (h : tgt l f = src l g), tgt l (comp l f g h) = tgt l g
  /-- Left unit law, up to an `(l+2)`-cell each way. -/
  id_comp : ∀ l (f : cell (l + 1)),
    (∃ c : cell (l + 2), src (l + 1) c = comp l (id l (src l f)) f (tgt_id l _) ∧
      tgt (l + 1) c = f) ∧
    (∃ c : cell (l + 2), src (l + 1) c = f ∧
      tgt (l + 1) c = comp l (id l (src l f)) f (tgt_id l _))
  /-- Right unit law, up to an `(l+2)`-cell each way. -/
  comp_id : ∀ l (f : cell (l + 1)),
    (∃ c : cell (l + 2), src (l + 1) c = comp l f (id l (tgt l f)) (src_id l _).symm ∧
      tgt (l + 1) c = f) ∧
    (∃ c : cell (l + 2), src (l + 1) c = f ∧
      tgt (l + 1) c = comp l f (id l (tgt l f)) (src_id l _).symm)
  /-- Associativity, up to an `(l+2)`-cell each way. -/
  assoc : ∀ l (f g k : cell (l + 1)) (hfg : tgt l f = src l g) (hgk : tgt l g = src l k),
    (∃ c : cell (l + 2),
      src (l + 1) c = comp l (comp l f g hfg) k ((tgt_comp l f g hfg).trans hgk) ∧
      tgt (l + 1) c = comp l f (comp l g k hgk) (hfg.trans (src_comp l g k hgk).symm)) ∧
    (∃ c : cell (l + 2),
      src (l + 1) c = comp l f (comp l g k hgk) (hfg.trans (src_comp l g k hgk).symm) ∧
      tgt (l + 1) c = comp l (comp l f g hfg) k ((tgt_comp l f g hfg).trans hgk))

end CategoryTheory
