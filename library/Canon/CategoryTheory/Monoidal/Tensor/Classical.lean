import Mathlib.Algebra.Category.FGModuleCat.Basic

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A *tensor category* in the sense of Saavedra Rivano and Deligne–Milne, as used by Simpson:
a `k`-linear symmetric monoidal category whose tensor product is `k`-bilinear. Concretely, `C` is
a `k`-linear category (the `Preadditive C` and `Linear k C` parameters: Hom-sets are `k`-modules
and composition is bilinear) with a monoidal structure (the `MonoidalCategory C` parameter:
associativity constraint with the pentagon identity, and a unit object with unit constraints and
the triangle identity) and a commutativity constraint `ψ_{X,Y} = β_ X Y : X ⊗ Y ≅ Y ⊗ X`,
natural, satisfying the hexagon identities and `ψ_{Y,X} ∘ ψ_{X,Y} = id` (the
`SymmetricCategory C` parameter), such that `⊗` is additive and `k`-linear in each variable on
morphisms (`MonoidalPreadditive`, `MonoidalLinear k`), i.e. `k`-bilinear. The class is a property
of these structures, not extra data.

No rigidity, abelianness, finiteness or `End(𝟙) = k` is required: those are added separately
(`TannakianCategory`, EGNO tensor categories). Simpson's case is `k = ℂ`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §9, unnumbered (opening paragraph), p. 48.
Catalogue: rt-def-tensor-category-symmetric-monoidal-category. -/
class LinearSymmetricCategory (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C] : Prop extends
    MonoidalPreadditive C, MonoidalLinear k C

namespace LinearSymmetricCategory

variable (k : Type w) [CommRing k]

/-- The `k`-modules, with the tensor product over `k` and the flip `m ⊗ n ↦ n ⊗ m` as
commutativity constraint (Mathlib's `ModuleCat.symmetricCategory`), form a tensor category in
the sense of Saavedra Rivano and Deligne–Milne (not rigid: infinite-dimensional modules have no
duals).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §9, unnumbered (opening paragraph), p. 48.
Catalogue: rt-def-tensor-category-symmetric-monoidal-category. -/
instance moduleCat : LinearSymmetricCategory k (ModuleCat.{w} k) where

/-- The finitely generated `k`-modules, a full monoidal subcategory of `ModuleCat k`, form a
tensor category in the sense of Saavedra Rivano and Deligne–Milne, with the flip restricted
from `ModuleCat k` as commutativity constraint; for `k = ℂ` this is `Vect`, the
finite-dimensional complex vector spaces with the standard tensor product.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §9, unnumbered (opening paragraph), p. 48.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.3, unnumbered, p. 9.
See more: Freed, Hopkins, Lurie, Teleman, Topological quantum field theories from compact Lie
groups, §1, unnumbered, p. 3.
Catalogue: rt-def-tensor-category-symmetric-monoidal-category. -/
instance fgModuleCat : LinearSymmetricCategory k (FGModuleCat.{w} k) where

end LinearSymmetricCategory

end CategoryTheory
