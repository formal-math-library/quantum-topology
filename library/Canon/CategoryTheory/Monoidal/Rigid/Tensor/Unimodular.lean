/-
Unimodular finite tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.TensorCat.DistinguishedInvertible

/-!
# Unimodular tensor categories

A finite tensor category with simple unit is unimodular when its distinguished invertible object,
the socle of the projective cover of the unit, is the unit object.

## Main definitions

* `CategoryTheory.IsUnimodularCategory k C`: the `k`-linear monoidal category `C` is a unimodular
  finite tensor category.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

/-- A `k`-linear abelian monoidal category is unimodular when it is a finite tensor category, its
unit is simple and the unit is the distinguished invertible object, the socle of the projective
cover of the unit.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 6.5.7
See more: bbrp-algebraic-presentation-4 p.8
See more: egno-tensor-categories p.145
Convention: unimodularity is read as triviality of the distinguished invertible object, which in a finite ribbon category is the self-duality of the projective cover of the unit asked in the footnote; a finite tensor category is taken with simple unit, as in EGNO. -/
structure IsUnimodularCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop where
  /-- The category is a finite tensor category. -/
  finite : IsFiniteTensorCategory k C
  /-- The unit is simple. -/
  simple_unit : Simple (𝟙_ C)
  /-- The distinguished invertible object is the unit. -/
  distinguished : TensorCat.IsDistinguishedInvertible (𝟙_ C)

end CategoryTheory
