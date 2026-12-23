import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Hom systems

A Hom system for a set of labels `L` with an involution `a ↦ â` and a trivial label `1` is a
family of finite dimensional vector spaces `W^x_l` over a field `k`, one for every label `x` and
every finite list `l` of labels, with identifications that let one cut a list into pieces, turn
it round and remove a trivial label at its end. The complex vector spaces are the case `k = ℂ`.
A structure for Hom systems is not declared; this file has maps that its laws are stated with.

## Main definitions

* `FusionRules.spaceCast`, `FusionRules.splitComponent`, `FusionRules.rotateTotal`: for a family
  of spaces `W^x_l`, the change of a list for an equal one, a component of an identification
  `W^x_{l₁l₂l₃} ≅ ⊕_y W^x_{l₁yl₃} ⊗ W^y_{l₂}`, and an identification `W^x_{yl} ≅ W^ŷ_{lx̂}` on
  the vectors of all the spaces at once.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe u v w

variable {k : Type w} [Field k] {L : Type u} (space : L → List L → FGModuleCat.{v} k)

/-- The space `W^x_l` read as `W^x_{l'}`, for two equal lists `l = l'` of labels. -/
def spaceCast (x : L) {l l' : List L} (h : l = l') : space x l ≃ₗ[k] space x l' :=
  h ▸ LinearEquiv.refl k (space x l)

/-- The component at the label `y` of identifications
`split x l₁ l₂ l₃ : W^x_{l₁l₂l₃} ≅ ⊕_y W^x_{l₁yl₃} ⊗ W^y_{l₂}`, as a map
`W^x_l → W^x_{l₁yl₃} ⊗ W^y_{l₂}` on any list `l` equal to `l₁l₂l₃`. -/
def splitComponent
    (split : ∀ x l₁ l₂ l₃,
      space x (l₁ ++ l₂ ++ l₃) ≃ₗ[k] ⨁ y, space x (l₁ ++ y :: l₃) ⊗[k] space y l₂)
    (x : L) (l₁ l₂ l₃ : List L) {l : List L} (h : l = l₁ ++ l₂ ++ l₃) (y : L) :
    space x l →ₗ[k] space x (l₁ ++ y :: l₃) ⊗[k] space y l₂ :=
  DirectSum.component k L (fun y => space x (l₁ ++ y :: l₃) ⊗[k] space y l₂) y ∘ₗ
    (split x l₁ l₂ l₃).toLinearMap ∘ₗ (spaceCast space x h).toLinearMap

/-- Identifications `rotate x y l : W^x_{yl} ≅ W^ŷ_{lx̂}` on the vectors of all the spaces
`W^x_l` at once: a vector of `W^x_{yl}` is sent to its image in `W^ŷ_{lx̂}`, and a vector of
`W^x_∅` is left where it is. -/
def rotateTotal (dual : L → L)
    (rotate : ∀ x y l, space x (y :: l) ≃ₗ[k] space (dual y) (l ++ [dual x])) :
    (Σ (x : L) (l : List L), space x l) → Σ (x : L) (l : List L), space x l
  | ⟨x, [], v⟩ => ⟨x, [], v⟩
  | ⟨x, y :: l, v⟩ => ⟨dual y, l ++ [dual x], rotate x y l v⟩

end FusionRules
