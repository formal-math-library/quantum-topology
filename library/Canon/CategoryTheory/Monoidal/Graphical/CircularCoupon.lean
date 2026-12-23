/-
Circular coupons in the graphical calculus of a monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity

/-!
# Circular coupons

In the graphical calculus of a pivotal tensor category a morphism is drawn as a rectangular
coupon: a box that carries the morphism as its label, with the strands of the source attached
to its bottom and the strands of the target attached to its top. The calculus is enlarged by
circular coupons. A circular coupon is a disk with strands `V₁, …, Vₙ` attached around its
boundary, in this order, whose label is an element of the multiplicity space
`⟨V₁, …, Vₙ⟩ = Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`. It is another way of drawing the rectangular coupon with
the same label, with no strand at the bottom and the strands `V₁, …, Vₙ` at the top, so that
diagrams with circular coupons give no new morphisms.

## Main definitions

* `CategoryTheory.MonoidalCategory.RectangularCoupon`: a rectangular coupon, with the labels of
  its strands and its label.
* `CategoryTheory.MonoidalCategory.CircularCoupon`: a circular coupon, with the labels of its
  strands and its label.
* `CategoryTheory.MonoidalCategory.CircularCoupon.toRectangularCoupon`: the rectangular coupon
  that a circular coupon stands for.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A rectangular coupon of the graphical calculus of a monoidal category `C`: the labels of the
strands attached to its bottom and of the strands attached to its top, both from left to right,
and its label, a morphism from the product of the labels at the bottom to the product of the
labels at the top.

See more: standard textbooks
Convention: the product of a list of labels is bracketed to the right and the empty product is the unit object. -/
structure RectangularCoupon : Type max u v where
  /-- The labels of the strands at the bottom of the coupon, from left to right. -/
  bottom : List C
  /-- The labels of the strands at the top of the coupon, from left to right. -/
  top : List C
  /-- The label of the coupon. -/
  label : tensorList bottom ⟶ tensorList top

/-- A circular coupon of the graphical calculus of a monoidal category `C`: a disk with `n ≥ 0`
strands attached to its boundary circle, with the labels `strands = [V₁, …, Vₙ]` in this order,
whose label is an element of the multiplicity space
`⟨V₁, …, Vₙ⟩ = Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
Convention: stated for every monoidal category, the source's being the pivotal tensor categories: neither duals nor the pivotal structure enter; the product of a list is bracketed to the right and the empty product is the unit object. -/
structure CircularCoupon : Type max u v where
  /-- The labels of the strands attached to the boundary of the disk, in their order. -/
  strands : List C
  /-- The label of the disk, an element of the multiplicity space of the strands. -/
  label : MultiplicitySpace strands

variable {C}

/-- The rectangular coupon that a circular coupon stands for: it has the label of the disk, no
strand at its bottom and the strands of the disk, in their order, at its top. -/
@[simps]
def CircularCoupon.toRectangularCoupon (c : CircularCoupon C) : RectangularCoupon C where
  bottom := []
  top := c.strands
  label := c.label

end CategoryTheory.MonoidalCategory
