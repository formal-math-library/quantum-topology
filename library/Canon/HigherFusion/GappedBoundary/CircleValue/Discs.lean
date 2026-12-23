/-
The braided category of states on the bounding circle.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category of states on the bounding circle

The states of a 3-dimensional field theory on the bounding circle form a category. Two states are
multiplied by a pair of pants, a disc of the plane with two smaller discs removed, and the two
factors are exchanged by moving the small discs round each other.

## Main definitions

* `AdditionalLemmas.Discs.Products f V hom`: products of states that agree with a tensor product, its
  unit and its braiding.
* `AdditionalLemmas.Discs.Comparisons f B`: comparisons that exhibit `B` as the braided category of
  states on the bounding circle.
-/

open CategoryTheory MonoidalCategory HigherBord HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.Discs

universe v w

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : PBordFrGamma 3 3 ⟶ R)
  {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Let `V` send the states of the strict 3-framed field theory `f` on the bounding circle to
objects of a braided category, and let `hom` send 3-morphisms of states to morphisms. Comparisons of
the tensor product with the product of states given by discs with holes.

For two states that come from two families of discs inside the circle, continued along planar
surfaces, their product is the state that comes from the discs of both. This product is natural,
does not change when the surfaces move or when lower parts of them are counted with the states, and
is associative for three families in a row. The braiding exchanges the factors by moving their discs
round each other: for a first family at larger `t₀` and larger `x` than the second one, the products
in the order of `t₀` and in that of `x` differ by it. The unit is the state of a disc without holes.

Convention: the first of two families of discs is the one at larger `t₀` or at smaller `x`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: carqueville-runkel-introductory-lectures-tqft p.37 -/
structure Products [BraidedCategory B] (V : Chain (Fill f circle) 0 → B)
    (hom : ∀ r : Chain (Fill f circle) 1, V (r.vertex 0) ⟶ V (r.vertex 1)) where
  /-- The product of two states. -/
  product {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ : Continuation f r₁}
    {c₂ : Continuation f r₂} {c : Continuation f r} (h : IsPair v c₁ c₂ c) : V r₁ ⊗ V r₂ ≅ V r
  /-- The product is natural in the states. -/
  natural {v : Filled f 2 0 1} {r₁ r₂ r : Chain (Fill f circle) 1} {c₁ : Continuation f r₁}
    {c₂ : Continuation f r₂} {c : Continuation f r} (h : IsPair v c₁ c₂ c) :
    (hom r₁ ⊗ₘ hom r₂) ≫ (product (h.vertex 1)).hom = (product (h.vertex 0)).hom ≫ hom r
  /-- The surfaces may move. -/
  isotopy {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ c₁' : Continuation f r₁}
    {c₂ c₂' : Continuation f r₂} {c c' : Continuation f r} (h : IsPair v c₁ c₂ c)
    (h' : IsPair v c₁' c₂' c') : IsIsotopic c₁ c₁' → IsIsotopic c₂ c₂' → IsIsotopic c c' →
      product h = product h'
  /-- A lower part of the surfaces in the two colours may be counted with the states. -/
  raise {U : Filled f 2 1 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ c₁' : Continuation f r₁}
    {c₂ c₂' : Continuation f r₂} {c c' : Continuation f r} (h : IsPair (U.face 1) c₁ c₂ c)
    (h' : IsPair (U.face 0) c₁' c₂' c') : IsRaised (U.fold ![1, 0]) c₁ c₁' →
      IsRaised (U.fold ![0, 1]) c₂ c₂' → IsRaised (U.fold ![1, 1]) c c' → product h = product h'
  /-- The product of states on three families of discs in a row is associative. -/
  assoc {v : Filled f 3 0 0} {r₁ r₂ r₃ r₁₂ r₂₃ r : Chain (Fill f circle) 0}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c₃ : Continuation f r₃}
    {c₁₂ : Continuation f r₁₂} {c₂₃ : Continuation f r₂₃} {c : Continuation f r}
    (h₁₂ : IsPair (v.fold ![1, 2, 0]) c₁ c₂ c₁₂) (h₂₃ : IsPair (v.fold ![0, 1, 2]) c₂ c₃ c₂₃)
    (h : IsPair (v.fold ![1, 1, 2]) c₁₂ c₃ c) (h' : IsPair (v.fold ![1, 2, 2]) c₁ c₂₃ c) :
    IsAbove c₁.surface.discs c₂.surface.discs → IsAbove c₂.surface.discs c₃.surface.discs →
      IsAbove c₁₂.surface.discs c₃.surface.discs → IsAbove c₁.surface.discs c₂₃.surface.discs →
        (product h₁₂).hom ▷ _ ≫ (product h).hom =
          (α_ _ _ _).hom ≫ _ ◁ (product h₂₃).hom ≫ (product h').hom
  /-- The two orders of a product differ by the braiding. -/
  braiding {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ : Continuation f r₁}
    {c₂ : Continuation f r₂} {c : Continuation f r} (h : IsPair v c₁ c₂ c)
    (h' : IsPair (v.fold ![2, 1]) c₂ c₁ c) : IsAbove c₁.surface.discs c₂.surface.discs →
      IsLeftOf c₂.surface.discs c₁.surface.discs →
        (product h).hom = (β_ _ _).hom ≫ (product h').hom
  /-- The unit of `B` is the state of a disc without holes. -/
  disc {r : Chain (Fill f circle) 0} {c : Continuation f r} : c.surface.discs = ∅ →
    (c.chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ → Nonempty (𝟙_ B ≅ V r)

set_option genInjectivity false in
variable (B) in
/-- Comparisons that exhibit the braided category `B` as the value of the strict 3-framed field
theory `f` at the bounding circle.

The states on the circle, that is the 2-morphisms from the unit to its value, form a category
equivalent to `B`. The tensor product, its unit and the braiding are given by discs with holes and
without. The source's theories have linear categories as values. Here any target `R` is allowed, so
that `B` is not asked to be linear; `HigherFusion.FusEmbedding.IsCircleValue` adds this.

Convention: for injectively fibrant symmetric monoidal `R`, one cell over `⟨0⟩`; else a default.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: carqueville-runkel-introductory-lectures-tqft p.37 -/
structure Comparisons [BraidedCategory B] where
  /-- The unit. -/
  unit : (R.obj (1 : ℕ)).Obj
  /-- The identity of the unit. -/
  source : ((R.obj (1 : ℕ)).homSpace unit unit).Obj
  /-- The value of the bounding circle. -/
  target : ((R.obj (1 : ℕ)).homSpace unit unit).Obj
  /-- States are 2-morphisms. -/
  state : Fill f circle ⟶ ((R.obj (1 : ℕ)).homSpace unit unit).homSpace source target
  state_app k : ∃ a, IsStrict (state.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _)
  /-- The object of `B` that a state gives. -/
  functor : hoCat (((R.obj (1 : ℕ)).homSpace unit unit).homSpace source target) ⥤ B
  isEquivalence : functor.IsEquivalence
  /-- The products of states. -/
  products : Products f (fun r => (hoCat.map state ⋙ functor).obj (hoCat.mk r))
    fun r => (hoCat.map state ⋙ functor).map r.hom

end AdditionalLemmas.Discs
