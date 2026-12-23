import Canon.CategoryTheory.Bicategory.Monoidal.Gray
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category of endomorphisms of the unit of a Gray monoid

In a Gray monoid `M` (a semistrict monoidal 2-category) the 1-morphisms from the unit object to
itself form a strict monoidal category under composition, and the interchange isomorphisms of
`M` give it a braiding.

## Main definitions

* `CategoryTheory.Bicategory.GrayMonoid.endUnitBraided M`: the braiding of the monoidal category
  of endomorphisms of the unit object, the tensor product of `f` and `g` being the composite
  `f` after `g`.
-/

namespace CategoryTheory.Bicategory.GrayMonoid

open MonoidalOpposite

universe w v u

/-- Laws of a family `β` of 2-cells `f ≫ g ≅ g ≫ f` on the endomorphisms of an object `u`, read
off from a family `e` with the same laws after two functors `R` and `L` which are equal to the
identity functor up to an equality of objects `X = u`: naturality in each argument, the inverse
2-cells, and the value on a composite in each argument. -/
private theorem transport_laws {B : Type u} [Bicategory.{w, v} B] {u X : B} (hX : X = u)
    (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u))) (hL : HEq L (𝟭 (u ⟶ u)))
    (e : ∀ f g : u ⟶ u, R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f)
    (β : ∀ f g : u ⟶ u, f ≫ g ≅ g ≫ f) (hβ : ∀ f g, HEq (β f g).hom (e f g).hom)
    (hRc : ∀ f f' : u ⟶ u, R.obj (f ≫ f') = R.obj f ≫ R.obj f')
    (hLc : ∀ g g' : u ⟶ u, L.obj (g ≫ g') = L.obj g ≫ L.obj g')
    (n₁ : ∀ {f f' : u ⟶ u} (η : f ⟶ f') (g : u ⟶ u),
      (R.map η ▷ L.obj g) ≫ (e f' g).hom = (e f g).hom ≫ (L.obj g ◁ R.map η))
    (n₂ : ∀ (f : u ⟶ u) {g g' : u ⟶ u} (θ : g ⟶ g'),
      (R.obj f ◁ L.map θ) ≫ (e f g').hom = (e f g).hom ≫ (L.map θ ▷ R.obj f))
    (c₁ : ∀ f f' g : u ⟶ u, (e (f ≫ f') g).hom =
      eqToHom (congrArg (· ≫ L.obj g) (hRc f f')) ≫ (α_ (R.obj f) (R.obj f') (L.obj g)).hom ≫
        (R.obj f ◁ (e f' g).hom) ≫ (α_ (R.obj f) (L.obj g) (R.obj f')).inv ≫
        ((e f g).hom ▷ R.obj f') ≫ (α_ (L.obj g) (R.obj f) (R.obj f')).hom ≫
        eqToHom (congrArg (L.obj g ≫ ·) (hRc f f').symm))
    (c₂ : ∀ f g g' : u ⟶ u, (e f (g ≫ g')).hom =
      eqToHom (congrArg (R.obj f ≫ ·) (hLc g g')) ≫ (α_ (R.obj f) (L.obj g) (L.obj g')).inv ≫
        ((e f g).hom ▷ L.obj g') ≫ (α_ (L.obj g) (R.obj f) (L.obj g')).hom ≫
        (L.obj g ◁ (e f g').hom) ≫ (α_ (L.obj g) (L.obj g') (R.obj f)).inv ≫
        eqToHom (congrArg (· ≫ R.obj f) (hLc g g').symm)) :
    (∀ {f f' : u ⟶ u} (η : f ⟶ f') (g : u ⟶ u),
      (η ▷ g) ≫ (β f' g).hom = (β f g).hom ≫ (g ◁ η)) ∧
    (∀ (f : u ⟶ u) {g g' : u ⟶ u} (θ : g ⟶ g'),
      (f ◁ θ) ≫ (β f g').hom = (β f g).hom ≫ (θ ▷ f)) ∧
    (∀ f g : u ⟶ u, HEq (β f g).inv (e f g).inv) ∧
    (∀ f f' g : u ⟶ u, (β (f ≫ f') g).hom =
      (α_ f f' g).hom ≫ (f ◁ (β f' g).hom) ≫ (α_ f g f').inv ≫ ((β f g).hom ▷ f') ≫
        (α_ g f f').hom) ∧
    ∀ f g g' : u ⟶ u, (β f (g ≫ g')).hom =
      (α_ f g g').inv ≫ ((β f g).hom ▷ g') ≫ (α_ g f g').hom ≫ (g ◁ (β f g').hom) ≫
        (α_ g g' f).inv := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  have hβ' : ∀ f g, β f g = e f g := fun f g => Iso.ext (eq_of_heq (hβ f g))
  obtain rfl : β = e := funext fun f => funext fun g => hβ' f g
  refine ⟨fun η g => n₁ η g, fun f _ _ θ => n₂ f θ, fun f g => HEq.rfl, fun f f' g => ?_,
    fun f g g' => ?_⟩
  · have h : (β (f ≫ f') g).hom = eqToHom rfl ≫ (α_ f f' g).hom ≫ (f ◁ (β f' g).hom) ≫
        (α_ f g f').inv ≫ ((β f g).hom ▷ f') ≫ (α_ g f f').hom ≫ eqToHom rfl := c₁ f f' g
    simpa using h
  · have h : (β f (g ≫ g')).hom = eqToHom rfl ≫ (α_ f g g').inv ≫ ((β f g).hom ▷ g') ≫
        (α_ g f g').hom ≫ (g ◁ (β f g').hom) ≫ (α_ g g' f).inv ≫ eqToHom rfl := c₂ f g g'
    simpa using h

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- The laws of the interchange isomorphisms of a Gray monoid on the endomorphisms of its unit
object. -/
private theorem endUnitBraiding_laws :
    (∀ {f f' : M.tensorUnit ⟶ M.tensorUnit} (η : f ⟶ f') (g : M.tensorUnit ⟶ M.tensorUnit),
      (η ▷ g) ≫ (M.endUnitBraiding f' g).hom = (M.endUnitBraiding f g).hom ≫ (g ◁ η)) ∧
    (∀ (f : M.tensorUnit ⟶ M.tensorUnit) {g g' : M.tensorUnit ⟶ M.tensorUnit} (θ : g ⟶ g'),
      (f ◁ θ) ≫ (M.endUnitBraiding f g').hom = (M.endUnitBraiding f g).hom ≫ (θ ▷ f)) ∧
    (∀ f g : M.tensorUnit ⟶ M.tensorUnit,
      HEq (M.endUnitBraiding f g).inv (M.interchange f g).inv) ∧
    (∀ f f' g : M.tensorUnit ⟶ M.tensorUnit, (M.endUnitBraiding (f ≫ f') g).hom =
      (α_ f f' g).hom ≫ (f ◁ (M.endUnitBraiding f' g).hom) ≫ (α_ f g f').inv ≫
        ((M.endUnitBraiding f g).hom ▷ f') ≫ (α_ g f f').hom) ∧
    ∀ f g g' : M.tensorUnit ⟶ M.tensorUnit, (M.endUnitBraiding f (g ≫ g')).hom =
      (α_ f g g').inv ≫ ((M.endUnitBraiding f g).hom ▷ g') ≫ (α_ g f g').hom ≫
        (g ◁ (M.endUnitBraiding f g').hom) ≫ (α_ g g' f).inv :=
  transport_laws (M.tensorObj_unit_left _) (M.rightTensor M.tensorUnit)
    (M.leftTensor M.tensorUnit) (M.rightTensor_unit _ _) (M.leftTensor_unit _ _)
    (fun f g => M.interchange f g) M.endUnitBraiding M.endUnitBraiding_hom
    (fun f f' => M.rightTensor_comp _ f f') (fun g g' => M.leftTensor_comp _ g g')
    (fun η g => M.interchange_naturality_left η g)
    (fun f _ _ θ => M.interchange_naturality_right f θ)
    (fun f f' g => M.interchange_comp_left f f' g)
    (fun f g g' => M.interchange_comp_right f g g')

/-- The inverse of the braiding of the endomorphisms of the unit object of a Gray monoid is the
inverse of the interchange isomorphism. -/
theorem endUnitBraiding_inv (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraiding f g).inv (M.interchange f g).inv :=
  M.endUnitBraiding_laws.2.2.1 f g

/-- The interchange isomorphisms `f ≫ g ≅ g ≫ f` of a Gray monoid `M` on the endomorphisms of
its unit object are a braiding of their monoidal category, in which the tensor product of `f`
and `g` is `f ≫ g`. -/
abbrev endUnitInterchangeBraided : BraidedCategory (EndMonoidal M.tensorUnit) where
  braiding f g := M.endUnitBraiding f g
  braiding_naturality_right f _ _ θ := M.endUnitBraiding_laws.2.1 f θ
  braiding_naturality_left η g := M.endUnitBraiding_laws.1 η g
  hexagon_forward f g h := by
    change (α_ f g h).hom ≫ (M.endUnitBraiding f (g ≫ h)).hom ≫ (α_ g h f).hom =
      ((M.endUnitBraiding f g).hom ▷ h) ≫ (α_ g f h).hom ≫ (g ◁ (M.endUnitBraiding f h).hom)
    rw [M.endUnitBraiding_laws.2.2.2.2 f g h]
    simp
  hexagon_reverse f g h := by
    change (α_ f g h).inv ≫ (M.endUnitBraiding (f ≫ g) h).hom ≫ (α_ h f g).inv =
      (f ◁ (M.endUnitBraiding g h).hom) ≫ (α_ f h g).inv ≫ ((M.endUnitBraiding f h).hom ▷ g)
    rw [M.endUnitBraiding_laws.2.2.2.1 f g h]
    simp

/-- The *braided category of endomorphisms of the unit object* of a Gray monoid `M`, that is, of
a semistrict monoidal 2-category.  Its objects are the 1-morphisms from the unit object to
itself and its morphisms are the 2-morphisms between them; the tensor product of `f` and `g` is
the composite `f` after `g`, written `mop f ⊗ mop g = mop (g ≫ f)`, the tensor product of
2-morphisms is their horizontal composite, and the unit is the identity 1-morphism.  The
braiding from the composite `f` after `g` to the composite `g` after `f` is the interchange
2-isomorphism of `f` and `g`, from `(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`.

See more: standard textbooks
Convention: `≫` composes in diagrammatic order, so the source's `f ∘ g` is `g ≫ f`, and the monoidal opposite of Mathlib's `EndMonoidal` has the source's tensor product. `M.interchange f g` goes from `(f ⊗ 1) ≫ (1 ⊗ g)` to `(1 ⊗ g) ≫ (f ⊗ 1)`; the source's interchange 2-isomorphism is its inverse. -/
abbrev endUnitBraided : BraidedCategory (EndMonoidal M.tensorUnit)ᴹᵒᵖ :=
  @MonoidalOpposite.instBraiding _ _ _ (@reverseBraiding _ _ _ M.endUnitInterchangeBraided)

end CategoryTheory.Bicategory.GrayMonoid
