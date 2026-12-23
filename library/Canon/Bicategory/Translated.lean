/-
The translation closure of a graded bicategory.
-/
import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.Graded

/-!
# The translation closure of a graded bicategory

Khovanov and Lauda pass from their graded 2-category `U`, whose 2-morphisms preserve the degree,
to a 2-category `U*` with the same objects and 1-morphisms and with 2-morphisms of all degrees:
the 2-morphisms from `x` to `y` of `U*` form the graded group `HOM(x, y)`, the direct sum over
the integers `t` of the groups of 2-morphisms from `x{t}` to `y` of `U`.  Here this 2-category
is built from any graded bicategory `B`.

* `CategoryTheory.Bicategory.Translated B`: the type of its objects, a copy of the objects of
  `B`.
* `Translated.bicategory`: the 1-morphisms are the shifted 1-morphisms `f{t}`, the pairs of a
  1-morphism `f` of `B` and an integer `t`, and the 2-morphisms from `f{t}` to `g{t'}` are all
  the 2-morphisms `f ⟶ g` of `B`.
* `Translated.grading`: a 2-morphism from `f{t}` to `g{t'}` has degree `n` when it has degree
  `n + t - t'` in `B`.

The identity of `f` is then an isomorphism from `f{t}` to `f{t + m}` of degree `m`, so that
`Translated B` admits translation, and the 2-morphisms of degree zero of `Translated B` are the
2-morphisms of the bicategory `Shifted B` of shifted 1-morphisms of `B`.  The tests are in
`Canon/Bicategory/Translated/Sanity.lean`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

/-- The objects of the translation closure `U*` of a graded bicategory `B`: a copy of the type
of objects of `B`.  An object carries no grading shift: the shifts are attached to the
1-morphisms.  The type carries the bicategory structure `Translated.bicategory`, whose
1-morphisms are the shifted 1-morphisms `f{t}` and whose 2-morphisms from `f{t}` to `g{t'}` are
all the 2-morphisms `f ⟶ g` of `B`, and for a graded `B` the grading `Translated.grading`.

Convention: only the type of objects, one for each object of the graded 2-category; the shifted 1-morphisms, all the 2-morphisms between them, the compositions and the grading are the structures Translated.bicategory and Translated.grading on this type. -/
structure Translated (B : Type u) where
  /-- The object of `B` that an object of `Translated B` stands for. -/
  as : B

namespace Translated

variable {B : Type u} [Bicategory.{w, v} B]

/-- The 1-morphisms of the translation closure: the pairs `f{t}` of a 1-morphism `f` of `B`
and an integer `t`. -/
def Hom (a b : Translated B) : Type v :=
  (a.as ⟶ b.as) × ℤ

/-- The category of 1-morphisms from `a` to `b` of the translation closure: a morphism from
`f{t}` to `g{t'}` is any 2-morphism `f ⟶ g` of `B`. -/
instance homCategory (a b : Translated B) : Category (Hom a b) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp {f g h} η θ := (η : f.1 ⟶ g.1) ≫ (θ : g.1 ⟶ h.1)
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc ..

/-- The translation closure of a bicategory `B`: the 1-morphisms are the pairs `f{t}`, composed
by composing the 1-morphisms and adding the integers, and the 2-morphisms, their compositions
and the constraints are those of `B`. -/
instance bicategory : Bicategory (Translated B) where
  Hom := Hom
  id a := (𝟙 a.as, 0)
  comp f g := (f.1 ≫ g.1, f.2 + g.2)
  homCategory := homCategory
  whiskerLeft f _ _ η := f.1 ◁ η
  whiskerRight η h := η ▷ h.1
  associator f g h :=
    { hom := (α_ f.1 g.1 h.1).hom
      inv := (α_ f.1 g.1 h.1).inv
      hom_inv_id := Iso.hom_inv_id _
      inv_hom_id := Iso.inv_hom_id _ }
  leftUnitor f :=
    { hom := (λ_ f.1).hom
      inv := (λ_ f.1).inv
      hom_inv_id := Iso.hom_inv_id _
      inv_hom_id := Iso.inv_hom_id _ }
  rightUnitor f :=
    { hom := (ρ_ f.1).hom
      inv := (ρ_ f.1).inv
      hom_inv_id := Iso.hom_inv_id _
      inv_hom_id := Iso.inv_hom_id _ }
  whiskerLeft_id _ _ := whiskerLeft_id ..
  whiskerLeft_comp _ _ _ _ _ _ := whiskerLeft_comp ..
  id_whiskerLeft _ := id_whiskerLeft _
  comp_whiskerLeft _ _ _ _ _ := comp_whiskerLeft ..
  id_whiskerRight _ _ := id_whiskerRight ..
  comp_whiskerRight _ _ _ := comp_whiskerRight ..
  whiskerRight_id _ := whiskerRight_id _
  whiskerRight_comp _ _ _ := whiskerRight_comp ..
  whisker_assoc _ _ _ _ _ := whisker_assoc ..
  whisker_exchange _ _ := whisker_exchange ..
  pentagon _ _ _ _ := pentagon ..
  triangle _ _ := triangle ..

/-- The 1-morphism `f{t}` of the translation closure. -/
abbrev shift {a b : B} (f : a ⟶ b) (t : ℤ) : ({ as := a } : Translated B) ⟶ { as := b } :=
  (f, t)

variable [∀ a b : B, Preadditive (a ⟶ b)]

instance instAddCommGroupHom₂ {a b : Translated B} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  inferInstanceAs (AddCommGroup (f.1 ⟶ g.1))

instance instPreadditiveHom (a b : Translated B) : Preadditive (a ⟶ b) where
  homGroup f g := instAddCommGroupHom₂ f g
  add_comp f g h η η' θ := Preadditive.add_comp f.1 g.1 h.1 η η' θ
  comp_add f g h η θ θ' := Preadditive.comp_add f.1 g.1 h.1 η θ θ'

/-- The translation closure of a graded bicategory is graded: a 2-morphism from `f{t}` to
`g{t'}` has degree `n` when it is a 2-morphism `f ⟶ g` of `B` of degree `n + t - t'`. -/
@[instance_reducible]
def grading [G : Grading B] : Grading (Translated B) where
  whiskerLeft_add f g h η θ :=
    LocallyPreadditive.whiskerLeft_add f.1 (g := g.1) (h := h.1) η θ
  add_whiskerRight {_ _ _ f g} η θ h :=
    LocallyPreadditive.add_whiskerRight (f := f.1) (g := g.1) η θ h.1
  deg f g n := Grading.deg f.1 g.1 (n + f.2 - g.2)
  isInternal f g :=
    GradedModule.isInternal_comp_equiv ((Equiv.addRight f.2).trans (Equiv.subRight g.2))
      (Grading.isInternal f.1 g.1)
  id_mem f := Grading.mem_of_eq (by ring) (Grading.id_mem f.1)
  comp_mem hη hθ := Grading.mem_of_eq (by ring) (Grading.comp_mem hη hθ)
  whiskerLeft_mem f g h n _ hη :=
    Grading.mem_of_eq (show n + g.2 - h.2 = n + (f.2 + g.2) - (f.2 + h.2) by ring)
      (Grading.whiskerLeft_mem f.1 hη)
  whiskerRight_mem {_ _ _ f g n _} h hη :=
    Grading.mem_of_eq (show n + f.2 - g.2 = n + (f.2 + h.2) - (g.2 + h.2) by ring)
      (Grading.whiskerRight_mem h.1 hη)
  associator_hom_mem f g h :=
    Grading.mem_of_eq (show (0 : ℤ) = 0 + (f.2 + g.2 + h.2) - (f.2 + (g.2 + h.2)) by ring)
      (Grading.associator_hom_mem f.1 g.1 h.1)
  leftUnitor_hom_mem f :=
    Grading.mem_of_eq (show (0 : ℤ) = 0 + (0 + f.2) - f.2 by ring)
      (Grading.leftUnitor_hom_mem f.1)
  rightUnitor_hom_mem f :=
    Grading.mem_of_eq (show (0 : ℤ) = 0 + (f.2 + 0) - f.2 by ring)
      (Grading.rightUnitor_hom_mem f.1)

end Translated

end CategoryTheory.Bicategory
