/-
Tests for isomorphisms of 2-categories.
-/
import Canon.Bicategory.Isomorphism
import Canon.Lemmas.Bicategory.StrictInverse
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `CategoryTheory.StrictPseudofunctor.IsIsomorphism`

* Examples: the identity strict pseudofunctor and the swap of the two factors of a product of
  bicategories are isomorphisms; a composite of isomorphisms is an isomorphism.
* The notion back: a strict pseudofunctor `Φ` with a strict pseudofunctor `Ψ` such that both
  composites are identity strict pseudofunctors is an isomorphism
  (`isIsomorphism_of_comp_eq_id`).
* Property: an isomorphism reflects isomorphy of 1-morphisms.
* Things that fail: the projection of a product onto its first factor, when the second factor
  has two objects (not injective on objects); the inclusion of a full sub-bicategory that
  misses an object (not surjective on objects), in particular of the empty one; the inclusion
  of the pith of a bicategory that has a 2-morphism without inverse, which is bijective on
  objects and on 1-morphisms but not on 2-morphisms; the strict pseudofunctor of locally
  discrete bicategories induced by the functor from the trivial monoid to the multiplicative
  monoid of natural numbers, which is bijective on objects and on 2-morphisms but not
  surjective on 1-morphisms; the projection of a product onto its first factor, when the second
  factor has two different parallel 1-morphisms (not injective on 1-morphisms), in particular
  for the second factor with one object, two 1-morphisms and exactly one 2-morphism between
  any two of them, where the projection is bijective on objects and on 2-morphisms and
  surjective on 1-morphisms; the projection of a product onto its first factor, when the second
  factor has two different parallel 2-morphisms (not injective on 2-morphisms), in particular
  for the second factor with one object, one 1-morphism and the natural numbers under
  multiplication as 2-morphisms, where the projection is bijective on objects and on
  1-morphisms and surjective on 2-morphisms.
* A criterion: the strict pseudofunctor of locally discrete bicategories induced by a functor
  is an isomorphism exactly when the functor is bijective on objects and on morphisms
  (`isIsomorphism_ofFunctor_iff`).
-/

namespace CategoryTheory.StrictPseudofunctor

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The identity strict pseudofunctor is an isomorphism. -/
theorem isIsomorphism_id : (StrictPseudofunctor.id B).IsIsomorphism :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id, fun _ _ _ _ => Function.bijective_id⟩

/-- A composite of isomorphisms is an isomorphism. -/
theorem IsIsomorphism.comp {Φ : StrictPseudofunctor B C} {Ψ : StrictPseudofunctor C D}
    (hΦ : Φ.IsIsomorphism) (hΨ : Ψ.IsIsomorphism) : (Φ.comp Ψ).IsIsomorphism :=
  ⟨hΨ.1.comp hΦ.1, fun a b => (hΨ.2.1 _ _).comp (hΦ.2.1 a b),
    fun a b f g => (hΨ.2.2 _ _ _ _).comp (hΦ.2.2 a b f g)⟩

/-- Equal strict pseudofunctors have the same values on 1-morphisms. -/
theorem map_heq_of_eq {F G : StrictPseudofunctor B C} (h : F = G) {a b : B} (f : a ⟶ b) :
    HEq (F.map f) (G.map f) := by
  subst h
  rfl

/-- Equal strict pseudofunctors have the same values on 2-morphisms. -/
theorem map₂_heq_of_eq {F G : StrictPseudofunctor B C} (h : F = G) {a b : B} {f g : a ⟶ b}
    (η : f ⟶ g) : HEq (F.map₂ η) (G.map₂ η) := by
  subst h
  rfl

/-- A strict pseudofunctor takes 1-morphisms that are equal, between objects that are equal,
to 1-morphisms that are equal. -/
theorem map_heq_of_heq (F : StrictPseudofunctor B C) {a a' b b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') : HEq (F.map f) (F.map f') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

/-- A strict pseudofunctor takes 2-morphisms that are equal, between 1-morphisms that are
equal, to 2-morphisms that are equal. -/
theorem map₂_heq_of_heq (F : StrictPseudofunctor B C) {a a' b b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (hη : HEq η η') : HEq (F.map₂ η) (F.map₂ η') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hη
  rfl

/-- A 1-morphism can be carried along equalities of its source and its target. -/
theorem exists_heq_hom {a a' b b' : B} (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    ∃ f' : a' ⟶ b', HEq f' f := by
  subst ha hb
  exact ⟨f, HEq.rfl⟩

/-- A 2-morphism can be carried along equalities of its source and its target. -/
theorem exists_heq_hom₂ {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (η : f ⟶ g) :
    ∃ η' : f' ⟶ g', HEq η' η := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨η, HEq.rfl⟩

/-- A strict pseudofunctor `Φ` with a strict pseudofunctor `Ψ` such that `Ψ` after `Φ` is the
identity is injective on objects, on 1-morphisms and on 2-morphisms. -/
theorem injective_of_comp_eq_id {Φ : StrictPseudofunctor B C} {Ψ : StrictPseudofunctor C B}
    (h : Φ.comp Ψ = StrictPseudofunctor.id B) :
    Function.Injective Φ.obj ∧
      (∀ a b : B, Function.Injective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))) ∧
      ∀ (a b : B) (f g : a ⟶ b),
        Function.Injective (Φ.map₂ : (f ⟶ g) → (Φ.map f ⟶ Φ.map g)) := by
  have hobj : ∀ b, Ψ.obj (Φ.obj b) = b := fun b => congrArg (fun F => F.obj b) h
  refine ⟨fun a b hab => ?_, fun a b f g hfg => ?_, fun a b f g η θ hηθ => ?_⟩
  · rw [← hobj a, ← hobj b, hab]
  · have h1 : HEq (Ψ.map (Φ.map f)) f := map_heq_of_eq h f
    have h2 : HEq (Ψ.map (Φ.map g)) g := map_heq_of_eq h g
    rw [hfg] at h1
    exact eq_of_heq (h1.symm.trans h2)
  · have h1 : HEq (Ψ.map₂ (Φ.map₂ η)) η := map₂_heq_of_eq h η
    have h2 : HEq (Ψ.map₂ (Φ.map₂ θ)) θ := map₂_heq_of_eq h θ
    rw [hηθ] at h1
    exact eq_of_heq (h1.symm.trans h2)

/-- The notion back: a strict pseudofunctor `Φ` that has an inverse, a strict pseudofunctor `Ψ`
such that both composites are the identity strict pseudofunctors, is an isomorphism. -/
theorem isIsomorphism_of_comp_eq_id {Φ : StrictPseudofunctor B C} (Ψ : StrictPseudofunctor C B)
    (h : Φ.comp Ψ = StrictPseudofunctor.id B) (h' : Ψ.comp Φ = StrictPseudofunctor.id C) :
    Φ.IsIsomorphism := by
  obtain ⟨i0, i1, i2⟩ := injective_of_comp_eq_id h
  have hobj : ∀ b, Ψ.obj (Φ.obj b) = b := fun b => congrArg (fun F => F.obj b) h
  have hobj' : ∀ c, Φ.obj (Ψ.obj c) = c := fun c => congrArg (fun F => F.obj c) h'
  refine ⟨⟨i0, fun c => ⟨Ψ.obj c, hobj' c⟩⟩, fun a b => ⟨i1 a b, fun g => ?_⟩,
    fun a b f g => ⟨i2 a b f g, fun η => ?_⟩⟩
  · obtain ⟨f, hf⟩ := exists_heq_hom (hobj a) (hobj b) (Ψ.map g)
    refine ⟨f, eq_of_heq ?_⟩
    have h1 : HEq (Φ.map f) (Φ.map (Ψ.map g)) :=
      map_heq_of_heq Φ (hobj a).symm (hobj b).symm hf
    exact h1.trans (map_heq_of_eq h' g)
  · have hf : HEq (Ψ.map (Φ.map f)) f := map_heq_of_eq h f
    have hg : HEq (Ψ.map (Φ.map g)) g := map_heq_of_eq h g
    obtain ⟨θ, hθ⟩ := exists_heq_hom₂ (hobj a) (hobj b) hf hg (Ψ.map₂ η)
    refine ⟨θ, eq_of_heq ?_⟩
    have h1 : HEq (Φ.map₂ θ) (Φ.map₂ (Ψ.map₂ η)) :=
      map₂_heq_of_heq Φ (hobj a).symm (hobj b).symm hf.symm hg.symm hθ
    exact h1.trans (map₂_heq_of_eq h' η)

/-- The swap of the two factors of a product of bicategories is an isomorphism. -/
theorem isIsomorphism_swap : (Bicategory.Prod.swap B C).IsIsomorphism := by
  refine ⟨⟨fun x y h => ?_, fun y => ⟨(y.2, y.1), rfl⟩⟩,
    fun a b => ⟨fun f g h => ?_, fun g => ⟨(g.2, g.1), rfl⟩⟩,
    fun a b f g => ⟨fun η θ h => ?_, fun θ => ⟨(θ.2, θ.1), rfl⟩⟩⟩
  · exact Prod.ext (congrArg (fun z : C × B => z.2) h) (congrArg (fun z : C × B => z.1) h)
  · exact Prod.ext (congrArg (fun z : (a.2 ⟶ b.2) × (a.1 ⟶ b.1) => z.2) h)
      (congrArg (fun z : (a.2 ⟶ b.2) × (a.1 ⟶ b.1) => z.1) h)
  · exact Prod.ext (congrArg (fun z : (f.2 ⟶ g.2) × (f.1 ⟶ g.1) => z.2) h)
      (congrArg (fun z : (f.2 ⟶ g.2) × (f.1 ⟶ g.1) => z.1) h)

/-- An isomorphism reflects isomorphy of 1-morphisms: if the images of `f` and `g` are
isomorphic, so are `f` and `g`. -/
theorem IsIsomorphism.nonempty_iso {Φ : StrictPseudofunctor B C} (hΦ : Φ.IsIsomorphism) {a b : B}
    {f g : a ⟶ b} (e : Φ.map f ≅ Φ.map g) : Nonempty (f ≅ g) := by
  obtain ⟨η, hη⟩ := (hΦ.2.2 a b f g).2 e.hom
  obtain ⟨θ, hθ⟩ := (hΦ.2.2 a b g f).2 e.inv
  refine ⟨⟨η, θ, (hΦ.2.2 a b f f).1 ?_, (hΦ.2.2 a b g g).1 ?_⟩⟩
  · rw [Φ.map₂_comp, hη, hθ, e.hom_inv_id, Φ.map₂_id]
  · rw [Φ.map₂_comp, hη, hθ, e.inv_hom_id, Φ.map₂_id]

/-- The projection of a product of bicategories onto the first factor is not an isomorphism
when the second factor has two different objects: it is not injective on objects. -/
theorem not_isIsomorphism_fst (b : B) (c c' : C) (h : c ≠ c') :
    ¬ (Bicategory.Prod.fst B C).IsIsomorphism := fun hΦ =>
  h (congrArg (fun z : B × C => z.2) (hΦ.1.1 (a₁ := (b, c)) (a₂ := (b, c')) rfl))

end

section

variable {B : Type u₁} {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The inclusion of the full sub-bicategory on a family of objects that misses an object is not
an isomorphism: it is not surjective on objects. -/
theorem not_isIsomorphism_forget (F : B → C) (c : C) (hc : ∀ b, F b ≠ c) :
    ¬ (InducedBicategory.forget (C := C) (F := F)).IsIsomorphism := fun hΦ => by
  obtain ⟨b, hb⟩ := hΦ.1.2 c
  exact hc b hb

end

/-- The inclusion of the empty sub-bicategory into the bicategory with one object whose
1-morphisms are the types is not an isomorphism. -/
theorem not_isIsomorphism_forget_pempty :
    ¬ (InducedBicategory.forget (C := MonoidalSingleObj Type)
      (F := (PEmpty.elim : PEmpty → MonoidalSingleObj Type))).IsIsomorphism :=
  not_isIsomorphism_forget _ (MonoidalSingleObj.star _) fun b => b.elim

section

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

/-- The inclusion of the pith of a bicategory, which has the same objects and 1-morphisms and
only the invertible 2-morphisms, as a strict pseudofunctor. -/
def pithInclusion : StrictPseudofunctor (Pith B) B :=
  StrictPseudofunctor.mk'
    { obj := fun x => x.as
      map := fun f => f.of
      map₂ := fun η => η.iso.hom }

/-- The inclusion of the pith is bijective on objects. -/
theorem pithInclusion_obj_bijective : Function.Bijective (pithInclusion B).obj :=
  ⟨fun _ _ h => congrArg Pith.mk h, fun b => ⟨⟨b⟩, rfl⟩⟩

/-- The inclusion of the pith is bijective on 1-morphisms. -/
theorem pithInclusion_map_bijective (a b : Pith B) :
    Function.Bijective ((pithInclusion B).map : (a ⟶ b) → (a.as ⟶ b.as)) :=
  ⟨fun _ _ h => congrArg Core.mk h, fun f => ⟨⟨f⟩, rfl⟩⟩

variable {B}

/-- The inclusion of the pith of a bicategory that has a 2-morphism without inverse is not an
isomorphism: it is not surjective on 2-morphisms. -/
theorem not_isIsomorphism_pithInclusion {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (hη : ¬ IsIso η) :
    ¬ (pithInclusion B).IsIsomorphism := fun hΦ => by
  obtain ⟨θ, hθ⟩ := (hΦ.2.2 ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩).2 η
  have h : η = θ.iso.hom := hθ.symm
  exact hη (h ▸ inferInstance)

end

/-- In the bicategory with one object whose 1-morphisms are the types and whose 2-morphisms
are the maps, the map from the empty type to a one-point type has no inverse, so the inclusion
of the pith is not an isomorphism. -/
theorem not_isIsomorphism_pithInclusion_types :
    ¬ (pithInclusion (MonoidalSingleObj Type)).IsIsomorphism :=
  not_isIsomorphism_pithInclusion (a := MonoidalSingleObj.star _) (b := MonoidalSingleObj.star _)
    (f := (PEmpty : Type)) (g := (PUnit : Type))
    (TypeCat.ofHom fun x : PEmpty => x.elim) fun _ =>
      PEmpty.elim ((inv (TypeCat.ofHom fun x : PEmpty => x.elim :
        (PEmpty : Type) ⟶ (PUnit : Type)) : (PUnit : Type) ⟶ (PEmpty : Type)) PUnit.unit)

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The strict pseudofunctor between the locally discrete bicategories of two categories that
is induced by a functor: the functor on objects and on 1-morphisms, and on 2-morphisms, which
are equalities of 1-morphisms, the image of the equality. -/
def ofFunctor (F : C ⥤ D) : StrictPseudofunctor (LocallyDiscrete C) (LocallyDiscrete D) :=
  .mk''
    { obj := fun a => ⟨F.obj a.as⟩
      map := fun f => ⟨F.map f.as⟩
      map₂ := fun η => eqToHom (congrArg (fun f => Discrete.mk (F.map f.as))
        (LocallyDiscrete.eq_of_hom η))
      map₂_id := fun _ => Subsingleton.elim _ _
      map₂_comp := fun _ _ => Subsingleton.elim _ _
      map_id := fun a => Discrete.ext (F.map_id a.as)
      map_comp := fun f g => Discrete.ext (F.map_comp f.as g.as)
      map₂_whisker_left := fun _ _ _ _ => Subsingleton.elim _ _
      map₂_whisker_right := fun _ _ => Subsingleton.elim _ _ }

/-- For a functor that is bijective on objects and injective on morphisms, the induced strict
pseudofunctor of locally discrete bicategories is bijective on objects and on 2-morphisms. -/
theorem ofFunctor_bijective (F : C ⥤ D) (hobj : Function.Bijective F.obj)
    (hmap : ∀ a b : C, Function.Injective (F.map : (a ⟶ b) → (F.obj a ⟶ F.obj b))) :
    Function.Bijective (ofFunctor F).obj ∧
      ∀ (a b : LocallyDiscrete C) (f g : a ⟶ b),
        Function.Bijective ((ofFunctor F).map₂ : (f ⟶ g) → ((ofFunctor F).map f ⟶ _)) := by
  refine ⟨⟨fun a b h => ?_, fun d => ?_⟩, fun a b f g => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun θ => ?_⟩⟩
  · exact congrArg LocallyDiscrete.mk (hobj.1 (congrArg LocallyDiscrete.as h))
  · obtain ⟨c, hc⟩ := hobj.2 d.as
    exact ⟨⟨c⟩, congrArg LocallyDiscrete.mk hc⟩
  · have h : f = g :=
      Discrete.ext (hmap _ _ (congrArg Discrete.as (LocallyDiscrete.eq_of_hom θ)))
    exact ⟨eqToHom h, Subsingleton.elim _ _⟩

/-- The strict pseudofunctor of locally discrete bicategories induced by a functor is an
isomorphism exactly when the functor is bijective on objects and on morphisms. -/
theorem isIsomorphism_ofFunctor_iff (F : C ⥤ D) :
    (ofFunctor F).IsIsomorphism ↔ Function.Bijective F.obj ∧
      ∀ a b : C, Function.Bijective (F.map : (a ⟶ b) → (F.obj a ⟶ F.obj b)) := by
  constructor
  · rintro ⟨h0, h1, -⟩
    refine ⟨⟨fun a b h => ?_, fun d => ?_⟩, fun a b => ⟨fun f g h => ?_, fun f => ?_⟩⟩
    · exact congrArg LocallyDiscrete.as (@h0.1 ⟨a⟩ ⟨b⟩ (congrArg LocallyDiscrete.mk h))
    · obtain ⟨c, hc⟩ := h0.2 ⟨d⟩
      exact ⟨c.as, congrArg LocallyDiscrete.as hc⟩
    · exact congrArg Discrete.as
        (@(h1 ⟨a⟩ ⟨b⟩).1 ⟨f⟩ ⟨g⟩ (congrArg Discrete.mk h))
    · obtain ⟨g, hg⟩ := (h1 ⟨a⟩ ⟨b⟩).2 ⟨f⟩
      exact ⟨g.as, congrArg Discrete.as hg⟩
  · rintro ⟨hobj, hmap⟩
    obtain ⟨h0, h2⟩ := ofFunctor_bijective F hobj fun a b => (hmap a b).1
    refine ⟨h0, fun a b => ⟨fun f g h => ?_, fun f => ?_⟩, h2⟩
    · exact Discrete.ext ((hmap _ _).1 (congrArg Discrete.as h))
    · obtain ⟨g, hg⟩ := (hmap _ _).2 f.as
      exact ⟨⟨g⟩, Discrete.ext hg⟩

end

/-- The functor from the one-object category of the trivial monoid to that of the
multiplicative monoid of natural numbers induces a strict pseudofunctor of locally discrete
bicategories that is bijective on objects and on 2-morphisms. -/
theorem ofFunctor_mapHom_bijective :
    Function.Bijective (ofFunctor (SingleObj.mapHom PUnit.{1} ℕ 1)).obj ∧
      ∀ (a b : LocallyDiscrete (SingleObj PUnit.{1})) (f g : a ⟶ b),
        Function.Bijective ((ofFunctor (SingleObj.mapHom PUnit.{1} ℕ 1)).map₂ :
          (f ⟶ g) → ((ofFunctor (SingleObj.mapHom PUnit.{1} ℕ 1)).map f ⟶ _)) :=
  ofFunctor_bijective _ ⟨fun _ _ _ => rfl, fun _ => ⟨SingleObj.star _, rfl⟩⟩
    fun _ _ _ _ _ => rfl

/-- It is not an isomorphism: it is not surjective on 1-morphisms, since the 1-morphism `2`
is not the image of the only 1-morphism of the source. -/
theorem not_isIsomorphism_ofFunctor_mapHom :
    ¬ (ofFunctor (SingleObj.mapHom PUnit.{1} ℕ 1)).IsIsomorphism := fun h => by
  obtain ⟨f, hf⟩ := (((isIsomorphism_ofFunctor_iff _).1 h).2 (SingleObj.star _)
    (SingleObj.star _)).2 (2 : ℕ)
  exact absurd (show (1 : ℕ) = 2 from hf) (by decide)

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The projection of a product of bicategories onto the first factor is not an isomorphism
when the second factor has two different parallel 1-morphisms: it is not injective on
1-morphisms. -/
theorem not_isIsomorphism_fst_of_hom_ne (b : B) {c c' : C} (f g : c ⟶ c') (h : f ≠ g) :
    ¬ (Bicategory.Prod.fst B C).IsIsomorphism := fun hΦ =>
  h (congrArg (fun z : (b ⟶ b) × (c ⟶ c') => z.2)
    ((hΦ.2.1 (b, c) (b, c')).1 (a₁ := (𝟙 b, f)) (a₂ := (𝟙 b, g)) rfl))

end

/-- The bicategory with one object, the two truth values as 1-morphisms, composed by
conjunction, and exactly one 2-morphism between any two 1-morphisms. -/
def TwoArrows : Type := PUnit.{1}

instance : Bicategory.{0, 0} TwoArrows where
  Hom _ _ := Codiscrete Bool
  id _ := ⟨true⟩
  comp f g := ⟨f.as && g.as⟩
  whiskerLeft _ _ _ _ := ()
  whiskerRight _ _ := ()
  associator _ _ _ := Codiscrete.iso _ _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _

section

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

/-- The projection of the product with `TwoArrows` onto the first factor is bijective on
objects and on 2-morphisms, and surjective on 1-morphisms. -/
theorem fst_twoArrows_bijective :
    Function.Bijective (Bicategory.Prod.fst B TwoArrows).obj ∧
      (∀ a b : B × TwoArrows, Function.Surjective
        ((Bicategory.Prod.fst B TwoArrows).map : (a ⟶ b) → (a.1 ⟶ b.1))) ∧
      ∀ (a b : B × TwoArrows) (f g : a ⟶ b), Function.Bijective
        ((Bicategory.Prod.fst B TwoArrows).map₂ : (f ⟶ g) → (f.1 ⟶ g.1)) :=
  ⟨⟨fun _ _ h => Prod.ext h rfl, fun b => ⟨(b, PUnit.unit), rfl⟩⟩,
    fun _ _ f => ⟨(f, ⟨true⟩), rfl⟩,
    fun _ _ _ _ => ⟨fun _ _ h => Prod.ext h rfl, fun η => ⟨(η, ()), rfl⟩⟩⟩

/-- It is not an isomorphism when `B` has an object: it is not injective on 1-morphisms, since
it forgets the truth value. -/
theorem not_isIsomorphism_fst_twoArrows (b : B) :
    ¬ (Bicategory.Prod.fst B TwoArrows).IsIsomorphism :=
  not_isIsomorphism_fst_of_hom_ne b (c := (PUnit.unit : TwoArrows)) (c' := PUnit.unit)
    ⟨true⟩ ⟨false⟩ fun h => Bool.noConfusion (congrArg Codiscrete.as h)

end

/-- The projection of the product of `TwoArrows` with itself onto the first factor is not an
isomorphism. -/
theorem not_isIsomorphism_fst_twoArrows_self :
    ¬ (Bicategory.Prod.fst TwoArrows TwoArrows).IsIsomorphism :=
  not_isIsomorphism_fst_twoArrows TwoArrows PUnit.unit

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The projection of a product of bicategories onto the first factor is not an isomorphism
when the second factor has two different parallel 2-morphisms: it is not injective on
2-morphisms. -/
theorem not_isIsomorphism_fst_of_hom₂_ne (b : B) {c c' : C} {f g : c ⟶ c'} (η θ : f ⟶ g)
    (h : η ≠ θ) : ¬ (Bicategory.Prod.fst B C).IsIsomorphism := fun hΦ =>
  h (congrArg (fun z : (𝟙 b ⟶ 𝟙 b) × (f ⟶ g) => z.2)
    ((hΦ.2.2 (b, c) (b, c') (𝟙 b, f) (𝟙 b, g)).1 (a₁ := (𝟙 _, η)) (a₂ := (𝟙 _, θ)) rfl))

end

/-- The bicategory with one object, one 1-morphism, and the natural numbers as 2-morphisms,
composed by multiplication. -/
def TwoCells : Type := PUnit.{1}

instance : Bicategory.{0, 0} TwoCells where
  Hom _ _ := SingleObj ℕ
  id _ := SingleObj.star ℕ
  comp _ _ := SingleObj.star ℕ
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  id_whiskerLeft η := ((Category.id_comp _).trans (Category.comp_id η)).symm
  whiskerRight_id η := ((Category.id_comp _).trans (Category.comp_id η)).symm
  whisker_exchange η θ := mul_comm (G := ℕ) η θ

section

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

/-- The projection of the product with `TwoCells` onto the first factor is bijective on
objects and on 1-morphisms, and surjective on 2-morphisms. -/
theorem fst_twoCells_bijective :
    Function.Bijective (Bicategory.Prod.fst B TwoCells).obj ∧
      (∀ a b : B × TwoCells, Function.Bijective
        ((Bicategory.Prod.fst B TwoCells).map : (a ⟶ b) → (a.1 ⟶ b.1))) ∧
      ∀ (a b : B × TwoCells) (f g : a ⟶ b), Function.Surjective
        ((Bicategory.Prod.fst B TwoCells).map₂ : (f ⟶ g) → (f.1 ⟶ g.1)) :=
  ⟨⟨fun _ _ h => Prod.ext h rfl, fun b => ⟨(b, PUnit.unit), rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => Prod.ext h rfl, fun f => ⟨(f, SingleObj.star ℕ), rfl⟩⟩,
    fun _ _ _ _ η => ⟨(η, (1 : ℕ)), rfl⟩⟩

/-- It is not an isomorphism when `B` has an object: it is not injective on 2-morphisms, since
it forgets the natural number. -/
theorem not_isIsomorphism_fst_twoCells (b : B) :
    ¬ (Bicategory.Prod.fst B TwoCells).IsIsomorphism :=
  not_isIsomorphism_fst_of_hom₂_ne b (c := (PUnit.unit : TwoCells)) (c' := PUnit.unit)
    (f := SingleObj.star ℕ) (g := SingleObj.star ℕ) (1 : ℕ) (2 : ℕ)
    fun h => absurd (show (1 : ℕ) = 2 from h) (by decide)

end

/-- The projection of the product of `TwoCells` with itself onto the first factor is not an
isomorphism. -/
theorem not_isIsomorphism_fst_twoCells_self :
    ¬ (Bicategory.Prod.fst TwoCells TwoCells).IsIsomorphism :=
  not_isIsomorphism_fst_twoCells TwoCells PUnit.unit

/-- The notion back: the isomorphisms are the strict pseudofunctors with an inverse. -/
theorem isIsomorphism_iff_comp_eq_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (Φ : StrictPseudofunctor B C) :
    Φ.IsIsomorphism ↔ ∃ Ψ : StrictPseudofunctor C B,
      Φ.comp Ψ = StrictPseudofunctor.id B ∧ Ψ.comp Φ = StrictPseudofunctor.id C :=
  isIsomorphism_iff_exists_inverse Φ

end CategoryTheory.StrictPseudofunctor
