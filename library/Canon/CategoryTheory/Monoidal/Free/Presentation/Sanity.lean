/-
Tests for free symmetric monoidal categories on generating objects and morphisms.
-/
import Canon.CategoryTheory.Monoidal.Free.Presentation
import Canon.CategoryTheory.Monoidal.Free.GraphModel.Sanity
import Canon.CategoryTheory.Monoidal.Free.Presentation.Widening.ExampleFreeOnEmpty
import Canon.Lemmas.CategoryTheory.Monoidal.FreeSymmetric.Universal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for free symmetric monoidal categories on a set, a graph and a presentation

* Free on a set: the universal property unpacked (a family of objects is the restriction of a
  symmetric monoidal functor, a family of maps between restrictions comes from exactly one
  monoidal transformation); the one-object discrete category is free on the empty set and is not
  free on a one-point set.
* Free on generating objects and morphisms: existence and uniqueness of lifts, on objects and on
  morphisms.
* The one-object category of `(ℕ, +)` is free on an endomorphism of the unit over the free
  symmetric monoidal category on the empty set.
* Two non-examples in which the generator is sent to an identity.
* Over free bases with generating objects: the notion on a set is given back when there are no
  generating morphisms; an added object and an identity arrow are non-examples; the source's
  graph with two points and the two duality arrows.

* Free on a set, continued (namespace `FreeOnSetSanity`): the term model of tensor words is
  free on every set; two free pairs on the same set are equivalent, compatibly with the
  generators; in a free category the generators are pairwise non-isomorphic and their
  self-symmetries are not identities; conditions (i) and (ii) of the source give the universal
  property back; the unit object is never a free generator, and one of two free generators does
  not generate freely.
* Free on a presentation (namespace `PresentationSanity`): existence and uniqueness of lifts, on
  objects and on morphisms; `B(ℤ/2)` is free on the presentation of `B(ℕ, +)` by the relation
  `f ∘ f = id`; three non-examples (the relation not imposed, an identification without a
  relation, a generator collapsed without a relation).

The tests of the category `F^{G₀,G₁}(C)` itself are in
`Canon.CategoryTheory.Monoidal.Free.GraphModel.Sanity`.
-/

namespace CategoryTheory.GraphModelSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section FreeOnSet

universe w₀ v₀ u₀ v' u'

variable {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F] [MonoidalCategory F] [SymmetricCategory F]
  {ι : Discrete G₀ ⥤ F}

/-- The universal property of a free symmetric monoidal category on a set, existence: every
family of objects of a symmetric monoidal category `C` indexed by `G₀` is, up to isomorphism,
the family of values at the generating objects of a symmetric monoidal functor `F ⥤ C`. -/
theorem exists_lift_of_family (h : IsFreeSymmetricMonoidal.{w₀, v₀, u₀, v', u'} G₀ F ι)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] (x : G₀ → C) :
    ∃ Φ : StrongBraidedFunctor F C, ∀ g, Nonempty (Φ.obj.obj (ι.obj ⟨g⟩) ≅ x g) := by
  have := h.universal C
  exact ⟨_, fun g => ⟨((StrongBraidedFunctor.restrict (C := C) ι).objObjPreimageIso
    (Discrete.functor x)).app ⟨g⟩⟩⟩

/-- The universal property of a free symmetric monoidal category on a set, morphisms: between
two symmetric monoidal functors `F ⥤ C`, every family of maps between the values at the
generating objects is the family of components of exactly one monoidal transformation. -/
theorem existsUnique_hom_of_family (h : IsFreeSymmetricMonoidal.{w₀, v₀, u₀, v', u'} G₀ F ι)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Φ Ψ : StrongBraidedFunctor F C)
    (a : ∀ g, Φ.obj.obj (ι.obj ⟨g⟩) ⟶ Ψ.obj.obj (ι.obj ⟨g⟩)) :
    ∃! θ : Φ ⟶ Ψ, ∀ g, (StrongBraidedFunctor.toNatTrans θ).app (ι.obj ⟨g⟩) = a g := by
  have := h.universal C
  let R := StrongBraidedFunctor.restrict (C := C) ι
  let α : R.obj Φ ⟶ R.obj Ψ := Discrete.natTrans fun g => a g.as
  refine ⟨R.preimage α, fun g => congrArg (fun η : R.obj Φ ⟶ R.obj Ψ => η.app ⟨g⟩)
    (R.map_preimage α), fun θ hθ => R.map_injective ?_⟩
  rw [R.map_preimage α]
  ext ⟨g⟩
  exact hθ g

/-- Example: the one-object discrete category `D1` is a free symmetric monoidal category on the
empty set. -/
theorem isFree_empty :
    IsFreeSymmetricMonoidal.{0, 0, 0, v', u'} PEmpty.{1} FreeEndUnitExample.D1
      FreeEndUnitExample.ιD1 :=
  FreeEndUnitExample.isFreeSymmetricMonoidal_d1

/-- Non-example: the one-object discrete category `D1` is not a free symmetric monoidal category
on a one-point set. A symmetric monoidal functor `D1 ⥤ Type` sends the object to a one-point
type, so the family with value `Bool` is not a restriction. -/
theorem not_isFree_d1_punit :
    ¬ IsFreeSymmetricMonoidal.{0, 0, 0, 0, 1} PUnit.{1} FreeEndUnitExample.D1
      (Discrete.functor fun _ => 𝟙_ FreeEndUnitExample.D1) := by
  intro h
  obtain ⟨Φ, hΦ⟩ := exists_lift_of_family h Type fun _ => (Bool : Type)
  obtain ⟨i⟩ := hΦ PUnit.unit
  have := Φ.property.1
  let j : (PUnit : Type) ≅ Bool := asIso (ε Φ.obj.toFunctor) ≪≫ i
  have h₁ : ∀ b : Bool, (j.hom : (PUnit : Type) ⟶ Bool) ((j.inv : (Bool : Type) ⟶ PUnit) b) = b :=
    fun b => congrArg (fun f : (Bool : Type) ⟶ Bool => f b) j.inv_hom_id
  have h₂ : (j.inv : (Bool : Type) ⟶ PUnit) true = (j.inv : (Bool : Type) ⟶ PUnit) false := rfl
  exact Bool.noConfusion
    ((h₁ true).symm.trans ((congrArg (j.hom : (PUnit : Type) ⟶ Bool) h₂).trans (h₁ false)))

end FreeOnSet

section Free

universe w₁ v₀ u₀ v u v' u'

variable {F₀ : Type u₀} [Category.{v₀} F₀] [MonoidalCategory F₀] [SymmetricCategory F₀]
  {G₁ : Type w₁} {s t : G₁ → F₀} {F : Type u} [Category.{v} F] [MonoidalCategory F]
  [SymmetricCategory F] {J : F₀ ⥤ F} [J.Braided] {j : ∀ f, J.obj (s f) ⟶ J.obj (t f)}

/-- The universal property, existence: over a free `(F, J, j)` every pair `(Φ, H)` in a
symmetric monoidal category `C` is, up to isomorphism, the restriction `(Ψ ∘ J, Ψ ∘ j)` of a
symmetric monoidal functor `Ψ : F ⥤ C`. -/
theorem exists_lift (h : IsFreeSymmetricMonoidalOnGraph.{w₁, v₀, u₀, v, u, v', u'} J j)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (P : GraphModel s t C) :
    ∃ Ψ : StrongBraidedFunctor F C,
      Nonempty ((StrongBraidedFunctor.graphRestrict (C := C) J j).obj Ψ ≅ P) := by
  have := h.universal C
  exact ⟨_, ⟨(StrongBraidedFunctor.graphRestrict (C := C) J j).objObjPreimageIso P⟩⟩

/-- The universal property, uniqueness: two symmetric monoidal functors out of a free
`(F, J, j)` with isomorphic restrictions are isomorphic. -/
theorem lift_unique (h : IsFreeSymmetricMonoidalOnGraph.{w₁, v₀, u₀, v, u, v', u'} J j)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ Ψ' : StrongBraidedFunctor F C)
    (e : (StrongBraidedFunctor.graphRestrict (C := C) J j).obj Ψ ≅
      (StrongBraidedFunctor.graphRestrict (C := C) J j).obj Ψ') : Nonempty (Ψ ≅ Ψ') := by
  have := h.universal C
  exact ⟨(StrongBraidedFunctor.graphRestrict (C := C) J j).preimageIso e⟩

/-- The universal property, morphisms: over a free `(F, J, j)` a monoidal transformation of
the restrictions that commutes with the generators comes from exactly one monoidal
transformation. -/
theorem existsUnique_map_eq (h : IsFreeSymmetricMonoidalOnGraph.{w₁, v₀, u₀, v, u, v', u'} J j)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ Ψ' : StrongBraidedFunctor F C)
    (φ : (StrongBraidedFunctor.graphRestrict (C := C) J j).obj Ψ ⟶
      (StrongBraidedFunctor.graphRestrict (C := C) J j).obj Ψ') :
    ∃! θ : Ψ ⟶ Ψ', (StrongBraidedFunctor.graphRestrict (C := C) J j).map θ = φ := by
  have := h.universal C
  exact ⟨(StrongBraidedFunctor.graphRestrict (C := C) J j).preimage φ,
    Functor.map_preimage _ φ, fun θ hθ =>
      (StrongBraidedFunctor.graphRestrict (C := C) J j).map_injective
        (hθ.trans (Functor.map_preimage _ φ).symm)⟩

end Free

/-- Example in the source's setting: the base `D1` is a free symmetric monoidal category on the
empty set, and over it the one-object category of `(ℕ, +)`, with tensor product also addition, is
free on one generating endomorphism `e : 𝟙 → 𝟙` of the unit: the base functor is the unique one
and the generator goes to `1`. -/
theorem isFree_natAdd :
    IsFreeSymmetricMonoidal.{0, 0, 0, 0, 1} PEmpty.{1} FreeEndUnitExample.D1
        FreeEndUnitExample.ιD1 ∧
      IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 1} (s := FreeEndUnitExample.sD1)
        (t := FreeEndUnitExample.sD1) FreeEndUnitExample.jD1 FreeEndUnitExample.genBN :=
  ⟨FreeEndUnitExample.isFreeSymmetricMonoidal_d1,
    FreeEndUnitExample.isFreeSymmetricMonoidalOnGraph_bN⟩

/-- Non-example: the same category is not free when the generator is sent to the identity
`0`: the morphism `1` is then not reached. -/
theorem not_isFree_natAdd_id :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 0} (s := FreeEndUnitExample.sD1)
      (t := FreeEndUnitExample.sD1) FreeEndUnitExample.jD1 (fun _ => 𝟙 _) :=
  FreeEndUnitExample.not_isFreeSymmetricMonoidalOnGraph_bN_id

/-- Non-example: `Type` over itself with one generator `Bool → Bool` sent to the identity is
not free: the pair (identity functor, negation) is not a restriction, since a restriction sends
the generator to an identity. -/
theorem not_isFree_type_id :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 1, 0, 1, 0, 1} (s := fun _ : Unit => (Bool : Type))
      (t := fun _ : Unit => (Bool : Type)) (𝟭 Type) (fun _ => 𝟙 _) := by
  intro h
  obtain ⟨Ψ, ⟨e⟩⟩ := exists_lift h Type
    (⟨idFunctor Type, fun _ => ↾not⟩ :
      GraphModel (fun _ : Unit => (Bool : Type)) (fun _ : Unit => (Bool : Type)) Type)
  have e₂ : (StrongBraidedFunctor.toNatTrans e.inv.nat).app Bool ≫
      (StrongBraidedFunctor.toNatTrans e.hom.nat).app Bool = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp]
    exact congrArg (fun φ => (StrongBraidedFunctor.toNatTrans (GraphModel.Hom.nat φ)).app Bool)
      e.inv_hom_id
  have hc := e.hom.natTrans_comm ()
  have hg : ((StrongBraidedFunctor.graphRestrict (C := Type) (s := fun _ : Unit => (Bool : Type))
      (t := fun _ : Unit => (Bool : Type)) (𝟭 Type) (fun _ => 𝟙 _)).obj Ψ).gen () = 𝟙 _ :=
    Ψ.obj.toFunctor.map_id _
  rw [hg, Category.id_comp] at hc
  have hgen : (⟨idFunctor Type, fun _ => ↾not⟩ : GraphModel (fun _ : Unit => (Bool : Type))
      (fun _ : Unit => (Bool : Type)) Type).gen () = 𝟙 _ := by
    rw [← Category.id_comp (GraphModel.gen _ ()), ← e₂, Category.assoc, ← hc]
  have hnot : (↾not : (Bool : Type) ⟶ Bool) = 𝟙 _ := hgen
  have := congrArg (fun f : (Bool : Type) ⟶ Bool => f true) hnot
  simp at this

end CategoryTheory.GraphModelSanity

namespace CategoryTheory.FreeOnSetSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal GraphModelSanity

section Universal

universe w₀ v₀ u₀ v' u'

variable {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F] [MonoidalCategory F] [SymmetricCategory F]
  {ι : Discrete G₀ ⥤ F}

/-- Condition (i) of the source, uniqueness: two symmetric monoidal functors out of a free
`(F, ι)` whose restrictions to the generators are naturally isomorphic are isomorphic (by a
monoidal isomorphism). -/
theorem lift_unique_of_family (h : IsFreeSymmetricMonoidal.{w₀, v₀, u₀, v', u'} G₀ F ι)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ Ψ' : StrongBraidedFunctor F C) (e : ι ⋙ Ψ.obj.toFunctor ≅ ι ⋙ Ψ'.obj.toFunctor) :
    Nonempty (Ψ ≅ Ψ') := by
  have := h.universal C
  exact ⟨(StrongBraidedFunctor.restrict (C := C) ι).preimageIso e⟩

/-- Conditions (i) and (ii) of the source together give the universal property back: if every
family of objects is, up to isomorphism, the family of values of a symmetric monoidal functor
at the generators, and every family of maps between such values is the family of components of
exactly one monoidal transformation, then `(F, ι)` is free. -/
theorem isFree_of_conditions
    (h₁ : ∀ (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
      (x : G₀ → C), ∃ Φ : StrongBraidedFunctor F C, ∀ g, Nonempty (Φ.obj.obj (ι.obj ⟨g⟩) ≅ x g))
    (h₂ : ∀ (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
      (Φ Ψ : StrongBraidedFunctor F C) (a : ∀ g, Φ.obj.obj (ι.obj ⟨g⟩) ⟶ Ψ.obj.obj (ι.obj ⟨g⟩)),
      ∃! θ : Φ ⟶ Ψ, ∀ g, (StrongBraidedFunctor.toNatTrans θ).app (ι.obj ⟨g⟩) = a g) :
    IsFreeSymmetricMonoidal.{w₀, v₀, u₀, v', u'} G₀ F ι where
  universal C _ _ _ := by
    let R := StrongBraidedFunctor.restrict (C := C) ι
    have : R.Faithful := ⟨fun {Φ Ψ θ θ'} e => by
      obtain ⟨θ₀, -, huniq⟩ := h₂ C Φ Ψ fun g => (StrongBraidedFunctor.toNatTrans θ).app (ι.obj ⟨g⟩)
      rw [huniq θ fun _ => rfl]
      exact (huniq θ' fun g => (congrArg (fun τ : R.obj Φ ⟶ R.obj Ψ => τ.app ⟨g⟩) e).symm).symm⟩
    have : R.Full := ⟨fun {Φ Ψ} η => by
      obtain ⟨θ, hθ, -⟩ := h₂ C Φ Ψ fun g => η.app ⟨g⟩
      refine ⟨θ, ?_⟩
      ext ⟨g⟩
      exact hθ g⟩
    have : R.EssSurj := ⟨fun P => by
      obtain ⟨Φ, hΦ⟩ := h₁ C fun g => P.obj ⟨g⟩
      exact ⟨Φ, ⟨Discrete.natIso fun g => (hΦ g.as).some⟩⟩⟩
    exact { }

end Universal

section Uniqueness

universe w₀ v u

variable {G₀ : Type w₀} {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F]
  {ι : Discrete G₀ ⥤ F} {F' : Type u} [Category.{v} F'] [MonoidalCategory F']
  [SymmetricCategory F'] {ι' : Discrete G₀ ⥤ F'}

/-- The composite of two symmetric monoidal functors, as a symmetric monoidal functor. -/
def compStrong {F'' : Type u} [Category.{v} F''] [MonoidalCategory F''] [SymmetricCategory F'']
    (Ψ : StrongBraidedFunctor F F') (Ψ' : StrongBraidedFunctor F' F'') :
    StrongBraidedFunctor F F'' :=
  ⟨{ toFunctor := Ψ.obj.toFunctor ⋙ Ψ'.obj.toFunctor, laxBraided := inferInstance }, by
    have := Ψ.property.1
    have := Ψ'.property.1
    refine ⟨by dsimp; infer_instance, fun X Y => ?_⟩
    have := Ψ.property.2 X Y
    have := Ψ'.property.2 (Ψ.obj.obj X) (Ψ.obj.obj Y)
    dsimp; infer_instance⟩

/-- Half of the comparison: over a free pair `(F, ι)`, a symmetric monoidal functor `F ⥤ F'`
followed by one `F' ⥤ F`, compatible with the generators, is isomorphic to the identity. -/
theorem comp_iso_id (h : IsFreeSymmetricMonoidal.{w₀, v, u, v, u} G₀ F ι)
    (Ψ : StrongBraidedFunctor F F') (Ψ' : StrongBraidedFunctor F' F)
    (e : ι ⋙ Ψ.obj.toFunctor ≅ ι') (e' : ι' ⋙ Ψ'.obj.toFunctor ≅ ι) :
    Nonempty (Ψ.obj.toFunctor ⋙ Ψ'.obj.toFunctor ≅ 𝟭 F) := by
  let I : StrongBraidedFunctor F F := FreeEndUnitExample.idSBF F
  have e₀ : ι ⋙ (compStrong Ψ Ψ').obj.toFunctor ≅ ι ⋙ I.obj.toFunctor :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ e' ≪≫
      (Functor.rightUnitor ι).symm
  obtain ⟨i⟩ := lift_unique_of_family h F (compStrong Ψ Ψ') I e₀
  exact ⟨NatIso.ofComponents (fun X => StrongBraidedFunctor.appIso i X)
    fun f => (StrongBraidedFunctor.toNatTrans i.hom).naturality f⟩

/-- Uniqueness of the free symmetric monoidal category on a set: two free pairs `(F, ι)` and
`(F', ι')` on the same set are related by symmetric monoidal functors compatible with `ι` and
`ι'` and inverse to each other up to isomorphism. -/
theorem exists_comparison (h : IsFreeSymmetricMonoidal.{w₀, v, u, v, u} G₀ F ι)
    (h' : IsFreeSymmetricMonoidal.{w₀, v, u, v, u} G₀ F' ι') :
    ∃ (Ψ : StrongBraidedFunctor F F') (Ψ' : StrongBraidedFunctor F' F),
      Nonempty (ι ⋙ Ψ.obj.toFunctor ≅ ι') ∧ Nonempty (ι' ⋙ Ψ'.obj.toFunctor ≅ ι) ∧
      Nonempty (Ψ.obj.toFunctor ⋙ Ψ'.obj.toFunctor ≅ 𝟭 F) ∧
      Nonempty (Ψ'.obj.toFunctor ⋙ Ψ.obj.toFunctor ≅ 𝟭 F') := by
  have := h.universal F'
  have := h'.universal F
  let R := StrongBraidedFunctor.restrict (C := F') ι
  let R' := StrongBraidedFunctor.restrict (C := F) ι'
  let e : ι ⋙ (R.objPreimage ι').obj.toFunctor ≅ ι' := R.objObjPreimageIso ι'
  let e' : ι' ⋙ (R'.objPreimage ι).obj.toFunctor ≅ ι := R'.objObjPreimageIso ι
  exact ⟨R.objPreimage ι', R'.objPreimage ι, ⟨e⟩, ⟨e'⟩, comp_iso_id h _ _ e e',
    comp_iso_id h' _ _ e' e⟩

/-- In particular two free pairs on the same set are equivalent categories, compatibly with the
generators. -/
theorem exists_equivalence (h : IsFreeSymmetricMonoidal.{w₀, v, u, v, u} G₀ F ι)
    (h' : IsFreeSymmetricMonoidal.{w₀, v, u, v, u} G₀ F' ι') :
    ∃ E : F ≌ F', Nonempty (ι ⋙ E.functor ≅ ι') := by
  obtain ⟨Ψ, Ψ', ⟨e⟩, -, ⟨i⟩, ⟨i'⟩⟩ := exists_comparison h h'
  exact ⟨CategoryTheory.Equivalence.mk Ψ.obj.toFunctor Ψ'.obj.toFunctor i.symm i', ⟨e⟩⟩

end Uniqueness

section Properties

universe w₀ v₀ u₀

variable {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F] [MonoidalCategory F] [SymmetricCategory F]
  {ι : Discrete G₀ ⥤ F}

/-- The generators of a free symmetric monoidal category are pairwise non-isomorphic (in the
list realisation of the source: one-letter lists with different letters). -/
theorem eq_of_iso (h : IsFreeSymmetricMonoidal.{w₀, v₀, u₀, 0, 1} G₀ F ι) {x y : G₀}
    (e : ι.obj ⟨x⟩ ≅ ι.obj ⟨y⟩) : x = y := by
  obtain ⟨Ψ, hΨ⟩ := exists_lift_of_family h Type fun z => PLift (z = x)
  obtain ⟨ix⟩ := hΨ x
  obtain ⟨iy⟩ := hΨ y
  have e' := Ψ.obj.toFunctor.mapIso e
  exact (iy.hom (e'.hom (ix.inv ⟨rfl⟩))).down.symm

/-- The symmetry of a generator of a free symmetric monoidal category with itself is not the
identity (in the list realisation of the source: the transposition of the list `(x, x)`). -/
theorem braiding_ne_id (h : IsFreeSymmetricMonoidal.{w₀, v₀, u₀, 0, 1} G₀ F ι) (x : G₀) :
    (β_ (ι.obj ⟨x⟩) (ι.obj ⟨x⟩)).hom ≠ 𝟙 _ := by
  intro hβ
  obtain ⟨Ψ, hΨ⟩ := exists_lift_of_family h Type fun _ => Bool
  obtain ⟨i⟩ := hΨ x
  have := Ψ.property.2
  have hb := Functor.LaxBraided.braided (F := Ψ.obj.toFunctor) (ι.obj ⟨x⟩) (ι.obj ⟨x⟩)
  rw [hβ, Ψ.obj.toFunctor.map_id, Category.comp_id] at hb
  have hβ' : (β_ (Ψ.obj.obj (ι.obj ⟨x⟩)) (Ψ.obj.obj (ι.obj ⟨x⟩))).hom = 𝟙 _ := by
    rw [← cancel_mono (μ Ψ.obj.toFunctor _ _), Category.id_comp]
    exact hb.symm
  let a : Ψ.obj.obj (ι.obj ⟨x⟩) := i.inv true
  let b : Ψ.obj.obj (ι.obj ⟨x⟩) := i.inv false
  have hab : a = b := by
    have := congrArg (fun f : (Ψ.obj.obj (ι.obj ⟨x⟩) ⊗ Ψ.obj.obj (ι.obj ⟨x⟩) : Type) ⟶ _ =>
      (f (a, b)).1) hβ'
    dsimp only at this
    rw [braiding_hom_apply] at this
    exact this.symm
  have := congrArg (fun c => i.hom c) hab
  simp [a, b] at this

/-- Non-example: the unit object of a symmetric monoidal category is never a free generator,
since its symmetry with itself is the identity. -/
theorem not_isFree_unit :
    ¬ IsFreeSymmetricMonoidal.{0, v₀, u₀, 0, 1} Unit F (Discrete.functor fun _ => 𝟙_ F) := by
  intro h
  refine braiding_ne_id h () ?_
  change (β_ (𝟙_ F) (𝟙_ F)).hom = 𝟙 _
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

end Properties

section TermModel

open FreeSymmetricMonoidalCategory

universe u v' u'

/-- Example: the term model, whose objects are the tensor words in the elements of `G` and whose
morphisms are the formal composites of associators, unitors and symmetries modulo the laws of a
symmetric monoidal category, is free on `G`, for every set `G`. The source realises `F(G₀)` by
lists and permutations instead; any two realisations are equivalent (`exists_equivalence`). -/
theorem isFree_termModel (G : Type u) :
    IsFreeSymmetricMonoidal.{u, u, u, v', u'} G (FreeSymmetricMonoidalCategory G) (ι G) :=
  ⟨fun C _ _ _ => isEquivalence_restrict_ι G C⟩

/-- Every free symmetric monoidal category on `G` (in the universe of `G`) is equivalent to the
term model, compatibly with the generators. -/
theorem exists_equivalence_termModel {G : Type u} {F : Type u} [Category.{u} F]
    [MonoidalCategory F] [SymmetricCategory F] {ι' : Discrete G ⥤ F}
    (h : IsFreeSymmetricMonoidal.{u, u, u, u, u} G F ι') :
    ∃ E : FreeSymmetricMonoidalCategory G ≌ F, Nonempty (ι G ⋙ E.functor ≅ ι') :=
  exists_equivalence (isFree_termModel G) h

/-- In the term model on two letters the symmetry of the one-letter word with itself is not the
identity, and the two one-letter words are not isomorphic. -/
theorem braiding_of_ne_id_and_not_iso :
    (β_ (of true : FreeSymmetricMonoidalCategory Bool) (of true)).hom ≠ 𝟙 _ ∧
      IsEmpty ((of true : FreeSymmetricMonoidalCategory Bool) ≅ of false) :=
  ⟨braiding_ne_id (isFree_termModel Bool) true,
    ⟨fun e => absurd (eq_of_iso (isFree_termModel Bool) (x := true) (y := false) e) (by decide)⟩⟩

/-- Non-example: the free symmetric monoidal category on two generators is not free on one of
them: a monoidal transformation is not determined by its component there. -/
theorem not_isFree_termModel_bool :
    ¬ IsFreeSymmetricMonoidal.{0, 0, 0, 0, 1} Unit (FreeSymmetricMonoidalCategory Bool)
      (Discrete.functor fun _ => of true) := by
  intro h
  let Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Bool) Type :=
    projectStrong fun _ => Bool
  obtain ⟨θ₀, -, huniq⟩ := existsUnique_hom_of_family h Type Ψ Ψ fun _ => 𝟙 _
  let θ : Ψ ⟶ Ψ := extendHom Ψ Ψ fun b => if b then 𝟙 _ else ↾not
  have h₁ : θ = θ₀ := huniq θ fun _ => rfl
  have h₂ : 𝟙 Ψ = θ₀ := huniq (𝟙 Ψ) fun _ => rfl
  have h₃ : (StrongBraidedFunctor.toNatTrans θ).app (of false) = ↾not := rfl
  have h₄ : (StrongBraidedFunctor.toNatTrans (𝟙 Ψ)).app (of false) = 𝟙 _ := rfl
  have h₅ := congrArg (fun τ : Ψ ⟶ Ψ => (StrongBraidedFunctor.toNatTrans τ).app (of false))
    (h₁.trans h₂.symm)
  rw [h₃, h₄] at h₅
  have h₆ : (not true) = true := congrArg (fun f : (Bool : Type) ⟶ Bool => f true) h₅
  exact absurd h₆ (by decide)

end TermModel

end CategoryTheory.FreeOnSetSanity

namespace CategoryTheory.FreeOnGraphSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal FreeSymmetricMonoidalCategory
  GraphModelSanity

universe u v v' u'

/-- The source and target map of a graph without generating morphisms. -/
abbrev noArrow (G : Type u) : PEmpty.{1} → FreeSymmetricMonoidalCategory G := fun f => f.elim

/-- The notion on a set is given back: with no generating morphisms, the free symmetric monoidal
category on a set `G`, of any size, is free on the graph `(G, ∅)`, by the identity functor. -/
theorem isFree_noArrow (G : Type u) :
    IsFreeSymmetricMonoidalOnGraph.{0, u, u, u, u, v', u'} (s := noArrow G) (t := noArrow G)
      (𝟭 (FreeSymmetricMonoidalCategory G)) (fun f => f.elim) := by
  refine ⟨fun C _ _ _ => ?_⟩
  let R := StrongBraidedFunctor.graphRestrict (C := C) (s := noArrow G) (t := noArrow G)
    (𝟭 (FreeSymmetricMonoidalCategory G)) (fun f => f.elim)
  have : R.Faithful := ⟨fun {Φ Ψ θ θ'} h => hom_ext fun x =>
    congrArg (fun φ : R.obj Φ ⟶ R.obj Ψ =>
      (StrongBraidedFunctor.toNatTrans φ.nat).app (of x)) h⟩
  have : R.Full := ⟨fun {Φ Ψ} φ => by
    refine ⟨extendHom Φ Ψ fun x => (StrongBraidedFunctor.toNatTrans φ.nat).app (of x), ?_⟩
    exact GraphModel.Hom.ext (hom_ext fun x => rfl)⟩
  have : R.EssSurj := ⟨fun P => by
    let e : (R.obj P.fn).fn ≅ P.fn :=
      { hom := extendHom _ _ fun _ => 𝟙 _
        inv := extendHom _ _ fun _ => 𝟙 _
        hom_inv_id := hom_ext fun _ => Category.comp_id _
        inv_hom_id := hom_ext fun _ => Category.comp_id _ }
    exact ⟨P.fn,
      ⟨{ hom := GraphModel.Hom.mk e.hom fun f => f.elim
         inv := GraphModel.Hom.mk e.inv fun f => f.elim
         hom_inv_id := GraphModel.Hom.ext e.hom_inv_id
         inv_hom_id := GraphModel.Hom.ext e.inv_hom_id }⟩⟩⟩
  exact { }

/-- Non-example: one more generating object.  The free symmetric monoidal category on one object
is not free on the empty graph over the one on no objects: a monoidal transformation may be
anything at the new object. -/
theorem not_isFree_addObject :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 1}
      (s := fun f : PEmpty.{1} => (f.elim : FreeSymmetricMonoidalCategory PEmpty.{1}))
      (t := fun f : PEmpty.{1} => (f.elim : FreeSymmetricMonoidalCategory PEmpty.{1}))
      (project fun x : PEmpty.{1} => (x.elim : FreeSymmetricMonoidalCategory Unit))
      (fun f => f.elim) := by
  intro h
  let J := project fun x : PEmpty.{1} => (x.elim : FreeSymmetricMonoidalCategory Unit)
  let Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Unit) Type :=
    projectStrong fun _ => PEmpty
  let Ψ' : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Unit) Type :=
    projectStrong fun _ => PUnit
  let R := StrongBraidedFunctor.graphRestrict (C := Type) (s := noArrow PEmpty.{1})
    (t := noArrow PEmpty.{1}) J (fun f => f.elim)
  let e : (R.obj Ψ).fn ≅ (R.obj Ψ').fn :=
    { hom := extendHom _ _ fun x => x.elim
      inv := extendHom _ _ fun x => x.elim
      hom_inv_id := hom_ext fun x => x.elim
      inv_hom_id := hom_ext fun x => x.elim }
  obtain ⟨i⟩ := lift_unique h Type Ψ Ψ'
    { hom := GraphModel.Hom.mk e.hom fun f => f.elim
      inv := GraphModel.Hom.mk e.inv fun f => f.elim
      hom_inv_id := GraphModel.Hom.ext e.hom_inv_id
      inv_hom_id := GraphModel.Hom.ext e.inv_hom_id }
  exact ((StrongBraidedFunctor.appIso i (of ())).inv PUnit.unit : PEmpty).elim

/-- Non-example: adjoining a generating endomorphism of a generating object and sending it to the
identity adds nothing, so the free symmetric monoidal category on the object is not free on that
graph: negation of a two-element set is not an identity. -/
theorem not_isFree_identityArrow :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 1}
      (s := fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit))
      (t := fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit))
      (𝟭 (FreeSymmetricMonoidalCategory Unit)) (fun _ => 𝟙 _) := by
  intro h
  obtain ⟨Ψ, ⟨e⟩⟩ := exists_lift h Type
    (⟨projectStrong fun _ => Bool, fun _ => ↾not⟩ :
      GraphModel (fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit))
        (fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit)) Type)
  have e₂ := congrArg
    (fun φ => (StrongBraidedFunctor.toNatTrans (GraphModel.Hom.nat φ)).app (of ())) e.inv_hom_id
  have hc := e.hom.natTrans_comm ()
  have hg : ((StrongBraidedFunctor.graphRestrict (C := Type)
      (s := fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit))
      (t := fun _ : Unit => (of () : FreeSymmetricMonoidalCategory Unit))
      (𝟭 (FreeSymmetricMonoidalCategory Unit)) (fun _ => 𝟙 _)).obj Ψ).gen () = 𝟙 _ :=
    Ψ.obj.toFunctor.map_id _
  rw [hg, Category.id_comp] at hc
  have hnot : (↾not : (Bool : Type) ⟶ Bool) = 𝟙 _ := by
    change (StrongBraidedFunctor.toNatTrans e.inv.nat).app (of ()) ≫
      (StrongBraidedFunctor.toNatTrans e.hom.nat).app (of ()) = 𝟙 _ at e₂
    exact (((Category.id_comp _).symm.trans (congrArg (· ≫ ↾not) e₂.symm)).trans
      (Category.assoc _ _ _)).trans ((congrArg _ hc.symm).trans e₂)
  simpa using congrArg (fun f : (Bool : Type) ⟶ Bool => f true) hnot

section Duality

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F]

/-- The generating objects `•+`, `•-` of the one-dimensional oriented example of the source. -/
abbrev point (b : Bool) : FreeSymmetricMonoidalCategory Bool := of b

/-- Sources of the generators `b` (index `true`) and `d` (index `false`): `s b = ()` and
`s d = (•-, •+)`. -/
abbrev dualitySource : Bool → FreeSymmetricMonoidalCategory Bool :=
  fun f => if f then 𝟙_ _ else point false ⊗ point true

/-- Targets of the generators: `t b = (•+, •-)` and `t d = ()`. -/
abbrev dualityTarget : Bool → FreeSymmetricMonoidalCategory Bool :=
  fun f => if f then point true ⊗ point false else 𝟙_ _

/-- The source's example `({•+, •-}, {b, d})`: out of a free symmetric monoidal category on it
there is, for all sets `U`, `W` and all maps `1 → U × W`, `W × U → 1`, a symmetric monoidal
functor to `Type` that takes these values on the generators. -/
theorem exists_functor_duality {J : FreeSymmetricMonoidalCategory Bool ⥤ F} [J.Braided]
    {j : ∀ f, J.obj (dualitySource f) ⟶ J.obj (dualityTarget f)}
    (h : IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, v, u, 0, 1} (s := dualitySource)
      (t := dualityTarget) J j)
    (U W : Type) (b : 𝟙_ Type ⟶ U ⊗ W) (d : W ⊗ U ⟶ 𝟙_ Type) :
    ∃ (Ψ : StrongBraidedFunctor F Type) (_ : Ψ.obj.obj (J.obj (point true)) ≅ U)
      (_ : Ψ.obj.obj (J.obj (point false)) ≅ W),
        Nonempty ((StrongBraidedFunctor.graphRestrict (C := Type) J j).obj Ψ ≅
          (⟨projectStrong fun c => if c then U else W, fun
            | true => b
            | false => d⟩ : GraphModel dualitySource dualityTarget Type)) := by
  obtain ⟨Ψ, ⟨e⟩⟩ := exists_lift h Type
    (⟨projectStrong fun c => if c then U else W, fun
      | true => b
      | false => d⟩ : GraphModel dualitySource dualityTarget Type)
  let i := fun X => StrongBraidedFunctor.appIso
    ({ hom := e.hom.nat
       inv := e.inv.nat
       hom_inv_id := congrArg GraphModel.Hom.nat e.hom_inv_id
       inv_hom_id := congrArg GraphModel.Hom.nat e.inv_hom_id } :
      (StrongBraidedFunctor.precomp J).obj Ψ ≅ projectStrong fun c => if c then U else W) X
  exact ⟨Ψ, i (point true), i (point false), ⟨e⟩⟩

/-- In any free symmetric monoidal category on that graph the two generating objects are not
isomorphic: a functor to `Type` may send them to a two-element and to a one-element set. -/
theorem duality_points_not_iso {J : FreeSymmetricMonoidalCategory Bool ⥤ F} [J.Braided]
    {j : ∀ f, J.obj (dualitySource f) ⟶ J.obj (dualityTarget f)}
    (h : IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, v, u, 0, 1} (s := dualitySource)
      (t := dualityTarget) J j) :
    IsEmpty (J.obj (point true) ≅ J.obj (point false)) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨Ψ, eU, eW, -⟩ := exists_functor_duality h Bool PUnit
    (↾fun _ => (true, PUnit.unit)) (↾fun _ => PUnit.unit)
  let q : (Bool : Type) ≅ PUnit := eU.symm ≪≫ Ψ.obj.mapIso i ≪≫ eW
  have : true = false := by
    have key := fun x => congrArg (fun f : (Bool : Type) ⟶ Bool => f x) q.hom_inv_id
    exact (key true).symm.trans (key false)
  cases this

end Duality

end CategoryTheory.FreeOnGraphSanity

namespace CategoryTheory.PresentationSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal FreeEndUnitExample

section Universal

universe v₁ u₁ v u v' u'

variable {F₁ : Type u₁} [Category.{v₁} F₁] [MonoidalCategory F₁] [SymmetricCategory F₁]
  {rel : HomRel F₁} {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F]
  {S : F₁ ⥤ F} [S.Braided]

/-- Every symmetric monoidal functor of the form `Ψ ∘ S` identifies the related pairs, when `S`
does. -/
theorem precomp_respectsRel
    (h : IsFreeSymmetricMonoidalOnPresentation.{v₁, u₁, v, u, v', u'} rel S)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ : StrongBraidedFunctor F C) ⦃X Y : F₁⦄ (f₁ f₂ : X ⟶ Y) (hf : rel f₁ f₂) :
    Ψ.obj.map (S.map f₁) = Ψ.obj.map (S.map f₂) :=
  congrArg (fun g => Ψ.obj.map g) (h.map_rel f₁ f₂ hf)

/-- The universal property, existence: over a free `(F, S)` every symmetric monoidal functor
`Φ : F₁ ⥤ C` that identifies the related pairs is, up to monoidal isomorphism, of the form
`Ψ ∘ S` for a symmetric monoidal functor `Ψ : F ⥤ C`. -/
theorem exists_lift (h : IsFreeSymmetricMonoidalOnPresentation.{v₁, u₁, v, u, v', u'} rel S)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Φ : StrongBraidedFunctor F₁ C)
    (hΦ : ∀ ⦃X Y : F₁⦄ (f₁ f₂ : X ⟶ Y), rel f₁ f₂ → Φ.obj.map f₁ = Φ.obj.map f₂) :
    ∃ Ψ : StrongBraidedFunctor F C,
      Nonempty ((StrongBraidedFunctor.precomp S).obj Ψ ≅ Φ) := by
  have := h.universal C
  let L := ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) rel)
    (StrongBraidedFunctor.precomp S) fun Ψ _ _ f₁ f₂ hf =>
      congrArg (fun g => Ψ.obj.map g) (h.map_rel f₁ f₂ hf)
  exact ⟨L.objPreimage ⟨Φ, hΦ⟩,
    ⟨(ObjectProperty.ι _).mapIso (L.objObjPreimageIso ⟨Φ, hΦ⟩)⟩⟩

/-- The universal property, uniqueness: two symmetric monoidal functors out of a free `(F, S)`
with isomorphic composites with `S` are isomorphic. -/
theorem lift_unique (h : IsFreeSymmetricMonoidalOnPresentation.{v₁, u₁, v, u, v', u'} rel S)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ Ψ' : StrongBraidedFunctor F C)
    (e : (StrongBraidedFunctor.precomp S).obj Ψ ≅ (StrongBraidedFunctor.precomp S).obj Ψ') :
    Nonempty (Ψ ≅ Ψ') := by
  have := h.universal C
  let L := ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) rel)
    (StrongBraidedFunctor.precomp S) fun Ψ _ _ f₁ f₂ hf =>
      congrArg (fun g => Ψ.obj.map g) (h.map_rel f₁ f₂ hf)
  exact ⟨L.preimageIso (ObjectProperty.isoMk _ e)⟩

/-- The universal property, morphisms: over a free `(F, S)` every monoidal transformation
`Ψ ∘ S ⟶ Ψ' ∘ S` is the whiskering with `S` of exactly one monoidal transformation
`Ψ ⟶ Ψ'`. -/
theorem existsUnique_whisker
    (h : IsFreeSymmetricMonoidalOnPresentation.{v₁, u₁, v, u, v', u'} rel S)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Ψ Ψ' : StrongBraidedFunctor F C)
    (θ : (StrongBraidedFunctor.precomp S).obj Ψ ⟶ (StrongBraidedFunctor.precomp S).obj Ψ') :
    ∃! θ' : Ψ ⟶ Ψ', (StrongBraidedFunctor.precomp S).map θ' = θ := by
  have := h.universal C
  let L := ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) rel)
    (StrongBraidedFunctor.precomp S) fun Ψ _ _ f₁ f₂ hf =>
      congrArg (fun g => Ψ.obj.map g) (h.map_rel f₁ f₂ hf)
  let η : L.obj Ψ ⟶ L.obj Ψ' := ObjectProperty.homMk θ
  refine ⟨L.preimage η, ?_, fun θ' hθ' => L.map_injective ?_⟩
  · exact congrArg (fun τ : L.obj Ψ ⟶ L.obj Ψ' => τ.hom) (L.map_preimage η)
  · rw [L.map_preimage]
    ext : 1
    exact hθ'

end Universal

/-- Example: `B(ℤ/2)` is free on the presentation of `B(ℕ, +)` (free on one endomorphism `f` of
the unit) by the single relation `f ∘ f = id`, via reduction mod `2`. -/
theorem isFree_zmod2.{v', u'} :
    IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, v', u'} relZ2 sZ2 :=
  isFreeSymmetricMonoidalOnPresentation_bZ2

/-- The source's setting: in the example the category `F₁ = B(ℕ, +)` carrying the relation is
itself free on a graph, as `F(G₀, G₁)` is in the source. -/
theorem isFree_zmod2_over_free_graph :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 1} (s := sD1) (t := sD1) jD1 genBN ∧
      IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 1} relZ2 sZ2 :=
  ⟨isFreeSymmetricMonoidalOnGraph_bN, isFreeSymmetricMonoidalOnPresentation_bZ2⟩

/-- Non-example: the identity of `B(ℕ, +)` does not identify the related pair `(f ∘ f, id)`. -/
theorem not_isFree_natAdd_id :
    ¬ IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 0} relZ2 (𝟭 BN) :=
  not_isFreeSymmetricMonoidalOnPresentation_bN_id

/-- Non-example: without the relation, reduction mod `2` is not free: it identifies `f ∘ f`
with the identity though no relation says so, and the identity functor of `B(ℕ, +)` does not
factor through it. -/
theorem not_isFree_zmod2_of_no_relation :
    ¬ IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 0} (fun _ _ _ _ => False) sZ2 := by
  intro h
  obtain ⟨Ψ, ⟨e⟩⟩ := exists_lift h BN (idSBF BN) fun _ _ _ _ hf => hf.elim
  have hnat := (StrongBraidedFunctor.toNatTrans e.hom).naturality (homBN 2)
  have h₀ : sZ2.map (homBN 2) = 𝟙 _ := BM.hom_ext (by rw [elt_sZ2_map]; decide)
  have h₁ : ((StrongBraidedFunctor.precomp sZ2).obj Ψ).obj.map (homBN 2) = 𝟙 _ :=
    (congrArg (fun g => Ψ.obj.map g) h₀).trans (Ψ.obj.toFunctor.map_id _)
  rw [h₁, Category.id_comp] at hnat
  have h₂ := congrArg BM.elt hnat
  rw [BM.elt_comp] at h₂
  have h₃ := congrArg Multiplicative.toAdd h₂
  change _ = Multiplicative.toAdd (BM.elt (homBN 2) * _) at h₃
  simp only [toAdd_mul] at h₃
  change _ = 2 + _ at h₃
  omega

section Collapse

open FreeSymmetricMonoidalCategory

/-- Non-example: the symmetric monoidal functor from the free symmetric monoidal category on
one generator to the one on no generators that sends the generator to the unit is not free on
the presentation without relations: it identifies the generator with the unit, which no
symmetric monoidal functor out of the source need do. -/
theorem not_isFree_project_unit :
    ¬ IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 0}
      (F₁ := FreeSymmetricMonoidalCategory Unit) (fun _ _ _ _ => False)
      (project fun _ : Unit => 𝟙_ (FreeSymmetricMonoidalCategory PEmpty)) := by
  intro h
  obtain ⟨Ψ, ⟨e⟩⟩ := exists_lift h (FreeSymmetricMonoidalCategory Unit)
    (idSBF (FreeSymmetricMonoidalCategory Unit)) fun _ _ _ _ hf => hf.elim
  have := Ψ.property.1
  let i : 𝟙_ (FreeSymmetricMonoidalCategory Unit) ≅ of () :=
    asIso (ε Ψ.obj.toFunctor) ≪≫ StrongBraidedFunctor.appIso e (of ())
  let P : FreeSymmetricMonoidalCategory Unit ⥤ Type := project fun _ => PEmpty
  exact ((P.mapIso i).hom PUnit.unit : PEmpty).elim

end Collapse

end CategoryTheory.PresentationSanity
