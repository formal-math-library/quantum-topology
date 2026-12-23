import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Functors from a quasicategory to the nerve of a category

The functors from a quasicategory `T` to the nerve of a category `V` and their 2-morphisms are the
functors from the homotopy category of `T` to `V` and their natural transformations. So they form a
preadditive category if `V` is one, and composition with a functor to `T` is additive.

## Main definitions

* `ComplementaryLemmas.nerveCells`: the functor to functors on the homotopy category.
* `ComplementaryLemmas.nervePreadditive`: the preadditive structure.

## Main results

* `ComplementaryLemmas.nerveCells_full`, `ComplementaryLemmas.nerveCells_faithful`.
* `ComplementaryLemmas.bijective_whiskerRight_of_bijective_comp`: 2-morphisms to a product of nerves.
* `ComplementaryLemmas.whiskerLeft_add`: composition is additive.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk descOfTruncation)

open InfinityCat InfinityCat.TwoCells

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable (V : Type u) [SmallCategory V] (T : QCat.{u})

/-- The functor that sends a functor from a quasicategory to the nerve of a category to the functor
on the homotopy category. -/
noncomputable def nerveCells :
    (T ⟶ nerveQCat V) ⥤ (((truncation 2).obj T.obj).HomotopyCategory ⥤ V) :=
  toHo ⋙ (Functor.whiskeringRight _ _ _).obj (descOfTruncation (𝟙 ((truncation 2).obj (nerve V))))

variable {V T}

/-- The components of the natural transformation of a homotopy. -/
theorem nerveCells_map_twoCell {e e' : T ⟶ nerveQCat V} (h : T.obj ⊗ Δ[1] ⟶ (nerveQCat V).obj)
    (h₀ : ι₀ ≫ h = e.hom) (h₁ : ι₁ ≫ h = e'.hom) (t : T.obj _⦋0⦌) :
    ((nerveCells V T).map (twoCell h h₀ h₁)).app (Truncated.HomotopyCategory.mk t) =
      nerve.homEquiv (TwoCells.componentEdge h h₀ h₁ t) :=
  (congrArg (fun z => (descOfTruncation (𝟙 ((truncation 2).obj (nerve V)))).map z)
    (toHo_twoCell_app h h₀ h₁ t)).trans
    (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 ((truncation 2).obj (nerve V)))
      (TwoCells.componentEdge h h₀ h₁ t).toTruncated)

/-- The value of the functor on the homotopy category at the class of an edge. -/
theorem nerveCells_obj_map (e : T ⟶ nerveQCat V) {x y : T.obj _⦋0⦌} (d : SSet.Edge x y) :
    ((nerveCells V T).obj e).map (homMk d.toTruncated) = nerve.homEquiv (d.map e.hom) :=
  Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 ((truncation 2).obj (nerve V)))
    (d.map e.hom).toTruncated

/-- Homotopies of functors to the nerve of a category are equal if their 2-morphisms are. -/
theorem eq_of_twoCell_eq {e e' : T ⟶ nerveQCat V} {h h' : T.obj ⊗ Δ[1] ⟶ (nerveQCat V).obj}
    {h₀ : ι₀ ≫ h = e.hom} {h₁ : ι₁ ≫ h = e'.hom} {h₀' : ι₀ ≫ h' = e.hom} {h₁' : ι₁ ≫ h' = e'.hom}
    (hh : (nerveCells V T).map (twoCell h h₀ h₁) = (nerveCells V T).map (twoCell h' h₀' h₁')) :
    h = h' := by
  refine cylinder_hom_ext (Y := nerve V) (h₀.trans h₀'.symm) (h₁.trans h₁'.symm) fun t => ?_
  have key := congrArg (fun θ => θ.app (Truncated.HomotopyCategory.mk t)) hh
  have key' := congrArg SSet.Edge.edge (nerve.homEquiv.injective
    ((nerveCells_map_twoCell h h₀ h₁ t).symm.trans
      (key.trans (nerveCells_map_twoCell h' h₀' h₁' t))))
  exact (component_eq_app_σ h t).symm.trans (key'.trans (component_eq_app_σ h' t))

variable (V T) in
/-- **2-morphisms of functors to a nerve are determined by their components.** -/
theorem nerveCells_faithful : (nerveCells V T).Faithful := by
  refine ⟨fun {e e' m m'} hm => ?_⟩
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨h', h₀', h₁', rfl⟩ := exists_twoCell_eq m'
  obtain rfl := eq_of_twoCell_eq hm
  rfl

variable (V T) in
/-- **Natural transformations are 2-morphisms of functors to a nerve.** -/
theorem nerveCells_full : (nerveCells V T).Full := by
  refine ⟨fun {e e'} θ => ?_⟩
  obtain ⟨w, hw, -⟩ := OrdinaryMonads.exists_map_of_functor (C := V)
    (𝟭 ((truncation 2).obj T.obj).HomotopyCategory)
  have hv (t : T.obj _⦋0⦌) : w.app _ t = nerveEquiv.symm (Truncated.HomotopyCategory.mk t) := by
    have h := congrArg ((nerve ((truncation 2).obj T.obj).HomotopyCategory).δ 1) (hw (.id t))
    rw [← δ_naturality_apply, (SSet.Edge.id t).src_eq] at h
    rw [h]
    exact ComposableArrows.ext₀ rfl
  have he (e : T ⟶ nerveQCat V) : w ≫ nerveMap ((nerveCells V T).obj e) = e.hom := by
    refine hom_ext_of_app_one (Y := nerve V) fun d => ?_
    refine (congrArg ((nerveMap ((nerveCells V T).obj e)).app _) (hw (SSet.Edge.mk' d))).trans ?_
    exact (nerveMap_app_mk₁ _ _).trans ((congrArg ComposableArrows.mk₁
      (nerveCells_obj_map e (SSet.Edge.mk' d))).trans
        (congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply ((SSet.Edge.mk' d).map e.hom))))
  have h₀ : ι₀ ≫ w ▷ Δ[1] ≫ nerveHomotopy θ = e.hom := by
    rw [← he, ι₀_comp_assoc, ι₀_nerveHomotopy]
  have h₁ : ι₁ ≫ w ▷ Δ[1] ≫ nerveHomotopy θ = e'.hom := by
    rw [← he, ι₁_comp_assoc, ι₁_nerveHomotopy]
  refine ⟨twoCell _ h₀ h₁, ?_⟩
  ext X
  obtain ⟨t, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  refine (nerveCells_map_twoCell _ h₀ h₁ t).trans
    (nerve.homEquiv.symm.injective (SSet.Edge.ext ?_))
  refine (congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply _)).trans
    ((HoCat.component_whiskerRight (nerveHomotopy θ) w t).trans ?_)
  exact (congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ nerveHomotopy θ))
    (hv t)).trans (component_nerveHomotopy θ _)

/-- 2-morphisms of functors to a product of nerves are families of 2-morphisms. -/
theorem bijective_whiskerRight_of_bijective_comp {D : QCat.{u}} {ι : Type*}
    {p : ι → (D ⟶ nerveQCat V)}
    (hp : ∀ K : SSet.{u}, Function.Bijective fun (h : K ⟶ D.obj) i => h ≫ (p i).hom)
    (g g' : T ⟶ D) : Function.Bijective fun (α : g ⟶ g') i => Bicategory.whiskerRight α (p i) := by
  have e₀ {h : T.obj ⊗ Δ[1] ⟶ D.obj} (h₀ : ι₀ ≫ h = g.hom) (i : ι) :
      ι₀ ≫ h ≫ (p i).hom = (g ≫ p i).hom := by
    rw [← Category.assoc, h₀]
    rfl
  have e₁ {h : T.obj ⊗ Δ[1] ⟶ D.obj} (h₁ : ι₁ ≫ h = g'.hom) (i : ι) :
      ι₁ ≫ h ≫ (p i).hom = (g' ≫ p i).hom := by
    rw [← Category.assoc, h₁]
    rfl
  constructor
  · intro α α' hα
    obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq α
    obtain ⟨h', h₀', h₁', rfl⟩ := exists_twoCell_eq α'
    obtain rfl : h = h' := (hp _).1 (funext fun i => eq_of_twoCell_eq (congrArg (nerveCells V T).map
      ((twoCell_whiskerRight h h₀ h₁ (p i) (e₀ h₀ i) (e₁ h₁ i)).symm.trans ((congrFun hα i).trans
        (twoCell_whiskerRight h' h₀' h₁' (p i) (e₀ h₀' i) (e₁ h₁' i))))))
    rfl
  · intro β
    choose k k₀ k₁ hk using fun i => exists_twoCell_eq (β i)
    obtain ⟨h, rfl⟩ := (hp _).2 k
    have h₀ : ι₀ ≫ h = g.hom := (hp _).1 (funext fun i => by
      exact (Category.assoc _ _ _).trans (k₀ i))
    have h₁ : ι₁ ≫ h = g'.hom := (hp _).1 (funext fun i => by
      exact (Category.assoc _ _ _).trans (k₁ i))
    exact ⟨twoCell h h₀ h₁, funext fun i =>
      (twoCell_whiskerRight h h₀ h₁ (p i) (e₀ h₀ i) (e₁ h₁ i)).trans (hk i)⟩

section Preadditive

variable (V T) [Preadditive V]

/-- The 1-morphisms of the homotopy 2-category of quasicategories. -/
abbrev QCatHom (S T : QCat.{u}) : Type u :=
  @Quiver.Hom QCat.{u} Bicategory.toCategoryStruct.toQuiver S T

/-- Functors from a quasicategory to the nerve of a preadditive category form a preadditive
category. -/
@[instance_reducible]
noncomputable def nervePreadditive : Preadditive (QCatHom T (nerveQCat V)) :=
  haveI := nerveCells_full V T
  haveI := nerveCells_faithful V T
  .ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful (nerveCells V T))

attribute [local instance] nervePreadditive

variable {V T}

/-- The functor to functors on the homotopy category is additive. -/
theorem nerveCells_map_add {e e' : QCatHom T (nerveQCat V)} (x y : e ⟶ e') :
    (nerveCells V T).map (x + y) = (nerveCells V T).map x + (nerveCells V T).map y :=
  haveI := nerveCells_full V T
  haveI := nerveCells_faithful V T
  (Functor.FullyFaithful.ofFullyFaithful (nerveCells V T)).additive_ofFullyFaithful.map_add

/-- Composition with a functor of quasicategories is additive. -/
theorem whiskerLeft_add {S : QCat.{u}} (j : QCatHom S T) {e e' : QCatHom T (nerveQCat V)}
    (x y : e ⟶ e') : Bicategory.whiskerLeft j (x + y) =
      Bicategory.whiskerLeft j x + Bicategory.whiskerLeft j y := by
  have := nerveCells_faithful V S
  have key (z : e ⟶ e') (s : S.obj _⦋0⦌) : ((nerveCells V S).map
      (Bicategory.whiskerLeft j z)).app (Truncated.HomotopyCategory.mk s) =
        ((nerveCells V T).map z).app (Truncated.HomotopyCategory.mk (j.hom.app _ s)) :=
    congrArg (fun z => (descOfTruncation (𝟙 ((truncation 2).obj (nerve V)))).map z)
      (toHo_whiskerLeft_app j z s)
  refine (nerveCells V S).map_injective ?_
  ext X
  obtain ⟨s, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  refine (key _ s).trans ?_
  rw [nerveCells_map_add, nerveCells_map_add]
  exact congrArg₂ (· + ·) (key x s).symm (key y s).symm

end Preadditive

end ComplementaryLemmas
