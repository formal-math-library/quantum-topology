import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Functors that are fully faithful on some objects alone

For the tests of Satake functors: an object `w` of a category that is no retract of an object with
a property `P` gives a functor that is bijective on the maps between objects with the property, but
neither on those from them to `w` nor on those back.

## Main definitions and results

* `LanglandsStatement.SatakeMapSanity.withMaps P w`: the functor, with `bijective_withMaps_map` and
  `not_surjective_withMaps_map`.
* `LanglandsStatement.SatakeMapSanity.ofHoFunctor`: a functor on the homotopy category of a
  simplicial set as a map of simplicial sets.
-/

noncomputable section

universe u v

open CategoryTheory Opposite

namespace LanglandsStatement.SatakeMapSanity

section Category

variable {C : Type u} [SmallCategory C] (P : ObjectProperty C)

/-- A map passes through an object with the property `P`. -/
def PassesThrough {x y : C} (f : x ⟶ y) : Prop :=
  ∃ (z : C) (g : x ⟶ z) (h : z ⟶ y), P z ∧ g ≫ h = f

/-- The relation that identifies the maps through objects with the property `P`. -/
def throughObjects : HomRel C := fun _ _ f g => f = g ∨ PassesThrough P f ∧ PassesThrough P g

variable {P} in
/-- A map through an object with the property stays one when maps come before and after it. -/
theorem PassesThrough.comp {w x y z : C} {f : x ⟶ y} (a : w ⟶ x) (b : y ⟶ z) :
    PassesThrough P f → PassesThrough P (a ≫ f ≫ b)
  | ⟨v, g, h, hv, e⟩ => ⟨v, a ≫ g, h ≫ b, hv, by simp [← e]⟩

instance : Congruence (throughObjects P) where
  comp_left f _ _ := Or.imp (congrArg (f ≫ ·)) (And.imp (fun h => by simpa using h.comp f (𝟙 _))
    fun h => by simpa using h.comp f (𝟙 _))
  comp_right g := Or.imp (congrArg (· ≫ g)) (And.imp (fun h => by simpa using h.comp (𝟙 _) g)
    fun h => by simpa using h.comp (𝟙 _) g)
  equivalence := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, fun {f g h} => by
    rintro (rfl | ⟨hf, hg⟩) (rfl | ⟨hg', hh⟩)
    exacts [.inl rfl, .inr ⟨hg', hh⟩, .inr ⟨hf, hg⟩, .inr ⟨hf, hh⟩]⟩

/-- An object with its maps from and to `w`, where those through objects with the property `P` are
identified. -/
def withMaps (w : C) : C ⥤ C × Type u × (Type u)ᵒᵖ :=
  (𝟭 C).prod' ((Quotient.functor (throughObjects P) ⋙ coyoneda.obj (op ⟨w⟩)).prod'
    ((Quotient.functor (throughObjects P)).op ⋙ yoneda.obj ⟨w⟩).rightOp)

variable {P}

/-- Maps that pass through objects with the property are identified. -/
theorem subsingleton_hom {x y : C} (h : P x ∨ P y) :
    Subsingleton ((⟨x⟩ : Quotient (throughObjects P)) ⟶ ⟨y⟩) := ⟨fun f g => by
  have key (f : x ⟶ y) : PassesThrough P f := h.elim
    (fun h => ⟨x, 𝟙 x, f, h, Category.id_comp f⟩) fun h => ⟨y, f, 𝟙 y, h, Category.comp_id f⟩
  obtain ⟨f, rfl⟩ := (Quotient.functor (throughObjects P)).map_surjective f
  obtain ⟨g, rfl⟩ := (Quotient.functor (throughObjects P)).map_surjective g
  exact (Quotient.functor_map_eq_iff _ _ _).2 (.inr ⟨key f, key g⟩)⟩

/-- So between two such objects the maps stay the same. -/
theorem bijective_withMaps_map (w : C) {x y : C} (hx : P x) (hy : P y) :
    Function.Bijective ((withMaps P w).map : (x ⟶ y) → _) := by
  have := subsingleton_hom (P := P) (x := w) (.inr hy)
  have := subsingleton_hom (P := P) (y := w) (.inl hx)
  refine ⟨fun _ _ e => congrArg (fun f => f.1) e, fun f => ⟨f.1, ?_⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext a
    exact Subsingleton.elim (α := (⟨w⟩ : Quotient (throughObjects P)) ⟶ ⟨y⟩) _ _
  · refine Quiver.Hom.unop_inj ?_
    ext a
    exact Subsingleton.elim (α := (⟨x⟩ : Quotient (throughObjects P)) ⟶ ⟨w⟩) _ _

/-- If `w` is no retract of such an object, there are further maps between the two. -/
theorem not_surjective_withMaps_map {w x : C} (hw : ¬ PassesThrough P (𝟙 w)) (hx : P x)
    (f : x ⟶ w) (g : w ⟶ x) :
    ¬ Function.Surjective ((withMaps P w).map : (x ⟶ w) → _) ∧
      ¬ Function.Surjective ((withMaps P w).map : (w ⟶ x) → _) := by
  have key (f : x ⟶ w) (g : w ⟶ x) :
      (Quotient.functor (throughObjects P)).map (g ≫ f) ≠ 𝟙 _ := fun e =>
    ((Quotient.functor_map_eq_iff (throughObjects P) (g ≫ f) (𝟙 w)).1 e).elim
      (fun e => hw ⟨x, g, f, hx, e⟩) fun h => hw h.2
  constructor <;> intro h
  · obtain ⟨f', e⟩ := h ⟨f, ↾fun _ => 𝟙 _, ((withMaps P w).map f).2.2⟩
    have e := ConcreteCategory.congr_hom (C := Type u) (congrArg (fun m => m.2.1) e)
      (show (⟨w⟩ : Quotient (throughObjects P)) ⟶ ⟨x⟩ from (Quotient.functor _).map g)
    exact key f' g e
  · obtain ⟨g', e⟩ := h ⟨g, ((withMaps P w).map g).2.1, Quiver.Hom.op (↾fun _ => 𝟙 _)⟩
    have e := ConcreteCategory.congr_hom (C := Type u) (congrArg (fun m => m.2.2.unop) e)
      (show (⟨x⟩ : Quotient (throughObjects P)) ⟶ ⟨w⟩ from (Quotient.functor _).map f)
    exact key f g' e

end Category

section Simplicial

variable {C : Type u} [SmallCategory C] {E : Type v} [Category.{u} E]

/-- A functor as one to the category that it induces on its source. -/
def toInduced (Φ : C ⥤ E) : C ⥤ InducedCategory E Φ.obj where
  obj x := x
  map f := InducedCategory.homMk (Φ.map f)

/-- The map of a simplicial set to the nerve of a category that a functor on its homotopy category
gives. -/
def ofHoFunctor {A : SSet.{u}} (Φ : SSet.hoFunctor.obj A ⥤ E) :
    A ⟶ nerve (InducedCategory E Φ.obj) :=
  nerveAdjunction.homEquiv A (.of _) (toInduced Φ).toCatHom

/-- On homotopy categories it is bijective on maps where the functor is. -/
theorem bijective_ofHoFunctor_map_iff {A : SSet.{u}} (Φ : SSet.hoFunctor.obj A ⥤ E)
    (x y : SSet.hoFunctor.obj A) :
    Function.Bijective ((SSet.hoFunctor.map (ofHoFunctor Φ)).toFunctor.map : (x ⟶ y) → _) ↔
      Function.Bijective (Φ.map : (x ⟶ y) → _) := by
  let ε := nerveAdjunction.counit.app (.of (InducedCategory E Φ.obj))
  have h : (SSet.hoFunctor.map (ofHoFunctor Φ)).toFunctor ⋙ ε.toFunctor = toInduced Φ :=
    congrArg Cat.Hom.toFunctor ((nerveAdjunction.homEquiv_counit A
      (.of (InducedCategory E Φ.obj)) (ofHoFunctor Φ)).symm.trans (Equiv.symm_apply_apply _ _))
  have hb := (Cat.equivOfIso (asIso ε)).fullyFaithfulFunctor.map_bijective
  have key : Function.Bijective ((toInduced Φ).map : (x ⟶ y) → _) ↔
      Function.Bijective (Φ.map : (x ⟶ y) → _) :=
    ((InducedCategory.homEquiv (F := Φ.obj)).bijective.of_comp_iff' (toInduced Φ).map).symm
  rw [← key]
  generalize toInduced Φ = Ψ at h ⊢
  subst h
  exact ((hb _ _).of_comp_iff' _).symm

end Simplicial

end LanglandsStatement.SatakeMapSanity

end
