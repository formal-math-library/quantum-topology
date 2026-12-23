/-
Unitary monoidal equivalences, unitary module equivalences and positive auto-equivalences by the
data of their functors.
-/
import Canon.Lemmas.TensorCat.UnitaryEquivalenceInverse
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.TensorCat.CStarModule
import Canon.TensorCat.Unitary.CStarTensor
import Canon.TensorCat.Unitary.ModuleEquivalence

/-!
# Unitary equivalences and positive auto-equivalences

In the theory of C*-tensor categories a monoidal functor is often given by its isomorphisms
`F X ⊗ F Y ≅ F (X ⊗ Y)` alone, without a comparison of the unit objects, and a `*`-equivalence is a
`*`-functor with a `*`-functor as inverse, up to unitary isomorphisms. The notions of the library
name the comparison of the unit objects as well, and ask for full and faithful functors or
equivalences of the underlying categories. The two ways of putting it agree.

## Main results

* `Checks.UnitaryEquivalence.isUnitaryMonoidalEquivalence_iff`: monoidal `*`-equivalences;
* `Checks.UnitaryEquivalence.isPositiveMonoidalAutoequivalence_iff`: positive auto-equivalences;
* `Checks.UnitaryEquivalence.isUnitaryModuleEquivalence_iff`: equivalences of module categories.
-/

namespace Checks.UnitaryEquivalence

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A `*`-functor: linear and compatible with the daggers. -/
def IsStarFunctor (F : D ⥤ C) : Prop :=
  (F.Additive ∧ F.Linear ℂ) ∧ IsDaggerFunctor F

/-- A `*`-equivalence: a `*`-functor with a `*`-functor in the other direction, such that both
composites are isomorphic to the identity by natural isomorphisms with unitary components. -/
def IsStarEquivalence (F : D ⥤ C) : Prop :=
  IsStarFunctor F ∧ ∃ G : C ⥤ D, IsStarFunctor G ∧
    (∃ e : F ⋙ G ≅ 𝟭 D, ∀ X, dagger (e.hom.app X) = e.inv.app X) ∧
      ∃ e : G ⋙ F ≅ 𝟭 C, ∀ Y, dagger (e.hom.app Y) = e.inv.app Y

/-- A `*`-functor is a `*`-equivalence exactly when it is full and faithful and every object is
unitarily isomorphic to a value. -/
theorem isStarEquivalence_iff (F : D ⥤ C) :
    IsStarEquivalence F ↔ IsStarFunctor F ∧ (F.Full ∧ F.Faithful) ∧
      ∀ Y : C, ∃ (X : D) (u : F.obj X ≅ Y), dagger u.hom = u.inv := by
  constructor
  · rintro ⟨hF, G, -, ⟨e, -⟩, e', he'⟩
    have : F.IsEquivalence := (CategoryTheory.Equivalence.mk F G e.symm e').isEquivalence_functor
    exact ⟨hF, ⟨inferInstance, inferInstance⟩, fun Y => ⟨G.obj Y, e'.app Y, he' Y⟩⟩
  · rintro ⟨hF, ⟨_, _⟩, h⟩
    choose O u hu using h
    have hu' : ∀ Y, dagger (u Y).inv = (u Y).hom := fun Y => by rw [← hu, dagger_dagger]
    let G : C ⥤ D :=
      { obj := O
        map := fun {Y Y'} f => F.preimage ((u Y).hom ≫ f ≫ (u Y').inv)
        map_id := fun Y => F.map_injective (by simp)
        map_comp := fun f g => F.map_injective (by simp) }
    have hG : ∀ {Y Y' : C} (f : Y ⟶ Y'), F.map (G.map f) = (u Y).hom ≫ f ≫ (u Y').inv :=
      fun f => F.map_preimage _
    have := hF.1.1
    have := hF.1.2
    have hadd : G.Additive := ⟨fun {Y Y' f g} => F.map_injective (by simp [hG])⟩
    refine ⟨hF, G, ⟨⟨hadd, ⟨fun {Y Y'} f r => F.map_injective (by simp [hG])⟩⟩, fun Y Y' f =>
      F.map_injective ?_⟩, ⟨NatIso.ofComponents (fun X => F.preimageIso (u (F.obj X)))
        fun f => F.map_injective (by simp [hG]), fun X => F.map_injective ?_⟩,
      NatIso.ofComponents u fun f => by simp [hG], hu⟩
    · rw [hF.2, hG, hG, dagger_comp, dagger_comp, hu', hu, Category.assoc]
    · rw [hF.2]
      simp [hu]

/-- **Unitary module equivalences.** A module functor to a C*-module category is a unitary module
equivalence exactly when its underlying functor is a `*`-equivalence and the isomorphisms
`c ⊙ F m ≅ F (c ⊙ m)` are unitary. -/
theorem isUnitaryModuleEquivalence_iff {A : Type u₃} [Category.{v₃} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [IsFusion ℂ A] [DaggerCategory A] [IsCStarFusion A]
    [MonoidalLeftAction A D] [MonoidalLeftAction A C] [IsCStarModuleCategory A C] (F : D ⥤ C)
    [F.LeftLinear A] :
    IsUnitaryModuleEquivalence A F ↔ IsStarEquivalence F ∧ ∀ (a : A) (X : D),
      dagger (Functor.LaxLeftLinear.μₗ F a X) = Functor.OplaxLeftLinear.δₗ F a X := by
  rw [isStarEquivalence_iff]
  constructor
  · rintro ⟨hadd, hlin, _, hF, hμ⟩
    have hm : IsUnitaryModuleCategory A C := IsCStarModuleCategory.toIsUnitaryModuleCategory
    have : IsLocallyFinite ℂ C := hm.toIsModuleCategory.toIsLocallyFinite
    exact ⟨⟨⟨⟨hadd, hlin⟩, hF⟩, ⟨inferInstance, inferInstance⟩, fun Y => ⟨F.objPreimage Y,
      exists_unitary_iso_of_isCStarPositive (IsCStarModuleCategory.cstarPositive (C := A))
        (F.objObjPreimageIso Y)⟩⟩, hμ⟩
  · rintro ⟨⟨⟨⟨hadd, hlin⟩, hF⟩, ⟨_, _⟩, h⟩, hμ⟩
    have : F.EssSurj := ⟨fun Y => let ⟨X, u, _⟩ := h Y; ⟨X, ⟨u⟩⟩⟩
    exact ⟨hadd, hlin, { }, hF, hμ⟩

variable [MonoidalCategory D] [MonoidalCategory C]

/-- **Unitary monoidal equivalences.** Between `*`-monoidal categories a monoidal functor is a
unitary monoidal equivalence exactly when its underlying functor is a `*`-equivalence, the image of
the unit object is unitarily isomorphic to the unit object, and the isomorphisms
`F X ⊗ F Y ≅ F (X ⊗ Y)` are unitary. -/
theorem isUnitaryMonoidalEquivalence_iff (F : D ⥤ C) [F.Monoidal]
    (hD : ∀ X : D, dagger (λ_ X).hom = (λ_ X).inv) (hC : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv)
    (hC' : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) :
    IsUnitaryMonoidalEquivalence F ↔ IsStarEquivalence F ∧
      (∃ u : F.obj (𝟙_ D) ≅ 𝟙_ C, dagger u.hom = u.inv) ∧
        ∀ X Y : D, dagger (μ F X Y) = δ F X Y := by
  rw [isStarEquivalence_iff]
  constructor
  · rintro ⟨hlin, hff, ⟨hF, hμ, hε⟩, h⟩
    exact ⟨⟨⟨hlin, hF⟩, hff, h⟩, ⟨(Functor.Monoidal.εIso F).symm,
      (congrArg dagger hε.symm).trans (dagger_dagger _)⟩, hμ⟩
  · rintro ⟨⟨⟨hlin, hF⟩, hff, h⟩, -, hμ⟩
    refine ⟨hlin, hff, ⟨hF, hμ, ?_⟩, h⟩
    have hr : ∀ {X Y : C} (f : X ⟶ Y) (Z : C), dagger (f ▷ Z) = dagger f ▷ Z := fun f Z => by
      rw [← tensorHom_id, hC', dagger_id, tensorHom_id]
    have h1 : ε F ▷ F.obj (𝟙_ D) =
        (λ_ (F.obj (𝟙_ D))).hom ≫ F.map (λ_ (𝟙_ D)).inv ≫ δ F (𝟙_ D) (𝟙_ D) := by
      rw [Functor.LaxMonoidal.left_unitality F (𝟙_ D)]
      simp
    have h2 : dagger (ε F) ▷ F.obj (𝟙_ D) ≫ ε F ▷ F.obj (𝟙_ D) = 𝟙 _ := by
      rw [← hr, h1, dagger_comp, dagger_comp, ← hF, ← hD, dagger_dagger, hC, ← hμ, dagger_dagger,
        hμ, hD]
      simp
    have h3 : (dagger (ε F) ≫ ε F) ▷ 𝟙_ C = 𝟙 (F.obj (𝟙_ D)) ▷ 𝟙_ C := by
      rw [← cancel_mono (F.obj (𝟙_ D) ◁ ε F), ← whisker_exchange, comp_whiskerRight, h2]
      simp
    exact dagger_eq_of_dagger_comp_self (Functor.Monoidal.ε_η F) ((whiskerRight_iff _ _).1 h3)

omit [MonoidalCategory C] in
/-- The inverse of a positive isomorphism is positive. -/
theorem exists_inv_eq {X : C} {p q : X ⟶ X} (h : p ≫ q = 𝟙 X) (h' : q ≫ p = 𝟙 X) {g : X ⟶ X}
    (hg : p = g ≫ dagger g) : ∃ g' : X ⟶ X, q = g' ≫ dagger g' := by
  have hp : dagger p = p := by rw [hg, dagger_comp, dagger_dagger]
  have hq : dagger q = q := by
    rw [← Category.comp_id (dagger q), ← h, ← Category.assoc]
    nth_rewrite 1 [← hp]
    rw [← dagger_comp, h, dagger_id, Category.id_comp]
  refine ⟨q ≫ g, ?_⟩
  rw [dagger_comp, hq, Category.assoc, ← Category.assoc g, ← hg, ← Category.assoc, h',
    Category.id_comp]

/-- **Positive auto-equivalences.** A monoidal functor `P` from `C` to itself is a positive monoidal
auto-equivalence exactly when a natural isomorphism of `P` with the identity functor carries the
isomorphisms `P (X ⊗ Y) ≅ P X ⊗ P Y` to positive endomorphisms of `X ⊗ Y`. -/
theorem isPositiveMonoidalAutoequivalence_iff (P : C ⥤ C) [P.Monoidal] :
    IsPositiveMonoidalAutoequivalence P ↔ ∃ e : P ≅ 𝟭 C, ∀ X Y : C, ∃ g : X ⊗ Y ⟶ X ⊗ Y,
      e.inv.app (X ⊗ Y) ≫ δ P X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y) = g ≫ dagger g := by
  have h1 : ∀ (e : P ≅ 𝟭 C) (X Y : C),
      (e.inv.app (X ⊗ Y) ≫ δ P X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y)) ≫
        (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ P X Y ≫ e.hom.app (X ⊗ Y) = 𝟙 (X ⊗ Y) := fun e X Y => by
    simp [tensorHom_comp_tensorHom_assoc]
  have h2 : ∀ (e : P ≅ 𝟭 C) (X Y : C),
      ((e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ P X Y ≫ e.hom.app (X ⊗ Y)) ≫
        e.inv.app (X ⊗ Y) ≫ δ P X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y) = 𝟙 (X ⊗ Y) := fun e X Y => by
    simp [tensorHom_comp_tensorHom]
  constructor
  · rintro ⟨M, hM, e, he⟩
    refine ⟨e, fun X Y => ?_⟩
    obtain ⟨g, hg⟩ := hM X Y
    have h3 := he.tensor X Y
    rw [hg] at h3
    refine exists_inv_eq (h2 e X Y) (h1 e X Y) (g := g) ?_
    rw [h3]
    simp [tensorHom_comp_tensorHom_assoc]
  · rintro ⟨e, he⟩
    refine ⟨Functor.Monoidal.transport e, fun X Y => ?_, e,
      Functor.Monoidal.natTransIsMonoidal_of_transport e⟩
    obtain ⟨g, hg⟩ := he X Y
    obtain ⟨g', hg'⟩ := exists_inv_eq (h1 e X Y) (h2 e X Y) hg
    exact ⟨g', (Functor.Monoidal.transport_μ e X Y).trans hg'⟩

end Checks.UnitaryEquivalence
