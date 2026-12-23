/-
The two bicategories of Calabi–Yau objects.
-/
import Canon.Bridge.Proofs.Biequivalence
import Canon.Bridge.Proofs.Bord2.CalabiYau.Compatible
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.Bicategory.CalabiYauTransport
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.CalabiYau

/-!
# The two bicategories of Calabi–Yau objects are equivalent

For a bundled symmetric monoidal bicategory `C`, the objects that are fully dualizable in `C` are
those of `Canon.Bridge.symMon C`. A Calabi–Yau object of the unbundled structure, with its chosen
duality data, is a Calabi–Yau object of `C`, and this is an equivalence of bicategories.

## Main definitions and results

* `Canon.Bridge.isFullyDualizableObject_iff`: the two notions of fully dualizable object agree.
* `Canon.Bridge.toCalabiYau C`: the homomorphism between the bicategories of Calabi–Yau objects.
* `Canon.Bridge.isBiequivalence_toCalabiYau`, `Canon.Bridge.isEquivalence_toCalabiYau`: it is an
  equivalence of bicategories.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (C : SymMonBicat.{w, v, u})

attribute [local instance] symMon

/-- An object is fully dualizable in a bundled structure exactly when it is so in the unbundled
one. -/
theorem isFullyDualizableObject_iff (X : C.carrier) :
    C.monoidal.IsFullyDualizableObject X ↔ IsFullyDualizableObject X := by
  constructor
  · rintro ⟨P, rfl, he, hc⟩
    refine ⟨⟨P.right, P.ev, P.coev, ⟨P.cuspLeft⟩, ⟨P.cuspRight⟩⟩,
      fun _ _ g => HasAllAdjoints g, he, hc, fun a b g ⟨W, hW, hg⟩ => ?_⟩
    obtain ⟨⟨l, hl, hl'⟩, r, hr, hr'⟩ := hW g hg
    exact ⟨⟨r, hr', W, hW, hr⟩, l, hl', W, hW, hl⟩
  · rintro ⟨d, W, he, hc, hW⟩
    have key : ∀ ⦃a b : C.carrier⦄ (g : a ⟶ b), W g → HasAllAdjoints g := fun a b g hg =>
      ⟨W, fun x y f hf => by
        obtain ⟨⟨r, hr, hr'⟩, l, hl, hl'⟩ := hW f hf
        exact ⟨⟨l, hl', hl⟩, r, hr', hr⟩, hg⟩
    exact ⟨⟨X, d.dual, d.ev, d.coev, d.zigzag.some, d.zigzag'.some⟩, rfl, key _ he, key _ hc⟩

variable {C}

/-- Duality data of the unbundled structure, as duality data of the bundled one. -/
@[reducible]
def toAdjointDualPair {X : C.carrier} (d : SerreData X) : C.AdjointDualPair :=
  ⟨⟨X, d.dual, d.ev, d.coev, d.zigzag.some, d.zigzag'.some⟩, d.evRight, d.adj⟩

/-- A Calabi–Yau object of the unbundled structure, with its chosen duality data, as a Calabi–Yau
object of the bundled one. -/
@[reducible]
def toCalabiYauObj (X : CalabiYauObject C.carrier) : C.CalabiYauObject :=
  ⟨toAdjointDualPair X.isFullyDualizable.serreData,
    (isFullyDualizableObject_iff C X.obj).2 X.isFullyDualizable, X.trivialisation⟩

/-- Compatibility with the trivialisations is the same in both structures. -/
theorem isCompatible_toCalabiYauObj_iff {X Y : CalabiYauObject C.carrier} {f : X.obj ⟶ Y.obj}
    (hf : IsInternalEquivalence f) :
    (toCalabiYauObj X).IsCompatible (toCalabiYauObj Y) f ↔ CalabiYauObject.IsCompatible X Y f :=
  isCompatible_iff_exists_evalLift (X := toCalabiYauObj X) (Y := toCalabiYauObj Y) hf

/-- A 1-morphism of Calabi–Yau objects of the unbundled structure as one of the bundled one. -/
@[reducible]
def toCalabiYauHom {X Y : CalabiYauObject C.carrier} (f : X ⟶ Y) :
    toCalabiYauObj X ⟶ toCalabiYauObj Y :=
  ⟨f.map, (isEquivalence_iff_exists_equivalence f.map).1 f.isEquivalence,
    (isCompatible_toCalabiYauObj_iff f.isEquivalence).2 f.isCompatible⟩

/-- An invertible 2-cell as an isomorphism of 1-morphisms of Calabi–Yau objects. -/
def calabiYauIsoMk {X Y : C.CalabiYauObject} {f g : X ⟶ Y} (η : f.1 ≅ g.1) : f ≅ g :=
  @Iso.mk _ (SymMonBicat.calabiYauHomCategory X Y) f g η η.symm η.self_symm_id η.symm_self_id

variable (C)

/-- The homomorphism from the Calabi–Yau objects of the unbundled structure to those of the
bundled one. -/
def toCalabiYau : CalabiYauObject C.carrier ⥤ᵖ C.CalabiYauObject where
  obj := toCalabiYauObj
  map f := toCalabiYauHom f
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := calabiYauIsoMk (Iso.refl _)
  mapComp _ _ := calabiYauIsoMk (Iso.refl _)
  map₂_whisker_left {a b c} f {g h} η := Iso.ext (by
    change f.map ◁ η.hom = 𝟙 _ ≫ f.map ◁ η.hom ≫ 𝟙 _
    simp)
  map₂_whisker_right {a b c f g} η h := Iso.ext (by
    change η.hom ▷ h.map = 𝟙 _ ≫ η.hom ▷ h.map ≫ 𝟙 _
    simp)
  map₂_associator f g h := Iso.ext (by
    change (α_ f.map g.map h.map).hom = 𝟙 _ ≫ 𝟙 _ ▷ h.map ≫ (α_ f.map g.map h.map).hom ≫
      f.map ◁ 𝟙 _ ≫ 𝟙 _
    simp)
  map₂_left_unitor f := Iso.ext (by
    change (λ_ f.map).hom = 𝟙 _ ≫ 𝟙 _ ▷ f.map ≫ (λ_ f.map).hom
    simp)
  map₂_right_unitor f := Iso.ext (by
    change (ρ_ f.map).hom = 𝟙 _ ≫ f.map ◁ 𝟙 _ ≫ (ρ_ f.map).hom
    simp)

/-- The homomorphism between the two bicategories of Calabi–Yau objects is a biequivalence: it is
bijective on 1-morphisms and 2-morphisms, and an object of the target is equivalent to one on the
chosen duality data of its object. -/
theorem isBiequivalence_toCalabiYau : IsBiequivalence (toCalabiYau C) where
  essSurj Y := by
    let h := (isFullyDualizableObject_iff C Y.dual.pair.left).1 Y.fullyDualizable
    obtain ⟨t, ht, -⟩ := Y.existsUnique_triv_isCompatible (toAdjointDualPair h.serreData)
      Y.fullyDualizable (Bicategory.IsEquivalence.id _)
    have ht' := ht.of_inverse (λ_ _).symm (λ_ _)
    let f : toCalabiYauObj ⟨Y.dual.pair.left, h, t⟩ ⟶ Y :=
      ⟨𝟙 _, ⟨Bicategory.Equivalence.id _, rfl⟩, ht'⟩
    let g : Y ⟶ toCalabiYauObj ⟨Y.dual.pair.left, h, t⟩ :=
      ⟨𝟙 _, ⟨Bicategory.Equivalence.id _, rfl⟩, ht⟩
    exact ⟨⟨Y.dual.pair.left, h, t⟩, f, g, ⟨calabiYauIsoMk (λ_ _).symm⟩,
      ⟨calabiYauIsoMk (λ_ _)⟩⟩
  isEquivalence_mapFunctor X Y :=
    { faithful := ⟨fun {_ _ _ _} h => h⟩
      full := ⟨fun {_ _} η => ⟨η, rfl⟩⟩
      essSurj := ⟨fun f => by
        have hf := (isEquivalence_iff_exists_equivalence f.1).2 f.2.1
        exact ⟨⟨f.1, hf, (isCompatible_toCalabiYauObj_iff hf).1 f.2.2⟩,
          ⟨calabiYauIsoMk (Iso.refl _)⟩⟩⟩ }

/-- The two bicategories of Calabi–Yau objects are equivalent. -/
theorem isEquivalence_toCalabiYau : (toCalabiYau C).IsEquivalence :=
  isEquivalence_of_isBiequivalence (isBiequivalence_toCalabiYau C)

end Canon.Bridge
