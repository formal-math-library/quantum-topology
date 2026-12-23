/-
Monoidal functors given by their tensor comparison alone.
-/
import Canon.TensorCat.BraidedEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Monoidal functors given by their tensor comparison alone

Etingof, Gelaki, Nikshych and Ostrik define a monoidal functor (Definition 2.4.1) as a functor `F`
with natural isomorphisms `J : F X ⊗ F Y ≅ F (X ⊗ Y)` compatible with the associators (2.23), where
`F 𝟙` is isomorphic to `𝟙`.  Mathlib's monoidal functors also carry a chosen isomorphism `𝟙 ≅ F 𝟙`
with two unit laws.  The two notions agree, because there is exactly one such isomorphism, and so do
the notions of a braided functor, where `J` is compatible with the braidings (8.5).

* `Checks.MonoidalFunctors.existsUnique_monoidal`: `J` extends to exactly one monoidal functor in
  Mathlib's sense.
* `Checks.MonoidalFunctors.existsUnique_braided`: the same for braided functors.
* `Checks.MonoidalFunctors.exists_isBraidedEquivalence_iff`: the braided equivalences of
  `TensorCat.IsBraidedEquivalence` are the equivalences with isomorphisms `J` that satisfy (2.23)
  and (8.5); an equivalence always preserves the unit object.
-/

universe w v₁ v₂ u₁ u₂

namespace Checks.MonoidalFunctors

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Tensoring with an object isomorphic to the unit object is faithful. -/
theorem eq_of_whiskerRight_eq {U X Y : D} (e : U ≅ 𝟙_ D) {f g : X ⟶ Y} (h : f ▷ U = g ▷ U) :
    f = g := by
  have h' : f ▷ 𝟙_ D = g ▷ 𝟙_ D := by
    rw [← cancel_epi (X ◁ e.hom), whisker_exchange, whisker_exchange, h]
  simpa using h'

/-- Tensoring with an object isomorphic to the unit object is full on isomorphisms. -/
theorem exists_whiskerRight_eq {U X Y : D} (e : U ≅ 𝟙_ D) (t : X ⊗ U ≅ Y ⊗ U) :
    ∃ s : X ≅ Y, s.hom ▷ U = t.hom := by
  refine ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X e.symm ≪≫ t ≪≫ whiskerLeftIso Y e ≪≫ ρ_ Y, ?_⟩
  rw [← cancel_mono (Y ◁ e.hom), ← whisker_exchange]
  simp [← whiskerLeft_comp_assoc]

/-- A monoidal functor is determined by its comparisons `F X ⊗ F Y ≅ F (X ⊗ Y)`. -/
theorem monoidal_ext {F : C ⥤ D} {m m' : F.Monoidal} (h : ∀ X Y, m.μ X Y = m'.μ X Y) : m = m' := by
  apply Functor.Monoidal.toLaxMonoidal_injective
  refine Functor.LaxMonoidal.ext ?_ (funext₂ h)
  refine eq_of_whiskerRight_eq (@Functor.Monoidal.εIso _ _ _ _ _ _ F m).symm ?_
  have hl := (m.left_unitality (𝟙_ C)).symm.trans (m'.left_unitality (𝟙_ C))
  rw [h] at hl
  have : IsIso (m'.μ (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) :=
    inferInstanceAs (IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F m'.toLaxMonoidal _ _ ≫ _))
  exact (cancel_mono _).1 hl

section Unit

variable {F : C ⥤ D} (J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
  (natural : ∀ {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    (F.map f ⊗ₘ F.map g) ≫ (J Y Y').hom = (J X X').hom ≫ F.map (f ⊗ₘ g))
  (assoc : ∀ X Y Z : C, (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom)

include natural assoc

/-- The comparisons of `X` with `X ⊗ 𝟙` and of `Y` with `𝟙 ⊗ Y` agree on `F X ⊗ F 𝟙 ⊗ F Y`. -/
theorem whiskerRight_unit_eq (X Y : C) :
    ((J X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) ▷ F.obj Y =
      (α_ _ _ _).hom ≫ F.obj X ◁ ((J (𝟙_ C) Y).hom ≫ F.map (λ_ Y).hom) := by
  have h := assoc X (𝟙_ C) Y =≫ F.map (X ◁ (λ_ Y).hom)
  have hl := natural (ρ_ X).hom (𝟙 Y)
  have hr := natural (𝟙 X) (λ_ Y).hom
  simp only [F.map_id, tensorHom_id, id_tensorHom] at hl hr
  simp only [Category.assoc, ← F.map_comp, triangle] at h
  rw [← hl, ← hr] at h
  rw [← cancel_mono (J X Y).hom]
  simpa using h

/-- A functor with compatible isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` that takes the unit object to a
unit object has an isomorphism of unit objects with the two unit laws. -/
theorem exists_unit (e : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    ∃ ε : 𝟙_ D ≅ F.obj (𝟙_ C),
      (∀ X, (λ_ (F.obj X)).hom = ε.hom ▷ F.obj X ≫ (J (𝟙_ C) X).hom ≫ F.map (λ_ X).hom) ∧
      ∀ X, (ρ_ (F.obj X)).hom = F.obj X ◁ ε.hom ≫ (J X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom := by
  let b (X : C) : F.obj (𝟙_ C) ⊗ F.obj X ≅ F.obj X := J (𝟙_ C) X ≪≫ F.mapIso (λ_ X)
  have hb (X : C) : (b (𝟙_ C)).hom ▷ F.obj X = (α_ _ _ _).hom ≫ F.obj (𝟙_ C) ◁ (b X).hom := by
    have h := whiskerRight_unit_eq J natural assoc (𝟙_ C) X
    rw [← unitors_equal] at h
    exact h
  obtain ⟨ε, hε⟩ := exists_whiskerRight_eq e (λ_ _ ≪≫ (b (𝟙_ C)).symm)
  have hε' : ε.hom ▷ F.obj (𝟙_ C) ≫ (b (𝟙_ C)).hom = (λ_ _).hom := by simp [hε]
  have left (X : C) : ε.hom ▷ F.obj X ≫ (b X).hom = (λ_ (F.obj X)).hom := by
    have h := (ε.hom ▷ F.obj (𝟙_ C)) ▷ F.obj X ≫= hb X
    rw [← comp_whiskerRight, hε', associator_naturality_left_assoc, ← whisker_exchange,
      leftUnitor_whiskerRight, cancel_epi] at h
    have h' := h =≫ (b X).hom
    rw [← leftUnitor_naturality, Category.assoc, cancel_epi] at h'
    exact h'.symm
  refine ⟨ε, fun X ↦ (left X).symm, fun X ↦ eq_of_whiskerRight_eq e ?_⟩
  have h := (F.obj X ◁ ε.hom) ▷ F.obj (𝟙_ C) ≫= whiskerRight_unit_eq J natural assoc X (𝟙_ C)
  rw [← comp_whiskerRight, associator_naturality_middle_assoc, ← whiskerLeft_comp] at h
  refine .trans ?_ h.symm
  rw [← triangle]
  exact congr(_ ≫ _ ◁ $(left (𝟙_ C))).symm

/-- A functor `F` with natural isomorphisms `J : F X ⊗ F Y ≅ F (X ⊗ Y)` compatible with the
associators that takes the unit object to a unit object is a monoidal functor in exactly one way. -/
theorem existsUnique_monoidal (e : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    ∃! m : F.Monoidal, ∀ X Y, m.μ X Y = (J X Y).hom := by
  obtain ⟨ε, hl, hr⟩ := exists_unit J natural assoc e
  let core : F.CoreMonoidal :=
    { εIso := ε
      μIso := J
      μIso_hom_natural_left f X' := by simpa using natural f (𝟙 X')
      μIso_hom_natural_right X' f := by simpa using natural (𝟙 X') f
      associativity := assoc
      left_unitality := hl
      right_unitality := hr }
  exact ⟨core.toMonoidal, fun X Y ↦ rfl, fun m hm ↦ monoidal_ext hm⟩

/-- If `J` is moreover compatible with the braidings, then `F` is a braided functor in exactly one
way. -/
theorem existsUnique_braided [BraidedCategory C] [BraidedCategory D]
    (braided : ∀ X Y : C,
      (β_ (F.obj X) (F.obj Y)).hom ≫ (J Y X).hom = (J X Y).hom ≫ F.map (β_ X Y).hom)
    (e : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    ∃! m : F.Braided, ∀ X Y, m.μ X Y = (J X Y).hom := by
  obtain ⟨m, hm, h⟩ := existsUnique_monoidal J natural assoc e
  refine ⟨{ toMonoidal := m, braided X Y := ?_ }, hm, fun m' hm' ↦ ?_⟩
  · rw [hm, hm, braided]
  · obtain rfl := h m'.toMonoidal hm'
    rfl

end Unit

/-- An essentially surjective functor with isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` takes the unit
object to a unit object. -/
theorem nonempty_unit_iso {F : C ⥤ D} [F.EssSurj]
    (J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) : Nonempty (F.obj (𝟙_ C) ≅ 𝟙_ D) :=
  let e := F.objObjPreimageIso (𝟙_ D)
  ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫ J _ _ ≪≫ F.mapIso (λ_ _) ≪≫ e⟩

/-- A functor between braided `k`-linear monoidal categories is a braided equivalence, for some
braided structure, exactly when it is a `k`-linear equivalence with natural isomorphisms
`F X ⊗ F Y ≅ F (X ⊗ Y)` compatible with the associators and with the braidings. -/
theorem exists_isBraidedEquivalence_iff (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] [Preadditive D] [Linear k D] [BraidedCategory D] (F : C ⥤ D) :
    (∃ _ : F.Braided, IsBraidedEquivalence k F) ↔
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
      ∃ J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y),
        (∀ {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
          (F.map f ⊗ₘ F.map g) ≫ (J Y Y').hom = (J X X').hom ≫ F.map (f ⊗ₘ g)) ∧
        (∀ X Y Z : C, (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
          (α_ _ _ _).hom ≫ F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom) ∧
        ∀ X Y : C, (β_ _ _).hom ≫ (J Y X).hom = (J X Y).hom ≫ F.map (β_ X Y).hom := by
  constructor
  · rintro ⟨_, ⟨hA, hL, -⟩, hE⟩
    refine ⟨hE, hA, hL, Functor.Monoidal.μIso F, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro X Y
      simp
  · rintro ⟨_, hA, hL, J, natural, assoc, braided⟩
    obtain ⟨e⟩ := nonempty_unit_iso J
    obtain ⟨m, -⟩ := existsUnique_braided J natural assoc braided e
    exact ⟨m, ⟨hA, hL, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

end Checks.MonoidalFunctors
