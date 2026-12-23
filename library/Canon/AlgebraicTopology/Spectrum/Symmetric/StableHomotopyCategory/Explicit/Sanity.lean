import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory.Explicit

open CategoryTheory

universe w v v' u u'

namespace SSet.SymmetricSpectrum.InjectiveOmegaReplacement

variable (ω : InjectiveOmegaReplacement.{u})

/-- A symmetric spectrum as an object of `SHC`. -/
abbrev toSHC (X : SSet.SymmetricSpectrum.{u}) : ω.StableHomotopyCategory := X

/-- The morphism `[f] : X → Y` of `SHC` represented by `f : X → ωY`. -/
abbrev cls {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ ω.obj Y) : ω.toSHC X ⟶ ω.toSHC Y :=
  (Quot.mk _ f : HomotopyClasses X (ω.obj Y))

/-- In `SHC`, `[g] ∘ [f] = [ḡ ∘ f]` for every `ḡ : ωY → ωZ` with `ḡ ∘ p_Y` homotopic to `g`, not
only for the chosen extension.
Catalogue: ht-def-stable-homotopy-category-2. -/
theorem stableHomotopyCategory_comp_eq {X Y Z : SSet.SymmetricSpectrum.{u}} (f : X ⟶ ω.obj Y)
    (g : Y ⟶ ω.obj Z) (gbar : ω.obj Y ⟶ ω.obj Z)
    (hg : (Quot.mk _ (ω.p Y ≫ gbar) : HomotopyClasses Y (ω.obj Z)) = Quot.mk _ g) :
    ω.cls f ≫ ω.cls g = ω.cls (f ≫ gbar) :=
  congrArg (HomotopyClasses.precomp f)
    ((ω.isStableEquivalence Y (ω.obj Z) (ω.isInjective Z) (ω.isOmegaSpectrum Z)).2 _ _
      ((ω.extend g).2.trans hg.symm))

/-- For an injective Ω-spectrum `Y` the identity of `Y` in `SHC` is the homotopy class of the
identity map `Y → Y` (the convention `ωY = Y`, `p_Y = Id`).
Catalogue: ht-def-stable-homotopy-category-2. -/
theorem stableHomotopyCategory_id_of_injective (Y : SSet.SymmetricSpectrum.{u})
    (hi : IsInjective Y) (ho : IsOmegaSpectrum Y) :
    HEq (𝟙 (ω.toSHC Y)) (Quot.mk _ (𝟙 Y) : HomotopyClasses Y Y) := by
  change HEq (Quot.mk _ (ω.p Y) : HomotopyClasses Y (ω.obj Y)) _
  rw [ω.p_eq Y hi ho]
  generalize ω.obj_eq Y hi ho = h
  revert h
  generalize ω.obj Y = Z
  rintro rfl
  exact HEq.rfl

/-- `γ(p_Y) : Y → ωY` is an isomorphism of `SHC`, with inverse `[Id_{ωY}]`.
Catalogue: ht-def-the-localization-functor-to-the-stable-homotopy-category. -/
theorem isIso_localizationFunctor_map_p (Y : SSet.SymmetricSpectrum.{u}) :
    IsIso (ω.localizationFunctor.map (ω.p Y)) := by
  refine ⟨⟨ω.cls (𝟙 (ω.obj Y)), ?_, ?_⟩⟩
  · change (Quot.mk _ ((ω.p Y ≫ ω.p (ω.obj Y)) ≫ (ω.extend (𝟙 (ω.obj Y))).1) :
      HomotopyClasses Y (ω.obj Y)) = Quot.mk _ (ω.p Y)
    rw [Category.assoc]
    exact (congrArg (HomotopyClasses.precomp (ω.p Y)) (ω.extend (𝟙 (ω.obj Y))).2).trans
      (congrArg (Quot.mk _) (Category.comp_id (ω.p Y)))
  · change (Quot.mk _ (𝟙 (ω.obj Y) ≫ (ω.extend (ω.p Y ≫ ω.p (ω.obj Y))).1) :
      HomotopyClasses (ω.obj Y) (ω.obj (ω.obj Y))) = Quot.mk _ (ω.p (ω.obj Y))
    rw [Category.id_comp]
    exact (ω.isStableEquivalence Y (ω.obj (ω.obj Y)) (ω.isInjective (ω.obj Y))
      (ω.isOmegaSpectrum (ω.obj Y))).2 _ _ (ω.extend _).2

/-- For `α : W → X` and `[f] : X → Y`, `[f] ∘ γ(α) = [f ∘ α]`.
Catalogue: ht-def-the-localization-functor-to-the-stable-homotopy-category. -/
theorem localizationFunctor_map_comp_cls {W X Y : SSet.SymmetricSpectrum.{u}} (α : W ⟶ X)
    (f : X ⟶ ω.obj Y) : ω.localizationFunctor.map α ≫ ω.cls f = ω.cls (α ≫ f) := by
  change (Quot.mk _ ((α ≫ ω.p X) ≫ (ω.extend f).1) : HomotopyClasses W (ω.obj Y)) =
    Quot.mk _ (α ≫ f)
  rw [Category.assoc]
  exact congrArg (HomotopyClasses.precomp α) (ω.extend f).2

/-- Every morphism is a fraction: `[f] = [Id_{ωY}] ∘ γ(f) = γ(p_Y)⁻¹ ∘ γ(f)` for `f : X → ωY`.
Catalogue: ht-def-the-localization-functor-to-the-stable-homotopy-category. -/
theorem localizationFunctor_map_comp_cls_id {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ ω.obj Y) :
    ω.localizationFunctor.map f ≫ ω.cls (𝟙 (ω.obj Y)) = ω.cls f := by
  change (Quot.mk _ ((f ≫ ω.p (ω.obj Y)) ≫ (ω.extend (𝟙 (ω.obj Y))).1) :
    HomotopyClasses X (ω.obj Y)) = Quot.mk _ f
  rw [Category.assoc]
  exact (congrArg (HomotopyClasses.precomp f) (ω.extend (𝟙 (ω.obj Y))).2).trans
    (congrArg (Quot.mk _) (Category.comp_id f))

/-- For an injective Ω-spectrum `Y` and `φ : X → Y`, `γ(φ)` is the plain class `[φ] ∈ [X, Y]`
(the convention `ωY = Y`, `p_Y = Id`: `γ` uses `p_Y`, not another stable equivalence into `ωY`).
Catalogue: ht-def-the-localization-functor-to-the-stable-homotopy-category. -/
theorem localizationFunctor_map_of_injective {X Y : SSet.SymmetricSpectrum.{u}}
    (hi : IsInjective Y) (ho : IsOmegaSpectrum Y) (φ : X ⟶ Y) :
    HEq (ω.localizationFunctor.map φ) (Quot.mk _ φ : HomotopyClasses X Y) := by
  change HEq (Quot.mk _ (φ ≫ ω.p Y) : HomotopyClasses X (ω.obj Y)) _
  rw [ω.p_eq Y hi ho]
  generalize ω.obj_eq Y hi ho = h
  revert h
  generalize ω.obj Y = Z
  rintro rfl
  rw [eqToHom_refl, Category.comp_id]

/-- `f ≫ eqToHom e` is a stable equivalence when `f` is.
Catalogue: ht-def-stable-homotopy-category-2. -/
theorem isStableEquivalence_comp_eqToHom {Y A B : SSet.SymmetricSpectrum.{u}} (f : Y ⟶ A)
    (e : A = B) (hf : IsStableEquivalence f) : IsStableEquivalence (f ≫ eqToHom e) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

/-- `eqToHom e` is a stable equivalence.
Catalogue: ht-def-stable-homotopy-category-2. -/
theorem isStableEquivalence_eqToHom {Y B : SSet.SymmetricSpectrum.{u}} (e : Y = B) :
    IsStableEquivalence (eqToHom e) := by
  subst e
  exact fun _ _ _ => ⟨fun a => ⟨a, by simp only [eqToHom_refl, Category.id_comp]⟩,
    fun _ _ h => by simp only [eqToHom_refl, Category.id_comp] at h; exact h⟩

/-- The choice in Definition II.1.1 is the only input: a replacement exists once every symmetric
spectrum has a stable equivalence to an injective Ω-spectrum (Schwede, Propositions I.4.10 and
I.4.39, not in the library); `ωY = Y`, `p_Y = Id` is arranged by cases. A reduction, not an
inhabitant.
Catalogue: ht-def-stable-homotopy-category-2. -/
theorem nonempty_of_forall_exists_replacement
    (h : ∀ Y : SSet.SymmetricSpectrum.{u}, ∃ (E : SSet.SymmetricSpectrum.{u}) (p : Y ⟶ E),
      IsInjective E ∧ IsOmegaSpectrum E ∧ IsStableEquivalence p) :
    Nonempty InjectiveOmegaReplacement.{u} := by
  classical
  choose E p hi ho hs using h
  exact ⟨{
    obj := fun Y => if IsInjective Y ∧ IsOmegaSpectrum Y then Y else E Y
    p := fun Y => if hY : IsInjective Y ∧ IsOmegaSpectrum Y then eqToHom (if_pos hY).symm
      else p Y ≫ eqToHom (if_neg hY).symm
    isInjective := fun Y => by split_ifs with hY; exacts [hY.1, hi Y]
    isOmegaSpectrum := fun Y => by split_ifs with hY; exacts [hY.2, ho Y]
    isStableEquivalence := fun Y => by
      by_cases hY : IsInjective Y ∧ IsOmegaSpectrum Y
      · rw [dif_pos hY]; exact isStableEquivalence_eqToHom _
      · rw [dif_neg hY]; exact isStableEquivalence_comp_eqToHom _ _ (hs Y)
    obj_eq := fun Y h1 h2 => if_pos ⟨h1, h2⟩
    p_eq := fun Y h1 h2 => dif_pos ⟨h1, h2⟩ }⟩

end SSet.SymmetricSpectrum.InjectiveOmegaReplacement
