import Canon.AlgebraicTopology.CofibrationCategory.HomotopyCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ModelCategory.Injective

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace HomotopicalAlgebra

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences D] [CategoryWithCofibrations D]
  [CategoryWithWeakEquivalences E] [CategoryWithCofibrations E]

omit [CategoryWithCofibrations C] in
/-- `HoCat C` is a localization of `C` at its weak equivalences (Schwede, Theorem 1.15(i)–(ii)). -/
theorem HoCat.exists_isLocalization :
    ∃ L : C ⥤ HoCat C, L.IsLocalization (weakEquivalences C) :=
  ⟨(weakEquivalences C).Q, inferInstance⟩

/-- The identity functor is exact. -/
theorem isExactFunctor_id : IsExactFunctor (𝟭 C) where
  map_weakEquivalences _ _ _ hf := hf
  map_cofibrations _ _ _ hf := hf
  isInitial_obj hX := ⟨hX⟩
  isPushout_map sq _ := sq

/-- A composite of exact functors is exact. -/
theorem isExactFunctor_comp (F : C ⥤ D) (G : D ⥤ E) [IsExactFunctor F] [IsExactFunctor G] :
    IsExactFunctor (F ⋙ G) where
  map_weakEquivalences _ _ f hf := IsExactFunctor.map_weakEquivalences (F := G) _
    (IsExactFunctor.map_weakEquivalences (F := F) f hf)
  map_cofibrations _ _ f hf := IsExactFunctor.map_cofibrations (F := G) _
    (IsExactFunctor.map_cofibrations (F := F) f hf)
  isInitial_obj hX := IsExactFunctor.isInitial_obj (F := G)
    (IsExactFunctor.isInitial_obj (F := F) hX).some
  isPushout_map sq hi := IsExactFunctor.isPushout_map (F := G)
    (IsExactFunctor.isPushout_map (F := F) sq hi) (IsExactFunctor.map_cofibrations _ hi)

/-- The derived functor strictly commutes with the localization functors:
`γ^C ⋙ Ho(F) = F ⋙ γ^D`. -/
theorem HoCat.Q_comp_map (F : C ⥤ D) [IsExactFunctor F] :
    (weakEquivalences C).Q ⋙ HoCat.map F = F ⋙ (weakEquivalences D).Q :=
  Localization.Construction.fac _ _

/-- The derived functor of the identity is the identity of `Ho(C)`. -/
theorem HoCat.map_id :
    haveI := isExactFunctor_id (C := C)
    HoCat.map (𝟭 C) = 𝟭 (HoCat C) := by
  have := isExactFunctor_id (C := C)
  refine Localization.Construction.uniq _ _ ?_
  rw [HoCat.Q_comp_map, Functor.id_comp, Functor.comp_id]

/-- The derived functor of a composite is the composite of the derived functors. -/
theorem HoCat.map_comp (F : C ⥤ D) (G : D ⥤ E) [IsExactFunctor F] [IsExactFunctor G] :
    haveI := isExactFunctor_comp F G
    HoCat.map (F ⋙ G) = HoCat.map F ⋙ HoCat.map G := by
  have := isExactFunctor_comp F G
  refine Localization.Construction.uniq _ _ ?_
  calc (weakEquivalences C).Q ⋙ HoCat.map (F ⋙ G)
      _ = F ⋙ (G ⋙ (weakEquivalences E).Q) := HoCat.Q_comp_map _
      _ = F ⋙ ((weakEquivalences D).Q ⋙ HoCat.map G) := by rw [HoCat.Q_comp_map]
      _ = (F ⋙ (weakEquivalences D).Q) ⋙ HoCat.map G := rfl
      _ = ((weakEquivalences C).Q ⋙ HoCat.map F) ⋙ HoCat.map G := by rw [HoCat.Q_comp_map]

/-- The identity functor of a cofibration category has the approximation property. -/
theorem hasApproximationProperty_id [HasInitial C] [CofibrationCategory C] :
    HasApproximationProperty (𝟭 C) where
  toIsExactFunctor := isExactFunctor_id
  weakEquivalences_iff _ _ _ := Iff.rfl
  exists_weakEquivalence _ Z _ φ := by
    have := CofibrationCategory.isMultiplicative_weakEquivalences (C := C)
    exact ⟨Z, φ, 𝟙 Z, MorphismProperty.id_mem _ Z, Category.comp_id _⟩

end General

section TestCategories

local instance : CategoryWithWeakEquivalences (Fin 1) := ⟨MorphismProperty.isomorphisms _⟩
local instance : CategoryWithCofibrations (Fin 1) := ⟨⊤⟩
local instance : CategoryWithWeakEquivalences (Fin 2) := ⟨MorphismProperty.isomorphisms _⟩
local instance : CategoryWithCofibrations (Fin 2) := ⟨⊤⟩
local instance : CategoryWithWeakEquivalences (Set Bool) := ⟨⊤⟩
local instance : CategoryWithCofibrations (Set Bool) := ⟨⊤⟩

/-- The monotone self-map of `Set Bool` sending `∅ ↦ ∅`, both singletons to `{false}` and
`univ ↦ univ`. It preserves `⊥` but not the join `{false} ⊔ {true}`. -/
def collapse (s : Set Bool) : Set Bool := {b | (∃ y, y ∈ s) ∧ (b = false ∨ ∀ y, y ∈ s)}

theorem monotone_collapse : Monotone collapse := fun _ _ hst _ ⟨⟨y, hy⟩, h⟩ ↦
  ⟨⟨y, hst hy⟩, h.imp id fun h y ↦ hst (h y)⟩

theorem collapse_le_false {s : Set Bool} {y : Bool} (hy : y ∉ s) : collapse s ≤ {false} :=
  fun _ ⟨_, h⟩ ↦ h.elim id fun h' ↦ absurd (h' y) hy

/-- `univ` is the pushout of `{false} ← ∅ → {true}` in `Set Bool`. -/
theorem isPushout_singletons :
    IsPushout (homOfLE (bot_le : (⊥ : Set Bool) ≤ {false}))
      (homOfLE (bot_le : (⊥ : Set Bool) ≤ {true})) (homOfLE (Set.subset_univ {false}))
      (homOfLE (Set.subset_univ {true})) :=
  IsPushout.of_isColimit' ⟨Subsingleton.elim _ _⟩ <|
    PushoutCocone.IsColimit.mk _
      (fun s ↦ homOfLE (by
        intro b _
        cases b
        · exact leOfHom s.inl rfl
        · exact leOfHom s.inr rfl))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)

/-- Non-instance: if the weak equivalences of `Fin 2` are its isomorphisms, `HoCat (Fin 2)` is not
a groupoid (the map `0 ⟶ 1` is not inverted). -/
theorem HoCat.not_forall_isIso_fin_two : ¬ ∀ (a b : HoCat (Fin 2)) (g : a ⟶ b), IsIso g := by
  intro h
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hG : (weakEquivalences (Fin 2)).IsInvertedBy (𝟭 (Fin 2)) := fun _ _ u hu ↦ hu
  have := h _ _ ((weakEquivalences (Fin 2)).Q.map f)
  have h₁ : IsIso (((weakEquivalences (Fin 2)).Q ⋙
      Localization.Construction.lift _ hG).map f) :=
    Functor.map_isIso (Localization.Construction.lift _ hG) ((weakEquivalences (Fin 2)).Q.map f)
  rw [Localization.Construction.fac] at h₁
  have h₂ : (1 : Fin 2) ≤ 0 := leOfHom (inv ((𝟭 (Fin 2)).map f))
  exact absurd h₂ (by decide)

/-- Non-instance: the constant functor at `univ` on `Set Bool` preserves weak equivalences,
cofibrations and pushouts, but not the initial object `∅`, so it is not exact. -/
theorem not_isExactFunctor_const_univ :
    ¬ IsExactFunctor ((Functor.const (Set Bool)).obj (Set.univ : Set Bool)) := by
  intro h
  obtain ⟨hu⟩ := h.isInitial_obj (isInitialBot (α := Set Bool))
  have h₁ : (Set.univ : Set Bool) ≤ ⊥ := leOfHom (hu.to ⊥)
  simpa using h₁ (Set.mem_univ true)

/-- Non-instance: `collapse` preserves weak equivalences, cofibrations and `∅`, but not the
pushout `univ = {false} ⊔ {true}`, so it is not exact. -/
theorem not_isExactFunctor_collapse : ¬ IsExactFunctor monotone_collapse.functor := by
  intro h
  have sq := h.isPushout_map isPushout_singletons trivial
  have h₁ : collapse Set.univ ≤ {false} := leOfHom <| sq.desc
    (homOfLE (collapse_le_false (y := true) (by simp)))
    (homOfLE (collapse_le_false (y := false) (by simp))) (Subsingleton.elim _ _)
  have h₂ : true ∈ collapse Set.univ := ⟨⟨true, trivial⟩, Or.inr fun _ ↦ trivial⟩
  simpa using h₁ h₂

/-- Non-instance (App1): the constant functor `Fin 2 ⥤ Set Bool` sends the non-isomorphism
`0 ⟶ 1` to a weak equivalence, so it does not have the approximation property. -/
theorem not_hasApproximationProperty_const :
    ¬ HasApproximationProperty ((Functor.const (Fin 2)).obj (∅ : Set Bool)) := by
  intro h
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have : IsIso f := (h.weakEquivalences_iff f).mpr trivial
  have h₁ : (1 : Fin 2) ≤ 0 := leOfHom (inv f)
  exact absurd h₁ (by decide)

/-- Non-instance (App2): the inclusion `Fin 1 ⥤ Fin 2` of `0` reflects weak equivalences, but
`0 ⟶ 1` does not factor through a weak equivalence `F.obj A' ⟶ 1`, so it does not have the
approximation property. -/
theorem not_hasApproximationProperty_fin_one :
    ¬ HasApproximationProperty (monotone_const (β := Fin 2) (c := 0) (α := Fin 1)).functor := by
  intro h
  have hZ : HasTrivialCofibrationExtensions (1 : Fin 2) := fun _ _ j hj f ↦ by
    have : IsIso j := hj.2
    exact ⟨inv j ≫ f, by simp⟩
  obtain ⟨A', -, ψ, hψ, -⟩ := h.exists_weakEquivalence 0 1 hZ (homOfLE (by decide))
  have : IsIso ψ := hψ
  have h₁ := leOfHom (inv ψ)
  change (1 : Fin 2) ≤ 0 at h₁
  exact absurd h₁ (by decide)

/-- Non-instance (exactness): the constant functor at `univ` on `Set Bool` satisfies (App1) and
(App2), since every map is a weak equivalence (`α = 𝟙`, `ψ = φ`), but it sends the initial object
`∅` to `univ`, from which there is no map to `∅`; so it is not exact and does not have the
approximation property. -/
theorem not_hasApproximationProperty_const_univ :
    ¬ HasApproximationProperty ((Functor.const (Set Bool)).obj (Set.univ : Set Bool)) :=
  fun h ↦ HomotopicalAlgebra.not_isExactFunctor_const_univ h.toIsExactFunctor

end TestCategories

section Agreement

variable {C : Type u₁} [Category.{v₁} C] [CategoryWithWeakEquivalences C]

/-- Agreement of Schwede's localization functor `γ : C ⥤ Ho(C)` with Mathlib's
`MorphismProperty.Q`: `(weakEquivalences C).Q : C ⥤ HoCat C` is identity on objects (through
`Localization.Construction.objEquiv`), sends weak equivalences to isomorphisms, and is a
localization of `C` at the weak equivalences (Schwede, Theorem 1.15(i)–(ii)).
Catalogue: ht-con-localization-functor. -/
theorem localizationFunctor_agreement :
    (∀ X : C, (Localization.Construction.objEquiv (weakEquivalences C)).symm
        ((weakEquivalences C).Q.obj X) = X) ∧
    (∀ ⦃X Y : C⦄ (s : X ⟶ Y), weakEquivalences C s →
        IsIso ((weakEquivalences C).Q.map s)) ∧
    ((weakEquivalences C).Q : C ⥤ HoCat C).IsLocalization (weakEquivalences C) :=
  ⟨fun X ↦ (Localization.Construction.objEquiv (weakEquivalences C)).symm_apply_apply X,
    (weakEquivalences C).Q_inverts, inferInstance⟩

end Agreement

section EquivalenceWitness

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences D] [CategoryWithCofibrations D]

/-- An equivalence of categories whose functor preserves weak equivalences and
cofibrations is exact. -/
theorem isExactFunctor_of_equivalence_prepWitness (e : C ≌ D)
    (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f → weakEquivalences D (e.functor.map f))
    (hC : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (e.functor.map f)) :
    IsExactFunctor e.functor where
  map_weakEquivalences := hW
  map_cofibrations := hC
  isInitial_obj hX := ⟨hX.isInitialObj _⟩
  isPushout_map sq _ := e.functor.map_isPushout sq

/-- An equivalence of categories whose functor preserves and reflects weak equivalences
and preserves cofibrations, with the isomorphisms of `D` weak equivalences, has the approximation
property: it is exact, and `φ : F A ⟶ Z` is `F (η_A ≫ G φ) ≫ ε_Z`. -/
theorem hasApproximationProperty_of_equivalence_prepWitness (e : C ≌ D)
    (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f ↔ weakEquivalences D (e.functor.map f))
    (hC : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (e.functor.map f))
    (hiso : MorphismProperty.isomorphisms D ≤ weakEquivalences D) :
    HasApproximationProperty e.functor where
  toIsExactFunctor :=
    isExactFunctor_of_equivalence_prepWitness e (fun _ _ f hf ↦ (hW f).1 hf) hC
  weakEquivalences_iff := hW
  exists_weakEquivalence A Z _ φ :=
    ⟨e.inverse.obj Z, e.toAdjunction.homEquiv A Z φ, e.counit.app Z,
      hiso _ (inferInstanceAs (IsIso (e.counit.app Z))),
      (e.toAdjunction.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)⟩

end EquivalenceWitness

section ShiftWitness

open scoped CochainComplex.Plus.modelCategoryQuillen

/-- Bounded below cochain complexes of `ℤ`-modules, with Quillen's injective model structure. -/
abbrev PlusIntPrep : Type 1 := CochainComplex.Plus (ModuleCat.{0} ℤ)

/-- The shift `K ↦ K⟦n⟧` preserves and reflects quasi-isomorphisms of bounded below complexes. -/
theorem weakEquivalences_shift_iff_prepWitness (n : ℤ) {X Y : PlusIntPrep} (f : X ⟶ Y) :
    weakEquivalences PlusIntPrep f ↔
      weakEquivalences PlusIntPrep ((shiftFunctor PlusIntPrep n).map f) := by
  have h := (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).arrow_iso_iff
    (Arrow.isoOfNatIso ((CochainComplex.Plus.ι _).commShiftIso n) (Arrow.mk f))
  exact ((CochainComplex.quasiIso_shift_iff _ n).symm.trans h.symm :)

/-- Isomorphisms of bounded below complexes are quasi-isomorphisms. -/
theorem isomorphisms_le_weakEquivalences_prepWitness :
    MorphismProperty.isomorphisms PlusIntPrep ≤ weakEquivalences PlusIntPrep := fun _ _ f hf ↦ by
  have : IsIso f := hf
  change QuasiIso ((CochainComplex.Plus.ι _).map f)
  infer_instance

/-- The shift functor `K ↦ K⟦1⟧` on bounded below cochain complexes of `ℤ`-modules (Quillen's
injective structure: cofibrations the monomorphisms, weak equivalences the quasi-isomorphisms) is
an exact functor of cofibration categories; it is not the identity (it moves every complex one
degree) and the category is not degenerate.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.3; The mathlib Community,
Mathlib.Algebra.Homology.ModelCategory.Injective, module docstring,
CochainComplex.Plus.modelCategoryQuillen; Sattler, Constructive homotopy theory of marked
semisimplicial sets, arXiv:1809.11168, 2.2; Stacks Project, Tag 011G. Catalogue:
ht-def-exact-functor-2. -/
theorem isExactFunctor_shiftPlusInt_prepWitness :
    IsExactFunctor (shiftFunctor PlusIntPrep (1 : ℤ)) :=
  isExactFunctor_of_equivalence_prepWitness (shiftEquiv PlusIntPrep (1 : ℤ))
    (fun _ _ f hf ↦ (weakEquivalences_shift_iff_prepWitness 1 f).1 hf)
    (fun _ _ f (_ : Mono f) ↦ show Mono _ from inferInstance)

/-- The shift functor `K ↦ K⟦1⟧` on bounded below cochain complexes of `ℤ`-modules (Quillen's
injective structure) has the approximation property: it reflects quasi-isomorphisms, and every
`φ : A⟦1⟧ ⟶ Z` is the shift of its adjunct `A ⟶ Z⟦-1⟧` followed by the isomorphism
`Z⟦-1⟧⟦1⟧ ≅ Z`.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.4; The mathlib Community,
Mathlib.Algebra.Homology.ModelCategory.Injective, module docstring,
CochainComplex.Plus.modelCategoryQuillen; Ullmann, Controlled Algebra for Simplicial Rings and
Algebraic K-theory, arXiv:1401.7852, Definition 8.3.1; Nguyen, Uemura, ∞-type theories,
arXiv:2205.00798. Catalogue: ht-def-approximation-property. -/
theorem hasApproximationProperty_shiftPlusInt_prepWitness :
    HasApproximationProperty (shiftFunctor PlusIntPrep (1 : ℤ)) :=
  hasApproximationProperty_of_equivalence_prepWitness (shiftEquiv PlusIntPrep (1 : ℤ))
    (fun _ _ f ↦ weakEquivalences_shift_iff_prepWitness 1 f)
    (fun _ _ f (_ : Mono f) ↦ show Mono _ from inferInstance)
    isomorphisms_le_weakEquivalences_prepWitness

end ShiftWitness

end HomotopicalAlgebra

