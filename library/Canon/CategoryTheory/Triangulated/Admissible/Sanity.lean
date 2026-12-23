import Canon.CategoryTheory.Triangulated.Admissible
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace Pretriangulated

/-- Agreement: `IsExtension X Y Z` agrees with Mathlib's `*`-product of the isomorphism classes
`[X]` and `[Z]`, evaluated at `Y`.
Catalogue: rt-def-extension. -/
theorem isExtension_iff_extensionProduct (X Y Z : C) :
    IsExtension X Y Z ↔ ObjectProperty.extensionProduct (fun U => Nonempty (U ≅ X))
      (fun V => Nonempty (V ≅ Z)) Y := by
  constructor
  · rintro ⟨f, g, h, hT⟩
    exact ⟨X, Z, f, g, h, hT, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  · rintro ⟨U, V, f, g, h, hT, ⟨eU⟩, ⟨eV⟩⟩
    refine ⟨eU.inv ≫ f, g ≫ eV.hom, eV.inv ≫ h ≫ eU.hom⟦(1 : ℤ)⟧', ?_⟩
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ eU.symm (Iso.refl _) eV.symm ?_ ?_ ?_)
    · change (eU.inv ≫ f) ≫ 𝟙 Y = eU.inv ≫ f
      simp
    · change (g ≫ eV.hom) ≫ eV.inv = 𝟙 Y ≫ g
      simp
    · change (eV.inv ≫ h ≫ eU.hom⟦(1 : ℤ)⟧') ≫ eU.inv⟦(1 : ℤ)⟧' = eV.inv ≫ h
      simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
        Category.comp_id]

/-- Characterisation: `0` is an extension of `X⟦1⟧` by `X`, through the distinguished triangle
`X ⟶ 0 ⟶ X⟦1⟧ ⟶ X⟦1⟧`.
Catalogue: rt-def-extension. -/
theorem isExtension_zero_shift (X : C) : IsExtension X 0 (X⟦(1 : ℤ)⟧) :=
  ⟨0, 0, 𝟙 _, contractible_distinguished₂ X⟩

/-- Degenerate case: an extension of a zero object by `X` is exactly an object isomorphic to `X`.
Catalogue: rt-def-extension. -/
theorem isExtension_iff_of_isZero {X Y Z : C} (hZ : IsZero Z) :
    IsExtension X Y Z ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨f, g, h, hT⟩
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
    exact ⟨asIso f⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, 0, 0,
      (Triangle.distinguished_iff_of_isZero₃ _ hZ).2 (inferInstanceAs (IsIso e.hom))⟩

end Pretriangulated

namespace ObjectProperty

/-- Characterisation: the heart of a t-structure satisfies BBD's standing hypothesis 1.2.0.
Catalogue: rt-def-standing-setup-1-2-subcategories-vanishing-negative-hom. -/
theorem heart_negShiftedHomVanishing (t : Triangulated.TStructure C) :
    t.heart.NegShiftedHomVanishing := by
  intro X Y hX hY n hn f
  have hX' : t.le 0 X := hX.1
  have hY' : t.ge 0 Y := hY.2
  have hYn : t.ge (-n) (Y⟦n⟧) := t.ge_shift 0 n (-n) (by omega) Y hY'
  exact t.zero' f hX' (t.ge_antitone (show (1 : ℤ) ≤ -n by omega) _ hYn)

omit [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] in
/-- Non-instance: in a pretriangulated category with a nonzero object, the whole category does not
satisfy 1.2.0: `X ≅ X⟦1⟧⟦-1⟧` is a nonzero element of `Hom^{-1}(X, X⟦1⟧)`.
Catalogue: rt-def-standing-setup-1-2-subcategories-vanishing-negative-hom. -/
theorem not_negShiftedHomVanishing_top {X : C} (hX : ¬ IsZero X) :
    ¬ (⊤ : ObjectProperty C).NegShiftedHomVanishing := by
  intro h
  apply hX
  let e : X ≅ X⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ := ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app X).symm
  have he : e.hom = 0 := h trivial trivial (-1) (by omega) e.hom
  rw [IsZero.iff_id_eq_zero, ← e.hom_inv_id, he, zero_comp]

variable (P : ObjectProperty C)

/-- Characterisation: the first map of a distinguished triangle with all vertices in `P` is
`P`-admissible, when `P` contains a zero object (its kernel): its cone is the third vertex.
Catalogue: rt-def-admissible-morphism. -/
theorem isAdmissibleMorphism_mor₁ (T : Triangle C) (hT : T ∈ distTriang C) (h₁ : P T.obj₁)
    (h₂ : P T.obj₂) (h₃ : P T.obj₃) {Z : C} (hZ : IsZero Z) (hPZ : P Z) :
    P.IsAdmissibleMorphism T.mor₁ := by
  refine ⟨h₁, h₂, T.obj₃, ⟨T.mor₂, T.mor₃, hT⟩, Z, T.obj₃, 0, 𝟙 _, 0, ?_, hPZ, h₃⟩
  refine (Triangle.distinguished_iff_of_isZero₁ _ ?_).2 (inferInstanceAs (IsIso (𝟙 T.obj₃)))
  exact Functor.map_isZero _ hZ

/-- Characterisation: the second map of a distinguished triangle with all vertices in `P` is
`P`-admissible, when `P` contains a zero object (its cokernel): its cone is `T.obj₁⟦1⟧`, the shift
of its kernel.
Catalogue: rt-def-admissible-morphism. -/
theorem isAdmissibleMorphism_mor₂ (T : Triangle C) (hT : T ∈ distTriang C) (h₁ : P T.obj₁)
    (h₂ : P T.obj₂) (h₃ : P T.obj₃) {Z : C} (hZ : IsZero Z) (hPZ : P Z) :
    P.IsAdmissibleMorphism T.mor₂ := by
  refine ⟨h₂, h₃, T.obj₁⟦(1 : ℤ)⟧, ⟨T.mor₃, -T.mor₁⟦(1 : ℤ)⟧', rot_of_distTriang _ hT⟩,
    T.obj₁, Z, 𝟙 _, 0, 0, ?_, h₁, hPZ⟩
  exact (Triangle.distinguished_iff_of_isZero₃ _ hZ).2
    (inferInstanceAs (IsIso (𝟙 (T.obj₁⟦(1 : ℤ)⟧))))

/-- Agreement: the cone of a `P`-admissible morphism lies in `[P[1]] * [P]` (Mathlib's
`extensionProduct`), where `[P[1]]` is the class of the objects isomorphic to some `N⟦1⟧` with `N`
in `P`.
Catalogue: rt-def-admissible-morphism. -/
theorem IsAdmissibleMorphism.exists_cone_mem_extensionProduct {X Y : C} {f : X ⟶ Y}
    (hf : P.IsAdmissibleMorphism f) :
    ∃ S : C, IsCone f S ∧ extensionProduct (fun U => ∃ N : C, P N ∧ Nonempty (U ≅ N⟦(1 : ℤ)⟧))
      P S := by
  obtain ⟨-, -, S, hS, N, K, α, β, γ, hT, hN, hK⟩ := hf
  exact ⟨S, hS, N⟦(1 : ℤ)⟧, K, α, β, γ, hT, ⟨N, hN, ⟨Iso.refl _⟩⟩, hK⟩

/-- Agreement: for a morphism between objects of `P`, `IsAdmissibleMorphism` agrees with Mathlib's
`Triangulated.AbelianSubcategory.admissibleMorphism` for the inclusion functor `ι = P.ι` (some cone
against every cone: cones are unique up to isomorphism).
Catalogue: rt-def-admissible-morphism. -/
theorem isAdmissibleMorphism_iff_admissibleMorphism {X Y : C} (hX : P X) (hY : P Y)
    (f : X ⟶ Y) : P.IsAdmissibleMorphism f ↔
      Triangulated.AbelianSubcategory.admissibleMorphism P.ι
        (ObjectProperty.homMk f : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩) := by
  constructor
  · rintro ⟨-, -, S, ⟨g, h, hS⟩, N, K, α, β, γ, hT, hN, hK⟩ X₃ f₂ f₃ hT₃
    obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hS hT₃ (Iso.refl (Arrow.mk f))
    let e₃ : S ≅ X₃ := Triangle.π₃.mapIso e
    refine ⟨⟨N, hN⟩, ⟨K, hK⟩, α ≫ e₃.hom, e₃.inv ≫ β, γ, ?_⟩
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) e₃.symm (Iso.refl _) ?_ ?_ ?_)
    · change (α ≫ e₃.hom) ≫ e₃.inv = 𝟙 _ ≫ α
      simp
    · change (e₃.inv ≫ β) ≫ 𝟙 _ = e₃.inv ≫ β
      simp
    · change γ ≫ (𝟙 _)⟦(1 : ℤ)⟧' = 𝟙 _ ≫ γ
      simp
  · intro hf
    obtain ⟨S, g, h, hS⟩ := distinguished_cocone_triangle f
    obtain ⟨N, K, α, β, γ, hT⟩ := hf g h hS
    exact ⟨hX, hY, S, ⟨g, h, hS⟩, N.obj, K.obj, α, β, γ, hT, N.property, K.property⟩

/-- Characterisation: the split sequence `X ⟶ X ⊞ Z ⟶ Z` is an admissible short exact sequence when
its three terms lie in `P`.
Catalogue: rt-def-admissible-short-exact-sequence. -/
theorem isAdmissibleShortExact_biprod {X Z : C} (hX : P X) (hZ : P Z) (hXZ : P (X ⊞ Z)) :
    P.IsAdmissibleShortExact (biprod.inl : X ⟶ X ⊞ Z) biprod.snd :=
  ⟨hX, hXZ, hZ, 0, binaryBiproductTriangle_distinguished X Z⟩

/-- Non-instance: a complex `A ⟶ A ⟶ X` of zero maps with `X` nonzero is never an admissible short
exact sequence: the composite vanishes, but no distinguished triangle has these two maps.
Catalogue: rt-def-admissible-short-exact-sequence. -/
theorem not_isAdmissibleShortExact_zero {A X : C} (hX : ¬ IsZero X) :
    ¬ P.IsAdmissibleShortExact (0 : A ⟶ A) (0 : A ⟶ X) := by
  rintro ⟨-, -, -, h, hT⟩
  have hA : IsZero A := (Triangle.isZero₂_iff _ hT).2 ⟨rfl, rfl⟩
  exact hX (Triangle.isZero₃_of_isZero₁₂ _ hT hA hA)

/-- Degenerate case: the zero objects form an admissible abelian subcategory.
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem isAdmissibleAbelian_isZero : IsAdmissibleAbelian (fun X : C => IsZero X) where
  negShiftedHomVanishing := by
    intro X Y hX hY n hn f
    exact hX.eq_of_src f 0
  containsZero := ⟨⟨0, isZero_zero C, isZero_zero C⟩⟩
  biprod_mem := by
    intro X Y hX hY
    exact ⟨X ⊞ Y, (biprod_isZero_iff X Y).2 ⟨hX, hY⟩, ⟨Iso.refl _⟩⟩
  isAdmissibleMorphism := by
    intro X Y f hX hY
    have : IsIso f := ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩
    refine ⟨hX, hY, 0, ⟨0, 0, (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2
      (inferInstanceAs (IsIso f))⟩, 0, 0, 0, 𝟙 _, 0, ?_, isZero_zero C, isZero_zero C⟩
    exact (Triangle.distinguished_iff_of_isZero₁ _
      (Functor.map_isZero _ (isZero_zero C))).2 (inferInstanceAs (IsIso (𝟙 (0 : C))))

/-- Non-instance: in a pretriangulated category with a nonzero object, the whole category is not an
admissible abelian subcategory (it fails 1.2.0).
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem not_isAdmissibleAbelian_top {X : C} (hX : ¬ IsZero X) :
    ¬ (⊤ : ObjectProperty C).IsAdmissibleAbelian :=
  fun h => not_negShiftedHomVanishing_top hX h.negShiftedHomVanishing

/-- Characterisation: in an admissible abelian subcategory `P`, an extension of `W⟦1⟧` by `U` with
`U`, `W` in `P` lies in `[P[1]] * [P]`: the easy inclusion `[P] * [P[1]] ⊂ [P[1]] * [P]` of BBD
1.3.9, which uses the admissibility of the morphism `W ⟶ U` whose cone is the extension.
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem IsAdmissibleAbelian.mem_extensionProduct {P : ObjectProperty C}
    (hP : P.IsAdmissibleAbelian) (T : Triangle C) (hT : T ∈ distTriang C) {W : C}
    (e : T.obj₃ ≅ W⟦(1 : ℤ)⟧) (h₁ : P T.obj₁) (hW : P W) :
    extensionProduct (fun U => ∃ N : C, P N ∧ Nonempty (U ≅ N⟦(1 : ℤ)⟧)) P T.obj₂ := by
  let f : W ⟶ T.obj₁ := -(shiftFunctor C (1 : ℤ)).preimage (e.inv ≫ T.mor₃)
  have hT' : Triangle.mk f T.mor₁ (T.mor₂ ≫ e.hom) ∈ distTriang C := by
    rw [rotate_distinguished_triangle]
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (T.mor₂ ≫ e.hom) ≫ e.inv = 𝟙 T.obj₂ ≫ T.mor₂
      simp
    · change (-(f⟦(1 : ℤ)⟧')) ≫ (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = e.inv ≫ T.mor₃
      simp [f]
  obtain ⟨-, -, S, ⟨g, h, hS⟩, N, K, α, β, γ, hNK, hN, hK⟩ :=
    hP.isAdmissibleMorphism f hW h₁
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _ hT' hS (Iso.refl _)
  exact prop_of_iso _ (Triangle.π₃.mapIso e').symm
    ⟨N⟦(1 : ℤ)⟧, K, α, β, γ, hNK, ⟨N, hN, ⟨Iso.refl _⟩⟩, hK⟩

/-- Characterisation (BBD 1.3.6): the heart of a t-structure is an admissible abelian
subcategory. A cone `S` of a morphism of the heart lies in `D^{[-1,0]}`, and its truncation
triangle `τ≤-1 S ⟶ S ⟶ τ≥0 S ⟶` exhibits `f` as admissible, with `N = (τ≤-1 S)⟦-1⟧` and
`K = τ≥0 S` in the heart.
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem heart_isAdmissibleAbelian (t : Triangulated.TStructure C) :
    t.heart.IsAdmissibleAbelian where
  negShiftedHomVanishing := heart_negShiftedHomVanishing t
  containsZero := ⟨⟨0, isZero_zero C, (t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩
  biprod_mem := by
    intro X Y hX hY
    rw [t.mem_heart_iff] at hX hY
    obtain ⟨hX₁, hX₂⟩ := hX
    obtain ⟨hY₁, hY₂⟩ := hY
    have hT := binaryBiproductTriangle_distinguished X Y
    exact ⟨X ⊞ Y, (t.mem_heart_iff _).2 ⟨t.isLE₂ _ hT 0 hX₁ hY₁, t.isGE₂ _ hT 0 hX₂ hY₂⟩,
      ⟨Iso.refl _⟩⟩
  isAdmissibleMorphism := by
    intro X Y f hX hY
    rw [t.mem_heart_iff] at hX hY
    obtain ⟨hX₁, hX₂⟩ := hX
    obtain ⟨hY₁, hY₂⟩ := hY
    obtain ⟨S, g, h, hT⟩ := distinguished_cocone_triangle f
    have hTr := rot_of_distTriang _ hT
    have hXs₀ : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
    have hXs₁ : t.IsLE (X⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-1) 0
    have hXs₂ : t.IsGE (X⟦(1 : ℤ)⟧) (-1) := t.isGE_shift X 0 1 (-1)
    have hY₃ : t.IsGE Y (-1) := t.isGE_of_ge Y (-1) 0
    have hS₁ : t.IsLE S 0 := t.isLE₂ _ hTr 0 hY₁ hXs₁
    have hS₂ : t.IsGE S (-1) := t.isGE₂ _ hTr (-1) hY₃ hXs₂
    obtain ⟨U, K, hU', hK', α, β, γ, hUK⟩ := t.exists_triangle S (-1) 0 (by omega)
    have hU : t.IsLE U (-1) := (t.le_iff_isLE _ _).1 hU'
    have hK : t.IsGE K 0 := (t.ge_iff_isGE _ _).1 hK'
    have hUr := inv_rot_of_distTriang _ hUK
    have hKs : t.IsGE (K⟦(-1 : ℤ)⟧) 1 := t.isGE_shift K 0 (-1) 1
    have hKs' : t.IsGE (K⟦(-1 : ℤ)⟧) (-1) := t.isGE_of_ge _ (-1) 1
    have hU₂ : t.IsGE U (-1) := t.isGE₂ _ hUr (-1) hKs' hS₂
    have hUs : t.IsLE (U⟦(1 : ℤ)⟧) (-2) := t.isLE_shift U (-1) 1 (-2)
    have hUs' : t.IsLE (U⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-2) 0
    have hK₁ : t.IsLE K 0 := t.isLE₂ _ (rot_of_distTriang _ hUK) 0 hS₁ hUs'
    let N : C := U⟦(-1 : ℤ)⟧
    have hN₁ : t.IsLE N 0 := t.isLE_shift U (-1) (-1) 0
    have hN₂ : t.IsGE N 0 := t.isGE_shift U (-1) (-1) 0
    let e : N⟦(1 : ℤ)⟧ ≅ U := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app U
    refine ⟨(t.mem_heart_iff _).2 ⟨hX₁, hX₂⟩, (t.mem_heart_iff _).2 ⟨hY₁, hY₂⟩, S,
      ⟨g, h, hT⟩, N, K, e.hom ≫ α, β, γ ≫ e.inv⟦(1 : ℤ)⟧', ?_,
      (t.mem_heart_iff _).2 ⟨hN₁, hN₂⟩, (t.mem_heart_iff _).2 ⟨hK₁, hK⟩⟩
    refine isomorphic_distinguished _ hUK _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change (e.hom ≫ α) ≫ 𝟙 S = e.hom ≫ α
      simp
    · change β ≫ 𝟙 K = 𝟙 S ≫ β
      simp
    · change (γ ≫ e.inv⟦(1 : ℤ)⟧') ≫ e.hom⟦(1 : ℤ)⟧' = 𝟙 K ≫ γ
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        Functor.map_id, Category.comp_id, Category.id_comp]

end ObjectProperty

section Model

attribute [local instance] HasDerivedCategory.standard

/-- The image of `ℤ-Mod` in its derived category `D(ℤ-Mod)` (the heart of the canonical
t-structure, BBD 1.2.1 and 1.3.2) is an admissible abelian subcategory.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2.1, 1.3.2, 1.3.6.
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem heartDerivedInt_isAdmissibleAbelian :
    (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℤ)).heart.IsAdmissibleAbelian :=
  ObjectProperty.heart_isAdmissibleAbelian _

/-- Non-degeneracy of the model: `ℤ` placed in degree `0` lies in the heart of the canonical
t-structure on `D(ℤ-Mod)` and is not a zero object.
Catalogue: rt-def-admissible-abelian-subcategory. -/
theorem heartDerivedInt_single_zero :
    (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℤ)).heart
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩, ?_⟩
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [Functor.map_id, Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

end Model

end CategoryTheory

