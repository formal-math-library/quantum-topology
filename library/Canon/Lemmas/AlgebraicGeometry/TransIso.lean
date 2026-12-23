import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# A partial isomorphism followed by an isomorphism

For a partial isomorphism `f` from `X` to `Y` and an isomorphism `φ : Y ≅ Z`, the composite
`f.trans (.ofIso φ)` has the source of `f`, its target is the image of the target of `f`, and
it is `f` followed by the restriction of `φ` (`Scheme.PartialIso.trans_ofIso`). An isomorphism
of irreducible schemes carries the rational functions of one to those of the other
(`Scheme.functionFieldMap`), and the generic point of `Z` is read in `X`, through the inverse of
the composite, as the image of the generic point of `Y`
(`Scheme.PartialIso.fromFunctionField_trans_ofIso_symm`).
-/

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace Scheme.PartialIso

/-- Composing with an isomorphism does not change the source of a partial isomorphism. -/
theorem trans_ofIso_source (f : X.PartialIso Y) (φ : Y ≅ Z) :
    (f.trans (.ofIso φ)).source = f.source := by
  simp only [trans_source, ofIso_source, le_top, inf_of_le_left]
  change f.source.ι ''ᵁ f.iso.inv ''ᵁ f.target.ι ⁻¹ᵁ f.target = f.source
  simp [Scheme.Hom.image_top_eq_opensRange]

/-- Composing with an isomorphism `φ` replaces the target of a partial isomorphism by its image
under `φ`. -/
theorem trans_ofIso_target (f : X.PartialIso Y) (φ : Y ≅ Z) :
    (f.trans (.ofIso φ)).target = φ.hom ''ᵁ f.target := by
  simp only [trans_target, ofIso_source, le_top, inf_of_le_left]
  change (⊤ : Z.Opens).ι ''ᵁ (Y.topIso.hom ≫ φ.hom ≫ Z.topIso.inv) ''ᵁ
    (⊤ : Y.Opens).ι ⁻¹ᵁ f.target = _
  ext x
  simp only [Scheme.Hom.comp_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x₁, ⟨x₂, ⟨x₃, ⟨x₄, hx₄, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x₄.1, hx₄, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Z.topIso.inv (φ.hom y),
      ⟨φ.hom y, ⟨y, ⟨(⟨y, trivial⟩ : (⊤ : Y.Opens)), hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact congrArg (fun g : Z ⟶ Z => g (φ.hom y))
      (by simp : Z.topIso.inv ≫ (⊤ : Z.Opens).ι = 𝟙 Z)

/-- A partial isomorphism `f` followed by an isomorphism `φ`: the source is that of `f`, the
target is the image under `φ` of the target of `f`. -/
noncomputable def transIso (f : X.PartialIso Y) (φ : Y ≅ Z) : X.PartialIso Z where
  source := f.source
  dense_source := f.dense_source
  target := φ.hom ''ᵁ f.target
  dense_target := φ.hom.denseRange.dense_image φ.hom.continuous f.dense_target
  iso := f.iso ≪≫ φ.hom.isoImage f.target

/-- An identity of morphisms of schemes used for `trans_ofIso`. Write `U` for the open subscheme
`S.ι ''ᵁ i.inv ''ᵁ T.ι ⁻¹ᵁ W` of `X`. The chain of restrictions of `i.inv`, of inclusions of open
subschemes and of `φ` from `U` to an open subscheme of `Z`, followed by the inclusion into `Z` and
by `φ.inv`, equals the identification of `U` with `S` followed by `i.hom` and the inclusion of `T`
into `Y`. -/
private theorem trans_ofIso_aux (S : X.Opens) (T W : Y.Opens) (i : S.toScheme ≅ T.toScheme)
    (φ : Y ≅ Z) (hWT : W ≤ T) (hW : W ≤ ⊤) (e : S.ι ''ᵁ i.inv ''ᵁ T.ι ⁻¹ᵁ W = S) :
    ((S.ι.isoImage (i.inv ''ᵁ T.ι ⁻¹ᵁ W)).inv ≫ (i.inv.isoImage (T.ι ⁻¹ᵁ W)).inv ≫
      (Scheme.Opens.isoOfLE hWT).hom ≫ (Scheme.Opens.isoOfLE hW).inv ≫
      ((Y.topIso.hom ≫ φ.hom ≫ Z.topIso.inv).isoImage ((⊤ : Y.Opens).ι ⁻¹ᵁ W)).hom ≫
      ((⊤ : Z.Opens).ι.isoImage
        ((Y.topIso.hom ≫ φ.hom ≫ Z.topIso.inv) ''ᵁ (⊤ : Y.Opens).ι ⁻¹ᵁ W)).hom) ≫
      ((⊤ : Z.Opens).ι ''ᵁ (Y.topIso.hom ≫ φ.hom ≫ Z.topIso.inv) ''ᵁ
        (⊤ : Y.Opens).ι ⁻¹ᵁ W).ι ≫ φ.inv =
    (X.isoOfEq e).hom ≫ i.hom ≫ T.ι := by
  have h4 : (S.ι.isoImage (i.inv ''ᵁ T.ι ⁻¹ᵁ W)).inv ≫ (i.inv ''ᵁ T.ι ⁻¹ᵁ W).ι =
      (X.isoOfEq e).hom := by
    rw [← cancel_mono S.ι]
    simp
  have h3 : (i.inv.isoImage (T.ι ⁻¹ᵁ W)).inv ≫ (T.ι ⁻¹ᵁ W).ι =
      (i.inv ''ᵁ T.ι ⁻¹ᵁ W).ι ≫ i.hom := by
    rw [← cancel_mono i.inv]
    simp
  simp only [Category.assoc, Scheme.Hom.isoImage_hom_ι_assoc, Scheme.topIso_hom,
    Scheme.toIso_inv_ι_assoc, Iso.hom_inv_id, Category.comp_id, Scheme.Opens.isoOfLE_inv_ι,
    Scheme.Opens.isoOfLE_hom_ι]
  rw [reassoc_of% h3, reassoc_of% h4]

/-- The composite of a partial isomorphism `f` with the partial isomorphism of an isomorphism
`φ` is `f` followed by `φ`. -/
theorem trans_ofIso (f : X.PartialIso Y) (φ : Y ≅ Z) : f.trans (.ofIso φ) = f.transIso φ := by
  refine Scheme.PartialIso.ext _ _ (f.trans_ofIso_source φ) (f.trans_ofIso_target φ).symm ?_
  obtain ⟨S, hS, T, hT, i⟩ := f
  ext1
  rw [← cancel_mono (Scheme.Opens.ι _), ← cancel_mono φ.inv]
  simp only [trans_iso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.Hom.isoImage_hom_ι, transIso, Iso.hom_inv_id, Category.comp_id]
  dsimp only [symm, restrictSource, ofIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Scheme.isoOfEq_rfl, Iso.refl_hom,
    Category.id_comp, Iso.trans_hom, Iso.symm_hom]
  exact trans_ofIso_aux S T (T ⊓ ⊤) i φ inf_le_left inf_le_right _

end Scheme.PartialIso

variable [IrreducibleSpace Y] [IrreducibleSpace Z]

/-- The homomorphism of function fields given by an isomorphism `φ : Y ≅ Z` of irreducible
schemes: a rational function `h` on `Y` goes to the rational function `h ∘ φ⁻¹` on `Z`. -/
noncomputable def Scheme.functionFieldMap (φ : Y ≅ Z) : Y.functionField ⟶ Z.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_of_isOpenImmersion φ.inv)) ≫
    φ.inv.stalkMap (genericPoint Z)

/-- The generic point of `Z`, carried to `Y` by `φ⁻¹`, is the generic point of `Y`, and the
rational functions correspond by `Scheme.functionFieldMap`. -/
theorem Scheme.specMap_functionFieldMap_fromSpecStalk (φ : Y ≅ Z) :
    Spec.map (Scheme.functionFieldMap φ) ≫ Y.fromSpecStalk (genericPoint Y) =
      Z.fromSpecStalk (genericPoint Z) ≫ φ.inv := by
  rw [Scheme.functionFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The identity of a scheme acts as the identity on its rational functions. -/
theorem Scheme.functionFieldMap_refl : Scheme.functionFieldMap (Iso.refl Y) = 𝟙 _ := by
  apply Spec.map_injective
  rw [← cancel_mono (Y.fromSpecStalk (genericPoint Y)),
    Scheme.specMap_functionFieldMap_fromSpecStalk]
  simp

/-- The generic point of an irreducible scheme lies in the target of a partial isomorphism. -/
theorem Scheme.PartialIso.generic_mem_target (f : X.PartialIso Y) :
    genericPoint Y ∈ f.target :=
  ((genericPoint_spec Y).mem_open_set_iff f.target.isOpen).2
    (by simpa using f.dense_target.nonempty)

/-- The inverse of `f.trans (.ofIso φ)` at the generic point of `Z`: it is the inverse of `f` at
the generic point of `Y`, after the identification of the rational functions given by `φ`. -/
theorem Scheme.PartialIso.fromFunctionField_trans_ofIso_symm (f : X.PartialIso Y) (φ : Y ≅ Z) :
    (f.trans (.ofIso φ)).symm.toRationalMap.fromFunctionField =
      Spec.map (Scheme.functionFieldMap φ) ≫ f.symm.toRationalMap.fromFunctionField := by
  rw [Scheme.PartialIso.trans_ofIso]
  simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.PartialMap.fromSpecStalkOfMem]
  change (φ.hom ''ᵁ f.target).fromSpecStalkOfMem (genericPoint Z) _ ≫
      ((φ.hom.isoImage f.target).inv ≫ f.iso.inv) ≫ f.source.ι =
    Spec.map (Scheme.functionFieldMap φ) ≫ f.target.fromSpecStalkOfMem (genericPoint Y) _ ≫
      f.iso.inv ≫ f.source.ι
  have hZ : genericPoint Z ∈ φ.hom ''ᵁ f.target := (f.transIso φ).generic_mem_target
  have key : (φ.hom ''ᵁ f.target).fromSpecStalkOfMem (genericPoint Z) hZ ≫
        (φ.hom.isoImage f.target).inv =
      Spec.map (Scheme.functionFieldMap φ) ≫
        f.target.fromSpecStalkOfMem (genericPoint Y) f.generic_mem_target := by
    rw [← cancel_mono (f.target.ι ≫ φ.hom)]
    simp only [Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
    rw [reassoc_of% Scheme.specMap_functionFieldMap_fromSpecStalk φ, Iso.inv_hom_id,
      Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% key]

end AlgebraicGeometry
