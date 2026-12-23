import Canon.CategoryTheory.Enriched.DGNerve.Defs

open CategoryTheory Limits HomologicalComplex MonoidalCategory

noncomputable section

namespace DGNerve

/-- The inclusion `ιτ` is natural. -/
@[reassoc]
theorem ιτ_nat {K K' : ChainComplex A ℤ} (f : K ⟶ K') (i : ℕ) :
    (τ.map f).f i ≫ ιτ K' i = ιτ K i ≫ f.f (-(0 - (i : ℤ))) :=
  congrArg (fun g ↦ g.f i) (HomologicalComplex.truncLE'ToRestriction_naturality
    ((ChainComplex.cochainComplexEquivalence A).functor.map f) eτ)

/-- The inclusion `ιτ` is monic. -/
theorem ιτ_mono (K : ChainComplex A ℤ) (i : ℕ) : Mono (ιτ K i) :=
  inferInstanceAs (Mono (((coch K).truncLE'ToRestriction eτ).f i))

/-- `μ` is natural on the left. -/
theorem truncData_natL {K K' : ChainComplex A ℤ} (f : K ⟶ K') (L : ChainComplex A ℤ) :
    τ.map f ▷ τ.obj L ≫ truncData.μ K' L = truncData.μ K L ≫ τ.map (f ▷ L) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have := ιτ_mono (K' ⊗ L) i
  rw [← cancel_mono (ιτ (K' ⊗ L) i), HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, ιτ_nat]
  change _ ≫ muF K' L i ≫ _ = muF K L i ≫ ιτ (K ⊗ L) i ≫ _
  rw [muF_ιτ, reassoc_of% (muF_ιτ K L i)]
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  erw [ι_mapBifunctorMap_assoc, ι_muOut, ι_muOut_assoc]
  simp only [muSum, Category.assoc]
  erw [ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]
  erw [Category.id_comp]
  rw [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc, ιτ_nat]

/-- `μ` is natural on the right. -/
theorem truncData_natR (K : ChainComplex A ℤ) {L L' : ChainComplex A ℤ} (g : L ⟶ L') :
    τ.obj K ◁ τ.map g ≫ truncData.μ K L' = truncData.μ K L ≫ τ.map (K ◁ g) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have := ιτ_mono (K ⊗ L') i
  rw [← cancel_mono (ιτ (K ⊗ L') i), HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, ιτ_nat]
  change _ ≫ muF K L' i ≫ _ = muF K L i ≫ ιτ (K ⊗ L) i ≫ _
  rw [muF_ιτ, reassoc_of% (muF_ιτ K L i)]
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  erw [ι_mapBifunctorMap_assoc, ι_muOut, ι_muOut_assoc]
  simp only [muSum, Category.assoc]
  erw [ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    MonoidalCategory.id_whiskerRight]
  erw [Category.id_comp]
  erw [Category.id_comp]
  rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, ιτ_nat]

/-- A map out of `X ⊗ Y` with `X` zero is zero. -/
theorem eq_zero_of_isZero_left {X Y Z : A} (hX : IsZero X) (f : X ⊗ Y ⟶ Z) : f = 0 := by
  rw [← Category.id_comp f, ← id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- A map out of `X ⊗ Y` with `Y` zero is zero. -/
theorem eq_zero_of_isZero_right {X Y Z : A} (hY : IsZero Y) (f : X ⊗ Y ⟶ Z) : f = 0 := by
  rw [← Category.id_comp f, ← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
    MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

/-- The left unitor of `Ch(ℤ)_{≥0}` on the summand `(0, i)`. -/
@[reassoc]
theorem ι_leftUnitorN_hom (K : ChainComplex A ℕ) (i : ℕ) (h : 0 + i = i) :
    ιMapBifunctor (𝟙_ (ChainComplex A ℕ)) K (curriedTensor A) (ComplexShape.down ℕ) 0 i i h ≫
      (λ_ K).hom.f i =
    ((singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).hom ▷ K.X i) ≫ (λ_ (K.X i)).hom := by
  change _ ≫ ((GradedObject.eval i).mapIso (HomologicalComplex.leftUnitor' K)).hom = _
  refine (Iso.eq_comp_inv _).1 ?_
  change _ = _ ≫ (HomologicalComplex.leftUnitor' K).inv i
  erw [HomologicalComplex.leftUnitor'_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rfl

/-- The left unitor of `Ch(ℤ)` on the summand `(p, q)` with `p = 0`. -/
@[reassoc]
theorem ι_leftUnitorZ_hom (K : ChainComplex A ℤ) (p q : ℤ) (hp : p = 0) (h : p + q = q) :
    ιMapBifunctor (𝟙_ (ChainComplex A ℤ)) K (curriedTensor A) (ComplexShape.down ℤ) p q q h ≫
      (λ_ K).hom.f q =
    ((singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) p hp).hom ▷ K.X q) ≫
      (λ_ (K.X q)).hom := by
  subst hp
  change _ ≫ ((GradedObject.eval q).mapIso (HomologicalComplex.leftUnitor' K)).hom = _
  refine (Iso.eq_comp_inv _).1 ?_
  change _ = _ ≫ (HomologicalComplex.leftUnitor' K).inv q
  erw [HomologicalComplex.leftUnitor'_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rfl

/-- The right unitor of `Ch(ℤ)_{≥0}` on the summand `(i, 0)`. -/
@[reassoc]
theorem ι_rightUnitorN_hom (K : ChainComplex A ℕ) (i : ℕ) (h : i + 0 = i) :
    ιMapBifunctor K (𝟙_ (ChainComplex A ℕ)) (curriedTensor A) (ComplexShape.down ℕ) i 0 i h ≫
      (ρ_ K).hom.f i =
    (K.X i ◁ (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).hom) ≫ (ρ_ (K.X i)).hom := by
  change _ ≫ ((GradedObject.eval i).mapIso (HomologicalComplex.rightUnitor' K)).hom = _
  refine (Iso.eq_comp_inv _).1 ?_
  change _ = _ ≫ (HomologicalComplex.rightUnitor' K).inv i
  erw [HomologicalComplex.rightUnitor'_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rfl

/-- The right unitor of `Ch(ℤ)` on the summand `(p, q)` with `q = 0`. -/
@[reassoc]
theorem ι_rightUnitorZ_hom (K : ChainComplex A ℤ) (p q : ℤ) (hq : q = 0) (h : p + q = p) :
    ιMapBifunctor K (𝟙_ (ChainComplex A ℤ)) (curriedTensor A) (ComplexShape.down ℤ) p q p h ≫
      (ρ_ K).hom.f p =
    (K.X p ◁ (singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) q hq).hom) ≫
      (ρ_ (K.X p)).hom := by
  subst hq
  change _ ≫ ((GradedObject.eval p).mapIso (HomologicalComplex.rightUnitor' K)).hom = _
  refine (Iso.eq_comp_inv _).1 ?_
  change _ = _ ≫ (HomologicalComplex.rightUnitor' K).inv p
  erw [HomologicalComplex.rightUnitor'_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rfl

/-- The degree-`0` value of `ε`, followed by the inclusion and the identification of `ℤ[0]_0`,
is the identification of `ℤ[0]_0` in `Ch(ℤ)_{≥0}`. -/
theorem eps_ιτ_iso (hp : -(0 - ((0 : ℕ) : ℤ)) = 0) :
    (truncData.ε.f 0 ≫ ιτ (𝟙_ (ChainComplex A ℤ)) 0) ≫
      (singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) _ hp).hom =
    (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).hom := by
  refine (congrArg (· ≫ (singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (𝟙_ A) _ hp).hom)
    truncData_epsPin).trans ?_
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left unitality of `truncData`. -/
theorem truncData_unitL (K : ChainComplex A ℤ) :
    (λ_ (τ.obj K)).hom = truncData.ε ▷ τ.obj K ≫ truncData.μ (𝟙_ _) K ≫ τ.map (λ_ K).hom := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have := ιτ_mono K i
  rw [← cancel_mono (ιτ K i), HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, ιτ_nat]
  change _ = _ ≫ muF (𝟙_ _) K i ≫ ιτ (𝟙_ (ChainComplex A ℤ) ⊗ K) i ≫ _
  rw [muF_ιτ_assoc]
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  cases a with
  | succ a =>
    exact (eq_zero_of_isZero_left (HomologicalComplex.isZero_single_obj_X _ _ _ _
      (Nat.succ_ne_zero a)) _).trans (eq_zero_of_isZero_left
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero a)) _).symm
  | zero =>
    obtain rfl : b = i := by
      change 0 + b = i at h
      omega
    rw [ι_leftUnitorN_hom_assoc]
    erw [ι_mapBifunctorMap_assoc, ι_muOut_assoc]
    simp only [muSum, Category.assoc, curriedTensor_map_app, curriedTensor_obj_map,
      HomologicalComplex.id_f, MonoidalCategory.whiskerLeft_id]
    erw [Category.id_comp]
    rw [ι_leftUnitorZ_hom _ _ _ (by simp)]
    rw [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc]
    erw [eps_ιτ_iso]
    rw [tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality]

/-- The right unitality of `truncData`. -/
theorem truncData_unitR (K : ChainComplex A ℤ) :
    (ρ_ (τ.obj K)).hom = τ.obj K ◁ truncData.ε ≫ truncData.μ K (𝟙_ _) ≫ τ.map (ρ_ K).hom := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have := ιτ_mono K i
  rw [← cancel_mono (ιτ K i), HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, ιτ_nat]
  change _ = _ ≫ muF K (𝟙_ _) i ≫ ιτ (K ⊗ 𝟙_ (ChainComplex A ℤ)) i ≫ _
  rw [muF_ιτ_assoc]
  refine mapBifunctor.hom_ext (fun a b h ↦ ?_)
  cases b with
  | succ b =>
    exact (eq_zero_of_isZero_right (HomologicalComplex.isZero_single_obj_X _ _ _ _
      (Nat.succ_ne_zero b)) _).trans (eq_zero_of_isZero_right
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero b)) _).symm
  | zero =>
    obtain rfl : a = i := by
      change a + 0 = i at h
      omega
    rw [ι_rightUnitorN_hom_assoc]
    erw [ι_mapBifunctorMap_assoc, ι_muOut_assoc]
    simp only [muSum, Category.assoc, curriedTensor_map_app, curriedTensor_obj_map,
      HomologicalComplex.id_f, MonoidalCategory.id_whiskerRight]
    erw [Category.id_comp]
    rw [ι_rightUnitorZ_hom _ _ _ (by simp)]
    rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc]
    erw [eps_ιτ_iso]
    rw [tensorHom_def', Category.assoc, MonoidalCategory.rightUnitor_naturality]

/-- `μ` on a summand, followed by the inclusion, is `muSum`. -/
@[reassoc]
theorem ι_muF_ιτ (K L : ChainComplex A ℤ) (a b i : ℕ) (h : a + b = i) :
    ιMapBifunctor (τ.obj K) (τ.obj L) (curriedTensor A) (ComplexShape.down ℕ) a b i h ≫
      muF K L i ≫ ιτ (K ⊗ L) i = muSum K L a b i h := by
  rw [muF_ιτ, ι_muOut]

/-- `τK ◁ μ` on the summand `(a, i)`. -/
@[reassoc]
theorem ι_whiskerLeft_mu (K L M : ChainComplex A ℤ) (a i j : ℕ) (h : a + i = j) :
    ιMapBifunctor (τ.obj K) (mapBifunctor (τ.obj L) (τ.obj M) (curriedTensor A)
        (ComplexShape.down ℕ)) (curriedTensor A) (ComplexShape.down ℕ) a i j h ≫
      (τ.obj K ◁ truncData.μ L M).f j =
    ((τ.obj K).X a ◁ muF L M i) ≫
      ιMapBifunctor (τ.obj K) (τ.obj (L ⊗ M)) (curriedTensor A) (ComplexShape.down ℕ) a i j h := by
  erw [ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    MonoidalCategory.id_whiskerRight]
  erw [Category.id_comp]

/-- The laws of `truncData` proved here, as one `Prop`: every field of `TruncLaws truncData` but
associativity. -/
theorem truncData_laws_but_assoc :
    (∀ {K K' : ChainComplex A ℤ} (f : K ⟶ K') (L : ChainComplex A ℤ),
      τ.map f ▷ τ.obj L ≫ truncData.μ K' L = truncData.μ K L ≫ τ.map (f ▷ L)) ∧
    (∀ (K : ChainComplex A ℤ) {L L' : ChainComplex A ℤ} (g : L ⟶ L'),
      τ.obj K ◁ τ.map g ≫ truncData.μ K L' = truncData.μ K L ≫ τ.map (K ◁ g)) ∧
    (∀ K : ChainComplex A ℤ,
      (λ_ (τ.obj K)).hom = truncData.ε ▷ τ.obj K ≫ truncData.μ (𝟙_ _) K ≫ τ.map (λ_ K).hom) ∧
    (∀ K : ChainComplex A ℤ,
      (ρ_ (τ.obj K)).hom = τ.obj K ◁ truncData.ε ≫ truncData.μ K (𝟙_ _) ≫ τ.map (ρ_ K).hom) :=
  ⟨truncData_natL, truncData_natR, truncData_unitL, truncData_unitR⟩

/-- `TruncLaws truncData` follows from associativity alone, the one field left open. -/
theorem truncLaws_of_assoc
    (h : ∀ K L M : ChainComplex A ℤ,
      truncData.μ K L ▷ τ.obj M ≫ truncData.μ (K ⊗ L) M ≫ τ.map (α_ K L M).hom =
        (α_ (τ.obj K) (τ.obj L) (τ.obj M)).hom ≫ τ.obj K ◁ truncData.μ L M ≫
          truncData.μ K (L ⊗ M)) :
    TruncLaws truncData where
  natL := truncData_natL
  natR := truncData_natR
  assoc := h
  unitL := truncData_unitL
  unitR := truncData_unitR

end DGNerve

end
