import Canon.ClassicalLanglands.DModule.DerivedTensorProduct
import Canon.Lemmas.Algebra.Homology.BifunctorSplit
import Canon.Lemmas.Algebra.Homology.InverseImageTriangulated
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedTensor
import Canon.Lemmas.ClassicalLanglands.DModule.BiInduction

/-!
# The derived tensor product in one variable

The tensor product over `k` of complexes of D-modules sends sequences that split in every degree,
in either variable, to short exact sequences. Hence over a field the inverse image of a
triangulated property along the derived tensor product with a fixed object is triangulated.

## Main results

* `ClassicalLanglands.isTriangulated_inverseImage_derivedTensorProduct_left`
* `ClassicalLanglands.isTriangulated_inverseImage_derivedTensorProduct_right`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A presheaf sequence split exact on every open sheafifies to a short exact one. -/
theorem shortExact_biModuleSheafify
    (S : ShortComplex (PresheafOfModules.{u} (biOperatorPresheaf X)))
    (hf : ∀ U, Function.Injective (S.f.app U)) (hg : ∀ U, Function.Surjective (S.g.app U))
    (h : ∀ U, Function.Exact (S.f.app U) (S.g.app U)) :
    (S.map (biModuleSheafify X)).ShortExact := by
  have : (biModuleSheafify X).IsLeftAdjoint :=
    (PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).isLeftAdjoint
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    ((DerivedTensor.exact_iff_forall_function_exact S).2 h)
    (PresheafOfModules.mono_of_injective fun ⦃U⦄ => hf U)
    (PresheafOfModules.epi_of_surjective fun ⦃U⦄ => hg U)
  exact hS.map_of_exact (biModuleSheafify X)

/-- Splittings of modules give injectivity, surjectivity and exactness on elements. -/
theorem injective_surjective_exact_of_splitting {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (σ : S.Splitting) :
    Function.Injective S.f ∧ Function.Surjective S.g ∧ Function.Exact S.f S.g :=
  ⟨(ModuleCat.mono_iff_injective _).1 σ.shortExact.mono_f,
    (ModuleCat.epi_iff_surjective _).1 σ.shortExact.epi_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 σ.exact⟩

section

variable {R : Type u} [CommRing R] {A B C L K₁ K₂ K₃ : CochainComplex (ModuleCat.{u} R) ℤ}
  {f : A ⟶ B} {g : B ⟶ C} {l : L ⟶ L} {F : K₁ ⟶ K₂} {G : K₂ ⟶ K₃} {n : ℤ}

/-- The tensor product with a complex of modules takes degreewise split sequences in the first
variable to exact ones, on elements. -/
theorem injective_surjective_exact_tensor_left {hA : HasTensor A L} {hB : HasTensor B L}
    {hC : HasTensor C L} (w : f ≫ g = 0)
    (σ : ∀ p, (ShortComplex.mk (f.f p) (g.f p) (by rw [← comp_f, w, zero_f])).Splitting)
    (hl : l = 𝟙 L) (h₁ : tensorObj A L = K₁) (h₂ : tensorObj B L = K₂) (h₃ : tensorObj C L = K₃)
    (hF : HEq (tensorHom f l) F) (hG : HEq (tensorHom g l) G) :
    Function.Injective (F.f n) ∧ Function.Surjective (G.f n) ∧ Function.Exact (F.f n) (G.f n) := by
  subst hl h₁ h₂ h₃
  cases hF
  cases hG
  exact injective_surjective_exact_of_splitting (mapBifunctorSplitting₁ (ComplexShape.up ℤ)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} R)) (ShortComplex.mk f g w) L σ n)

/-- The tensor product with a complex of modules takes degreewise split sequences in the second
variable to exact ones, on elements. -/
theorem injective_surjective_exact_tensor_right {hA : HasTensor L A} {hB : HasTensor L B}
    {hC : HasTensor L C} (w : f ≫ g = 0)
    (σ : ∀ p, (ShortComplex.mk (f.f p) (g.f p) (by rw [← comp_f, w, zero_f])).Splitting)
    (hl : l = 𝟙 L) (h₁ : tensorObj L A = K₁) (h₂ : tensorObj L B = K₂) (h₃ : tensorObj L C = K₃)
    (hF : HEq (tensorHom l f) F) (hG : HEq (tensorHom l g) G) :
    Function.Injective (F.f n) ∧ Function.Surjective (G.f n) ∧ Function.Exact (F.f n) (G.f n) := by
  subst hl h₁ h₂ h₃
  cases hF
  cases hG
  exact injective_surjective_exact_of_splitting (mapBifunctorSplitting₂ (ComplexShape.up ℤ)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} R)) L (ShortComplex.mk f g w) σ n)

end

/-- A composite with a functor applied degreewise kills a map, with the functors, objects, maps
and zero maps given up to equality so that nothing is unfolded when it is used. -/
theorem map_eq_zero_of_eq {C P A B : Type*} [Category C] [Category P] [Category A] [Category B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [z : HasZeroMorphisms (CochainComplex B ℤ)]
    {G : C ⥤ CochainComplex B ℤ} {a b : C} {φ : a ⟶ b} {S : C ⥤ P}
    {T : P ⥤ CochainComplex B ℤ} {E : P ⥤ CochainComplex A ℤ}
    {F : A ⥤ B} [F.PreservesZeroMorphisms] (hG : G = S ⋙ T)
    (hT : T = E ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    {K L : CochainComplex A ℤ} (hK : E.obj (S.obj a) = K) (hL : E.obj (S.obj b) = L) {f : K ⟶ L}
    (hf : HEq (E.map (S.map φ)) f) (h : f = 0) : G.map φ = 0 := by
  subst hG hT hK hL
  cases hf
  cases Subsingleton.elim z HomologicalComplex.instHasZeroMorphisms
  exact (congrArg (F.mapHomologicalComplex (ComplexShape.up ℤ)).map h).trans
    (Functor.map_zero _ _ _)

/-- A composite takes a map to a quasi-isomorphism, with the functors, maps and zero maps given up
to equality. -/
theorem quasiIso_comp_map_of_eq {C P B : Type*} [Category C] [Category P] [Category B]
    {z z' : HasZeroMorphisms B} {a' b' : P}
    {T : P ⥤ @CochainComplex B _ z ℤ _ _} {ψ : a' ⟶ b'}
    {hT : ∀ i, @HasHomology B _ z ℤ _ (T.obj a') i} {hT' : ∀ i, @HasHomology B _ z ℤ _ (T.obj b') i}
    (q : @QuasiIso ℤ B _ z _ _ _ (T.map ψ) hT hT') (hz : z = z')
    {G : C ⥤ @CochainComplex B _ z' ℤ _ _} {S : C ⥤ P} (hG : HEq G (S ⋙ T))
    {a b : C} {φ : a ⟶ b} {hK : ∀ i, @HasHomology B _ z' ℤ _ (G.obj a) i}
    {hL : ∀ i, @HasHomology B _ z' ℤ _ (G.obj b) i} (ha : S.obj a = a') (hb : S.obj b = b')
    (hψ : HEq (S.map φ) ψ) : @QuasiIso ℤ B _ z' _ _ _ (G.map φ) hK hL := by
  subst hz ha hb
  cases hG
  cases hψ
  exact q

/-- The values in one degree of a composite with a functor applied degreewise form a short exact
sequence, with the functors, objects and maps given up to equality. -/
theorem shortExact_map_eval_of_eq {C P A B : Type*} [Category C] [Category P] [Category A]
    [Category B] [HasZeroMorphisms C] [HasZeroMorphisms A] [HasZeroMorphisms B]
    {G : C ⥤ CochainComplex B ℤ} [G.PreservesZeroMorphisms] {D : C ⥤ P}
    {T : P ⥤ CochainComplex B ℤ} {E : P ⥤ CochainComplex A ℤ} {F : A ⥤ B}
    [F.PreservesZeroMorphisms] (hG : G = D ⋙ T)
    (hT : T = E ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) {S : ShortComplex C} {n : ℤ}
    {S' : ShortComplex A} (h₁ : (E.obj (D.obj S.X₁)).X n = S'.X₁)
    (h₂ : (E.obj (D.obj S.X₂)).X n = S'.X₂) (h₃ : (E.obj (D.obj S.X₃)).X n = S'.X₃)
    (hf : HEq ((E.map (D.map S.f)).f n) S'.f) (hg : HEq ((E.map (D.map S.g)).f n) S'.g)
    (h : (S'.map F).ShortExact) :
    ((S.map G).map (eval B (ComplexShape.up ℤ) n)).ShortExact := by
  subst hG hT
  obtain ⟨f, g, w⟩ := S'
  subst h₁ h₂ h₃
  cases hf
  cases hg
  exact h

variable (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

instance : (Prod.sectL _ L ⋙ externalTensor X).PreservesZeroMorphisms where
  map_zero K K' := by
    refine map_eq_zero_of_eq (S := Prod.sectL _ L) (T := externalTensor X) (E := externalFunctor X)
      (F := biModuleSheafify X) rfl rfl (K := externalComplex K L) (L := externalComplex K' L)
      rfl rfl
      (f := externalMap (0 : K ⟶ K') (𝟙 L)) HEq.rfl ?_
    ext n U z
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (0 : K ⟶ K') (𝟙 L) U.unop).f n) (g := 0) fun p q h a b =>
        (externalMapSections_tmul _ _ h a b).trans ?_)) z
    refine (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

instance : (Prod.sectR L _ ⋙ externalTensor X).PreservesZeroMorphisms where
  map_zero K K' := by
    refine map_eq_zero_of_eq (S := Prod.sectR L _) (T := externalTensor X) (E := externalFunctor X)
      (F := biModuleSheafify X) rfl rfl (K := externalComplex L K) (L := externalComplex L K')
      rfl rfl
      (f := externalMap (𝟙 L) (0 : K ⟶ K')) HEq.rfl ?_
    ext n U z
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (𝟙 L) (0 : K ⟶ K') U.unop).f n) (g := 0) fun p q h a b =>
        (externalMapSections_tmul _ _ h a b).trans ?_)) z
    refine (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)

variable (S : ShortComplex (CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ))
  (σ : ∀ n, (S.map (eval _ (ComplexShape.up ℤ) n)).Splitting)

include σ in
/-- The maps of sections induced by a degreewise split sequence. -/
theorem injective_surjective_exact_externalMapSections_left (U : X.left.Opens) (n : ℤ) :
    Function.Injective ((externalMapSections S.f (𝟙 L) U).f n) ∧
      Function.Surjective ((externalMapSections S.g (𝟙 L) U).f n) ∧
        Function.Exact ((externalMapSections S.f (𝟙 L) U).f n)
          ((externalMapSections S.g (𝟙 L) U).f n) :=
  injective_surjective_exact_tensor_left
    ((Functor.map_comp _ S.f S.g).symm.trans ((congrArg _ S.zero).trans (Functor.map_zero _ _ _)))
    (fun p => (σ p).map (linearSections X U)) (CategoryTheory.Functor.map_id _ _) rfl rfl rfl
    HEq.rfl HEq.rfl

include σ in
/-- Sequences split in every degree in the first variable go to short exact sequences. -/
theorem shortExact_externalTensor_left :
    (S.map (Prod.sectL _ L ⋙ externalTensor X)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n => ?_
  have h := fun U => injective_surjective_exact_externalMapSections_left L S σ U n
  exact shortExact_map_eval_of_eq (D := Prod.sectL _ L) (T := externalTensor X)
    (E := externalFunctor X) rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
    (shortExact_biModuleSheafify (ShortComplex.mk (externalMapObj S.f (𝟙 L) n)
      (externalMapObj S.g (𝟙 L) n) (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
        (LinearMap.ext fun z => (h U.unop).2.2.apply_apply_eq_zero z)))
      (fun U => (h U.unop).1) (fun U => (h U.unop).2.1) fun U => (h U.unop).2.2)

include σ in
/-- The maps of sections induced by a degreewise split sequence in the second variable. -/
theorem injective_surjective_exact_externalMapSections_right (U : X.left.Opens) (n : ℤ) :
    Function.Injective ((externalMapSections (𝟙 L) S.f U).f n) ∧
      Function.Surjective ((externalMapSections (𝟙 L) S.g U).f n) ∧
        Function.Exact ((externalMapSections (𝟙 L) S.f U).f n)
          ((externalMapSections (𝟙 L) S.g U).f n) :=
  injective_surjective_exact_tensor_right
    ((Functor.map_comp _ S.f S.g).symm.trans ((congrArg _ S.zero).trans (Functor.map_zero _ _ _)))
    (fun q => (σ q).map (linearSections X U)) (CategoryTheory.Functor.map_id _ _) rfl rfl rfl
    HEq.rfl HEq.rfl

include σ in
/-- Sequences split in every degree in the second variable go to short exact sequences. -/
theorem shortExact_externalTensor_right :
    (S.map (Prod.sectR L _ ⋙ externalTensor X)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n => ?_
  have h := fun U => injective_surjective_exact_externalMapSections_right L S σ U n
  exact shortExact_map_eval_of_eq (D := Prod.sectR L _) (T := externalTensor X)
    (E := externalFunctor X) rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
    (shortExact_biModuleSheafify (ShortComplex.mk (externalMapObj (𝟙 L) S.f n)
      (externalMapObj (𝟙 L) S.g n) (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
        (LinearMap.ext fun z => (h U.unop).2.2.apply_apply_eq_zero z)))
      (fun U => (h U.unop).1) (fun U => (h U.unop).2.1) fun U => (h U.unop).2.2)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- On the localised objects the derived tensor product is the derived tensor product with the
bidifferential operators of the tensor product over `k`. -/
def derivedTensorProductFactors :
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
    DerivedCategory.Q.prod DerivedCategory.Q ⋙ derivedTensorProduct X ≅
      (externalTensor X ⋙ DerivedCategory.Q) ⋙
        RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Localization.fac (externalTensor X ⋙ DerivedCategory.Q) (externalTensor_isInvertedBy X)
      (DerivedCategory.Q.prod DerivedCategory.Q)) _

/-- The inverse image of a triangulated property along `- ⊗^L_O N` is triangulated. -/
theorem isTriangulated_inverseImage_derivedTensorProduct_left
    (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    (P.inverseImage (Prod.sectL _ N ⋙ derivedTensorProduct X)).IsTriangulated := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  let L := DerivedCategory.Q.objPreimage N
  have e : DerivedCategory.Q ⋙ Prod.sectL _ N ⋙ derivedTensorProduct X ≅
      ((Prod.sectL _ L ⋙ externalTensor X) ⋙ DerivedCategory.Q) ⋙
        RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X) :=
    sectLFactors (derivedTensorProductFactors (X := X)) (DerivedCategory.Q.objObjPreimageIso N)
  obtain ⟨G, hG⟩ : ∃ G : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ,
    G = Prod.sectL _ L ⋙ externalTensor X := ⟨_, rfl⟩
  rw [← hG] at e
  have : G.PreservesZeroMorphisms := hG ▸ inferInstance
  exact DerivedCategory.isTriangulated_inverseImage (G := G) (fun K K' φ hφ =>
    quasiIso_comp_map_of_eq (quasiIso_externalTensor_map φ (𝟙 L)) rfl (heq_of_eq hG) rfl rfl
      HEq.rfl) (fun S σ => by subst hG; exact shortExact_externalTensor_left L S σ) _ e P

/-- The inverse image of a triangulated property along `M ⊗^L_O -` is triangulated. -/
theorem isTriangulated_inverseImage_derivedTensorProduct_right
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    (P.inverseImage (Prod.sectR M _ ⋙ derivedTensorProduct X)).IsTriangulated := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  let L := DerivedCategory.Q.objPreimage M
  have e : DerivedCategory.Q ⋙ Prod.sectR M _ ⋙ derivedTensorProduct X ≅
      ((Prod.sectR L _ ⋙ externalTensor X) ⋙ DerivedCategory.Q) ⋙
        RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X) :=
    sectRFactors (derivedTensorProductFactors (X := X)) (DerivedCategory.Q.objObjPreimageIso M)
  obtain ⟨G, hG⟩ : ∃ G : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ,
    G = Prod.sectR L _ ⋙ externalTensor X := ⟨_, rfl⟩
  rw [← hG] at e
  have : G.PreservesZeroMorphisms := hG ▸ inferInstance
  exact DerivedCategory.isTriangulated_inverseImage (G := G) (fun K K' φ hφ =>
    quasiIso_comp_map_of_eq (quasiIso_externalTensor_map (𝟙 L) φ) rfl (heq_of_eq hG) rfl rfl
      HEq.rfl) (fun S σ => by subst hG; exact shortExact_externalTensor_right L S σ) _ e P

end ClassicalLanglands
