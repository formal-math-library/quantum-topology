import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Homotopies and mapping cones under alternating Čech complexes of complexes of diagrams

The total complex of the diagram of a complex respects homotopies and mapping cones.

## Main definitions

* `CategoryTheory.AlternatingCech.totalOnHomotopy`: the induced homotopy.
* `CategoryTheory.AlternatingCech.totalTriangleIso`: the image of the triangle of a map.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

open CochainComplex (mappingCone)

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- A homotopy gives a homotopy of the induced maps of total complexes. -/
def totalOnHomotopy {K L : CochainComplex E ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy ((totalOn Φ hU).map f) ((totalOn Φ hU).map g) :=
  mapTotalHomotopy ((system Φ).map f) hU (β := (system Φ).map g)
    (fun s ↦ (Φ ⋙ (evaluation (Finset ι) A).obj s).mapHomotopy h)
    fun s t hst p q _ ↦ by
      exact (Φ.map (h.hom p q)).naturality (homOfLE hst)

variable [HasBinaryBiproducts E] [HasBinaryBiproducts A] {K L : CochainComplex E ℤ} (φ : K ⟶ L)

/-- The diagram of a mapping cone is the system of mapping cones. -/
def systemConeIso : (system Φ).obj (mappingCone φ) ≅ coneSystem ((system Φ).map φ) :=
  NatIso.ofComponents
    (fun s ↦ CochainComplex.mappingCone.mapHomologicalComplexIso φ
      (Φ ⋙ (evaluation (Finset ι) A).obj s))
    fun {s t} f ↦ by
      ext n
      have h₁ := isNaturalFamily_inl ((system Φ).map φ) (leOfHom f) (n + 1) n (by omega)
      have h₂ := HomologicalComplex.congr_hom ((coneInr ((system Φ).map φ)).naturality f) n
      have n₁ := (Φ.map ((CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl)).naturality f
      have n₂ := (Φ.map ((CochainComplex.mappingCone.snd φ).v n n (add_zero n))).naturality f
      simp only [HomologicalComplex.comp_f, CochainComplex.mappingCone.mapHomologicalComplexIso,
        HomologicalComplex.Hom.isoOfComponents_hom_f,
        CochainComplex.mappingCone.mapHomologicalComplexXIso_eq φ _ n (n + 1) rfl]
      change (Φ.obj ((mappingCone φ).X n)).map f ≫
        ((Φ.map ((CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl)).app t ≫
            (inlFamily ((system Φ).map φ) t).v (n + 1) n (by omega) +
          (Φ.map ((CochainComplex.mappingCone.snd φ).v n n (add_zero n))).app t ≫
            ((coneInr ((system Φ).map φ)).app t).f n) =
        ((Φ.map ((CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl)).app s ≫
            (inlFamily ((system Φ).map φ) s).v (n + 1) n (by omega) +
          (Φ.map ((CochainComplex.mappingCone.snd φ).v n n (add_zero n))).app s ≫
            ((coneInr ((system Φ).map φ)).app s).f n) ≫
          ((coneSystem ((system Φ).map φ)).map f).f n
      rw [Preadditive.comp_add, Preadditive.add_comp]
      congr 1
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)))
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₂).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The total complex of the diagram of a mapping cone is the mapping cone. -/
def totalConeIso : (totalOn Φ hU).obj (mappingCone φ) ≅ mappingCone ((totalOn Φ hU).map φ) :=
  (totalFunctor hU).mapIso (systemConeIso Φ φ) ≪≫ mappingConeIso ((system Φ).map φ) hU

lemma map_inr_totalConeIso :
    (totalOn Φ hU).map (CochainComplex.mappingCone.inr φ) ≫ (totalConeIso Φ hU φ).hom =
      CochainComplex.mappingCone.inr ((totalOn Φ hU).map φ) := by
  have h : (system Φ).map (CochainComplex.mappingCone.inr φ) ≫ (systemConeIso Φ φ).hom =
      coneInr ((system Φ).map φ) := by
    ext s : 2
    exact CochainComplex.mappingCone.map_inr φ (Φ ⋙ (evaluation (Finset ι) A).obj s)
  change (totalFunctor hU).map _ ≫ (totalFunctor hU).map _ ≫ (mappingConeIso _ hU).hom = _
  rw [← Category.assoc, ← Functor.map_comp, h, ← Iso.eq_comp_inv]
  dsimp only [mappingConeIso, fromMappingCone]
  exact (CochainComplex.mappingCone.inr_desc _ _ _ _).symm

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma inl_v_systemConeIso_inv (s : Finset ι) (p q : ℤ) (h : p + (-1) = q) :
    (inlFamily ((system Φ).map φ) s).v p q h ≫ ((systemConeIso Φ φ).inv.app s).f q =
      (Φ.map ((CochainComplex.mappingCone.inl φ).v p q h)).app s := by
  obtain rfl : p = q + 1 := by omega
  change (CochainComplex.mappingCone.inl
      (((Φ ⋙ (evaluation (Finset ι) A).obj s).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).v
        (q + 1) q h ≫ (CochainComplex.mappingCone.mapHomologicalComplexXIso φ
          (Φ ⋙ (evaluation (Finset ι) A).obj s) q).inv = _
  rw [CochainComplex.mappingCone.mapHomologicalComplexXIso_eq φ _ q (q + 1) rfl,
    CochainComplex.mappingCone.mapHomologicalComplexXIso'_inv]
  refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
  erw [CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inl_v_snd_v_assoc]
  exact (congrArg _ zero_comp).trans (add_zero _)

omit [HasBinaryBiproducts E] [HasBinaryBiproducts A] in
lemma proj_XIsoOfEq (K : CochainComplex E ℤ) (n : ℤ) (s : Finset ι) {p q : ℤ} (h : p = q) :
    proj ((system Φ).obj K) U (n + 1) s p ≫ (Φ.map (K.XIsoOfEq h).hom).app s =
      proj ((system Φ).obj K) U (n + 1) s q := by
  subst h
  simp
  exact Category.comp_id _

lemma map_triangle_mor₃ :
    (totalOn Φ hU).map (CochainComplex.mappingCone.triangle φ).mor₃ ≫
        ((totalOn Φ hU).commShiftIso (1 : ℤ)).hom.app K =
      (totalConeIso Φ hU φ).hom ≫
        (CochainComplex.mappingCone.triangle ((totalOn Φ hU).map φ)).mor₃ := by
  obtain ⟨δ₁, hδ⟩ : ∃ δ₁ : mappingCone φ ⟶ K⟦(1 : ℤ)⟧,
      δ₁ = (CochainComplex.mappingCone.triangle φ).mor₃ := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : mappingCone ((totalOn Φ hU).map φ) ⟶ ((totalOn Φ hU).obj K)⟦(1 : ℤ)⟧,
      δ₂ = (CochainComplex.mappingCone.triangle ((totalOn Φ hU).map φ)).mor₃ := ⟨_, rfl⟩
  change (totalOn Φ hU).map (CochainComplex.mappingCone.triangle φ).mor₃ ≫
    (totalOnCommShiftIso Φ hU 1).hom.app K = _
  rw [← hδ, ← hδ₂]
  refine (Iso.inv_comp_eq _).1 ?_
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · have e₁ : (CochainComplex.mappingCone.inl ((totalOn Φ hU).map φ)).v (n + 1) n (by omega) ≫
        (totalConeIso Φ hU φ).inv.f n =
        cochainHom (U := U) (inlFamily ((system Φ).map φ)) (n + 1) n (by omega) ≫
          mapObj U (systemConeIso Φ φ).inv n := by
      change _ ≫ ((mappingConeIso _ hU).inv ≫ (totalFunctor hU).map (systemConeIso Φ φ).inv).f n = _
      rw [HomologicalComplex.comp_f, ← Category.assoc]
      refine congrArg (· ≫ mapObj U (systemConeIso Φ φ).inv n) ?_
      dsimp only [mappingConeIso, fromMappingCone]
      exact CochainComplex.mappingCone.inl_v_desc_f _ _ _ _ _ _ _
    have e₂ : (CochainComplex.mappingCone.inl ((totalOn Φ hU).map φ)).v (n + 1) n (by omega) ≫
        δ₂.f n = -𝟙 (obj ((system Φ).obj K) U (n + 1)) := by
      rw [hδ₂]
      refine (CochainComplex.mappingCone.inl_v_triangle_mor₃_f _ _ _ _).trans ?_
      simp
      rfl
    rw [HomologicalComplex.comp_f]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans (Eq.trans ?_ e₂.symm)
    refine (Category.assoc _ _ _).trans ?_
    change cochainHom (U := U) (inlFamily ((system Φ).map φ)) (n + 1) n (by omega) ≫
      mapObj U (systemConeIso Φ φ).inv n ≫ mapObj U ((system Φ).map δ₁) n ≫
        totalOnShiftHom Φ hU 1 K n = _
    refine hom_ext fun s _ q _ ↦ ?_
    rw [Preadditive.neg_comp, Category.id_comp]
    simp only [Category.assoc, totalOnShiftHom_proj, Preadditive.comp_zsmul]
    rw [mapObj_proj_assoc, mapObj_proj_assoc, ← Category.assoc, cochainHom_proj,
      Preadditive.zsmul_comp, smul_smul, ← cochainSign_add, show (1 : ℤ) + (-1) = 0 from rfl,
      cochainSign_zero, one_smul, Category.assoc]
    have e₃ : (CochainComplex.mappingCone.inl φ).v (q - 1 - (-1)) (q - 1) (by omega) ≫
        δ₁.f (q - 1) ≫
        (K.XIsoOfEq (sub_add_cancel q 1)).hom =
          -(K.XIsoOfEq (show q - 1 - (-1) = q by omega)).hom := by
      rw [hδ]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ _ _ _))).trans ?_
      simp
      exact (Preadditive.neg_comp _ _).trans (congrArg Neg.neg (Category.id_comp _))
    have e₄ :
      (Φ.map ((CochainComplex.mappingCone.inl φ).v (q - 1 - (-1)) (q - 1) (by omega))).app s ≫
        (((system Φ).map δ₁).app s).f (q - 1) ≫ shiftComparison Φ K s (sub_add_cancel q 1) =
          -(Φ.map (K.XIsoOfEq (show q - 1 - (-1) = q by omega)).hom).app s := by
      change (Φ.map _).app s ≫ (Φ.map _).app s ≫ (Φ.map _).app s = _
      erw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, e₃]
      simp
    refine (congrArg (proj _ U (n + 1) s _ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (inl_v_systemConeIso_inv Φ φ s _ _ _))).trans e₄)).trans ?_
    refine (Preadditive.comp_neg _ _).trans ?_
    exact congrArg Neg.neg (proj_XIsoOfEq Φ K n s _)
  · have h : CochainComplex.mappingCone.inr ((totalOn Φ hU).map φ) ≫
        (totalConeIso Φ hU φ).inv ≫ (totalOn Φ hU).map δ₁ = 0 := by
      rw [← map_inr_totalConeIso, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hδ]
      erw [CochainComplex.mappingCone.inr_triangleδ, Functor.map_zero]
    have e₂ : (CochainComplex.mappingCone.inr ((totalOn Φ hU).map φ)).f n ≫ δ₂.f n = 0 := by
      rw [hδ₂]
      exact CochainComplex.mappingCone.inr_f_triangle_mor₃_f _ _
    have h' := congrArg (· ≫ (totalOnCommShiftIso Φ hU 1).hom.app K) h
    simp only [Category.assoc, zero_comp] at h'
    rw [e₂, ← HomologicalComplex.comp_f]
    exact HomologicalComplex.congr_hom h' n

/-- **The image of the triangle of a map is the triangle of the image.** -/
def totalTriangleIso :
    (totalOn Φ hU).mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle ((totalOn Φ hU).map φ) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (totalConeIso Φ hU φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((map_inr_totalConeIso Φ hU φ).trans (Category.id_comp _).symm)
    ((congrArg (_ ≫ ·) ((shiftFunctor (CochainComplex A ℤ) (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans (map_triangle_mor₃ Φ hU φ)))

end CategoryTheory.AlternatingCech
