import Canon.CategoryTheory.Enriched.DGNerve.Defs

universe w u

open CategoryTheory Limits HomologicalComplex MonoidalCategory

noncomputable section

namespace DGNerve.DGComp

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{0} k C]

/-- The Leibniz rule on one summand `(p, q)` of `(Map(Y,Z) ⊗ Map(X,Y))_{n+1}`, elementwise. -/
theorem leibniz_summand (X Y Z : C) (p q n : ℤ) (h : p + q = n + 1)
    (g : (homZ k C Y Z).X p) (f : (homZ k C X Y).X q) :
    ((homZ k C X Z).d (n + 1) n).hom (dgCompSummand k X Y Z p q (n + 1) h (g ⊗ₜ f)) =
      dgCompSummand k X Y Z (p - 1) q n (by omega) (((homZ k C Y Z).d p (p - 1)).hom g ⊗ₜ f) +
        (p.negOnePow : ℤ) •
          dgCompSummand k X Y Z p (q - 1) n (by omega) (g ⊗ₜ ((homZ k C X Y).d q (q - 1)).hom f)
    := by
  rw [dgCompSummand_tmul, dgCompSummand_tmul, dgCompSummand_tmul]
  exact (EnrichedDGCategory.leibniz (k := k) p q (n + 1) (p - 1) (q - 1) n h (by omega)
    (by omega) rfl g f).trans (congrArg (_ + ·) (Units.smul_def _ _))

/-- The first sign of `Ch(ℤ)`'s tensor product (Canon's `tensorSignsDownInt`) is `1`. -/
theorem ε₁_down (p q : ℤ) :
    ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (p, q) = 1 :=
  rfl

/-- The second sign of `Ch(ℤ)`'s tensor product is `(-1)^p`, as in the pack's Leibniz rule. -/
theorem ε₂_down (p q : ℤ) :
    ComplexShape.ε₂ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (p, q) =
      p.negOnePow :=
  rfl

/-- The summand inclusion `Map(Y,Z)_p ⊗ Map(X,Y)_q → (Map(Y,Z) ⊗ Map(X,Y))_n`. -/
abbrev ιZ (X Y Z : C) (p q n : ℤ) (h : p + q = n) :
    (homZ k C Y Z).X p ⊗ (homZ k C X Y).X q ⟶ (homZ k C Y Z ⊗ homZ k C X Y).X n :=
  ιMapBifunctor (homZ k C Y Z) (homZ k C X Y) (curriedTensor A) (ComplexShape.down ℤ) p q n h

/-- `dgCompF` on the summand `(p, q)` is `dgCompSummand`. -/
theorem ι_dgCompF (X Y Z : C) (p q n : ℤ) (h : p + q = n) :
    ιZ k X Y Z p q n h ≫ dgCompF k X Y Z n = dgCompSummand k X Y Z p q n h := by
  change ιZ k X Y Z p q n h ≫ mapBifunctorDesc (c := ComplexShape.down ℤ)
      (fun p q h ↦ dgCompSummand k X Y Z p q n h) = _
  exact ι_mapBifunctorDesc _ _ _ _

/-- TC on the summand `(p, q)` of degree `n + 1`: `d ∘ (g ⊗ f ↦ g ∘ f) = (g ⊗ f ↦ g ∘ f) ∘ d`. -/
theorem dgCompComm_summand (X Y Z : C) (p q n : ℤ) (h : p + q = n + 1) :
    ιZ k X Y Z p q (n + 1) h ≫ dgCompF k X Y Z (n + 1) ≫ (homZ k C X Z).d (n + 1) n =
      ιZ k X Y Z p q (n + 1) h ≫ (homZ k C Y Z ⊗ homZ k C X Y).d (n + 1) n ≫
        dgCompF k X Y Z n := by
  rw [← Category.assoc, ι_dgCompF]
  change _ = ιZ k X Y Z p q (n + 1) h ≫
    (mapBifunctor.D₁ _ _ _ _ (n + 1) n + mapBifunctor.D₂ _ _ _ _ (n + 1) n) ≫ dgCompF k X Y Z n
  rw [Preadditive.add_comp, Preadditive.comp_add, mapBifunctor.ι_D₁_assoc,
    mapBifunctor.ι_D₂_assoc,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℤ).Rel p (p - 1) from sub_add_cancel p 1)
      q n (by change p - 1 + q = n; omega),
    mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.down ℤ).Rel q (q - 1) from sub_add_cancel q 1)
      n (by change p + (q - 1) = n; omega),
    ε₁_down, ε₂_down, one_smul, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    Category.assoc, ι_dgCompF, ι_dgCompF, curriedTensor_map_app, curriedTensor_obj_map]
  refine ModuleCat.MonoidalCategory.tensor_ext fun g f ↦ ?_
  exact leibniz_summand k X Y Z p q n h g f

/-- The dg composition commutes with the differentials. -/
theorem dgCompComm (X Y Z : C) : DGCompComm k X Y Z := fun n ↦
  mapBifunctor.hom_ext fun p q h ↦ dgCompComm_summand k X Y Z p q n h

/-- `dgId` in degree `0` is `dgIdF`, through `(ℤ[0])_0 = ℤ`. -/
theorem dgId_f_zero (X : C) :
    (dgId k X).f 0 = (singleObjXSelf (ComplexShape.down ℤ) 0 (𝟙_ A)).hom ≫ dgIdF k X :=
  mkHomFromSingle_f _ _

/-- `id_Y ∘ -` on `ℤ ⊗ Map(X,Y)_i` is the left unitor: `1 ⊗ f ↦ id_Y ∘ f = f`. -/
theorem dgIdF_comp (X Y : C) (i : ℤ) :
    (λ_ ((homZ k C X Y).X i)).inv ≫ (dgIdF k Y ▷ _) ≫ dgCompSummand k X Y Y 0 i i (zero_add i) =
      𝟙 _ := by
  ext f
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, dgCompSummand_tmul, dgIdF_one]
  exact EnrichedDGCategory.id_comp (k := k) i f

/-- `- ∘ id_X` on `Map(X,Y)_i ⊗ ℤ` is the right unitor: `g ⊗ 1 ↦ g ∘ id_X = g`. -/
theorem comp_dgIdF (X Y : C) (i : ℤ) :
    (ρ_ ((homZ k C X Y).X i)).inv ≫ (_ ◁ dgIdF k X) ≫ dgCompSummand k X X Y i 0 i (add_zero i) =
      𝟙 _ := by
  ext g
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, dgCompSummand_tmul, dgIdF_one]
  exact EnrichedDGCategory.comp_id (k := k) i g

/-- **Left unit law** (`DGLaws.idComp`): `id_Y ∘ f = f`, as chain maps. -/
theorem dgIdComp (X Y : C) :
    dgId k Y ▷ homZ k C X Y ≫ dgComp k X Y Y (dgCompComm k X Y Y) = (λ_ _).hom := by
  rw [← cancel_epi (λ_ (homZ k C X Y)).inv, Iso.inv_hom_id]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  change (leftUnitor' (homZ k C X Y)).inv i ≫ (dgId k Y ▷ homZ k C X Y).f i ≫
    (dgComp k X Y Y (dgCompComm k X Y Y)).f i = 𝟙 _
  rw [leftUnitor'_inv, Category.assoc, Category.assoc]
  erw [ι_mapBifunctorMap_assoc]
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp,
    curriedTensor_map_app,
    dgComp_ι, ← comp_whiskerRight_assoc, dgId_f_zero, Iso.inv_hom_id_assoc]
  exact dgIdF_comp k X Y i

/-- **Right unit law** (`DGLaws.compId`): `g ∘ id_X = g`, as chain maps. -/
theorem dgCompId (X Y : C) :
    homZ k C X Y ◁ dgId k X ≫ dgComp k X X Y (dgCompComm k X X Y) = (ρ_ _).hom := by
  rw [← cancel_epi (ρ_ (homZ k C X Y)).inv, Iso.inv_hom_id]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  change (rightUnitor' (homZ k C X Y)).inv i ≫ (homZ k C X Y ◁ dgId k X).f i ≫
    (dgComp k X X Y (dgCompComm k X X Y)).f i = 𝟙 _
  rw [rightUnitor'_inv, Category.assoc, Category.assoc]
  erw [ι_mapBifunctorMap_assoc]
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    curriedTensor_obj_map, dgComp_ι, ← whiskerLeft_comp_assoc, dgId_f_zero, Iso.inv_hom_id_assoc]
  exact comp_dgIdF k X Y i

/-- The pack's associativity on one triple summand `(p, q, r)`: `(h ∘ g) ∘ f = h ∘ (g ∘ f)`. -/
theorem dgCompSummand_assoc (W X Y Z : C) (p q r n : ℤ) (hn : p + q + r = n) :
    (dgCompSummand k X Y Z p q (p + q) rfl ▷ _) ≫
        dgCompSummand k W X Z (p + q) r n hn =
      (α_ _ _ _).hom ≫ (_ ◁ dgCompSummand k W X Y q r (q + r) rfl) ≫
        dgCompSummand k W Y Z p (q + r) n (by omega) := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun h g f ↦ ?_
  change ModuleCat.Hom.hom _ _ = ModuleCat.Hom.hom _ _
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    dgCompSummand_tmul, dgCompSummand_tmul, dgCompSummand_tmul, dgCompSummand_tmul]
  exact EnrichedDGCategory.assoc (k := k) p q r (p + q) (q + r) n rfl hn rfl (by omega) h g f

/-- The summand inclusion `(Map(Y,Z)_p ⊗ Map(X,Y)_q) ⊗ Map(W,X)_r → ((⋯ ⊗ ⋯) ⊗ ⋯)_n`. -/
abbrev ι₁₂Z (W X Y Z : C) (p q r n : ℤ) (h : p + q + r = n) :
    ((homZ k C Y Z).X p ⊗ (homZ k C X Y).X q) ⊗ (homZ k C W X).X r ⟶
      ((homZ k C Y Z ⊗ homZ k C X Y) ⊗ homZ k C W X).X n :=
  mapBifunctor₁₂.ι (curriedTensor A) (curriedTensor A) (homZ k C Y Z) (homZ k C X Y)
    (homZ k C W X) (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r n h

/-- `(h ∘ g) ∘ f` on the triple summand `(p, q, r)`. -/
theorem ι₁₂Z_compLeft (W X Y Z : C) (p q r n : ℤ) (hn : p + q + r = n) :
    ι₁₂Z k W X Y Z p q r n hn ≫
        (dgComp k X Y Z (dgCompComm k X Y Z) ▷ homZ k C W X ≫
          dgComp k W X Z (dgCompComm k W X Z)).f n =
      (dgCompSummand k X Y Z p q (p + q) rfl ▷ _) ≫ dgCompSummand k W X Z (p + q) r n hn := by
  unfold ι₁₂Z
  rw [HomologicalComplex.comp_f,
    mapBifunctor₁₂.ι_eq (curriedTensor A) (curriedTensor A) (homZ k C Y Z) (homZ k C X Y)
      (homZ k C W X) (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r (p + q) n rfl hn,
    Category.assoc]
  erw [ι_mapBifunctorMap_assoc]
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp, dgComp_ι,
    ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, dgComp_ι, curriedTensor_map_app]

/-- `h ∘ (g ∘ f)` on the triple summand `(p, q, r)`, through Mathlib's associator. -/
theorem ι₁₂Z_compRight (W X Y Z : C) (p q r n : ℤ) (hn : p + q + r = n) :
    ι₁₂Z k W X Y Z p q r n hn ≫
        ((α_ _ _ _).hom ≫ homZ k C Y Z ◁ dgComp k W X Y (dgCompComm k W X Y) ≫
          dgComp k W Y Z (dgCompComm k W Y Z)).f n =
      (α_ _ _ _).hom ≫ (_ ◁ dgCompSummand k W X Y q r (q + r) rfl) ≫
        dgCompSummand k W Y Z p (q + r) n (by omega) := by
  unfold ι₁₂Z
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    show (α_ (homZ k C Y Z) (homZ k C X Y) (homZ k C W X)).hom.f n =
      (mapBifunctorAssociatorX (curriedAssociatorNatIso A) (homZ k C Y Z) (homZ k C X Y)
        (homZ k C W X) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) n).hom
      from rfl]
  erw [ι_mapBifunctorAssociatorX_hom_assoc]
  refine congrArg
    (fun t ↦ (α_ ((homZ k C Y Z).X p) ((homZ k C X Y).X q) ((homZ k C W X).X r)).hom ≫ t) ?_
  rw [mapBifunctor₂₃.ι_eq (curriedTensor A) (curriedTensor A) (homZ k C Y Z) (homZ k C X Y)
      (homZ k C W X) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) p q r
      (q + r) n rfl (by change p + (q + r) = n; omega)]
  refine (Category.assoc _ _ _).trans ?_
  erw [ι_mapBifunctorMap_assoc]
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    dgComp_ι]
  refine (CategoryTheory.Functor.map_comp_assoc _ _ _ _).symm.trans ?_
  rw [dgComp_ι, curriedTensor_obj_map]

/-- **Associativity** (`DGLaws.assoc`): `(h ∘ g) ∘ f = h ∘ (g ∘ f)`, as chain maps. -/
theorem dgCompAssoc (W X Y Z : C) :
    dgComp k X Y Z (dgCompComm k X Y Z) ▷ homZ k C W X ≫ dgComp k W X Z (dgCompComm k W X Z) =
      (α_ _ _ _).hom ≫ homZ k C Y Z ◁ dgComp k W X Y (dgCompComm k W X Y) ≫
        dgComp k W Y Z (dgCompComm k W Y Z) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine mapBifunctor₁₂.hom_ext fun p q r h ↦ ?_
  exact (ι₁₂Z_compLeft k W X Y Z p q r n h).trans
    ((dgCompSummand_assoc k W X Y Z p q r n h).trans (ι₁₂Z_compRight k W X Y Z p q r n h).symm)

end DGNerve.DGComp

end
