import Canon.AlgebraicTopology.DoldKan.GammaLax.Counit
import Canon.AlgebraicTopology.DoldKan.GammaLax.Forget
import Canon.CategoryTheory.Enriched.DGNerve.DGComp
import Canon.CategoryTheory.Enriched.DGNerve.TruncLaws

universe w u

noncomputable section

namespace DGNerve

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  Opposite

/-- `ιτ0` lands in the cycles of `d : Map(X,Y)_0 → Map(X,Y)_{-1}`. -/
theorem iotaTauCycle (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{0} k C]
    (X Y : C) : IotaTauCycle k X Y := by
  rw [IotaTauCycle, ιτ0, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
  exact ιτ_zero_d _

/-- The vertex map of `Γ₀ K` at `⦋0⦌` for a complex `K` over `ℕ`, by the splitting. -/
def vtc (K : ChainComplex A ℕ) : (Idempotents.DoldKan.Γ.obj K).obj (op ⦋0⦌) ⟶ K.X 0 :=
  (DoldKan.Γ₀.splitting K).desc (op ⦋0⦌) fun A ↦
    eqToHom (congrArg K.X (indexSet_len_zero A))

/-- A map between complexes seen in the Karoubi envelope comes back as itself. -/
theorem karoubi_back {P Q : ChainComplex A ℕ}
    (φ : (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).functor.obj P ⟶
      (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).functor.obj Q) :
    (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).unitIso.hom.app P ≫
        (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).inverse.map φ ≫
        (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).unitIso.inv.app Q = φ.f := by
  have h : φ = (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).functor.map φ.f := by
    ext
    rfl
  conv_lhs => rw [h]
  erw [← (Idempotents.toKaroubiEquivalence (ChainComplex A ℕ)).unitIso.hom.naturality_assoc]
  simp
  rfl

/-- The splitting's projection onto the summand `id ⦋0⦌` is `vtc`. -/
theorem πSummand_id_zero (K : ChainComplex A ℕ) :
    (DoldKan.Γ₀.splitting K).πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) =
      vtc K := by
  refine (DoldKan.Γ₀.splitting K).hom_ext' _ _ fun B ↦ ?_
  obtain rfl : B = SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌) :=
    (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le B).2 (by rw [indexSet_len_zero B])
  rw [SimplicialObject.Splitting.cofan_inj_πSummand_eq_id, vtc]
  erw [(DoldKan.Γ₀.splitting K).ι_desc]
  rfl

/-- The counit of Mathlib's Dold–Kan equivalence in degree `0`. -/
theorem counit_f_zero (K : ChainComplex A ℕ) :
    ((Abelian.DoldKan.equivalence (A := A)).counit.app K).f 0 =
      (inclusionOfMooreComplexMap (Idempotents.DoldKan.Γ.obj K)).f 0 ≫ vtc K := by
  have h2 : Idempotents.DoldKan.equivalence.counitIso.hom.app K =
      Idempotents.DoldKan.η.hom.app K := by
    rw [Idempotents.DoldKan.equivalence_counitIso]
  change (Abelian.DoldKan.comparisonN.hom.app (Idempotents.DoldKan.Γ.obj K)).f 0 ≫
      (Idempotents.DoldKan.equivalence.counitIso.hom.app K).f 0 = _
  erw [h2]
  rw [Abelian.DoldKan.comparisonN_hom_app_f, Idempotents.DoldKan.η_hom_app_f]
  have h3 := HomologicalComplex.congr_hom
    (karoubi_back (P := (normalizedMooreComplex A).obj (Idempotents.DoldKan.Γ.obj K)) (Q := K)
      ((DoldKan.N₁_iso_normalizedMooreComplex_comp_toKaroubi A).inv.app
        (Idempotents.DoldKan.Γ.obj K) ≫ DoldKan.N₁Γ₀.hom.app K)) 0
  erw [Functor.map_comp, HomologicalComplex.comp_f] at h3
  simp only [Category.assoc] at h3 ⊢
  refine h3.trans ?_
  erw [Idempotents.Karoubi.comp_f, HomologicalComplex.comp_f, DoldKan.N₁Γ₀_hom_app_f_f]
  erw [SimplicialObject.Splitting.toKaroubiNondegComplexIsoN₁_inv_f_f, πSummand_id_zero]
  rfl

/-- `vtc` is natural in the complex. -/
theorem vtc_natural {K L : ChainComplex A ℕ} (f : K ⟶ L) :
    (Idempotents.DoldKan.Γ.map f).app (op ⦋0⦌) ≫ vtc L = vtc K ≫ f.f 0 := by
  rw [← πSummand_id_zero, ← πSummand_id_zero]
  refine (DoldKan.Γ₀.splitting K).hom_ext' _ _ fun B ↦ ?_
  obtain rfl : B = SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌) :=
    (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le B).2 (by rw [indexSet_len_zero B])
  erw [SimplicialObject.Splitting.cofan_inj_πSummand_eq_id_assoc]
  change _ ≫ (DoldKan.Γ₀.splitting K).desc _ (fun B ↦ f.f B.1.unop.len ≫
    ((DoldKan.Γ₀.splitting L).cofan _).inj B) ≫ _ = _
  erw [(DoldKan.Γ₀.splitting K).ι_desc_assoc, Category.assoc,
    SimplicialObject.Splitting.cofan_inj_πSummand_eq_id]
  rfl

/-- In degree `0` the inclusion of the normalized complex has the inverse `π`. -/
theorem incl_πN_zero (X : SimplicialObject A) :
    (inclusionOfMooreComplexMap X).f 0 ≫ (πN X).f 0 = 𝟙 _ := by
  have : Mono ((inclusionOfMooreComplexMap X).f 0) := by
    rw [inclusionOfMooreComplexMap_f]
    exact Subobject.arrow_mono _
  rw [← cancel_mono ((inclusionOfMooreComplexMap X).f 0), Category.assoc,
    ← HomologicalComplex.comp_f, AWAssoc.πN_u, DoldKan.PInfty_f_0]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `π` then the inclusion is the identity in degree `0` (`P_∞ = 𝟙` there). -/
theorem πN_incl_zero (X : SimplicialObject A) :
    (πN X).f 0 ≫ (inclusionOfMooreComplexMap X).f 0 = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, AWAssoc.πN_u, DoldKan.PInfty_f_0]
  rfl

/-- A left inverse of the degree-`0` inclusion, through `vtc`, is also a right inverse. -/
theorem unit_vtc_aux (X : SimplicialObject A)
    (u : X.obj (op ⦋0⦌) ⟶ (Idempotents.DoldKan.Γ.obj ((normalizedMooreComplex A).obj X)).obj
      (op ⦋0⦌))
    (h : (inclusionOfMooreComplexMap X).f 0 ≫ u ≫ vtc ((normalizedMooreComplex A).obj X) = 𝟙 _) :
    u ≫ vtc ((normalizedMooreComplex A).obj X) ≫ (inclusionOfMooreComplexMap X).f 0 = 𝟙 _ := by
  calc _ = (πN X).f 0 ≫ ((inclusionOfMooreComplexMap X).f 0 ≫ u ≫
          vtc ((normalizedMooreComplex A).obj X)) ≫ (inclusionOfMooreComplexMap X).f 0 := by
        simp only [Category.assoc]
        rw [reassoc_of% (πN_incl_zero X)]
    _ = 𝟙 _ := by rw [h, Category.id_comp, πN_incl_zero]

/-- The unit of Mathlib's Dold–Kan equivalence at `⦋0⦌`, read through `vtc`. -/
theorem unit_vtc (X : SimplicialObject A) :
    ((Abelian.DoldKan.equivalence (A := A)).unit.app X).app (op ⦋0⦌) ≫
        vtc ((normalizedMooreComplex A).obj X) ≫ (inclusionOfMooreComplexMap X).f 0 = 𝟙 _ := by
  have h := HomologicalComplex.congr_hom
    ((Abelian.DoldKan.equivalence (A := A)).functor_unit_comp X) 0
  rw [HomologicalComplex.comp_f] at h
  erw [counit_f_zero] at h
  have h4 := HomologicalComplex.congr_hom
    (AWAssoc.incl_map ((Abelian.DoldKan.equivalence (A := A)).unit.app X)) 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h4
  have h5 : (inclusionOfMooreComplexMap X).f 0 ≫
      ((Abelian.DoldKan.equivalence (A := A)).unit.app X).app (op ⦋0⦌) ≫
        vtc ((normalizedMooreComplex A).obj X) = 𝟙 _ := by
    refine Eq.trans ?_ h
    exact ((reassoc_of% h4) (vtc _)).symm
  exact unit_vtc_aux X _ h5

/-- The unit at `⦋0⦌` followed by `vtc` is the projection `π` in degree `0`. -/
theorem unit_vtc_π (X : SimplicialObject A)
    (u : X.obj (op ⦋0⦌) ⟶ (Idempotents.DoldKan.Γ.obj ((normalizedMooreComplex A).obj X)).obj
      (op ⦋0⦌))
    (h : u ≫ vtc ((normalizedMooreComplex A).obj X) ≫ (inclusionOfMooreComplexMap X).f 0 = 𝟙 _) :
    u ≫ vtc ((normalizedMooreComplex A).obj X) = (πN X).f 0 := by
  rw [← Category.comp_id (u ≫ vtc _), ← incl_πN_zero, ← Category.assoc, Category.assoc u, h,
    Category.id_comp]

/-- Canon's Alexander–Whitney map in degree `0` is the summand inclusion at `(0, 0)`. -/
theorem aw_zero (X Y : SimplicialObject A) :
    SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y 0 =
      ιMapBifunctor ((alternatingFaceMapComplex A).obj X) ((alternatingFaceMapComplex A).obj Y)
        (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl := by
  rw [AW.awApp_eq, AW.awG, Finset.sum_range_one, AWAssoc.front_self]
  rw [show AW.back (0 - 0) 0 = 𝟙 _ from AWAssoc.back_self 0]
  rw [AW.T, op_id, X.map_id, Y.map_id, Category.comp_id, Category.comp_id, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  exact ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (show 0 + (0 - 0) = 0 from rfl)

/-- A right inverse of the inclusion, followed by `ηN` in degree `0`, is `singleObjXSelf.inv`. -/
theorem gammaε_aux
    (u : (𝟙_ (SimplicialObject A)).obj (op ⦋0⦌) ⟶
      (Idempotents.DoldKan.Γ.obj ((normalizedMooreComplex A).obj (𝟙_ _))).obj (op ⦋0⦌))
    (h : u ≫ vtc ((normalizedMooreComplex A).obj (𝟙_ _)) ≫
      (inclusionOfMooreComplexMap (𝟙_ (SimplicialObject A))).f 0 = 𝟙 _) :
    u ≫ vtc ((normalizedMooreComplex A).obj (𝟙_ _)) ≫ ηN0 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).inv =
        (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).inv := by
  rw [reassoc_of% h]

/-- The unit of the lax structure of `Γ` at `⦋0⦌`, read through `vtc`: `1 ↦ 1`. -/
theorem gammaε_vtc (L : NLaws) :
    (letI := gammaLax L; Functor.LaxMonoidal.ε (Idempotents.DoldKan.Γ (C := A))).app (op ⦋0⦌) ≫
      vtc (𝟙_ (ChainComplex A ℕ)) = (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).inv := by
  change (((Abelian.DoldKan.equivalence (A := A)).unit.app (𝟙_ _) ≫
    Idempotents.DoldKan.Γ.map (ηN L.eta)).app (op ⦋0⦌)) ≫ vtc _ = _
  erw [NatTrans.comp_app, Category.assoc, vtc_natural]
  rw [ηN, mkHomToSingle_f]
  exact gammaε_aux _ (unit_vtc _)

/-- `π` in degree `0`, then the counit in degree `0`, is `vtc`. -/
theorem πN_counit_zero (K : ChainComplex A ℕ) :
    (πN (Idempotents.DoldKan.Γ.obj K)).f 0 ≫
      ((Abelian.DoldKan.equivalence (A := A)).counit.app K).f 0 = vtc K := by
  rw [counit_f_zero, ← Category.assoc, πN_incl_zero]
  exact Category.id_comp _

/-- Alexander–Whitney in degree `0`, then `π ⊗ π`, then two chain maps: the tensor of their
degree-`0` parts on the summand `(0, 0)`. -/
theorem aw_tail (X Y : SimplicialObject A) {K K' : ChainComplex A ℕ}
    (c : (normalizedMooreComplex A).obj X ⟶ K) (c' : (normalizedMooreComplex A).obj Y ⟶ K')
    {v : X.obj (op ⦋0⦌) ⟶ K.X 0} {v' : Y.obj (op ⦋0⦌) ⟶ K'.X 0}
    (hc : (πN X).f 0 ≫ c.f 0 = v) (hc' : (πN Y).f 0 ≫ c'.f 0 = v') :
    (AWAssoc.awN X Y).f 0 ≫ (πN X ⊗ₘ πN Y).f 0 ≫ (c ⊗ₘ c').f 0 =
      (v ⊗ₘ v') ≫ ιMapBifunctor K K' (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl := by
  have s1 : (πN X ⊗ₘ πN Y).f 0 ≫ (c ⊗ₘ c').f 0 = ((πN X ≫ c) ⊗ₘ (πN Y ≫ c')).f 0 := by
    rw [← HomologicalComplex.comp_f, tensorHom_comp_tensorHom]
  have s2 : (AWAssoc.awN X Y).f 0 = ιMapBifunctor ((alternatingFaceMapComplex A).obj X)
      ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl :=
    (AWAssoc.awD_f X Y 0).trans (aw_zero X Y)
  have s3 : ιMapBifunctor ((alternatingFaceMapComplex A).obj X)
      ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl ≫
        ((πN X ≫ c) ⊗ₘ (πN Y ≫ c')).f 0 =
      ((πN X ≫ c).f 0 ⊗ₘ (πN Y ≫ c').f 0) ≫
        ιMapBifunctor K K' (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl := by
    refine (ι_mapBifunctorMap (πN X ≫ c) (πN Y ≫ c') (curriedTensor A) (ComplexShape.down ℕ)
      0 0 0 rfl).trans ?_
    rw [← Category.assoc, AW.F_tensor]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hc, hc'] at s3
  exact (congrArg (_ ≫ ·) s1).trans ((congrArg (· ≫ _) s2).trans s3)

/-- The product of the lax structure of `Γ` at `⦋0⦌`, read through `vtc`, with the unit
abstracted. -/
theorem gammaμ_aux (L : NLaws) (K K' : ChainComplex A ℕ)
    (u : (Idempotents.DoldKan.Γ.obj K ⊗ Idempotents.DoldKan.Γ.obj K').obj (op ⦋0⦌) ⟶
      (Idempotents.DoldKan.Γ.obj ((normalizedMooreComplex A).obj
        (Idempotents.DoldKan.Γ.obj K ⊗ Idempotents.DoldKan.Γ.obj K'))).obj (op ⦋0⦌))
    (h : u ≫ vtc ((normalizedMooreComplex A).obj
        (Idempotents.DoldKan.Γ.obj K ⊗ Idempotents.DoldKan.Γ.obj K')) ≫
      (inclusionOfMooreComplexMap
        (Idempotents.DoldKan.Γ.obj K ⊗ Idempotents.DoldKan.Γ.obj K')).f 0 = 𝟙 _)
    (c : (normalizedMooreComplex A).obj (Idempotents.DoldKan.Γ.obj K) ⟶ K)
    (c' : (normalizedMooreComplex A).obj (Idempotents.DoldKan.Γ.obj K') ⟶ K')
    (hc : (πN (Idempotents.DoldKan.Γ.obj K)).f 0 ≫ c.f 0 = vtc K)
    (hc' : (πN (Idempotents.DoldKan.Γ.obj K')).f 0 ≫ c'.f 0 = vtc K') :
    u ≫ vtc ((normalizedMooreComplex A).obj
        (Idempotents.DoldKan.Γ.obj K ⊗ Idempotents.DoldKan.Γ.obj K')) ≫
      (δN L.aw (Idempotents.DoldKan.Γ.obj K) (Idempotents.DoldKan.Γ.obj K') ≫ (c ⊗ₘ c')).f 0 =
      (vtc K ⊗ₘ vtc K') ≫ ιMapBifunctor K K' (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl := by
  rw [reassoc_of% (unit_vtc_π _ u h), AWAssoc.δN_eq _ _ L.aw, Category.assoc,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
    ← HomologicalComplex.comp_f, AWAssoc.πN_u, DoldKan.PInfty_f_0]
  erw [Category.id_comp, Category.assoc]
  exact aw_tail _ _ c c' hc hc'

/-- The product of the lax structure of `Γ` at `⦋0⦌`, read through `vtc`: on the summand
`(0, 0)` it is `vtc ⊗ vtc`. -/
theorem gammaμ_vtc (L : NLaws) (K K' : ChainComplex A ℕ) :
    (letI := gammaLax L; Functor.LaxMonoidal.μ (Idempotents.DoldKan.Γ (C := A)) K K').app
        (op ⦋0⦌) ≫ vtc (K ⊗ K') =
      (vtc K ⊗ₘ vtc K') ≫ ιMapBifunctor K K' (curriedTensor A) (ComplexShape.down ℕ) 0 0 0 rfl := by
  change (((Abelian.DoldKan.equivalence (A := A)).unit.app _ ≫ Idempotents.DoldKan.Γ.map
    (δN L.aw _ _ ≫ ((Abelian.DoldKan.equivalence (A := A)).counit.app K ⊗ₘ
      (Abelian.DoldKan.equivalence (A := A)).counit.app K'))).app (op ⦋0⦌)) ≫ vtc _ = _
  erw [NatTrans.comp_app, Category.assoc, vtc_natural]
  exact gammaμ_aux L K K' _ (unit_vtc _) _ _ (πN_counit_zero K) (πN_counit_zero K')

section Laws

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{0} k C]

/-- `vertexToCycle` is `vtc` of the truncation. -/
theorem vertexToCycle_eq (K : ChainComplex A ℤ) : vertexToCycle K = vtc (τ.obj K) := rfl

/-- `ιτ0` is natural. -/
theorem ιτ0_nat {X Y X' Y' : C} (φ : homZ k C X Y ⟶ homZ k C X' Y') :
    (τ.map φ).f 0 ≫ ιτ0 k X' Y' = ιτ0 k X Y ≫ φ.f 0 := by
  rw [ιτ0, ιτ0, reassoc_of% (ιτ_nat φ 0), Category.assoc,
    HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The identity vertex, at the level of maps: `ℤ → Map(X,X)_0`, `1 ↦ id_X`. -/
theorem vertexId_mor (D : TruncData) (hε : TruncEpsPin D) (L : NLaws) (X : C) :
    (letI := gammaLax L; Functor.LaxMonoidal.ε (Idempotents.DoldKan.Γ (C := A))).app (op ⦋0⦌) ≫
      (Idempotents.DoldKan.Γ.map D.ε).app (op ⦋0⦌) ≫
        (Idempotents.DoldKan.Γ.map (τ.map (dgId k X))).app (op ⦋0⦌) ≫
          vertexToCycle (homZ k C X X) ≫ ιτ0 k X X = dgIdF k X := by
  rw [vertexToCycle_eq]
  erw [reassoc_of% (vtc_natural (τ.map (dgId k X))), reassoc_of% (vtc_natural D.ε),
    reassoc_of% (gammaε_vtc L)]
  rw [ιτ0, reassoc_of% (ιτ_nat (dgId k X) 0), reassoc_of% hε, Iso.inv_hom_id_assoc,
    HomologicalComplex.XIsoOfEq_hom_naturality, DGComp.dgId_f_zero]
  simp [HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.singleObjXSelf]

/-- `VertexHomId`: the identity vertex of `C^Δ` goes to the identity of `C₀`. -/
theorem vertexHomId (D : TruncData) (P : LaxLaws D) (h : ∀ X Y : C, IotaTauCycle k X Y) :
    VertexHomId k D P h := by
  intro X u
  apply Subtype.ext
  change ((letI := gammaLax P.nLaws; Functor.LaxMonoidal.ε (Idempotents.DoldKan.Γ (C := A))).app
      (op ⦋0⦌) ≫ (Idempotents.DoldKan.Γ.map D.ε).app (op ⦋0⦌) ≫
        (Idempotents.DoldKan.Γ.map (τ.map (dgId k X))).app (op ⦋0⦌) ≫
          vertexToCycle (homZ k C X X) ≫ ιτ0 k X X) (forgetLax.ε u) = _
  rw [vertexId_mor k D P.pinε P.nLaws X, forgetPin.1 u, dgIdF_one]
  rfl

/-- The dg composition on the summand `(p, p)` with `p = 0`, carried to the summand `(0, 0)`. -/
theorem dgCompSummand_xIso (X Y Z : C) (p : ℤ) (hp : p = 0) (h : p + p = p) :
    dgCompSummand k X Y Z p p p h ≫ ((homZ k C X Z).XIsoOfEq hp).hom =
      (((homZ k C Y Z).XIsoOfEq hp).hom ⊗ₘ ((homZ k C X Y).XIsoOfEq hp).hom) ≫
        dgCompSummand k X Y Z 0 0 0 rfl := by
  subst hp
  simp [HomologicalComplex.XIsoOfEq_rfl]

/-- From the summand `(0, 0)` of `τ≥0 Map(Y,Z) ⊗ τ≥0 Map(X,Y)`, through `μ`, the inclusion and
the dg composition: the dg composition in degree `0` of the two inclusions. -/
theorem comp_tail (D : TruncData) (hμ : TruncMuPin D) (G : DGLaws k C) (X Y Z : C) {W V : A}
    (a : W ⟶ (τ.obj (homZ k C Y Z)).X 0) (b : V ⟶ (τ.obj (homZ k C X Y)).X 0) :
    ((a ⊗ₘ b) ≫ ιMapBifunctor (τ.obj (homZ k C Y Z)) (τ.obj (homZ k C X Y)) (curriedTensor A)
        (ComplexShape.down ℕ) 0 0 0 rfl) ≫ (D.μ (homZ k C Y Z) (homZ k C X Y)).f 0 ≫
      ιτ (homZ k C Y Z ⊗ homZ k C X Y) 0 ≫
        (dgComp k X Y Z (G.comm X Y Z)).f (-(0 - ((0 : ℕ) : ℤ))) ≫
          ((homZ k C X Z).XIsoOfEq (show -(0 - ((0 : ℕ) : ℤ)) = 0 by omega)).hom =
      ((a ≫ ιτ0 k Y Z) ⊗ₘ (b ≫ ιτ0 k X Y)) ≫ dgCompSummand k X Y Z 0 0 0 rfl := by
  rw [Category.assoc, reassoc_of% (hμ _ _ 0 0 0 rfl), reassoc_of% (dgComp_ι k X Y Z _ _ _ _ _),
    tensorHom_comp_tensorHom_assoc, dgCompSummand_xIso, ← tensorHom_comp_tensorHom_assoc]
  simp only [ιτ0, ← tensorHom_comp_tensorHom, Category.assoc]

/-- The composite vertex, at the level of maps: on `Z_0 ⊗ Z_0` it is the dg composition in
degree `0`. -/
theorem vertexComp_mor (D : TruncData) (hμ : TruncMuPin D) (L : NLaws) (G : DGLaws k C)
    (X Y Z : C) :
    (letI := gammaLax L; Functor.LaxMonoidal.μ (Idempotents.DoldKan.Γ (C := A))
        (τ.obj (homZ k C Y Z)) (τ.obj (homZ k C X Y))).app (op ⦋0⦌) ≫
      (Idempotents.DoldKan.Γ.map (D.μ (homZ k C Y Z) (homZ k C X Y))).app (op ⦋0⦌) ≫
        (Idempotents.DoldKan.Γ.map (τ.map (dgComp k X Y Z (G.comm X Y Z)))).app (op ⦋0⦌) ≫
          vertexToCycle (homZ k C X Z) ≫ ιτ0 k X Z =
      ((vertexToCycle (homZ k C Y Z) ≫ ιτ0 k Y Z) ⊗ₘ
        (vertexToCycle (homZ k C X Y) ≫ ιτ0 k X Y)) ≫ dgCompSummand k X Y Z 0 0 0 rfl := by
  rw [vertexToCycle_eq, vertexToCycle_eq, vertexToCycle_eq]
  erw [reassoc_of% (vtc_natural (τ.map (dgComp k X Y Z (G.comm X Y Z)))),
    reassoc_of% (vtc_natural (D.μ (homZ k C Y Z) (homZ k C X Y))),
    reassoc_of% (gammaμ_vtc L _ _)]
  rw [ιτ0, reassoc_of% (ιτ_nat _ 0)]
  exact comp_tail k D hμ G X Y Z _ _

/-- `VertexHomComp`: the composite vertex of `C^Δ` goes to the composite of `C₀`. -/
theorem vertexHomComp (D : TruncData) (P : LaxLaws D) (G : DGLaws k C)
    (h : ∀ X Y : C, IotaTauCycle k X Y) : VertexHomComp k D P G h := by
  intro X Y Z f g
  apply Subtype.ext
  change ((letI := gammaLax P.nLaws; Functor.LaxMonoidal.μ (Idempotents.DoldKan.Γ (C := A))
        (τ.obj (homZ k C Y Z)) (τ.obj (homZ k C X Y))).app (op ⦋0⦌) ≫
      (Idempotents.DoldKan.Γ.map (D.μ (homZ k C Y Z) (homZ k C X Y))).app (op ⦋0⦌) ≫
        (Idempotents.DoldKan.Γ.map (τ.map (dgComp k X Y Z (G.comm X Y Z)))).app (op ⦋0⦌) ≫
          vertexToCycle (homZ k C X Z) ≫ ιτ0 k X Z) (forgetLax.μ _ _ (g, f)) = _
  rw [vertexComp_mor k D P.pinμ P.nLaws G X Y Z]
  erw [forgetPin.2]
  rfl

/-- The laws of the underlying category hold for any lax data with its laws. -/
theorem underlyingLaws_of (D : TruncData) (P : LaxLaws D) (G : DGLaws k C) :
    UnderlyingLaws k D P G where
  cyc := iotaTauCycle k
  id := vertexHomId k D P _
  comp := vertexHomComp k D P G _

end Laws

end DGNerve

end
