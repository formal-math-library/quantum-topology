import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConstantFamily
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Constant connections as coCartesian sections from the ground ring

The family of constant connections over the points of finite type and the ground ring sends every
map to a coCartesian edge: from the ground ring it extends to quasi-isomorphisms out of the base
changes.  So it gives coCartesian sections over the semifree resolutions with the ground ring
initial, whose value there is the constant forms and whose restriction to the points is the
crystal of the constant connections.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.constantPointsMap k`: the algebras, with
  `nerveMap_incl_constantPointsMap`;
* `DerivedGeometry.DeRhamLine.constantSections k`: the sections, with `constantSections_proj`,
  `constantSections_eval`, `constantSections_restrict`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Over one algebra the forms of a map of semifree tuples are its constant forms. -/
theorem tupleConstantForms_map_eq {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {V W : SemifreeOperators R.1} (F : V ⟶ W) :
    (tupleConstantForms k).map (InducedCategory.homMk F.1 :
      @Quiver.Hom (SemifreeTuples k) _ V.toTuple W.toTuple) = (constantFormsFunctor R).map F :=
  Subtype.ext (NatTrans.ext (funext fun n => SemifreeTuple.hom_ext_constants
    ((tupleExtension_algHom _ n).trans ((congrArg (formsMap · n) F.2).trans
      ((formsMap_id R n).trans (levelExtension_algHom F n).symm)))
    ((tupleExtension_indexHom _ n).trans (levelExtension_indexHom F n).symm)
    ((constants_tupleExtension _ n).trans (constants_levelExtension F n).symm)))

omit [CharZero k] in
/-- A map to an iterated base change that is the identity on generators extends to a
quasi-isomorphism out of the base change. -/
theorem quasiIsomorphisms_baseChangeLift_of_gen {A B C : DGAlgCat.{u} k} (M : SemifreeModule A)
    (φ : A ⟶ C) (η : A ⟶ B) (c : B ⟶ C)
    (h : M.toDGModule ⟶ ((M.baseChange η).baseChange c).toDGModule.restrictScalars φ)
    (hh : ∀ i, h.toLinearMap (M.gen i).val = (((M.baseChange η).baseChange c).gen i).val) :
    DGModule.quasiIsomorphisms C (DGModule.baseChangeLift φ h) := by
  let := (M.baseChange φ).toDGModule.module
  let := ((M.baseChange η).baseChange c).toDGModule.module
  let L := (DGModule.baseChangeLift φ h).toLinearMap
  have hL : ∀ x, L x = x := fun x => by
    induction (show M.basis →₀ C.carrier from x) using Finsupp.induction_linear with
    | zero => exact map_zero L
    | add x y hx hy => exact (map_add L x y).trans (congrArg₂ (· + ·) hx hy)
    | single i r =>
      have e : (Finsupp.single i r : M.basis →₀ C.carrier) = r • Finsupp.single i 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      refine (congrArg L e).trans ((L.map_smul' r _).trans (Eq.trans ?_ e.symm))
      refine congrArg (fun v : M.basis →₀ C.carrier => r • v) ?_
      exact (DGModule.baseChangeLift_gen _ h i).trans (hh i)
  exact DGModule.quasiIsomorphisms_of_bijective
    ⟨fun x y e => ((hL x).symm.trans e).trans (hL y), fun y => ⟨y, hL y⟩⟩
    fun _ y hy => ⟨y, hy, hL y⟩

omit [CharZero k] in
/-- The value of the map to the crystal. -/
theorem constantPoint_maps (V : SemifreeOperators (groundAlgebra k)) (z : LinePoint k)
    (a : Fin V.index.card) (x : ∀ b, ((V.obj b).toDGModule).Homog) :
    ((constantPoint V z).maps a).toFun x =
      ((constantTuple (lineDerivation k) V).obj a).toSemifree.toBaseChange (coordHom z.pt)
        ((V.obj a).toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom (x a).val) :=
  (constantInclusion_comp_maps (V := V) (δ := lineDerivation k)
    (constantsAt (constantTuple (lineDerivation k) V) z) a x).trans rfl

omit [CharZero k] in
/-- An iterated base change maps generators to generators. -/
theorem toBaseChange_toBaseChange_gen {A B C : DGAlgCat.{u} k} (M : SemifreeModule A)
    (η : A ⟶ B) (c : B ⟶ C) (i : M.basis) :
    (M.baseChange η).toBaseChange c (M.toBaseChange η (M.gen i).val) =
      (((M.baseChange η).baseChange c).gen i).val :=
  (congrArg _ (M.toBaseChange_gen η i)).trans ((M.baseChange η).toBaseChange_gen c i)

omit [CharZero k] in
/-- From the ground ring to the crystal of a constant connection: a quasi-isomorphism out of the
base change. -/
theorem exists_constantPoint_hom (V : SemifreeOperators (groundAlgebra k)) (z : LinePoint k)
    (a : Fin V.index.card) :
    ∃ h : (V.obj a).toDGModule ⟶ (fibreAt (constantConnection (lineDerivation k) (V.obj a))
        z.pt).toDGModule.restrictScalars (constantPoint V z).algHom.hom,
      (∀ x, ((constantPoint V z).maps a).toFun x = h.toLinearMap (x a).val) ∧
      DGModule.quasiIsomorphisms _ (DGModule.baseChangeLift (constantPoint V z).algHom.hom h) := by
  let u := constantPoint V z
  have hu : fibre u.indexHom a = {a} := by
    rw [show u.indexHom = 𝟙 V.index from Category.id_comp _]
    exact ModuleTuple.fibre_id a
  obtain ⟨h, hh⟩ := MultilinearMap.exists_semilinear_hom_eq (u.maps a) (a := a) hu
  refine ⟨h, hh, ?_⟩
  have hy : ∀ i, (DGModule.slot (fun b => (V.obj b).toDGModule.zeroHomog) a ((V.obj a).gen i) a) =
      (V.obj a).gen i := fun i => Function.update_self _ _ _
  refine quasiIsomorphisms_baseChangeLift_of_gen (V.obj a) u.algHom.hom
    (unitMap (polynomialDGAlgebra k 1).1).hom (coordHom z.pt) h fun i => ?_
  let x := DGModule.slot (fun b => (V.obj b).toDGModule.zeroHomog) a ((V.obj a).gen i)
  have hx : (x a).val = ((V.obj a).gen i).val := congrArg DGModule.Homog.val (hy i)
  refine (congrArg h.toLinearMap hx.symm).trans ((hh x).symm.trans ?_)
  exact ((constantPoint_maps V z a x).trans (congrArg (fun v =>
      ((V.obj a).baseChange (unitMap (polynomialDGAlgebra k 1).1).hom).toBaseChange
        (coordHom z.pt) ((V.obj a).toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom v))
    hx)).trans (toBaseChange_toBaseChange_gen _ _ _ i)

/-- From the ground ring to the replaced crystal of a constant connection: a quasi-isomorphism out
of the base change. -/
theorem exists_groundToCrystal_hom (V : SemifreeOperators (groundAlgebra k))
    (z : (finitePoints k).FullSubcategory) (a : Fin V.index.card) :
    ∃ g : (V.obj a).toDGModule ⟶ (ModuleTuple.replacementModule
        (ModuleTuple.restrictObj (resolutionProjNat k)
          (crystalObj (constantTuple (lineDerivation k) V) z.obj)) a).toDGModule.restrictScalars
        (fromGround (semifreeResolution (CommDGAlgCat.ofAlgebra k z.obj.alg))).hom,
      (∀ x, ((((groundToCrystal z).app V).hom).maps a).toFun x = g.toLinearMap (x a).val) ∧
      DGModule.quasiIsomorphisms _ (DGModule.baseChangeLift
        (fromGround (semifreeResolution (CommDGAlgCat.ofAlgebra k z.obj.alg))).hom g) := by
  let A := CommDGAlgCat.ofAlgebra k z.obj.alg
  let u := constantPoint V z.obj
  have hu : fibre u.indexHom a = {a} := by
    rw [show u.indexHom = 𝟙 V.index from Category.id_comp _]
    exact ModuleTuple.fibre_id a
  obtain ⟨h, hh, hqh⟩ := exists_constantPoint_hom V z.obj a
  obtain ⟨g, hg⟩ := MultilinearMap.exists_semilinear_hom_eq
    ((ModuleTuple.liftScalar (resolutionProjNat k) u).maps a) (a := a) hu
  refine ⟨g, hg, ?_⟩
  have hy : ∀ i, (DGModule.slot (fun b => (V.obj b).toDGModule.zeroHomog) a ((V.obj a).gen i) a) =
      (V.obj a).gen i := fun i => Function.update_self _ _ _
  let R := ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
    (crystalObj (constantTuple (lineDerivation k) V) z.obj)) a
  have hk : ∀ (m : ℤ) (c : (semifreeResolution A).obj.carrier),
      c ∈ (semifreeResolution A).obj.deg (m - 1) → (resolutionProj A).hom.toAlgHom c = 0 →
        (semifreeResolution A).obj.d c = 0 → ∃ e ∈ (semifreeResolution A).obj.deg m,
          (resolutionProj A).hom.toAlgHom e = 0 ∧ (semifreeResolution A).obj.d e = c := by
    intro m c hc h₀ hd
    obtain ⟨e, he, he₀, hde⟩ := CellExtension.Factorization.exists_primitive (fromGround A)
      groundAlgebra_deg_eq_zero (m - 1) c hc h₀ hd
    exact ⟨e, (sub_add_cancel m 1) ▸ he, he₀, hde⟩
  refine DGModule.quasiIsomorphisms_baseChangeLift_of_square
    (φ := (fromGround (semifreeResolution A)).hom) (β := (resolutionProj A).hom)
    (α := 𝟙 (groundAlgebra k).obj) (f := u.algHom.hom)
    ((congrArg InducedCategory.Hom.hom (groundAlgebra_hom_ext
      (fromGround (semifreeResolution A) ≫ resolutionProj A) u.algHom)).trans
        (Category.id_comp _).symm)
    (fun _ b hb => ⟨b, hb, rfl⟩)
    (fun m c _ h₀ _ => ⟨0, zero_mem _, map_zero _,
      (_root_.map_zero (groundAlgebra k).obj.d).trans (show (0 : _) = c from h₀.symm)⟩)
    (CellExtension.Factorization.exists_proj_eq (fromGround A)
      fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc)
    (hk) (P := V.obj a) (M := V.obj a)
    (N := (fibreAt (constantConnection (lineDerivation k) (V.obj a)) z.obj.pt).toDGModule)
    (p := ModuleTuple.toRestrictId (𝟙 (V.obj a).toDGModule))
    (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩)
    (q := R.map) R.quasiIsomorphisms_map (h := h) (fun i => ?_) hqh
  · refine (congrArg (fun v => R.map.toLinearMap (g.toLinearMap v))
      (congrArg DGModule.Homog.val (hy i)).symm).trans ?_
    refine ((congrArg R.map.toLinearMap (hg _).symm).trans (R.map_sec _)).trans ?_
    exact (hh _).trans (congrArg (fun v => h.toLinearMap v)
      (congrArg DGModule.Homog.val (hy i)))

/-- The edges out of the ground ring are coCartesian. -/
theorem isCoCartesianEdge_groundToCrystal (V : SemifreeOperators (groundAlgebra k))
    (z : (finitePoints k).FullSubcategory) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge ((groundToCrystal z).app V)) := by
  choose g hg hq using exists_groundToCrystal_hom V z
  exact SemifreeTuples.isCoCartesianEdge_edge (R := groundSemifree k)
    (S := (pointsModel k).obj z.obj) (n := V.index.card) V.obj
    (fun a => ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
      (crystalObj (constantTuple (lineDerivation k) V) z.obj)) a)
    ((groundToCrystal z).app V) (Category.id_comp _)
    (fun a => DGModule.baseChangeLift _ (g a)) hq fun a x => (hg a x).trans
      (congrArg (fun e => e.toLinearMap (x a).val)
        (DGModule.toBaseChangeHom_baseChangeLift _ (g a))).symm

/-- The family sends maps of points to coCartesian edges. -/
theorem isCoCartesianEdge_constantFamilyModel
    (V : SemifreeOperators (groundAlgebra k))
    {a b : WithInitial (finitePoints k).FullSubcategory} (f : a ⟶ b) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((constantFamilyModel k).map (X := (a, V)) (Y := (b, V)) (f, 𝟙 V))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  cases a with
  | star =>
    cases b with
    | star =>
      have h : (constantFamilyModel k).map (X := (WithInitial.star, V))
          (Y := (WithInitial.star, V)) (f, 𝟙 V) = 𝟙 ((groundTuples k).obj V) :=
        (Category.id_comp _).trans ((groundTuples k).map_id V)
      rw [h]
      show IsCoCartesianEdge _ ((SemifreeTuples.toFamily k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 ((groundTuples k).obj V))))
      rw [← nerve.σ₀_mk₀_eq]
      exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
        (SSet.σ_naturality_apply (SemifreeTuples.toFamily k) 0
          (ComposableArrows.mk₀ ((groundTuples k).obj V)))).mpr
        (isCoCartesianEdge_σ (innerFibration_moduleFamilyProj k) _)
    | of w =>
      have h : (constantFamilyModel k).map (X := (WithInitial.star, V))
          (Y := (WithInitial.of w, V)) (f, 𝟙 V) = (groundToCrystal w).app V :=
        (congrArg (_ ≫ ·) ((constantCrystal k).map_id (w, V))).trans (Category.comp_id _)
      rw [h]
      exact isCoCartesianEdge_groundToCrystal V w
  | of z =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of w =>
      have h : (constantFamilyModel k).map (X := (WithInitial.of z, V))
          (Y := (WithInitial.of w, V)) (f, 𝟙 V) = (connectionModel k).map
            (X := (z.obj, constantTuple (lineDerivation k) V))
            (Y := (w.obj, constantTuple (lineDerivation k) V))
            ((finitePoints k).ι.map (WithInitial.down f), 𝟙 _) :=
        ((congrArg (_ ≫ ·) ((constantCrystal k).map_id (w, V))).trans (Category.comp_id _)).trans
          (congrArg (connectionModel k).map
            (Prod.ext rfl ((constantConnections (lineDerivation k)).map_id V)))
      rw [h]
      exact isCoCartesianEdge_connectionModel _ _

variable (k)

/-- The semifree resolutions of the algebras of the points, with the ground ring initial. -/
def constantPointsMap : nerve (WithInitial (finitePoints k).FullSubcategory) ⟶ DGAlgebra k :=
  nerveMap (constantPointsModel k ⋙ algebraConstantForms k) ≫
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj

/-- On the points these are their resolutions. -/
theorem nerveMap_incl_constantPointsMap :
    nerveMap WithInitial.incl ≫ constantPointsMap k = finitePointsMap k :=
  rfl

/-- A chain of points and one of tuples, as a chain of their pairs. -/
def constantPairs : nerve (WithInitial (finitePoints k).FullSubcategory) ⊗
    nerve (SemifreeOperators (groundAlgebra k)) ⟶
      nerve (WithInitial (finitePoints k).FullSubcategory ×
        SemifreeOperators (groundAlgebra k)) where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

/-- The family of constant connections, in the family of modules. -/
def constantFamily : nerve (WithInitial (finitePoints k).FullSubcategory) ⊗
    nerve (SemifreeOperators (groundAlgebra k)) ⟶ moduleFamily k :=
  constantPairs k ≫ nerveMap (constantFamilyModel k) ≫ SemifreeTuples.toFamily k

/-- The family lies over the algebras and the positions. -/
theorem constantFamily_proj :
    constantFamily k ≫ moduleFamilyProj k =
      nerve (WithInitial (finitePoints k).FullSubcategory) ◁
          SemifreeOperators.toNFin (groundAlgebra k) ≫
        constantPointsMap k ▷ NFin.{u + 1} := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, constantFamily, Category.assoc,
      Category.assoc, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]
    refine (congrArg (constantPairs k ≫ ·) ((congrArg (nerveMap (constantFamilyModel k) ≫ ·)
      (tupleConstantForms_toAlgebra (k := k))).trans (congrArg (fun F =>
        nerveMap (F ⋙ algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
          (constantFamilyModel_toAlgebra k)))).trans ?_
    rfl
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, whiskerRight_snd,
      whiskerLeft_snd]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
      d.unop.len _).trans ?_
    have hobj : ∀ p : WithInitial (finitePoints k).FullSubcategory ×
        SemifreeOperators (groundAlgebra k),
        ((constantFamilyModel k).obj p).index = p.2.index := by
      rintro ⟨a, V⟩
      cases a <;> rfl
    refine CategoryTheory.Functor.hext
      (fun i => congrArg (fun n : FinPtd.{u} => FinPtd.of.{u + 1} n.card) (hobj _))
      fun i j f => ?_
    refine (heq_of_eq (tupleExtension_indexHom _ (op ⦋0⦌))).trans ?_
    exact constantFamilyModel_map_indexHom k _

/-- The family sends maps of points to coCartesian edges. -/
theorem isCoCartesianEdge_constantFamily
    (e : (nerve (WithInitial (finitePoints k).FullSubcategory)) _⦋1⦌)
    (y : (nerve (SemifreeOperators (groundAlgebra k))) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((constantFamily k).app _ (e, (nerve (SemifreeOperators (groundAlgebra k))).σ 0 y)) := by
  let e' : ComposableArrows (WithInitial (finitePoints k).FullSubcategory) 1 := e
  let y' : ComposableArrows (SemifreeOperators (groundAlgebra k)) 0 := y
  let F : ComposableArrows
      (WithInitial (finitePoints k).FullSubcategory × SemifreeOperators (groundAlgebra k)) 1 :=
    (constantPairs k).app (op ⦋1⦌) (e, (nerve (SemifreeOperators (groundAlgebra k))).σ 0 y)
  let G : ComposableArrows (SemifreeTuples k) 1 := F ⋙ constantFamilyModel k
  have hF : F.hom = (show F.left ⟶ F.right from (e'.hom, 𝟙 (y'.obj 0))) :=
    Prod.ext rfl (y'.map_id 0)
  have h : (constantFamily k).app (op ⦋1⦌) (e, (nerve (SemifreeOperators (groundAlgebra k))).σ 0 y)
      = SemifreeTuples.edge ((constantFamilyModel k).map F.hom) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := G) (G := ComposableArrows.mk₁ ((constantFamilyModel k).map F.hom))
        rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h, hF]
  exact isCoCartesianEdge_constantFamilyModel (y'.obj 0) e'.hom

/-- The constant connections, as sections from the ground ring. -/
theorem exists_constantSections :
    ∃ h : nerve (SemifreeOperators (groundAlgebra k)) ⟶
        (coCartesianSections (moduleFamilyProj k) (constantPointsMap k ▷ NFin.{u + 1}) :
          SSet.{u + 1}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections (moduleFamilyProj k)
          (constantPointsMap k ▷ NFin.{u + 1})).ι ≫ fst _ _) = constantFamily k ∧
      h ≫ coCartesianSectionsProj (moduleFamilyProj k) (constantPointsMap k ▷ NFin.{u + 1}) =
        SemifreeOperators.toNFin (groundAlgebra k) :=
  exists_hom_coCartesianSections _ _ (constantFamily_proj k) (isCoCartesianEdge_constantFamily k)

/-- The constant connections as coCartesian sections from the ground ring. -/
def constantSections : nerve (SemifreeOperators (groundAlgebra k)) ⟶
    (coCartesianSections (moduleFamilyProj k) (constantPointsMap k ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
  (exists_constantSections k).choose

/-- The family of the sections. -/
theorem uncurry_constantSections :
    MonoidalClosed.uncurry (constantSections k ≫ (coCartesianSections (moduleFamilyProj k)
        (constantPointsMap k ▷ NFin.{u + 1})).ι ≫ fst _ _) = constantFamily k :=
  (exists_constantSections k).choose_spec.1

/-- The sections lie over the positions. -/
theorem constantSections_proj :
    constantSections k ≫
        coCartesianSectionsProj (moduleFamilyProj k) (constantPointsMap k ▷ NFin.{u + 1}) =
      SemifreeOperators.toNFin (groundAlgebra k) :=
  (exists_constantSections k).choose_spec.2

/-- **Their value at the ground ring is the constant forms.** -/
theorem constantSections_eval :
    constantSections k ≫ coCartesianSectionsEval (moduleFamilyProj k)
        (constantPointsMap k ▷ NFin.{u + 1}) (nerveEquiv.symm WithInitial.star) =
      constantForms (groundSemifree k) ≫ (Mod (algebraVertex (groundSemifree k))).ι := by
  unfold InfinityCat.coCartesianSectionsEval
  refine (comp_lift_const_assoc _ _ _).trans ?_
  refine (congrArg (lift _ (𝟙 _) ≫ ·) ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
    (uncurry_constantSections k))).trans ?_
  have h : CategoryTheory.Prod.sectR (WithInitial.star : WithInitial (finitePoints k).FullSubcategory)
      (SemifreeOperators (groundAlgebra k)) ⋙ constantFamilyModel k ⋙ tupleConstantForms k =
        constantFormsFunctor (groundSemifree k) := by
    rw [← Functor.assoc, sectR_constantFamilyModel]
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ F =>
      heq_of_eq (tupleConstantForms_map_eq (R := groundSemifree k) F)
  refine Eq.trans ?_ ((congrArg (fun G => nerveMap G ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    h).trans (Subcomplex.lift_ι _ _).symm)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact rfl

/-- **Their restriction to the points is the crystal of constant connections.** -/
theorem constantSections_restrict :
    constantSections k ≫ coCartesianSectionsRestrict (moduleFamilyProj k)
        (constantPointsMap k ▷ NFin.{u + 1}) (nerveMap WithInitial.incl) ≫
      (coCartesianSections _ _).ι =
    (nerveMap (constantConnections (lineDerivation k)) ≫ connectionSections k) ≫
      (coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})).ι := by
  refine CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective ?_) ?_
  · rw [Category.assoc, Category.assoc, coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc,
      Category.assoc, whiskerRight_fst]
    simp only [← Category.assoc]
    rw [MonoidalClosed.uncurry_pre_app]
    simp only [Category.assoc]
    rw [uncurry_constantSections, MonoidalClosed.uncurry_natural_left, uncurry_connectionSections]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun G => (SemifreeTuples.toFamily k).app d (Functor.prod' x.1 x.2 ⋙ G))
      (incl_prod_constantFamilyModel k)
  · rw [Category.assoc, Category.assoc, coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc,
      Category.assoc, whiskerRight_snd, Category.assoc, Category.assoc]
    refine (constantSections_proj k).trans (Eq.trans ?_
      (congrArg (nerveMap (constantConnections _) ≫ ·) (connectionSections_proj k)).symm)
    have h : constantConnections (lineDerivation k) ⋙ ConnectionTuples.forget (lineDerivation k) ⋙
        SemifreeOperators.toFinPtd (polynomialDGAlgebra k 1).1 =
        SemifreeOperators.toFinPtd (groundAlgebra k) :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ F => heq_of_eq (constantMap_indexHom F)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun G => x ⋙ G) h.symm

end DerivedGeometry.DeRhamLine
