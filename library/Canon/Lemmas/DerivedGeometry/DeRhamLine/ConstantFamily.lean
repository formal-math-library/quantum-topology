import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.ScalarLift
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Constant connections as a family over the points and an initial point

The crystal of the constant connections of a tuple of complexes over the ground ring receives the
tuple itself, and the Taylor transport fixes it.  With the sections of the semifree replacements
this extends the crystal, on the points of finite type, to a strict functor on these points with
the ground ring adjoined as an initial object, with the tuple as the value there.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.constantPoint V z`: the tuple, mapped to the crystal at a point;
* `DerivedGeometry.DeRhamLine.constantFamilyModel k`: the functor, with
  `incl_prod_constantFamilyModel`, `constantFamilyModel_toAlgebra`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.DeRhamLine

section Ring

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {V W : SemifreeOperators (groundAlgebra k)}

variable (δ) in
/-- A tuple over the ground ring, mapped to its tuple of constant connections. -/
def constantInclusion (V : SemifreeOperators (groundAlgebra k)) :
    V.toModuleTuple ⟶ (constantTuple δ V).toSemifree.toModuleTuple where
  algHom := unitMap R
  indexHom := 𝟙 V.index
  maps a := MultilinearMap.ofSemilinear (unitMap R).hom V.toModuleTuple.obj a
    (ModuleTuple.fibre_id a) ((constantTuple δ V).obj a).toSemifree.toDGModule
    ((V.obj a).toBaseChange (unitMap R).hom) (fun h => (V.obj a).toBaseChange_mem _ h)
    (fun r v => (V.obj a).toBaseChange_smul _ r v) fun v => (V.obj a).toBaseChange_d _ v

/-- A map out of the constant connections, preceded by the inclusion. -/
theorem constantInclusion_comp_maps {Z : ModuleTuple.{u} k}
    (g : (constantTuple δ V).toSemifree.toModuleTuple ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ a, ((V.obj a).toDGModule).Homog) :
    ((constantInclusion δ V ≫ g).maps j).toFun x =
      (g.maps j).toFun (baseChangeElements V.obj (unitMap R).hom x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show crossing (constantInclusion δ V).indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine (g.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
  change ∑ b ∈ fibre (𝟙 V.index : V.index ⟶ V.index) a, (x b).degree = _
  exact (Finset.sum_congr (ModuleTuple.fibre_id (n := V.index) a) fun _ _ => rfl).trans
    (Finset.sum_singleton (fun b => (x b).degree) a)

/-- The inclusion is natural. -/
theorem constantInclusion_naturality (F : V ⟶ W) :
    constantInclusion δ V ≫ ((constantConnections δ).map F).1.1 =
      F.1 ≫ constantInclusion δ W := by
  change constantInclusion δ V ≫ (constantMap (δ := δ) F).1.1 = _
  refine ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) ?_ fun j x => ?_
  · exact ((Category.id_comp (constantMap (δ := δ) F).1.1.indexHom).trans
      (constantMap_indexHom F)).trans (Category.comp_id F.1.indexHom).symm
  refine (constantInclusion_comp_maps (constantMap (δ := δ) F).1.1 j x).trans ?_
  refine Eq.trans (b := (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x))
    (constantMap_maps F j x) ?_
  change _ = ((crossing F.1.indexHom _ _).negOnePow : ℤ) •
    (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x)
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.1.indexHom ≫ 𝟙 W.index : V.index ⟶ W.index) j →
      F.1.indexHom e = some j := fun e he => by
    have he' : (F.1.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- A tuple over the ground ring, mapped to the crystal of its constant connections. -/
def constantPoint (V : SemifreeOperators (groundAlgebra k)) (z : LinePoint k) :
    V.toModuleTuple ⟶ crystalObj (constantTuple (lineDerivation k) V) z :=
  constantInclusion (lineDerivation k) V ≫ constantsAt (constantTuple (lineDerivation k) V) z

/-- The map to the crystal is natural in the tuple. -/
theorem constantPoint_pushTuple (F : V ⟶ W) (z : LinePoint k) :
    constantPoint V z ≫ pushTuple ((constantConnections (lineDerivation k)).map F) z =
      F.1 ≫ constantPoint W z :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constantsAt_pushTuple _ z)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (constantInclusion_naturality F)).trans (Category.assoc _ _ _))))

/-- The connection kills the constants. -/
theorem delLin_toBaseChange (V : SemifreeModule (groundAlgebra k).obj) (v : V.toDGModule.carrier) :
    delLin (constantConnection (lineDerivation k) V)
      (V.toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom v) = 0 :=
  Finsupp.ext fun _ => (lineDerivation k).map_algebraMap _

/-- The transport fixes the constants. -/
theorem transportGen_toBaseChange {B : Type u} [CommRing B] [Algebra k B] [Algebra ℚ B] {b e : B}
    (he : IsNilpotent e) (V : SemifreeModule (groundAlgebra k).obj) (v : V.toDGModule.carrier) :
    transportGen (constantConnection (lineDerivation k) V) b e
        (V.toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom v) =
      evalLin (constantConnection (lineDerivation k) V) b
        (V.toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom v) := by
  obtain ⟨m, hm⟩ := he
  have hn : e ^ (m + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ m) hm
  refine (taylor_apply (delLin (constantConnection (lineDerivation k) V)) hn _ _).trans ?_
  refine (Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => absurd (by simp) h)).trans ?_
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    refine (congrArg (fun z => dividedPow e (i + 1) • evalLin _ b z) ?_).trans
      ((congrArg (dividedPow e (i + 1) • ·) (map_zero _)).trans (smul_zero _))
    refine (LinearMap.congr_fun (pow_succ _ i) _).trans ?_
    exact (congrArg (delLin (constantConnection (lineDerivation k) V) ^ i)
      (delLin_toBaseChange V v)).trans (LinearMap.map_zero _)
  · exact (congrArg (· • _) (dividedPow_zero e)).trans (one_smul _ _)

/-- The transport of the crystal fixes the map to it. -/
theorem constantPoint_transportTuple [Algebra ℚ k] (V : SemifreeOperators (groundAlgebra k))
    {z w : LinePoint k} (f : z ⟶ w) :
    constantPoint V z ≫ transportTuple (constantTuple (lineDerivation k) V) f =
      constantPoint V w := by
  refine ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) (Category.comp_id _) fun j x => ?_
  have sign : ∀ {m : ℤ} {U : Type u} [AddCommGroup U] (v : U),
      m = 0 → (m.negOnePow : ℤ) • v = v := fun v h => by
    rw [h, Int.negOnePow_zero, Units.val_one, one_smul]
  refine (sign _ (Koszul.crossing_id_eq_zero _ _)).trans ?_
  let M := constantConnection (lineDerivation k) (V.obj j)
  let v := (V.obj j).toBaseChange (unitMap (polynomialDGAlgebra k 1).1).hom (x j).val
  have key : pushLin M f.toAlgHom w.pt (displacement f)
      (M.toSemifree.toBaseChange (coordHom z.pt) v) =
        M.toSemifree.toBaseChange (coordHom w.pt) v :=
    (congrArg _ (evalLin_eq M z.pt v).symm).trans ((pushLin_evalLin M (isNilpotent_displacement f)
      (apply_pt f) v).trans ((transportGen_toBaseChange (isNilpotent_displacement f) _ _).trans
        (evalLin_eq M w.pt v)))
  refine ((congrArg (pushLin M f.toAlgHom w.pt (displacement f)) ?_).trans key).trans
    (sign _ (Koszul.crossing_id_eq_zero _ _)).symm
  exact sign _ (Koszul.crossing_id_eq_zero _ _)

end Ring

variable (k : Type u) [Field k] [CharZero k]

/-- The crystal of constant connections, on the points of finite type. -/
def constantCrystal :
    (finitePoints k).FullSubcategory × SemifreeOperators (groundAlgebra k) ⥤ SemifreeTuples k :=
  (finitePoints k).ι.prod (constantConnections (lineDerivation k)) ⋙ connectionModel k

/-- The tuples over the ground ring, as semifree tuples. -/
def groundTuples : SemifreeOperators (groundAlgebra k) ⥤ SemifreeTuples k where
  obj V := SemifreeOperators.toTuple (R := groundSemifree k) V
  map F := InducedCategory.homMk F.1

variable {k}

/-- The map from a tuple over the ground ring to its crystal, through the replacements. -/
def groundToCrystal (z : (finitePoints k).FullSubcategory) :
    groundTuples k ⟶ (Functor.curry.obj (constantCrystal k)).obj z where
  app V := InducedCategory.homMk
    (ModuleTuple.liftScalar (resolutionProjNat k) (constantPoint V z.obj))
  naturality V W F := by
    refine InducedCategory.hom_ext ?_
    show F.1 ≫ ModuleTuple.liftScalar (resolutionProjNat k) (constantPoint W z.obj) =
      ModuleTuple.liftScalar (resolutionProjNat k) (constantPoint V z.obj) ≫
        (ModuleTuple.replacementAlong (resolutionProjNat k)).map
          ((connectionCrystal k).map (X := (z.obj, constantTuple _ V))
            (Y := (z.obj, constantTuple _ W))
            ((finitePoints k).ι.map (𝟙 z), (constantConnections (lineDerivation k)).map F))
    refine (ModuleTuple.comp_liftScalar (resolutionProjNat k) _ F.1).trans
      (Eq.trans ?_ (ModuleTuple.liftScalar_comp (resolutionProjNat k) _ _).symm)
    refine congrArg (ModuleTuple.liftScalar (resolutionProjNat k)) ?_
    show _ = constantPoint V z.obj ≫ pushTuple _ z.obj ≫ transportTuple _ (𝟙 z.obj)
    rw [transportTuple_id]
    exact (constantPoint_pushTuple F z.obj).symm.trans
      (congrArg (constantPoint V z.obj ≫ ·) (Category.comp_id _).symm)

theorem groundToCrystal_comp (z w : (finitePoints k).FullSubcategory) (f : z ⟶ w) :
    groundToCrystal z ≫ (Functor.curry.obj (constantCrystal k)).map f = groundToCrystal w := by
  refine NatTrans.ext (funext fun V => InducedCategory.hom_ext ?_)
  show ModuleTuple.liftScalar (resolutionProjNat k) (constantPoint V z.obj) ≫
      (ModuleTuple.replacementAlong (resolutionProjNat k)).map
        ((connectionCrystal k).map (X := (z.obj, constantTuple _ V))
          (Y := (w.obj, constantTuple _ V))
          ((finitePoints k).ι.map f, (constantConnections (lineDerivation k)).map (𝟙 V))) = _
  refine (ModuleTuple.liftScalar_comp (resolutionProjNat k) _ _).trans ?_
  refine congrArg (ModuleTuple.liftScalar (resolutionProjNat k)) ?_
  show constantPoint V z.obj ≫ pushTuple _ z.obj ≫ transportTuple _ _ = constantPoint V w.obj
  exact (congrArg (fun p : crystalObj (constantTuple (lineDerivation k) V) z.obj ⟶
      crystalObj (constantTuple (lineDerivation k) V) z.obj =>
        constantPoint V z.obj ≫ p ≫ transportTuple _ _)
    ((congrArg (pushTuple · z.obj) ((constantConnections (lineDerivation k)).map_id V)).trans
      (pushTuple_id _))).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (constantPoint_transportTuple V _))

variable (k)

/-- **The family of constant connections** over the points of finite type and the ground ring. -/
def constantFamilyModel :
    WithInitial (finitePoints k).FullSubcategory × SemifreeOperators (groundAlgebra k) ⥤
      SemifreeTuples k :=
  Functor.uncurry.obj (WithInitial.lift (Functor.curry.obj (constantCrystal k)) groundToCrystal
    groundToCrystal_comp)

/-- At the points it is the crystal of constant connections. -/
theorem incl_prod_constantFamilyModel :
    WithInitial.incl.prod (𝟭 (SemifreeOperators (groundAlgebra k))) ⋙ constantFamilyModel k =
      constantCrystal k := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun p q g => heq_of_eq ?_
  show (constantCrystal k).map (X := p) (Y := (q.1, p.2)) (g.1, 𝟙 p.2) ≫
    (constantCrystal k).map (X := (q.1, p.2)) (Y := q) (𝟙 q.1, g.2) = (constantCrystal k).map g
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg _ (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- At the ground ring it is the tuple. -/
theorem sectR_constantFamilyModel :
    CategoryTheory.Prod.sectR WithInitial.star (SemifreeOperators (groundAlgebra k)) ⋙
      constantFamilyModel k = groundTuples k := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun V W F => heq_of_eq ?_
  exact Category.id_comp _

/-- The algebras of the points, with the ground ring initial. -/
def constantPointsModel :
    WithInitial (finitePoints k).FullSubcategory ⥤ SemifreeAlgebraMaps k :=
  WithInitial.lift (Z := groundSemifree k) ((finitePoints k).ι ⋙ pointsModel k)
    (fun _ => InducedCategory.homMk (fromGround _))
    fun _ _ _ => InducedCategory.hom_ext (groundAlgebra_hom_ext _ _)

/-- The crystal of connections lies over the algebras of the points, on maps. -/
theorem toAlgebra_map_connectionModel {p q : LinePoint k × ConnectionTuples (lineDerivation k)}
    (f : p ⟶ q) : (SemifreeTuples.toAlgebra k).map ((connectionModel k).map f) =
      (pointsModel k).map f.1 :=
  eq_of_heq (Functor.hcongr_hom connectionModel_toAlgebra f)

/-- The family lies over the algebras of the points. -/
theorem constantFamilyModel_toAlgebra :
    constantFamilyModel k ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.fst _ _ ⋙ constantPointsModel k := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨a, V⟩
    cases a <;> rfl
  rintro ⟨a, V⟩ ⟨b, W⟩ ⟨g, F⟩
  cases a with
  | star =>
    cases b with
    | star => exact heq_of_eq (InducedCategory.hom_ext (groundAlgebra_hom_ext _ _))
    | of w => exact heq_of_eq (InducedCategory.hom_ext (groundAlgebra_hom_ext _ _))
  | of z =>
    cases b with
    | star => exact (WithInitial.false_of_to_star g).elim
    | of w =>
      refine heq_of_eq ?_
      show (SemifreeTuples.toAlgebra k).map ((constantCrystal k).map (X := (z, V)) (Y := (w, V))
        (WithInitial.down g, 𝟙 V) ≫ (constantCrystal k).map (X := (w, V)) (Y := (w, W)) (𝟙 w, F)) =
        (pointsModel k).map ((finitePoints k).ι.map (WithInitial.down g))
      rw [← CategoryTheory.Functor.map_comp]
      exact (toAlgebra_map_connectionModel k _).trans
        (congrArg (fun f => (pointsModel k).map ((finitePoints k).ι.map f))
          (Category.comp_id (WithInitial.down g)))

/-- The family keeps the positions. -/
theorem constantFamilyModel_map_indexHom
    {p q : WithInitial (finitePoints k).FullSubcategory × SemifreeOperators (groundAlgebra k)}
    (g : p ⟶ q) : HEq ((constantFamilyModel k).map g).hom.indexHom g.2.1.indexHom := by
  obtain ⟨a, V⟩ := p
  obtain ⟨b, W⟩ := q
  obtain ⟨g, F⟩ := g
  cases a with
  | star =>
    cases b with
    | star => exact heq_of_eq (Category.id_comp _)
    | of w =>
      exact heq_of_eq ((congrArg (fun e : V.index ⟶ W.index => (𝟙 V.index ≫ 𝟙 V.index) ≫ e)
        ((connectionCrystal_map_indexHom _).trans (constantMap_indexHom F))).trans
          ((congrArg (· ≫ F.1.indexHom) (Category.id_comp _)).trans (Category.id_comp _)))
  | of z =>
    cases b with
    | star => exact (WithInitial.false_of_to_star g).elim
    | of w =>
      refine heq_of_eq (Eq.trans (congrArg (fun h => h.hom.indexHom)
        ((constantCrystal k).map_comp (X := (z, V)) (Y := (w, V)) (Z := (w, W))
          (WithInitial.down g, 𝟙 V) (𝟙 w, F)).symm) ?_)
      exact ((connectionCrystal_map_indexHom _).trans (constantMap_indexHom _)).trans
        (congrArg (fun F' : V ⟶ W => F'.1.indexHom) (Category.id_comp F))

end DerivedGeometry.DeRhamLine
