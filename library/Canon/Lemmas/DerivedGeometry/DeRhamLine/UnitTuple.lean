import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionModel
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The unit of the connections on the line

The nullary map to `k[x]` with the connection `d/dx`, with value `1`, is horizontal.  At every
point the crystal sends it to a coCartesian edge of the family of modules: the resolved base
change of `k[x]` is the unit module.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.unitHom k`: the nullary map.
* `DerivedGeometry.SemifreeTuples.isCoCartesianEdge_edge_nullary`;
* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_connectionFamily_unitHom`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A nullary map with value `v` such that `a ↦ a v` is a quasi-isomorphism gives a coCartesian
edge. -/
theorem SemifreeTuples.isCoCartesianEdge_edge_nullary
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M : Fin 0 → SemifreeModule R.1.obj}
    {N : Fin 1 → SemifreeModule R.1.obj}
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of 0, M⟩ ⟨R, FinPtd.of 1, N⟩)
    (hA : F.hom.algHom = 𝟙 R.1) (hI : F.hom.indexHom = FinPtd.fold.{u} 0)
    (g : ∀ j, (SemifreeModule.unit R.1.obj).toDGModule ⟶ (N j).toDGModule)
    (hg : ∀ j x, (g j).toLinearMap ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val =
      (F.hom.maps j).toFun x)
    (hq : ∀ j, DGModule.quasiIsomorphisms R.1.obj (g j)) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge F) := by
  obtain rfl : M = (emptyOperators R).obj := funext fun a => a.elim0
  let B : SemifreeOperators R.1 := ⟨FinPtd.of 1, fun _ => SemifreeModule.unit R.1.obj⟩
  let C : SemifreeOperators R.1 := ⟨FinPtd.of 1, N⟩
  let G : B ⟶ C := ⟨ModuleTuple.unaryHom (X := B.toModuleTuple) (Y := C.toModuleTuple) (𝟙 R.1)
    (𝟙 _) id (fun j => ModuleTuple.fibre_id j) fun j => ModuleTuple.toRestrictId (g j), rfl⟩
  have hG : ModuleTuple.IsQuasiIso G.1 :=
    isQuasiIso_unaryHom_id (A := R.1) (n := FinPtd.of 1) g hq
  let a : @Quiver.Hom (SemifreeTuples k) _ (emptyOperators R).toTuple B.toTuple :=
    InducedCategory.homMk (unitOperator R).1
  let q : @Quiver.Hom (SemifreeTuples k) _ B.toTuple C.toTuple := InducedCategory.homMk G.1
  have haq : a ≫ q = F := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext ((Category.comp_id _).trans hA.symm)
      ((Category.comp_id _).trans hI.symm) fun j x => ?_)
    refine (ModuleTuple.comp_unaryHom_maps (X := B.toModuleTuple) (Y := C.toModuleTuple)
      (𝟙 R.1) (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
      (fun j => ModuleTuple.toRestrictId (g j)) (unitOperator R).1 j x).trans ?_
    exact hg j x
  let t : (moduleFamily k) _⦋2⦌ :=
    (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ a q)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (toFamily k).app (op ⦋1⦌)
      ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ a q)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge F := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq _ q).trans (congrArg ComposableArrows.mk₁ haq))
  have h₂ : (moduleFamily k).δ 2 t = edge a := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ q)
  have h₀ : (moduleFamily k).δ 0 t = edge q := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ q)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle hp t ?_ ?_
  · rw [h₂, edge_eq_constantForms]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_moduleFamilyProj (k := k))
      (Prestack.isPullback_mod (algebraVertex R)) _).2 (isCoCartesianEdge_unitEdge R)
  · rw [h₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp (SSet.Edge.mk' (edge q))
      (isInvertibleEdge_edge G hG)

namespace DeRhamLine

/-- A linear map out of the free module of rank one, from its value at the generator. -/
private theorem map_unique_single {A V : Type*} [Semiring A] {_ : AddCommMonoid V}
    {_ : Module A V} (L : (PUnit.{u + 1} →₀ A) →ₗ[A] V) {v : V}
    (hL : L (Finsupp.single PUnit.unit 1) = v) (w : PUnit.{u + 1} →₀ A) :
    L w = w PUnit.unit • v := by
  conv_lhs => rw [Finsupp.unique_single w]
  rw [← hL, ← map_smul, Finsupp.smul_single_one]

variable (k)

/-- The empty tuple. -/
def emptyTuple : ConnectionTuples (lineDerivation k) :=
  ⟨FinPtd.of 0, fun a => a.elim0⟩

/-- `k[x]` with `d/dx`, on one position. -/
abbrev unitTuple : ConnectionTuples (lineDerivation k) :=
  (ConnectionModule.single (lineDerivation k)).obj (ConnectionModule.unit (lineDerivation k))

/-- The nullary map with value `1` to `k[x]` with `d/dx`. -/
def unitHom : emptyTuple k ⟶ unitTuple k :=
  ⟨⟨⟨𝟙 _, FinPtd.fold.{u} 0, fun _ => unitNullary (polynomialDGAlgebra k 1) _ _⟩, rfl⟩,
    fun j x => by
      refine Eq.trans ?_ (Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0).symm
      refine (Finsupp.mapRange_single (hf := map_zero (lineDerivation k).toLinearMap)).trans ?_
      rw [DGDerivation.map_one]
      exact Finsupp.single_zero _⟩

variable {k} (z : LinePoint k)

omit [CharZero k] in
/-- The base change of the nullary map has value the generator. -/
theorem pushTuple_unitHom_maps (x : ∀ a : Fin 0, ((crystalObj (emptyTuple k) z).obj a).Homog) :
    ((pushTuple (unitHom k) z).maps (0 : Fin 1)).toFun x =
      (Finsupp.single PUnit.unit (1 : z.alg) : PUnit.{u + 1} →₀ z.alg) := by
  let y : Inputs (emptyTuple k).obj := fun a => (show Fin 0 from a).elim0
  have h₁ := constantsAt_comp_maps (pushTuple (unitHom k) z) (0 : Fin 1) y
  have hx : baseChangeElements (fun a => ((emptyTuple k).obj a).toSemifree) (coordHom z.pt) y =
      x := funext fun a => (show Fin 0 from a).elim0
  refine (congrArg ((pushTuple (unitHom k) z).maps (0 : Fin 1)).toFun hx.symm).trans
    (h₁.symm.trans ?_)
  refine (congrArg (fun F => (ModuleTuple.Hom.maps F (0 : Fin 1)).toFun y)
    (constantsAt_pushTuple (unitHom k) z)).trans ?_
  change ((crossing _ _ _).negOnePow : ℤ) • (ConnectionModule.unit
    (lineDerivation k)).toSemifree.toBaseChange (coordHom z.pt)
      ((SemifreeModule.unit (polynomialDGAlgebra k 1).1.obj).gen PUnit.unit).val = _
  rw [show crossing (unitHom k).1.1.indexHom _ _ = 0 from
    Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0, Int.negOnePow_zero, Units.val_one,
    one_smul]
  exact SemifreeModule.toBaseChange_gen _ _

/-- The resolved base change of `k[x]`, with the map from the unit module. -/
theorem exists_unitComparison :
    ∃ g : (SemifreeModule.unit ((pointsModel k).obj z).1.obj).toDGModule ⟶
        (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
          (crystalObj (unitTuple k) z)) (0 : Fin 1)).toDGModule,
      (∀ x, g.toLinearMap
          ((SemifreeModule.unit ((pointsModel k).obj z).1.obj).gen PUnit.unit).val =
        (((connectionModel k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
          (𝟙 z, unitHom k)).hom.maps (0 : Fin 1)).toFun x) ∧
      DGModule.quasiIsomorphisms _ g := by
  let A := CommDGAlgCat.ofAlgebra k z.alg
  let R := ((pointsModel k).obj z).1.obj
  let U := SemifreeModule.unit R
  let Q := ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
    (crystalObj (unitTuple k) z)) (0 : Fin 1)
  let T := (connectionModel k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
    (𝟙 z, unitHom k)
  have hT : (connectionCrystal k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
      (𝟙 z, unitHom k) = pushTuple (unitHom k) z :=
    (congrArg (pushTuple (unitHom k) z ≫ ·) transportTuple_id).trans (Category.comp_id _)
  let x₀ : ∀ a : Fin 0, ((ModuleTuple.replacementObj (ModuleTuple.restrictObj (resolutionProjNat k)
      (crystalObj (emptyTuple k) z))).obj a).Homog := fun a => a.elim0
  let v := (T.hom.maps (0 : Fin 1)).toFun x₀
  have hdeg : v ∈ Q.Q.toDGModule.deg 0 := by
    have h := (T.hom.maps (0 : Fin 1)).mem' x₀
    rwa [show ∑ a ∈ fibre T.hom.indexHom (0 : Fin 1), (x₀ a).degree = 0 from
      Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0] at h
  let g : U.toDGModule ⟶ Q.Q.toDGModule := U.lift (fun _ => v) (fun _ => hdeg) fun i => by
    refine Eq.trans ((T.hom.maps (0 : Fin 1)).d_apply' x₀) ?_
    refine Eq.trans (Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0) ?_
    exact (map_zero (U.extend Q.Q.toDGModule fun _ => v)).symm
  refine ⟨g, fun x => (U.lift_gen _ _ _ PUnit.unit).trans
    ((T.hom.maps (0 : Fin 1)).congr' fun a _ => (show Fin 0 from a).elim0), ?_⟩
  let π := (resolutionProj A).hom
  have hv : Q.map.toLinearMap v =
      (Finsupp.single PUnit.unit (1 : z.alg) : PUnit.{u + 1} →₀ z.alg) := by
    have h := (ModuleTuple.isLift_replacementHom (ModuleTuple.restrictHom (resolutionProjNat k)
      ((connectionCrystal k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
        (𝟙 z, unitHom k))) (0 : Fin 1)).map_apply x₀
    refine h.trans ?_
    let x₁ : ∀ a : Fin 0, ((crystalObj (emptyTuple k) z).obj a).Homog := fun a => a.elim0
    refine Eq.trans ?_ ((congrArg (fun F : crystalObj (emptyTuple k) z ⟶
      crystalObj (unitTuple k) z => (F.maps (0 : Fin 1)).toFun x₁) hT).trans
        (pushTuple_unitHom_maps z x₁))
    exact (((connectionCrystal k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
      (𝟙 z, unitHom k)).maps (0 : Fin 1)).congr' fun a _ => (show Fin 0 from a).elim0
  have hs := CellExtension.Factorization.exists_proj_eq (fromGround A)
    (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc)
  have hk : ∀ (m : ℤ) (a : (semifreeResolution A).obj.carrier),
      a ∈ (semifreeResolution A).obj.deg (m - 1) → π.toAlgHom a = 0 →
        (semifreeResolution A).obj.d a = 0 → ∃ c ∈ (semifreeResolution A).obj.deg m,
          π.toAlgHom c = 0 ∧ (semifreeResolution A).obj.d c = a := by
    intro m a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround A)
      groundAlgebra_deg_eq_zero (m - 1) a ha h₀ hd
    exact ⟨c, (sub_add_cancel m 1) ▸ hc, hc₀, hdc⟩
  let f : U.toDGModule ⟶
      (fibreAt (ConnectionModule.unit (lineDerivation k)) z.pt).toDGModule.restrictScalars π :=
    g ≫ Q.map
  let h := DGModule.baseChangeLift π f
  have hgen : h.toLinearMap ((U.baseChange π).gen PUnit.unit).val =
      (Finsupp.single PUnit.unit (1 : z.alg) : PUnit.{u + 1} →₀ z.alg) :=
    (DGModule.baseChangeLift_gen π f PUnit.unit).trans
      ((congrArg Q.map.toLinearMap (U.lift_gen _ _ _ PUnit.unit)).trans hv)
  have hid : ∀ w : PUnit.{u + 1} →₀ z.alg, h.toLinearMap w = w := fun w =>
    (map_unique_single h.toLinearMap hgen w).trans
      ((Finsupp.smul_single_one _ _).trans (Finsupp.unique_single w).symm)
  have hh : DGModule.quasiIsomorphisms A.obj h :=
    DGModule.quasiIsomorphisms_of_bijective
      ⟨fun a b e => ((hid a).symm.trans e).trans (hid b), fun b => ⟨b, hid b⟩⟩
      fun n b hb => ⟨b, hb, hid b⟩
  have hQ : DGModule.quasiIsomorphisms R Q.map := Q.quasiIsomorphisms_map
  have hf : DGModule.quasiIsomorphisms R f := by
    rw [← DGModule.toBaseChangeHom_baseChangeLift π f]
    exact (DGModule.quasiIsomorphisms R).comp_mem _ _
      (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel π hs hk U).quasiIsomorphisms
      (DGModule.quasiIsomorphisms_restrictHom π hh)
  exact (DGModule.quasiIsomorphisms R).of_postcomp g Q.map hQ hf

/-- **The nullary map goes to coCartesian edges at every point.** -/
theorem isCoCartesianEdge_connectionFamily_unitHom :
    IsCoCartesianEdge (moduleFamilyProj k) ((connectionFamily k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (z, emptyTuple k)) (X₁ := (z, unitTuple k))
        (𝟙 z, unitHom k))) := by
  let R := (pointsModel k).obj z
  let T := (connectionModel k).map (X := (z, emptyTuple k)) (Y := (z, unitTuple k))
    (𝟙 z, unitHom k)
  obtain ⟨g, hg, hq⟩ := exists_unitComparison z
  let M : Fin 0 → SemifreeModule R.1.obj := fun a => ModuleTuple.replacementModule
    (ModuleTuple.restrictObj (resolutionProjNat k) (crystalObj (emptyTuple k) z)) a
  let N : Fin 1 → SemifreeModule R.1.obj := fun a => ModuleTuple.replacementModule
    (ModuleTuple.restrictObj (resolutionProjNat k) (crystalObj (unitTuple k) z)) a
  have hA : T.hom.algHom = 𝟙 R.1 :=
    (congrArg (semifreeResolutionFunctor k).map
      ((congrArg (· ≫ _) (pushTuple_algHom (unitHom k) z)).trans
        ((Category.id_comp _).trans ((pointsAlgebra k).map_id z)))).trans
      ((semifreeResolutionFunctor k).map_id _)
  have hI : T.hom.indexHom = FinPtd.fold.{u} 0 :=
    connectionCrystal_map_indexHom (p := (z, emptyTuple k)) (q := (z, unitTuple k))
      (𝟙 z, unitHom k)
  have h : IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      (T : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of 0, M⟩ ⟨R, FinPtd.of 1, N⟩)) := by
    refine SemifreeTuples.isCoCartesianEdge_edge_nullary _ hA hI
      (fun j => (Fin.fin_one_eq_zero j).symm ▸ g) (fun j x => ?_) fun j => ?_
    · obtain rfl := Fin.fin_one_eq_zero j
      exact hg x
    · obtain rfl := Fin.fin_one_eq_zero j
      exact hq
  refine cast (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_) h
  exact congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DeRhamLine

end DerivedGeometry
