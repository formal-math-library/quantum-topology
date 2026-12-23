import Canon.Lemmas.Algebra.SimplicialModules.ContractibleRows
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.FormsComplexes.PairComplexes
import Canon.Lemmas.DerivedGeometry.ModulePairs.Forms
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitHomology
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms

/-!
# The unit of the forms with values in an algebra

For a semifree algebra `R` over a `ℚ`-algebra the simplicial algebra `[n] ↦ Z₀(R ⊗ Ω(Δⁿ))` of cycles
of degree zero is, as a module over itself, the complex `[n] ↦ R ⊗ Ω(Δⁿ)` up to a total
quasi-isomorphism.

## Main definitions and results

* `DerivedGeometry.SemifreePair.unitForms R`: the inclusion of the cycles.
* `DerivedGeometry.SemifreePair.totalQuasiIsos_unitForms`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open SimplicialModuleTuple

namespace ModulePair

variable (S : SimplicialObject (ModulePair k))

/-- The alternating sums of the faces are exact on the elements of each degree of a simplicial dg
module over a simplicial algebra with a path of degree zero from `0` to `1`. -/
theorem exact_totalMap_degreeTerm (i : ℤ) (t : (S.obj (op ⦋1⦌)).alg.obj.carrier)
    (ht : t ∈ (S.obj (op ⦋1⦌)).alg.obj.deg 0)
    (h₀ : (algMap (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).hom.toAlgHom t = 0)
    (h₁ : (algMap (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).hom.toAlgHom t = 1) :
    Function.Exact (totalMap (degreeTerm S i) 0) (totalMap (degreeTerm S i) 0) := by
  let b {m : SimplexCategory} (α : m ⟶ ⦋1⦌) : (S.obj (op m)).alg.obj.carrier :=
    (algMap (S.map α.op)).hom.toAlgHom t
  have hb {m : SimplexCategory} (α : m ⟶ ⦋1⦌) : b α ∈ (S.obj (op m)).alg.obj.deg 0 :=
    (algMap (S.map α.op)).hom.map_mem ht
  have hbc {m m' : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ ⦋1⦌) :
      (algMap (S.map θ.op)).hom.toAlgHom (b α) = b (θ ≫ α) := by
    simp only [b, op_comp, S.map_comp]
    rfl
  have hbv (m : SimplexCategory) (v : ⦋0⦌ ⟶ ⦋1⦌) : b (toVertex m v) =
      (algMap (S.map (SimplexCategory.const m ⦋0⦌ 0).op)).hom.toAlgHom
        ((algMap (S.map v.op)).hom.toAlgHom t) := (hbc _ v).symm
  refine exact_totalMap_zero_of_operators (p := ⦋1⦌)
    (fun {m} α =>
      { toFun := fun x => ⟨b α • x.1, by simpa using (S.obj (op m)).module.smul_mem (hb α) x.2⟩
        map_add' := fun x y => Subtype.ext (smul_add (b α) x.1 y.1)
        map_smul' := fun r x => Subtype.ext ?_ })
    (fun θ α x => Subtype.ext ((DGModuleOver.Hom.apply_smul (S.map θ.op) (b α) x.1).trans
      (congrArg (fun c => (show (S.obj (op _)).alg.obj.carrier from c) •
        (show (S.obj (op _)).module.carrier from DGModuleOver.Hom.apply (S.map θ.op) x.1))
          (hbc θ α))))
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (fun m x => Subtype.ext ?_) (fun m x => Subtype.ext ?_)
  · have h : b α * r.1 = r.1 * b α := by simpa using (S.obj (op m)).alg.property (hb α) r.2.1
    change b α • r.1 • x.1 = r.1 • b α • x.1
    rw [smul_smul, h, mul_smul]
  · change b _ • x.1 = 0
    rw [hbv, h₀, map_zero, zero_smul]
  · change b _ • x.1 = x.1
    rw [hbv, h₁, map_one, one_smul]

end ModulePair

namespace SemifreePair

/-- Forms with values in an algebra contain a path of degree zero from `0` to `1`. -/
theorem exists_tensorForms_path (R : CommDGAlgCat.{u} k) :
    ∃ t ∈ ((tensorForms R).obj (op ⦋1⦌)).obj.deg 0,
      ((tensorForms R).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).hom.toAlgHom t = 0 ∧
        ((tensorForms R).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom.toAlgHom t = 1 := by
  let p : PolynomialForm k 1 :=
    algebraMap (MvPolynomial (Fin 1) k) _ (PolynomialForm.vertexCoordinate 1)
  let t := ((formsIncl R).app (op ⦋1⦌)).hom.toAlgHom p
  have ht (j : Fin 2) : ((tensorForms R).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).hom.toAlgHom t =
      ((formsIncl R).app (op ⦋0⦌)).hom.toAlgHom (algebraMap (MvPolynomial (Fin 0) k)
        (PolynomialForm k 0) (PolynomialForm.coordinateMap (fun _ => j)
          (PolynomialForm.vertexCoordinate 1))) :=
    (congrArg (fun f => f.hom.toAlgHom p)
      ((formsIncl R).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)).symm.trans
        (congrArg (fun q => ((formsIncl R).app (op ⦋0⦌)).hom.toAlgHom q)
          (PolynomialForm.pullback_algebraMap (k := k) (n := 0) (fun _ => j) _))
  refine ⟨t, ((formsIncl R).app (op ⦋1⦌)).hom.map_mem ?_, ?_, ?_⟩
  · have h : p ∈ PolynomialForm.deg k 1 0 := by
      simpa [PolynomialForm.coordinateMul_apply] using
        PolynomialForm.coordinateMul_mem_deg (k := k) (m := 1) 1 PolynomialForm.deg_one_mem
    exact h
  · rw [ht, PolynomialForm.coordinateMap_vertexCoordinate, Finset.filter_false_of_mem (by simp),
      Finset.sum_empty, map_zero]
    exact map_zero _
  · rw [ht, PolynomialForm.coordinateMap_vertexCoordinate, Finset.filter_true_of_mem (by simp),
      PolynomialForm.sum_vertexCoordinate, map_one]
    exact map_one _

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The forms with values in an algebra, as a complex over the cycles of degree zero. -/
noncomputable abbrev formsComplex : ModuleComplex (algebraRing (cycleAlgebra R.1)) :=
  ModulePair.degreeComplex (unitPair R).forms

/-- The forms with values in an algebra as elements of the free module of rank one. -/
noncomputable def toUnit (m : SimplexCategoryᵒᵖ) : ((tensorForms R.1).obj m).obj.carrier →+
    ((unitPair R).forms.obj m).module.carrier :=
  Finsupp.singleAddHom PUnit.unit

theorem toUnit_injective (m : SimplexCategoryᵒᵖ) : Function.Injective (toUnit R m) :=
  Finsupp.single_injective PUnit.unit

theorem toUnit_mem {m : SimplexCategoryᵒᵖ} {n : ℤ} {a : ((tensorForms R.1).obj m).obj.carrier}
    (ha : a ∈ ((tensorForms R.1).obj m).obj.deg n) :
    toUnit R m a ∈ ((unitPair R).forms.obj m).module.deg n :=
  SemifreeModule.single_mem _ ha (add_zero n)

/-- The differential of the forms with values in an algebra. -/
theorem d_toUnit (m : SimplexCategoryᵒᵖ) (a : ((tensorForms R.1).obj m).obj.carrier) :
    ((unitPair R).forms.obj m).module.d (toUnit R m a) =
      toUnit R m (((tensorForms R.1).obj m).obj.d a) := by
  let N := DGModule.levelMod (unitPair R).module m
  have key : ∀ i, N.differential i = 0 → SemifreeModule.extendD _ N.differential
      (Finsupp.single i a) = Finsupp.single i (((tensorForms R.1).obj m).obj.d a) := fun i h => by
    rw [SemifreeModule.extendD_single, h, smul_zero, add_zero]
  exact key PUnit.unit (Finsupp.mapRange_zero (hf := map_zero _))

/-- The elements of one degree of the forms with values in an algebra. -/
theorem exists_degreeValue_eq_toUnit {n : ℤ} {m : SimplexCategoryᵒᵖ}
    (z : ((formsComplex R).X n).obj m) : ∃ a ∈ ((tensorForms R.1).obj m).obj.deg n,
      ModulePair.degreeValue (unitPair R).forms n m z = toUnit R m a := by
  let x : PUnit.{u + 1} →₀ ((tensorForms R.1).obj m).obj.carrier :=
    ModulePair.degreeValue (unitPair R).forms n m z
  have hx : x PUnit.unit ∈ ((tensorForms R.1).obj m).obj.deg (n - 0) := z.2 PUnit.unit
  exact ⟨x PUnit.unit, by rwa [sub_zero] at hx, Finsupp.unique_single x⟩

/-- The inclusion of the cycles of degree zero of the forms with values in an algebra. -/
noncomputable def cyclesIncl :
    PresheafOfModules.unit (algebraRing (cycleAlgebra R.1) ⋙ forget₂ CommRingCat RingCat) ⟶
      (formsComplex R).X 0 :=
  (PresheafOfModules.unitHomEquiv ((formsComplex R).X 0)).symm (PresheafOfModules.sectionsMk
    (fun m => (⟨toUnit R m 1, toUnit_mem R SetLike.GradedOne.one_mem⟩ :
      (((unitPair R).forms.obj m).module.deg 0)))
    fun _ _ θ => Subtype.ext ((Finsupp.mapRange_single (hf := map_zero _)).trans
      (congrArg (Finsupp.single PUnit.unit)
        (map_one ((tensorForms R.1).map θ).hom.toAlgHom))))

/-- The cycles of degree zero, as elements of the complex. -/
theorem degreeValue_cyclesIncl (m : SimplexCategoryᵒᵖ)
    (r : CommDGAlgCat.zeroCycles ((tensorForms R.1).obj m)) :
    ModulePair.degreeValue (unitPair R).forms 0 m ((cyclesIncl R).app m r) = toUnit R m r.1 :=
  (Finsupp.smul_single r.1 PUnit.unit 1).trans (congrArg _ (mul_one r.1))

/-- The inclusion of the cycles of degree zero, as a map of complexes. -/
noncomputable def unitForms : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
    (PresheafOfModules.unit (algebraRing (cycleAlgebra R.1) ⋙ forget₂ CommRingCat RingCat)) ⟶
      formsComplex R :=
  HomologicalComplex.mkHomFromSingle (cyclesIncl R) fun j hj =>
    PresheafOfModules.hom_ext fun m => ModuleCat.hom_ext (LinearMap.ext fun r =>
      ModulePair.degreeValue_injective (unitPair R).forms j m
        ((ModulePair.degreeValue_d (unitPair R).forms m 0 j hj _).trans
          ((congrArg _ (degreeValue_cyclesIncl R m r)).trans ((d_toUnit R m _).trans
            ((congrArg _ r.2.2).trans (map_zero _))))))

variable [Algebra ℚ k]

/-- **The unit.**  The cycles of degree zero have the total homology of the forms. -/
theorem totalQuasiIsos_unitForms :
    totalQuasiIsos (algebraRing (cycleAlgebra R.1)) (unitForms R) := by
  have hd {n : ℤ} {m : SimplexCategoryᵒᵖ} {z : ((formsComplex R).X n).obj m}
      {a : ((tensorForms R.1).obj m).obj.carrier}
      (ha : ModulePair.degreeValue (unitPair R).forms n m z = toUnit R m a)
      (hz : ((formsComplex R).d n (n - 1)).app m z = 0) :
      ((tensorForms R.1).obj m).obj.d a = 0 := by
    have h := (ModulePair.degreeValue_d (unitPair R).forms m n (n - 1) (sub_add_cancel n 1)
      z).symm.trans ((congrArg _ hz).trans (map_zero _))
    rw [ha, d_toUnit] at h
    exact toUnit_injective R m (h.trans (map_zero _).symm)
  refine totalQuasiIsos_mkHomFromSingle (fun n m z hn hz => ?_) (fun n _ => ?_) _ _
    (fun m x y h => ?_) fun m z hz => ?_
  · obtain ⟨a, ha, e⟩ := exists_degreeValue_eq_toUnit R z
    obtain ⟨b, hb⟩ := exists_tensorForms_primitive_of_neg (S := R.1)
      (fun j hj a ha => by rwa [R.2.deg_eq_bot j hj, Submodule.mem_bot] at ha) m.unop n hn a ha
        (hd e hz)
    let c := decompose ((tensorForms R.1).obj m).obj.deg b (n + 1)
    have hc : ((tensorForms R.1).obj m).obj.d c = a := by
      rw [CommDGAlgCat.d_decompose, add_sub_cancel_right]
      exact (congrArg _ (congrArg (fun y => decompose _ y n) hb)).trans (decompose_of_mem_same _ ha)
    refine ⟨⟨toUnit R m c, toUnit_mem R c.2⟩, ModulePair.degreeValue_injective _ n m ?_⟩
    exact (ModulePair.degreeValue_d (unitPair R).forms m (n + 1) n rfl _).trans
      ((d_toUnit R m _).trans ((congrArg _ hc).trans e.symm))
  · obtain ⟨t, ht, h₀, h₁⟩ := exists_tensorForms_path R.1
    exact ModulePair.exact_totalMap_degreeTerm (unitPair R).forms n t ht h₀ h₁
  · exact Subtype.ext (toUnit_injective R m ((degreeValue_cyclesIncl R m x).symm.trans
      ((congrArg _ h).trans (degreeValue_cyclesIncl R m y))))
  · obtain ⟨a, ha, e⟩ := exists_degreeValue_eq_toUnit R z
    exact ⟨(⟨a, ha, hd e hz⟩ : CommDGAlgCat.zeroCycles _), ModulePair.degreeValue_injective _ 0 m
      ((degreeValue_cyclesIncl R m _).trans e.symm)⟩

end SemifreePair

end DerivedGeometry
