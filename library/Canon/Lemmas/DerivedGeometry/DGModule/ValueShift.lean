import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.Shift
import Canon.Lemmas.DerivedGeometry.DGModule.GeneratorValues

/-!
# The maps out of base changes of modules with zero differential as shifted values

For a generator of degree `n` of a module with zero differential a map gives a cycle of degree `n`,
and suspending it by `-n` gives a value of the module shifted by `-n`; pushing maps is the change
of values. The unit shifted by `n` is the case of one generator.

## Main definitions and results

* `DerivedGeometry.StrictModels.shiftValue`: the map to values at a generator.
* `DerivedGeometry.StrictModels.bijective_shiftValue`: the values are arbitrary.
* `DerivedGeometry.StrictModels.shiftValue_levelHom_comp`: precomposition with a strict map.
* `DerivedGeometry.StrictModels.shiftUnitValue`: the case of the shifted unit.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

theorem SemifreeModule.suspend_apply_apply {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    (M : SemifreeModule A) (n : ℤ) (x : M.basis →₀ A.carrier) (i : M.basis) :
    M.suspend n x i = Twist.twistPow A n (x i) := by
  simp [suspend]

namespace StrictModels

open DerivedGeometry.SemifreeModule (twistPow_map)
open DGModule (LevelHom levelMod levelAlg levelAlgMap mapSpace valueSpace valueOf homOfValue
  pullbackMap restrictLevel)

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k} (φ : R ⟶ S) (n : ℤ)
  {M : SemifreeModule R.obj} {d e : SimplexCategoryᵒᵖ}

/-- The base change of the shifted unit. -/
abbrev shiftedUnit : SemifreeModule S.obj :=
  ((SemifreeModule.unit R.obj).shift n).baseChange φ.hom

/-- The base change of the module shifted back. -/
abbrev shiftedTarget (M : SemifreeModule R.obj) : SemifreeModule S.obj :=
  (M.shift (-n)).baseChange φ.hom

/-- The suspension of the combinations at a level. -/
def levelSuspend (M : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) :
    (levelMod (M.baseChange φ.hom) d).toDGModule.carrier →+
      (levelMod (shiftedTarget φ n M) d).toDGModule.carrier :=
  (levelMod (M.baseChange φ.hom) d).suspend (-n)

/-- At a level the shift commutes with base change. -/
theorem differential_shiftedTarget (i : M.basis) :
    (levelMod (shiftedTarget φ n M) d).differential i =
      (levelMod (M.baseChange φ.hom) d).shiftDifferential (-n) i := by
  refine Finsupp.ext fun (j : M.basis) => ?_
  let χ := φ.hom ≫ ((constIncl S).app d).hom
  show χ.toAlgHom ((((-n).negOnePow : ℤ) • M.suspend (-n) (M.differential i)) j) =
    (((-n).negOnePow : ℤ) • (levelMod (M.baseChange φ.hom) d).suspend (-n)
      ((levelMod (M.baseChange φ.hom) d).differential i)) j
  rw [Finsupp.smul_apply, map_zsmul]
  refine (congrArg (fun z => ((-n).negOnePow : ℤ) • z) ?_).trans (Finsupp.smul_apply _ _ _).symm
  refine (congrArg χ.toAlgHom (M.suspend_apply_apply (-n) _ j)).trans ?_
  exact (twistPow_map χ (-n) _).trans
    ((levelMod (M.baseChange φ.hom) d).suspend_apply_apply (-n)
      ((levelMod (M.baseChange φ.hom) d).differential i) j).symm

theorem levelSuspend_mem {x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier}
    (hx : x ∈ (levelMod (M.baseChange φ.hom) d).toDGModule.deg n) :
    levelSuspend φ n M d x ∈ (levelMod (shiftedTarget φ n M) d).toDGModule.deg 0 := by
  have h := (levelMod (M.baseChange φ.hom) d).suspend_mem (-n) hx
  rwa [show n + -n = 0 by ring] at h

theorem levelSuspend_d (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    (levelMod (shiftedTarget φ n M) d).toDGModule.d (levelSuspend φ n M d x) =
      ((-n).negOnePow : ℤ) •
        levelSuspend φ n M d ((levelMod (M.baseChange φ.hom) d).toDGModule.d x) :=
  (congrArg (fun δ : M.basis → M.basis →₀ (levelAlg S d).carrier =>
      SemifreeModule.extendD (levelAlg S d) δ
        (show M.basis →₀ (levelAlg S d).carrier from levelSuspend φ n M d x))
    (funext (differential_shiftedTarget φ n))).trans
    ((levelMod (M.baseChange φ.hom) d).extendD_suspend (-n) x)

theorem levelSuspend_restrictLevel (θ : d ⟶ e)
    (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    levelSuspend φ n M e (restrictLevel θ (M.baseChange φ.hom) x) =
      restrictLevel θ (shiftedTarget φ n M) (levelSuspend φ n M d x) := by
  refine Finsupp.ext fun i => ?_
  refine ((levelMod (M.baseChange φ.hom) e).suspend_apply_apply (-n) _ i).trans ?_
  refine (twistPow_map (levelAlgMap S θ) (-n) _).symm.trans ?_
  exact congrArg (levelAlgMap S θ).toAlgHom
    ((levelMod (M.baseChange φ.hom) d).suspend_apply_apply (-n) _ i).symm

/-- Scalars of degree zero commute with the suspension. -/
theorem levelSuspend_smul {a : (levelAlg S d).carrier} (ha : a ∈ (levelAlg S d).deg 0)
    (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    levelSuspend φ n M d (a • x) = a • levelSuspend φ n M d x :=
  ((levelMod (M.baseChange φ.hom) d).suspend_smul (-n) a x).trans
    (congrArg (· • levelSuspend φ n M d x)
      ((Twist.twistPow_apply (-n) ha).trans (by
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul])))

section Generator

variable {X X' : SemifreeModule R.obj} (hX : ∀ l, X.differential l = 0) (i : X.basis)
  (hi : X.degree i = n)

include hX in
theorem baseChange_differential_eq_zero (l : (X.baseChange φ.hom).basis) :
    (X.baseChange φ.hom).differential l = 0 :=
  Finsupp.ext fun j : X.basis => (congrArg φ.hom.toAlgHom
    (congrArg (fun t : X.basis →₀ R.obj.carrier => t j) (hX l))).trans (map_zero _)

include hi in
theorem apply_levelGen_mem (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    g.toLinearMap ((levelMod (X.baseChange φ.hom) d).gen i).val ∈
      (levelMod (M.baseChange φ.hom) d).toDGModule.deg n :=
  hi ▸ g.map_mem ((levelMod (X.baseChange φ.hom) d).gen_mem i)

/-- A simplex of maps out of the base change, as a value at a generator. -/
def shiftValueHom (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    LevelHom (SemifreeModule.unit S.obj) (shiftedTarget φ n M) d :=
  homOfValue (levelSuspend φ n M d
      (g.toLinearMap ((levelMod (X.baseChange φ.hom) d).gen i).val))
    (levelSuspend_mem φ n (apply_levelGen_mem φ n i hi g))
    (by
      refine (levelSuspend_d φ n _).trans ?_
      refine (congrArg (fun x => ((-n).negOnePow : ℤ) • levelSuspend φ n M d x)
        (DGModule.d_apply_levelGen (X := X.baseChange φ.hom)
          (baseChange_differential_eq_zero φ hX) i g)).trans ?_
      rw [map_zero, smul_zero])

theorem valueOf_shiftValueHom (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    valueOf (shiftValueHom φ n hX i hi g) = levelSuspend φ n M d
      (g.toLinearMap ((levelMod (X.baseChange φ.hom) d).gen i).val) :=
  DGModule.valueOf_homOfValue _ _ _

theorem shiftValueHom_add (g g' : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    shiftValueHom φ n hX i hi (g + g') =
      shiftValueHom φ n hX i hi g + shiftValueHom φ n hX i hi g' :=
  DGModule.ext_of_valueOf ((valueOf_shiftValueHom φ n hX i hi _).trans
    ((map_add (levelSuspend φ n M d) _ _).trans (congrArg₂ (· + ·)
      (valueOf_shiftValueHom φ n hX i hi g).symm (valueOf_shiftValueHom φ n hX i hi g').symm)))

theorem shiftValueHom_pullbackMap (θ : d ⟶ e)
    (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    shiftValueHom φ n hX i hi (pullbackMap θ g) = pullbackMap θ (shiftValueHom φ n hX i hi g) :=
  DGModule.ext_of_valueOf (((valueOf_shiftValueHom φ n hX i hi _).trans
    ((congrArg (levelSuspend φ n M e) (DGModule.pullbackMap_gen θ g i)).trans
      (levelSuspend_restrictLevel φ n θ _))).trans
      ((DGModule.valueOf_pullbackMap θ _).trans
        (congrArg _ (valueOf_shiftValueHom φ n hX i hi g))).symm)

variable (M) in
/-- **The shifted values of maps at a generator of degree `n`.** -/
def shiftValue :
    mapSpace (X.baseChange φ.hom) (M.baseChange φ.hom) ⟶
      valueSpace ((M.shift (-n)).baseChange φ.hom) where
  app _ := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (shiftValueHom φ n hX i hi) (shiftValueHom_add φ n hX i hi))
  naturality _ _ θ := by
    ext g : 2
    exact shiftValueHom_pullbackMap φ n hX i hi θ g

/-- The value is the suspension of the image of the generator. -/
theorem valueOf_shiftValue (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    valueOf ((shiftValue φ n M hX i hi).app d g) = levelSuspend φ n M d
      (g.toLinearMap ((levelMod (X.baseChange φ.hom) d).gen i).val) :=
  valueOf_shiftValueHom φ n hX i hi g

/-- **With all generators of degree `n` the values determine the maps and are arbitrary.** -/
theorem bijective_shiftValue (hdeg : ∀ l, X.degree l = n) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (g : (mapSpace (X.baseChange φ.hom) (M.baseChange φ.hom)).obj d) l =>
      (shiftValue φ n M hX l (hdeg l)).app d g := by
  let N := levelMod (M.baseChange φ.hom) d
  let L := levelMod (X.baseChange φ.hom) d
  refine ⟨fun g g' h => L.hom_ext fun l => ?_, fun v => ?_⟩
  · have h' := congrArg (N.suspend (-n))
      ((valueOf_shiftValue φ n hX l (hdeg l) g).symm.trans
        ((congrArg valueOf (congrFun h l)).trans (valueOf_shiftValue φ n hX l (hdeg l) g')))
    exact (N.suspend_suspend (-n) _).symm.trans (h'.trans (N.suspend_suspend (-n) _))
  · let y : X.basis → N.toDGModule.carrier := fun l =>
      N.suspend (-n) (show M.basis →₀ _ from valueOf (v l))
    have hy : ∀ l, levelSuspend φ n M d (y l) = valueOf (v l) := fun l =>
      N.suspend_suspend (-n) _
    have hdeg' : ∀ l : X.basis, y l ∈ N.toDGModule.deg (X.degree l) := fun l (i : M.basis) => by
      show (show M.basis →₀ _ from y l) i ∈ (levelAlg S d).deg (X.degree l - M.degree i)
      refine (congrArg (· ∈ (levelAlg S d).deg (X.degree l - M.degree i))
        (N.suspend_apply_apply (-n) (show M.basis →₀ _ from valueOf (v l)) i)).mpr ?_
      rw [hdeg l, show n - M.degree i = 0 - (M.degree i + -n) by ring]
      exact Twist.twistPow_mem (-n) (DGModule.valueOf_mem (v l) i)
    have hd : ∀ l, N.toDGModule.d (y l) = 0 := fun l => by
      have h₀ := (levelSuspend_d φ n (y l)).symm.trans
        ((congrArg _ (hy l)).trans (DGModule.d_valueOf (v l)))
      have h₁ : N.suspend (-n) (N.toDGModule.d (y l)) = 0 :=
        ((-n).negOnePow.isUnit.smul_eq_zero).1 h₀
      exact (N.suspend_suspend (-n) _).symm.trans ((congrArg _ h₁).trans (map_zero _))
    refine ⟨L.lift y hdeg' (fun l => (hd l).trans ((congrArg _
        (DGModule.level_differential_eq_zero (X := X.baseChange φ.hom)
          (baseChange_differential_eq_zero φ hX) l)).trans
          (map_zero _)).symm), funext fun l => DGModule.ext_of_valueOf ?_⟩
    exact (valueOf_shiftValue φ n hX l (hdeg l) _).trans
      ((congrArg _ (L.lift_gen _ _ _ l)).trans (hy l))

variable (hX' : ∀ l, X'.differential l = 0) (i' : X'.basis) (hi' : X'.degree i' = n)

/-- **The value of a precomposite with a strict map** sending the generator to a combination of
generators of degree `n` with cycles of degree zero as coefficients. -/
theorem shiftValue_levelHom_comp {J : Type*} [Fintype J]
    (g₀ : (X'.baseChange φ.hom).toDGModule ⟶ (X.baseChange φ.hom).toDGModule) (σ : J → X.basis)
    (hσ : ∀ j, X.degree (σ j) = n) (z : J → S.obj.carrier) (hz : ∀ j, z j ∈ S.obj.deg 0)
    (hdz : ∀ j, S.obj.d (z j) = 0)
    (h : g₀.toLinearMap ((X'.baseChange φ.hom).gen i').val = ∑ j, Finsupp.single (σ j) (z j))
    (g : LevelHom (X.baseChange φ.hom) (M.baseChange φ.hom) d) :
    (shiftValue φ n M hX' i' hi').app d (DGModule.levelHom g₀ d ≫ g) =
      ∑ j, (DGModule.valueScalar (shiftedTarget φ n M) (z j) (hz j) (hdz j)).app d
        ((shiftValue φ n M hX (σ j) (hσ j)).app d g) := by
  refine DGModule.ext_of_valueOf ((valueOf_shiftValue φ n hX' i' hi' _).trans ?_)
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk'
    (fun v : LevelHom (SemifreeModule.unit S.obj) (shiftedTarget φ n M) d => valueOf v)
    fun _ _ => rfl) _ _).symm
  refine (congrArg (fun x => levelSuspend φ n M d (g.toLinearMap x))
    ((DGModule.levelHom_gen g₀ i').trans ((congrArg
      ((X.baseChange φ.hom).toBaseChange ((constIncl S).app d).hom) h).trans
        (map_sum _ _ _)))).trans ?_
  refine (congrArg _ (map_sum g.toLinearMap _ _)).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_))
  refine Eq.trans ?_ ((DGModule.valueOf_valueScalar (z j) (hz j) (hdz j) _).trans
    (congrArg _ (valueOf_shiftValue φ n hX (σ j) (hσ j) g))).symm
  refine (congrArg (levelSuspend φ n M d) ?_).trans
    (levelSuspend_smul φ n (((constIncl S).app d).hom.map_mem (hz j)) _)
  refine (congrArg g.toLinearMap ?_).trans (g.toLinearMap.map_smul _ _)
  exact (Finsupp.mapRange_single (hf := map_zero _)).trans
    (((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single (σ j)) (mul_one _))).symm)

end Generator

/-- Pushing maps is the change of their shifted values. -/
theorem pushMapSpace_shiftValue {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {φ : R ⟶ S.1} {ψ : R ⟶ T.1} (n : ℤ) {X : SemifreeModule R.obj}
    (hX : ∀ l, X.differential l = 0) (i : X.basis) (hi : X.degree i = n) (f : S.1 ⟶ T.1)
    (hf : φ ≫ f = ψ) :
    pushMapSpace X M f hf ≫ shiftValue ψ n M hX i hi =
      shiftValue φ n M hX i hi ≫ DGModule.valueChange (M.shift (-n)) f hf := by
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine DGModule.ext_of_valueOf ((valueOf_shiftValue ψ n hX i hi _).trans ?_)
  refine Eq.trans ?_ ((DGModule.valueOf_valueChange (M.shift (-n)) f hf _).trans
    (congrArg (DGModule.changeLevel (M.shift (-n)) f d)
      (valueOf_shiftValue φ n hX i hi g))).symm
  refine (congrArg (levelSuspend ψ n M d) (pushLevelHom_gen f hf g i)).trans ?_
  refine Finsupp.ext fun l => ?_
  refine ((levelMod (M.baseChange ψ.hom) d).suspend_apply_apply (-n) _ l).trans ?_
  refine (twistPow_map (formsMap f d).hom (-n) _).symm.trans ?_
  exact congrArg (formsMap f d).hom.toAlgHom
    ((levelMod (M.baseChange φ.hom) d).suspend_apply_apply (-n) _ l).symm

/-- The shift of the unit has zero differential. -/
theorem differential_unit_shift (l : (SemifreeModule.unit R.obj).basis) :
    ((SemifreeModule.unit R.obj).shift n).differential l = 0 :=
  (congrArg _ (map_zero _)).trans (smul_zero _)

/-- The generator of a level of the base change of the shifted unit. -/
abbrev shiftUnitGen (d : SimplexCategoryᵒᵖ) : (levelMod (shiftedUnit φ n) d).toDGModule.carrier :=
  ((levelMod (shiftedUnit φ n) d).gen PUnit.unit).val

variable (M) in
/-- Maps out of the base change of the shifted unit are values of the module shifted back. -/
def shiftUnitValue :
    mapSpace (((SemifreeModule.unit R.obj).shift n).baseChange φ.hom) (M.baseChange φ.hom) ⟶
      valueSpace ((M.shift (-n)).baseChange φ.hom) :=
  shiftValue φ n M (X := (SemifreeModule.unit R.obj).shift n)
    (differential_unit_shift n) PUnit.unit (zero_add n)

/-- The value is the suspension of the image of the generator. -/
theorem valueOf_shiftUnitValue (g : LevelHom (shiftedUnit φ n) (M.baseChange φ.hom) d) :
    valueOf ((shiftUnitValue φ n M).app d g) =
      levelSuspend φ n M d (g.toLinearMap (shiftUnitGen φ n d)) :=
  valueOf_shiftValue φ n (X := (SemifreeModule.unit R.obj).shift n)
    (differential_unit_shift n) PUnit.unit (zero_add n) g

theorem bijective_shiftUnitValue (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((shiftUnitValue φ n M).app d) :=
  (Function.Bijective.of_comp_iff'
    (f := fun v (_ : ((SemifreeModule.unit R.obj).shift n).basis) => v)
    ⟨fun _ _ e => congrFun e PUnit.unit, fun w => ⟨w PUnit.unit, funext fun _ => rfl⟩⟩ _).1
    (bijective_shiftValue φ n (X := (SemifreeModule.unit R.obj).shift n)
      (differential_unit_shift n) (fun _ => zero_add n) d)

/-- Pushing maps out of the shifted unit is the change of values. -/
theorem pushMapSpace_shiftUnitValue {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {φ : R ⟶ S.1} {ψ : R ⟶ T.1} (n : ℤ) (f : S.1 ⟶ T.1) (hf : φ ≫ f = ψ) :
    pushMapSpace ((SemifreeModule.unit R.obj).shift n) M f hf ≫ shiftUnitValue ψ n M =
      shiftUnitValue φ n M ≫ DGModule.valueChange (M.shift (-n)) f hf :=
  pushMapSpace_shiftValue n (X := (SemifreeModule.unit R.obj).shift n)
    (differential_unit_shift n) PUnit.unit (zero_add n) f hf

end StrictModels

end DerivedGeometry

end
