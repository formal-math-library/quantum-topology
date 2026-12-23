import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZeroBasis
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping

/-!
# Spaces of values of semifree modules

The space of values of a semifree module is the space of maps out of the free module of rank one:
its simplices are the cycles of degree zero with coefficients in forms.  Natural additive maps of
the levels act on it.  Examples are the base change along a map of algebras, multiplication by a
cycle of degree zero and, along an extension free on cycles of degree zero, the coefficients.

## Main definitions

* `DerivedGeometry.DGModule.valueSpace M`: the simplicial abelian group of values.
* `DerivedGeometry.DGModule.valuePush φ M`: the base change of values.
* `DerivedGeometry.DGModule.valueChange`: the map along a map of algebras under the ground one.
* `DerivedGeometry.DGModule.valueScalar a`: multiplication by a cycle of degree zero.
* `DerivedGeometry.DGModule.valueCoefficient`: the coefficient maps.
-/

universe u w

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

/-- A map of algebras applied to the coefficients commutes with differentials that it respects. -/
theorem SemifreeModule.mapRange_extendD {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k}
    (χ : A ⟶ B) {J : Type u} {δ : J → (J →₀ A.carrier)} {δ' : J → (J →₀ B.carrier)}
    (h : ∀ l j, δ' l j = χ.toAlgHom (δ l j)) (x : J →₀ A.carrier) :
    (SemifreeModule.extendD A δ x).mapRange χ.toAlgHom (map_zero _) =
      SemifreeModule.extendD B δ' (x.mapRange χ.toAlgHom (map_zero _)) := by
  refine (SemifreeModule.extendD_mapRange χ δ x).symm.trans ?_
  exact congrArg (fun δ'' => SemifreeModule.extendD B δ'' (x.mapRange χ.toAlgHom (map_zero _)))
    (funext fun l => Finsupp.ext fun j => (h l j).symm)

namespace DGModule

variable {k : Type u} [CommRing k] {R S S' : CommDGAlgCat.{u} k}

/-- The simplicial abelian group of values of a module. -/
abbrev valueSpace (M : SemifreeModule R.obj) : SimplicialObject AddCommGrpCat.{u} :=
  mapSpace (SemifreeModule.unit R.obj) M

variable {M : SemifreeModule R.obj} {N : SemifreeModule S.obj} {d e : SimplexCategoryᵒᵖ}

/-- The element of a simplex of values. -/
abbrev valueOf (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    (levelMod M d).toDGModule.carrier :=
  g.toLinearMap ((levelMod (SemifreeModule.unit R.obj) d).gen PUnit.unit).val

theorem valueOf_mem (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf g ∈ (levelMod M d).toDGModule.deg 0 :=
  g.map_mem ((levelMod (SemifreeModule.unit R.obj) d).gen_mem PUnit.unit)

theorem level_unit_differential (d : SimplexCategoryᵒᵖ)
    (i : (levelMod (SemifreeModule.unit R.obj) d).basis) :
    (levelMod (SemifreeModule.unit R.obj) d).differential i = 0 :=
  Finsupp.ext fun _ => map_zero ((constIncl R).app d).hom.toAlgHom

theorem d_valueOf (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    (levelMod M d).toDGModule.d (valueOf g) = 0 := by
  refine ((levelMod (SemifreeModule.unit R.obj) d).d_apply_gen g PUnit.unit).trans ?_
  exact (congrArg _ (level_unit_differential d _)).trans (map_zero _)

/-- A simplex of values is known by its element. -/
theorem ext_of_valueOf {g g' : LevelHom (SemifreeModule.unit R.obj) M d}
    (h : valueOf g = valueOf g') : g = g' :=
  (levelMod (SemifreeModule.unit R.obj) d).hom_ext fun _ => h

/-- The simplex with a given cycle of degree zero as its element. -/
def homOfValue (x : (levelMod M d).toDGModule.carrier)
    (hx : x ∈ (levelMod M d).toDGModule.deg 0) (hdx : (levelMod M d).toDGModule.d x = 0) :
    LevelHom (SemifreeModule.unit R.obj) M d :=
  (levelMod (SemifreeModule.unit R.obj) d).lift (fun _ => x) (fun _ => hx) fun _ =>
    hdx.trans ((congrArg _ (level_unit_differential d _)).trans (map_zero _)).symm

@[simp]
theorem valueOf_homOfValue (x : (levelMod M d).toDGModule.carrier)
    (hx : x ∈ (levelMod M d).toDGModule.deg 0) (hdx : (levelMod M d).toDGModule.d x = 0) :
    valueOf (homOfValue x hx hdx) = x :=
  (levelMod (SemifreeModule.unit R.obj) d).lift_gen _ _ _ PUnit.unit

theorem valueOf_pullbackMap (f : d ⟶ e) (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf (pullbackMap f g) = restrictLevel f M (valueOf g) :=
  pullbackMap_gen f g PUnit.unit

theorem valueOf_map (f : d ⟶ e) (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf ((valueSpace M).map f g) = restrictLevel f M (valueOf g) :=
  valueOf_pullbackMap f g

section Transform

variable (F : ∀ d, (levelMod M d).toDGModule.carrier →+ (levelMod N d).toDGModule.carrier)
  (hmem : ∀ d {x}, x ∈ (levelMod M d).toDGModule.deg 0 → F d x ∈ (levelMod N d).toDGModule.deg 0)
  (hd : ∀ d x, F d ((levelMod M d).toDGModule.d x) = (levelMod N d).toDGModule.d (F d x))
  (hnat : ∀ {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) x,
    F e (restrictLevel f M x) = restrictLevel f N (F d x))

include hmem hd in
/-- The image of a simplex of values. -/
def transformValue (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    LevelHom (SemifreeModule.unit S.obj) N d :=
  homOfValue (F d (valueOf g)) (hmem d (valueOf_mem g))
    ((hd d _).symm.trans ((congrArg (F d) (d_valueOf g)).trans (map_zero _)))

theorem valueOf_transformValue (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf (transformValue F hmem hd g) = F d (valueOf g) :=
  valueOf_homOfValue _ _ _

theorem transformValue_add (g g' : LevelHom (SemifreeModule.unit R.obj) M d) :
    transformValue F hmem hd (g + g') = transformValue F hmem hd g + transformValue F hmem hd g' :=
  ext_of_valueOf ((valueOf_transformValue F hmem hd _).trans ((map_add (F d) _ _).trans
    (congrArg₂ (· + ·) (valueOf_transformValue F hmem hd g).symm
      (valueOf_transformValue F hmem hd g').symm)))

include hnat in
theorem transformValue_pullbackMap (f : d ⟶ e) (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    transformValue F hmem hd (pullbackMap f g) = pullbackMap f (transformValue F hmem hd g) :=
  ext_of_valueOf (((valueOf_transformValue F hmem hd _).trans
    (congrArg (F e) (valueOf_pullbackMap f g))).trans ((hnat f _).trans
      ((valueOf_pullbackMap f _).trans
        (congrArg (restrictLevel f N) (valueOf_transformValue F hmem hd g))).symm))

/-- Natural additive chain maps of the levels act on values. -/
def valueTransform : valueSpace M ⟶ valueSpace N where
  app d := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (transformValue F hmem hd (d := d)) (transformValue_add F hmem hd))
  naturality {d e} f := by
    ext g : 2
    exact transformValue_pullbackMap F hmem hd hnat f g

theorem valueOf_valueTransform (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf ((valueTransform F hmem hd hnat).app d g) = F d (valueOf g) :=
  valueOf_transformValue F hmem hd g

end Transform

section Push

variable (φ : R ⟶ S)

theorem formsHom_naturality (f : d ⟶ e) (a : (levelAlg R d).carrier) :
    ((tensorFormsHom φ).app e).hom.toAlgHom ((levelAlgMap R f).toAlgHom a) =
      (levelAlgMap S f).toAlgHom (((tensorFormsHom φ).app d).hom.toAlgHom a) :=
  congrArg (fun t : (tensorForms R).obj d ⟶ (tensorForms S).obj e => t.hom.toAlgHom a)
    ((tensorFormsHom φ).naturality f)

theorem formsHom_constIncl (d : SimplexCategoryᵒᵖ) (a : R.obj.carrier) :
    ((tensorFormsHom φ).app d).hom.toAlgHom (((constIncl R).app d).hom.toAlgHom a) =
      ((constIncl S).app d).hom.toAlgHom (φ.hom.toAlgHom a) :=
  congrArg (fun t : R ⟶ (tensorForms S).obj d => t.hom.toAlgHom a)
    (CommDGAlgCat.tensorLeft_tensorMap φ (𝟙 _))

variable (M) in
/-- The base change of the elements of a level. -/
def pushLevel (d : SimplexCategoryᵒᵖ) :
    (levelMod M d).toDGModule.carrier →+ (levelMod (M.baseChange φ.hom) d).toDGModule.carrier :=
  (levelMod M d).toBaseChange ((tensorFormsHom φ).app d).hom

theorem pushLevel_d (d : SimplexCategoryᵒᵖ) (x : (levelMod M d).toDGModule.carrier) :
    pushLevel M φ d ((levelMod M d).toDGModule.d x) =
      (levelMod (M.baseChange φ.hom) d).toDGModule.d (pushLevel M φ d x) :=
  SemifreeModule.mapRange_extendD ((tensorFormsHom φ).app d).hom
    (fun l j => (formsHom_constIncl φ d (M.differential l j)).symm) x

theorem pushLevel_mem (d : SimplexCategoryᵒᵖ) {x : (levelMod M d).toDGModule.carrier}
    (hx : x ∈ (levelMod M d).toDGModule.deg 0) :
    pushLevel M φ d x ∈ (levelMod (M.baseChange φ.hom) d).toDGModule.deg 0 :=
  (levelMod M d).toBaseChange_mem ((tensorFormsHom φ).app d).hom hx

theorem pushLevel_natural {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (levelMod M d).toDGModule.carrier) :
    pushLevel M φ e (restrictLevel θ M x) =
      restrictLevel θ (M.baseChange φ.hom) (pushLevel M φ d x) :=
  Finsupp.ext fun i => formsHom_naturality φ θ ((show M.basis →₀ _ from x) i)

variable (M) in
/-- The base change of values along a map of algebras. -/
def valuePush : valueSpace M ⟶ valueSpace (M.baseChange φ.hom) :=
  valueTransform (pushLevel M φ) (fun d {_} hx => pushLevel_mem φ d hx) (pushLevel_d φ)
    (pushLevel_natural φ)

theorem valueOf_valuePush (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf ((valuePush M φ).app d g) = pushLevel M φ d (valueOf g) := by
  exact valueOf_valueTransform (pushLevel M φ) (fun d {_} hx => pushLevel_mem φ d hx)
    (pushLevel_d φ) (pushLevel_natural φ) g

end Push

section Change

variable (M) {f : R ⟶ S} {f' : R ⟶ S'} (χ : S ⟶ S') (h : f ≫ χ = f')

/-- The elements of a level changed along a map of algebras under `R`. -/
def changeLevel (d : SimplexCategoryᵒᵖ) :
    (levelMod (M.baseChange f.hom) d).toDGModule.carrier →+
      (levelMod (M.baseChange f'.hom) d).toDGModule.carrier :=
  (levelMod (M.baseChange f.hom) d).toBaseChange ((tensorFormsHom χ).app d).hom

theorem changeLevel_mem (d : SimplexCategoryᵒᵖ)
    {x : (levelMod (M.baseChange f.hom) d).toDGModule.carrier}
    (hx : x ∈ (levelMod (M.baseChange f.hom) d).toDGModule.deg 0) :
    changeLevel (f' := f') M χ d x ∈ (levelMod (M.baseChange f'.hom) d).toDGModule.deg 0 :=
  fun i => (levelMod (M.baseChange f.hom) d).toBaseChange_mem ((tensorFormsHom χ).app d).hom hx i

include h in
theorem changeLevel_d (d : SimplexCategoryᵒᵖ)
    (x : (levelMod (M.baseChange f.hom) d).toDGModule.carrier) :
    changeLevel (f' := f') M χ d ((levelMod (M.baseChange f.hom) d).toDGModule.d x) =
      (levelMod (M.baseChange f'.hom) d).toDGModule.d (changeLevel M χ d x) :=
  SemifreeModule.mapRange_extendD ((tensorFormsHom χ).app d).hom (fun l j =>
    ((formsHom_constIncl χ d (f.hom.toAlgHom (M.differential l j))).trans
      (congrArg ((constIncl S').app d).hom.toAlgHom
        (congrArg (fun t : R ⟶ S' => t.hom.toAlgHom (M.differential l j)) h))).symm) x

theorem changeLevel_natural {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (levelMod (M.baseChange f.hom) d).toDGModule.carrier) :
    changeLevel (f' := f') M χ e (restrictLevel θ (M.baseChange f.hom) x) =
      restrictLevel θ (M.baseChange f'.hom) (changeLevel M χ d x) :=
  Finsupp.ext fun i => formsHom_naturality χ θ ((show M.basis →₀ _ from x) i)

/-- The map of values along a map of algebras under `R`. -/
def valueChange : valueSpace (M.baseChange f.hom) ⟶ valueSpace (M.baseChange f'.hom) :=
  valueTransform (changeLevel M χ) (fun d {_} hx => changeLevel_mem M χ d hx)
    (changeLevel_d M χ h) (changeLevel_natural M χ)

theorem valueOf_valueChange
    (g : LevelHom (SemifreeModule.unit S.obj) (M.baseChange f.hom) d) :
    valueOf ((valueChange M χ h).app d g) = changeLevel M χ d (valueOf g) := by
  exact valueOf_valueTransform (changeLevel M χ) (fun d {_} hx => changeLevel_mem M χ d hx)
    (changeLevel_d M χ h) (changeLevel_natural M χ) g

/-- Base change and then change is base change. -/
theorem valuePush_valueChange : valuePush M f ≫ valueChange M χ h = valuePush M f' := by
  subst h
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine ext_of_valueOf ((valueOf_valueChange M χ rfl _).trans ?_)
  refine Eq.trans ?_ (valueOf_valuePush (f ≫ χ) g).symm
  refine (congrArg (changeLevel M χ d) (valueOf_valuePush f g)).trans ?_
  refine Finsupp.ext fun i => ?_
  exact congrArg (fun t : (tensorForms R).obj d ⟶ (tensorForms S').obj d =>
      t.hom.toAlgHom ((show M.basis →₀ _ from valueOf g) i))
    ((CommDGAlgCat.tensorMap_comp f (𝟙 _) χ (𝟙 _)).symm.trans
      (congrArg (CommDGAlgCat.tensorMap (f ≫ χ)) (Category.id_comp _)))

end Change

section Scalar

variable (a : R.obj.carrier) (ha : a ∈ R.obj.deg 0) (hda : R.obj.d a = 0)

variable (M) in
/-- Multiplication of the elements of a level by a constant. -/
def scalarLevel (d : SimplexCategoryᵒᵖ) :
    (levelMod M d).toDGModule.carrier →+ (levelMod M d).toDGModule.carrier :=
  DistribSMul.toAddMonoidHom _ (((constIncl R).app d).hom.toAlgHom a)

theorem scalarLevel_apply (d : SimplexCategoryᵒᵖ) (x : (levelMod M d).toDGModule.carrier) :
    scalarLevel M a d x = ((constIncl R).app d).hom.toAlgHom a • x :=
  rfl

include ha in
theorem scalarLevel_mem (d : SimplexCategoryᵒᵖ) {x : (levelMod M d).toDGModule.carrier}
    (hx : x ∈ (levelMod M d).toDGModule.deg 0) :
    scalarLevel M a d x ∈ (levelMod M d).toDGModule.deg 0 := by
  have h := (levelMod M d).toDGModule.smul_mem (((constIncl R).app d).hom.map_mem ha) hx
  rwa [zero_add] at h

include ha hda in
theorem scalarLevel_d (d : SimplexCategoryᵒᵖ) (x : (levelMod M d).toDGModule.carrier) :
    scalarLevel M a d ((levelMod M d).toDGModule.d x) =
      (levelMod M d).toDGModule.d (scalarLevel M a d x) := by
  have hd0 : (levelAlg R d).d (((constIncl R).app d).hom.toAlgHom a) = 0 :=
    ((((constIncl R).app d).hom.map_d a).symm.trans
      (congrArg ((constIncl R).app d).hom.toAlgHom hda)).trans (map_zero _)
  rw [scalarLevel_apply, scalarLevel_apply, (levelMod M d).toDGModule.d_smul_twist, hd0,
    Twist.twist_apply (((constIncl R).app d).hom.map_mem ha), zero_smul, zero_add,
    Int.negOnePow_zero, Units.val_one, one_smul]

theorem scalarLevel_natural {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (levelMod M d).toDGModule.carrier) :
    scalarLevel M a e (restrictLevel θ M x) = restrictLevel θ M (scalarLevel M a d x) :=
  (((levelMod M d).toBaseChange_smul (levelAlgMap R θ) _ x).trans
    (congrArg (· • restrictLevel θ M x)
      (congrArg (fun t : R.obj ⟶ levelAlg R e => t.toAlgHom a) (constIncl_levelAlgMap θ)))).symm

variable (M) in
/-- Multiplication of values by a cycle of degree zero. -/
def valueScalar : valueSpace M ⟶ valueSpace M :=
  valueTransform (scalarLevel M a) (fun d {_} hx => scalarLevel_mem a ha d hx)
    (scalarLevel_d a ha hda) (scalarLevel_natural a)

theorem valueOf_valueScalar (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    valueOf ((valueScalar M a ha hda).app d g) =
      ((constIncl R).app d).hom.toAlgHom a • valueOf g := by
  exact valueOf_valueTransform (scalarLevel M a) (fun d {_} hx => scalarLevel_mem a ha d hx)
    (scalarLevel_d a ha hda) (scalarLevel_natural a) g

end Scalar

section Coefficient

variable (M) {f : R ⟶ S} {f' : R ⟶ S'} {incl : S ⟶ S'} {ι : Type w} [Fintype ι] [DecidableEq ι]
  (c : DegreeZeroBasis incl.hom ι) (h : f ≫ incl = f')

/-- The basis on a level. -/
abbrev levelBasis (d : SimplexCategoryᵒᵖ) :
    DegreeZeroBasis ((tensorFormsHom incl).app d).hom ι :=
  c.tensor ((polynomialForms k).obj d)

/-- The coefficient of the elements of a level. -/
def coefficientLevel (i : ι) (d : SimplexCategoryᵒᵖ) :
    (levelMod (M.baseChange f'.hom) d).toDGModule.carrier →+
      (levelMod (M.baseChange f.hom) d).toDGModule.carrier :=
  (levelBasis c d).coefficient (η := f.hom) (α := ((constIncl S).app d).hom) M i

include h in
theorem levelSquare (d : SimplexCategoryᵒᵖ) :
    f.hom ≫ ((constIncl S).app d).hom ≫ ((tensorFormsHom incl).app d).hom =
      f'.hom ≫ ((constIncl S').app d).hom := by
  subst h
  exact congrArg (fun t : R ⟶ (tensorForms S').obj d => t.hom)
    ((congrArg (f ≫ ·) (CommDGAlgCat.tensorLeft_tensorMap incl (𝟙 _))).trans
      (Category.assoc _ _ _).symm)

theorem coefficient_natural {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (i : ι)
    (y : (levelAlg S' d).carrier) :
    (levelBasis c e).coeff i ((levelAlgMap S' θ).toAlgHom y) =
      (levelAlgMap S θ).toAlgHom ((levelBasis c d).coeff i y) := by
  change CommDGAlgCat.TensorCarrier S' ((polynomialForms k).obj d) at y
  change DegreeZeroBasis.tensorFirst _ (c.coeff i)
      (CommDGAlgCat.tensorMapLinear (𝟙 S') ((polynomialForms k).map θ) y) =
    CommDGAlgCat.tensorMapLinear (𝟙 S) ((polynomialForms k).map θ)
      (DegreeZeroBasis.tensorFirst _ (c.coeff i) y)
  induction y using CommDGAlgCat.tensor_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h p q y w hy hw => rfl

theorem coefficientLevel_mem (i : ι) (d : SimplexCategoryᵒᵖ)
    {x : (levelMod (M.baseChange f'.hom) d).toDGModule.carrier}
    (hx : x ∈ (levelMod (M.baseChange f'.hom) d).toDGModule.deg 0) :
    coefficientLevel (f := f) M c i d x ∈ (levelMod (M.baseChange f.hom) d).toDGModule.deg 0 :=
  (levelBasis c d).coefficient_mem i hx

include h in
theorem coefficientLevel_d (i : ι) (d : SimplexCategoryᵒᵖ)
    (x : (levelMod (M.baseChange f'.hom) d).toDGModule.carrier) :
    coefficientLevel (f := f) M c i d ((levelMod (M.baseChange f'.hom) d).toDGModule.d x) =
      (levelMod (M.baseChange f.hom) d).toDGModule.d (coefficientLevel M c i d x) :=
  (levelBasis c d).coefficient_d (levelSquare h d) i x

theorem coefficientLevel_natural (i : ι) {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (levelMod (M.baseChange f'.hom) d).toDGModule.carrier) :
    coefficientLevel (f := f) M c i e (restrictLevel θ (M.baseChange f'.hom) x) =
      restrictLevel θ (M.baseChange f.hom) (coefficientLevel M c i d x) :=
  Finsupp.ext fun l => coefficient_natural c θ i ((show M.basis →₀ _ from x) l)

/-- The coefficient map of values along an extension free on cycles of degree zero. -/
def valueCoefficient (i : ι) :
    valueSpace (M.baseChange f'.hom) ⟶ valueSpace (M.baseChange f.hom) :=
  valueTransform (coefficientLevel M c i) (fun d {_} hx => coefficientLevel_mem M c i d hx)
    (coefficientLevel_d M c h i) (coefficientLevel_natural M c i)

theorem valueOf_valueCoefficient (i : ι)
    (g : LevelHom (SemifreeModule.unit S'.obj) (M.baseChange f'.hom) d) :
    valueOf ((valueCoefficient M c h i).app d g) = coefficientLevel M c i d (valueOf g) := by
  exact valueOf_valueTransform (coefficientLevel M c i)
    (fun d {_} hx => coefficientLevel_mem M c i d hx)
    (coefficientLevel_d M c h i) (coefficientLevel_natural M c i) g

/-- **Coefficients determine values and are arbitrary.** -/
theorem bijective_valueCoefficient (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (g : (valueSpace (M.baseChange f'.hom)).obj d) i =>
      (valueCoefficient M c h i).app d g := by
  let b := levelBasis c d
  have hext : ∀ x y : (levelMod (M.baseChange f'.hom) d).toDGModule.carrier,
      (∀ i, coefficientLevel (f := f) M c i d x = coefficientLevel M c i d y) → x = y :=
    fun x y hxy => by
      refine (b.sum_extension (η := f.hom) (α := ((constIncl S).app d).hom) x).symm.trans ?_
      refine Eq.trans ?_ (b.sum_extension (η := f.hom) (α := ((constIncl S).app d).hom) y)
      exact Finset.sum_congr rfl fun i _ => congrArg
        (fun t => b.elem i • DegreeZeroBasis.extension (η := f.hom)
          (α := ((constIncl S).app d).hom) (θ := f'.hom) (β := ((constIncl S').app d).hom)
          ((tensorFormsHom incl).app d).hom M t) (hxy i)
  refine ⟨fun g g' hg => ext_of_valueOf (hext _ _ fun i => ?_), fun v => ?_⟩
  · exact ((valueOf_valueCoefficient M c h i g).symm.trans
      (congrArg valueOf (congrFun hg i))).trans (valueOf_valueCoefficient M c h i g')
  · let x : (levelMod (M.baseChange f'.hom) d).toDGModule.carrier :=
      ∑ j, b.elem j • DegreeZeroBasis.extension (θ := f'.hom)
        (β := ((constIncl S').app d).hom) ((tensorFormsHom incl).app d).hom M (valueOf (v j))
    have hx : x ∈ (levelMod (M.baseChange f'.hom) d).toDGModule.deg 0 := sum_mem fun j _ => by
      have h' := (levelMod (M.baseChange f'.hom) d).toDGModule.smul_mem (b.elem_mem j)
        (DegreeZeroBasis.extension_mem (φ' := ((tensorFormsHom incl).app d).hom)
          (θ := f'.hom) (β := ((constIncl S').app d).hom) (valueOf_mem (v j)))
      rwa [zero_add] at h'
    have hdx : (levelMod (M.baseChange f'.hom) d).toDGModule.d x = 0 := by
      refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
      rw [(levelMod (M.baseChange f'.hom) d).toDGModule.d_smul_twist, b.d_elem, zero_smul,
        zero_add]
      refine (congrArg (Twist.twist _ (b.elem j) • ·)
        ((DegreeZeroBasis.extension_d (levelSquare h d) (valueOf (v j))).symm.trans
          ((congrArg _ (d_valueOf (v j))).trans (map_zero _)))).trans (smul_zero _)
    refine ⟨homOfValue x hx hdx, funext fun i => ext_of_valueOf ?_⟩
    refine (valueOf_valueCoefficient M c h i _).trans ?_
    rw [valueOf_homOfValue]
    refine (map_sum ((levelBasis c d).coefficient M i) _ _).trans ?_
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · have := b.coefficient_extension (θ := f'.hom) (β := ((constIncl S').app d).hom) i j 1
        (valueOf (v j))
      rwa [map_one, one_mul, if_neg hj.symm] at this
    · have := b.coefficient_extension (θ := f'.hom) (β := ((constIncl S').app d).hom) i i 1
        (valueOf (v i))
      rwa [map_one, one_mul, if_pos rfl, one_smul] at this

/-- The coefficient of a multiple of a basis element times a pushed value. -/
theorem valueCoefficient_scalar (a : S.obj.carrier) (ha : a ∈ S.obj.deg 0)
    (hda : S.obj.d a = 0) (i j : ι) {t : S'.obj.carrier} (ht : t ∈ S'.obj.deg 0)
    (hdt : S'.obj.d t = 0) (e : t = incl.hom.toAlgHom a * c.elem j)
    (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    (valueCoefficient M c h i).app d
        ((valueScalar (M.baseChange f'.hom) t ht hdt).app d ((valuePush M f').app d g)) =
      if i = j then (valueScalar (M.baseChange f.hom) a ha hda).app d ((valuePush M f).app d g)
        else 0 := by
  subst e h
  refine ext_of_valueOf ((valueOf_valueCoefficient M c rfl i _).trans ?_)
  refine (congrArg (coefficientLevel M c i d) ((valueOf_valueScalar _ ht hdt _).trans
    (congrArg (_ • ·) (valueOf_valuePush (f ≫ incl) g)))).trans ?_
  have hsc : ((constIncl S').app d).hom.toAlgHom (incl.hom.toAlgHom a * c.elem j) =
      ((tensorFormsHom incl).app d).hom.toAlgHom (((constIncl S).app d).hom.toAlgHom a) *
        (levelBasis c d).elem j := by
    rw [map_mul, formsHom_constIncl incl d a]
    rfl
  have hp : pushLevel M (f ≫ incl) d (valueOf g) =
      DegreeZeroBasis.extension (θ := (f ≫ incl).hom) (β := ((constIncl S').app d).hom)
        (η := f.hom) (α := ((constIncl S).app d).hom) ((tensorFormsHom incl).app d).hom M
          (pushLevel M f d (valueOf g)) :=
    Finsupp.ext fun l =>
      congrArg (fun t : (tensorForms R).obj d ⟶ (tensorForms S').obj d =>
          t.hom.toAlgHom ((show M.basis →₀ _ from valueOf g) l))
        ((congrArg (CommDGAlgCat.tensorMap (f ≫ incl)) (Category.id_comp _).symm).trans
          (CommDGAlgCat.tensorMap_comp f (𝟙 _) incl (𝟙 _)))
  rw [hsc, hp]
  refine ((levelBasis c d).coefficient_extension i j _ _).trans ?_
  split_ifs with hij
  · exact ((valueOf_valueScalar a ha hda _).trans
      (congrArg (_ • ·) (valueOf_valuePush f g))).symm
  · rfl

end Coefficient

end DGModule

end DerivedGeometry

end
