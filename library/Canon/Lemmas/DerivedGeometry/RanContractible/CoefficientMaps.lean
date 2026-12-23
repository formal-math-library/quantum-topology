import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientResolution
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Maps between base changes of complexes, as a family over algebras

For semifree complexes `V`, `W` over the ground ring the simplicial groups of maps between their
base changes are natural in the algebra. A generator of `V` killed by the differential gives a map
to the space of maps from one cell, and for `V` with zero differential these maps together are
bijective: a map is the family of its values on the generators.

## Main definitions and results

* `DerivedGeometry.RanContractible.changeMap`: functoriality in the algebra.
* `DerivedGeometry.RanContractible.mapFamily`: the maps along a family of algebras.
* `DerivedGeometry.RanContractible.valueHom`: evaluation at a generator.
* `DerivedGeometry.RanContractible.valueHom_bijective`: the values determine the maps.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

open DGModule (LevelHom levelMod levelAlg pullbackMap restrictLevel mapSpace levelHom)

variable {k : Type u} [CommRing k] (V W : SemifreeModule (groundAlgebra k).obj)
  {R R' R'' : CommDGAlgCat.{u} k} {d e : SimplexCategoryᵒᵖ}

/-- The scalars in `R ⊗ Ω(Δᵈ)`, through `R`. -/
theorem fromGround_constIncl (R : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) :
    (fromGround R).hom ≫ ((constIncl R).app d).hom = (fromGround ((tensorForms R).obj d)).hom :=
  congrArg InducedCategory.Hom.hom (groundAlgebra_hom_ext (fromGround R ≫ (constIncl R).app d) _)

/-- The two descriptions of the base change to `R ⊗ Ω(Δᵈ)` have the same differential. -/
theorem levelMod_coefficients_differential :
    (levelMod (coefficients W R) d).differential =
      (coefficients W ((tensorForms R).obj d)).differential :=
  funext fun i => Finsupp.ext fun j =>
    congrArg (fun g : (groundAlgebra k).obj ⟶ ((tensorForms R).obj d).obj =>
      g.toAlgHom (W.differential i j)) (fromGround_constIncl R d)

/-- At a level the differential is that of the combinations. -/
theorem levelMod_coefficients_d (x : Chain W ((tensorForms R).obj d)) :
    (levelMod (coefficients W R) d).toDGModule.d x = chainD W ((tensorForms R).obj d) x :=
  congrArg (fun δ => SemifreeModule.extendD ((tensorForms R).obj d).obj δ x)
    (levelMod_coefficients_differential W)

variable {W} in
/-- The combinations at a level, pushed along a map of algebras. -/
def changeValue (f : R ⟶ R') :
    (levelMod (coefficients W R) d).toDGModule.carrier →+
      (levelMod (coefficients W R') d).toDGModule.carrier :=
  (chainMap W ((tensorFormsHom f).app d)).toAddMonoidHom

variable {W} in
/-- The pushing is semilinear. -/
theorem changeValue_smul (f : R ⟶ R') (a : (levelAlg R d).carrier)
    (x : (levelMod (coefficients W R) d).toDGModule.carrier) :
    changeValue f (a • x) = ((tensorFormsHom f).app d).hom.toAlgHom a • changeValue f x :=
  chainMap_smul W ((tensorFormsHom f).app d) a x

variable {W} in
/-- The pushing commutes with the differentials. -/
theorem changeValue_d (f : R ⟶ R') (x : (levelMod (coefficients W R) d).toDGModule.carrier) :
    changeValue f ((levelMod (coefficients W R) d).toDGModule.d x) =
      (levelMod (coefficients W R') d).toDGModule.d (changeValue f x) := by
  let y : Chain W ((tensorForms R).obj d) := x
  let z : Chain W ((tensorForms R').obj d) := chainMap W ((tensorFormsHom f).app d) y
  show chainMap W ((tensorFormsHom f).app d)
      ((levelMod (coefficients W R) d).toDGModule.d y) =
    (levelMod (coefficients W R') d).toDGModule.d z
  rw [levelMod_coefficients_d W y, levelMod_coefficients_d W z]
  exact chainMap_chainD W ((tensorFormsHom f).app d) y

variable {W} in
/-- The pushing keeps degrees. -/
theorem changeValue_mem (f : R ⟶ R') {n : ℤ}
    {x : (levelMod (coefficients W R) d).toDGModule.carrier}
    (hx : x ∈ (levelMod (coefficients W R) d).toDGModule.deg n) :
    changeValue f x ∈ (levelMod (coefficients W R') d).toDGModule.deg n :=
  chainMap_mem W ((tensorFormsHom f).app d) hx

/-- The differentials at a level correspond under a map of algebras. -/
theorem levelMod_differential_change (f : R ⟶ R') (i : V.basis) :
    ((levelMod (coefficients V R) d).differential i).mapRange
        ((tensorFormsHom f).app d).hom.toAlgHom (map_zero _) =
      (levelMod (coefficients V R') d).differential i :=
  Finsupp.ext fun j => congrArg (fun h : groundAlgebra k ⟶ (tensorForms R').obj d =>
      h.hom.toAlgHom (V.differential i j))
    (groundAlgebra_hom_ext
      ((fromGround R ≫ (constIncl R).app d) ≫ (tensorFormsHom f).app d)
      (fromGround R' ≫ (constIncl R').app d))

variable {V W} in
/-- A simplex of maps, pushed along a map of algebras. -/
def changeMap (f : R ⟶ R') (g : LevelHom (coefficients V R) (coefficients W R) d) :
    LevelHom (coefficients V R') (coefficients W R') d :=
  (levelMod (coefficients V R') d).lift
    (fun i => changeValue f (g.toLinearMap ((levelMod (coefficients V R) d).gen i).val))
    (fun i => changeValue_mem f (g.map_mem ((levelMod (coefficients V R) d).gen_mem i)))
    (fun i => by
      refine (changeValue_d f _).symm.trans
        ((congrArg (changeValue f) ((levelMod (coefficients V R) d).d_apply_gen g i)).trans
          (((levelMod (coefficients V R) d).map_extend ((tensorFormsHom f).app d).hom
            (changeValue f) (changeValue_smul f) _ _).trans ?_))
      exact congrArg (Finsupp.linearCombination _ _) (levelMod_differential_change V f i))

variable {V W}

/-- A pushed simplex has the pushed values. -/
theorem changeMap_gen (f : R ⟶ R') (g : LevelHom (coefficients V R) (coefficients W R) d)
    (i : V.basis) :
    (changeMap f g).toLinearMap ((levelMod (coefficients V R') d).gen i).val =
      changeValue f (g.toLinearMap ((levelMod (coefficients V R) d).gen i).val) :=
  (levelMod (coefficients V R') d).lift_gen _ _ _ i

/-- The pushing of simplices is additive. -/
theorem changeMap_add (f : R ⟶ R') (g g' : LevelHom (coefficients V R) (coefficients W R) d) :
    changeMap f (g + g') = changeMap f g + changeMap f g' := by
  refine (levelMod (coefficients V R') d).hom_ext fun i => ?_
  refine (changeMap_gen f (g + g') i).trans ((map_add (changeValue f) _ _).trans ?_)
  exact congrArg₂ (· + ·) (changeMap_gen f g i).symm (changeMap_gen f g' i).symm

/-- The pushing along the identity is the identity. -/
theorem changeMap_id (g : LevelHom (coefficients V R) (coefficients W R) d) :
    changeMap (𝟙 R) g = g := by
  refine (levelMod (coefficients V R) d).hom_ext fun i => ?_
  refine (changeMap_gen (𝟙 R) g i).trans ?_
  exact (congrArg (fun h : (tensorForms R).obj d ⟶ (tensorForms R).obj d =>
    chainMap W h (g.toLinearMap ((levelMod (coefficients V R) d).gen i).val))
    (congrArg (fun t : tensorForms R ⟶ tensorForms R => t.app d) (tensorFormsHom_id R))).trans
    (chainMap_id W _)

/-- The pushing along a composite is the composite. -/
theorem changeMap_comp (f : R ⟶ R') (f' : R' ⟶ R'')
    (g : LevelHom (coefficients V R) (coefficients W R) d) :
    changeMap (f ≫ f') g = changeMap f' (changeMap f g) := by
  refine (levelMod (coefficients V R'') d).hom_ext fun i => ?_
  refine (changeMap_gen (f ≫ f') g i).trans (Eq.trans ?_
    ((congrArg (changeValue f') (changeMap_gen f g i)).symm.trans
      (changeMap_gen f' (changeMap f g) i).symm))
  exact (congrArg (fun h : (tensorForms R).obj d ⟶ (tensorForms R'').obj d =>
    chainMap W h (g.toLinearMap ((levelMod (coefficients V R) d).gen i).val))
    (congrArg (fun t : tensorForms R ⟶ tensorForms R'' => t.app d)
      (tensorFormsHom_comp f f'))).trans (chainMap_comp W _ _ _)

/-- Functoriality in the algebra commutes with restriction along operators. -/
theorem changeMap_pullbackMap (f : R ⟶ R') (θ : d ⟶ e)
    (g : LevelHom (coefficients V R) (coefficients W R) d) :
    changeMap f (pullbackMap θ g) = pullbackMap θ (changeMap f g) := by
  refine (levelMod (coefficients V R') e).hom_ext fun i => ?_
  refine ((changeMap_gen f (pullbackMap θ g) i).trans
    (congrArg (changeValue f) (DGModule.pullbackMap_gen θ g i))).trans (Eq.trans ?_
      ((congrArg (restrictLevel θ (coefficients W R')) (changeMap_gen f g i)).symm.trans
        (DGModule.pullbackMap_gen θ (changeMap f g) i).symm))
  exact Finsupp.ext fun j => congrArg
    (fun h : (tensorForms R).obj d ⟶ (tensorForms R').obj e =>
      h.hom.toAlgHom ((show Chain W ((tensorForms R).obj d) from
        g.toLinearMap ((levelMod (coefficients V R) d).gen i).val) j))
    ((tensorFormsHom f).naturality θ)

/-- The scalars of a value, pushed along a map of algebras. -/
theorem changeValue_toBaseChange (f : R ⟶ R') (x : W.basis →₀ (groundAlgebra k).obj.carrier) :
    changeValue f ((coefficients W R).toBaseChange ((constIncl R).app d).hom
        (W.toBaseChange (fromGround R).hom x)) =
      (coefficients W R').toBaseChange ((constIncl R').app d).hom
        (W.toBaseChange (fromGround R').hom x) :=
  Finsupp.ext fun j => congrArg
    (fun h : groundAlgebra k ⟶ (tensorForms R').obj d => h.hom.toAlgHom (x j))
    (groundAlgebra_hom_ext ((fromGround R ≫ (constIncl R).app d) ≫ (tensorFormsHom f).app d)
      (fromGround R' ≫ (constIncl R').app d))

/-- The value of a constant simplex at a map from the ground ring. -/
theorem levelHom_baseChangeHom_gen (R : CommDGAlgCat.{u} k) (g : V.toDGModule ⟶ W.toDGModule)
    (i : V.basis) :
    (levelHom (SemifreeModule.baseChangeHom (fromGround R).hom g) d).toLinearMap
        ((levelMod (coefficients V R) d).gen i).val =
      (coefficients W R).toBaseChange ((constIncl R).app d).hom
        (W.toBaseChange (fromGround R).hom (g.toLinearMap (V.gen i).val)) :=
  (DGModule.levelHom_gen (M := coefficients V R) (N := coefficients W R) (d := d)
    (SemifreeModule.baseChangeHom (fromGround R).hom g) i).trans
    (congrArg ((coefficients W R).toBaseChange ((constIncl R).app d).hom)
      (SemifreeModule.baseChangeHom_gen (fromGround R).hom g i))

/-- Constant simplices at maps from the ground ring are preserved. -/
theorem changeMap_levelHom (f : R ⟶ R') (g : V.toDGModule ⟶ W.toDGModule) :
    changeMap f (levelHom (SemifreeModule.baseChangeHom (fromGround R).hom g) d) =
      levelHom (SemifreeModule.baseChangeHom (fromGround R').hom g) d :=
  (levelMod (coefficients V R') d).hom_ext fun i =>
    (changeMap_gen f (levelHom (SemifreeModule.baseChangeHom (fromGround R).hom g) d) i).trans
      ((congrArg (changeValue f) (levelHom_baseChangeHom_gen R g i)).trans
        ((changeValue_toBaseChange f (g.toLinearMap (V.gen i).val)).trans
          (levelHom_baseChangeHom_gen R' g i).symm))

section Family

variable {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ CommDGAlgCat.{u} k)

variable (V W) in
/-- The simplices of maps between the base changes along a family of algebras. -/
def mapLevel (l : SimplexCategoryᵒᵖ) : J ⥤ AddCommGrpCat.{u} where
  obj j := AddCommGrpCat.of (LevelHom (coefficients V (ι.obj j)) (coefficients W (ι.obj j)) l)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk' (changeMap (ι.map f)) (changeMap_add (ι.map f)))
  map_id j := by
    ext g : 2
    exact (congrArg (fun h => changeMap h g) (ι.map_id j)).trans (changeMap_id g)
  map_comp f f' := by
    ext g : 2
    exact (congrArg (fun h => changeMap h g) (ι.map_comp f f')).trans
      (changeMap_comp (ι.map f) (ι.map f') g)

variable (V W) in
/-- **The spaces of maps between the base changes of `V` and `W` along a family of algebras.** -/
def mapFamily : SimplicialObject (J ⥤ AddCommGrpCat.{u}) where
  obj l := mapLevel V W ι l
  map θ :=
    { app := fun j => (mapSpace (coefficients V (ι.obj j)) (coefficients W (ι.obj j))).map θ
      naturality := fun j j' f => by
        ext g : 2
        exact (changeMap_pullbackMap (ι.map f) θ g).symm }
  map_id l := NatTrans.ext (funext fun j =>
    (mapSpace (coefficients V (ι.obj j)) (coefficients W (ι.obj j))).map_id l)
  map_comp θ θ' := NatTrans.ext (funext fun j =>
    (mapSpace (coefficients V (ι.obj j)) (coefficients W (ι.obj j))).map_comp θ θ')

/-- A generator killed by the differential stays so at every level. -/
theorem levelMod_differential_eq_zero {i : V.basis} (hi : V.differential i = 0) :
    (levelMod (coefficients V R) d).differential i = 0 :=
  Finsupp.ext fun j => by
    show ((constIncl R).app d).hom.toAlgHom
      ((fromGround R).hom.toAlgHom (V.differential i (show V.basis from j))) = 0
    exact (congrArg (fun x : V.basis →₀ (groundAlgebra k).obj.carrier =>
      ((constIncl R).app d).hom.toAlgHom ((fromGround R).hom.toAlgHom (x j))) hi).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))

/-- An extension of values kills such a generator's differential. -/
theorem extend_differential_eq_zero {i : V.basis} (hi : V.differential i = 0)
    (N : DGModule (levelAlg R d)) (v : V.basis → N.carrier) :
    (levelMod (coefficients V R) d).extend N v
      ((levelMod (coefficients V R) d).differential i) = 0 :=
  (congrArg ((levelMod (coefficients V R) d).extend N v)
    (levelMod_differential_eq_zero hi)).trans (LinearMap.map_zero _)

variable (W) in
/-- The value of a simplex of maps on a generator, as a combination. -/
abbrev genValue (g : LevelHom (coefficients V R) (coefficients W R) d) (i : V.basis) :
    Chain W ((tensorForms R).obj d) :=
  g.toLinearMap ((levelMod (coefficients V R) d).gen i).val

variable (W) in
/-- A value has the degree of its generator. -/
theorem genValue_mem_chainDeg (g : LevelHom (coefficients V R) (coefficients W R) d)
    (i : V.basis) : genValue W g i ∈ chainDeg W ((tensorForms R).obj d) (V.degree i) :=
  g.map_mem ((levelMod (coefficients V R) d).gen_mem i)

variable (W) in
/-- The value on a generator killed by the differential is a cycle. -/
theorem chainD_genValue {i : V.basis} (hi : V.differential i = 0)
    (g : LevelHom (coefficients V R) (coefficients W R) d) :
    chainD W ((tensorForms R).obj d) (genValue W g i) = 0 :=
  ((levelMod_coefficients_d W (genValue W g i)).symm.trans
    ((levelMod (coefficients V R) d).d_apply_gen g i)).trans
      (extend_differential_eq_zero hi _ _)

variable (W) in
/-- The value of a simplex of maps on a generator killed by the differential. -/
def cellValue {i : V.basis} (hi : V.differential i = 0)
    (g : LevelHom (coefficients V R) (coefficients W R) d) :
    chainCycles W ((tensorForms R).obj d) (V.degree i) :=
  ⟨genValue W g i, (mem_chainCycles W).2 ⟨genValue_mem_chainDeg W g i, chainD_genValue W hi g⟩⟩

variable (W) in
/-- **Evaluation at a generator killed by the differential**, to the maps from one cell. -/
def valueHom {i : V.basis} (hi : V.differential i = 0) :
    mapFamily V W ι ⟶ coefficientSpace W ι (V.degree i) ⋙
      (Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}) where
  app l :=
    { app := fun j => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (cellValue W hi) fun _ _ => Subtype.ext rfl)
      naturality := fun _ _ f => by
        ext g : 2
        exact Subtype.ext (changeMap_gen (ι.map f) g i) }
  naturality l l' θ := by
    refine NatTrans.ext (funext fun j => ?_)
    ext g : 2
    exact Subtype.ext (DGModule.pullbackMap_gen θ g i)

/-- Evaluation is the value on the generator. -/
theorem valueHom_apply {i : V.basis} (hi : V.differential i = 0) (l : SimplexCategoryᵒᵖ) (j : J)
    (g : LevelHom (coefficients V (ι.obj j)) (coefficients W (ι.obj j)) l) :
    ((valueHom W ι hi).app l).app j g = cellValue W hi g :=
  rfl

/-- Values killed by the differential give a simplex of maps. -/
theorem exists_hom_of_cycles (hV : ∀ i, V.differential i = 0) (N : DGModule (levelAlg R d))
    (v : V.basis → N.carrier) (hv : ∀ i, v i ∈ N.deg (V.degree i)) (hd : ∀ i, N.d (v i) = 0) :
    ∃ g : (levelMod (coefficients V R) d).toDGModule ⟶ N,
      ∀ i, g.toLinearMap ((levelMod (coefficients V R) d).gen i).val = v i :=
  ⟨(levelMod (coefficients V R) d).lift v hv fun i =>
      (hd i).trans (extend_differential_eq_zero (hV i) N v).symm,
    fun i => (levelMod (coefficients V R) d).lift_gen v hv _ i⟩

/-- A simplex of maps with given values. -/
theorem exists_cellValue_eq (hV : ∀ i, V.differential i = 0)
    (c : ∀ i : V.basis, chainCycles W ((tensorForms R).obj d) (V.degree i)) :
    ∃ g : LevelHom (coefficients V R) (coefficients W R) d, ∀ i, cellValue W (hV i) g = c i := by
  let N : DGModule (levelAlg R d) := (levelMod (coefficients W R) d).toDGModule
  let v : V.basis → N.carrier := fun i => (c i).1
  have hv : ∀ i, v i ∈ N.deg (V.degree i) := fun i => ((mem_chainCycles W).1 (c i).2).1
  have hd : ∀ i, N.d (v i) = 0 := fun i => by
    have h : N.d (v i) = chainD W ((tensorForms R).obj d) (c i).1 :=
      levelMod_coefficients_d W (c i).1
    exact h.trans ((mem_chainCycles W).1 (c i).2).2
  obtain ⟨g, hg⟩ := exists_hom_of_cycles hV N v hv hd
  exact ⟨g, fun i => Subtype.ext (hg i)⟩

/-- Simplices of maps with the same values are equal. -/
theorem eq_of_cellValue_eq (hV : ∀ i, V.differential i = 0)
    {g g' : LevelHom (coefficients V R) (coefficients W R) d}
    (h : ∀ i, cellValue W (hV i) g = cellValue W (hV i) g') : g = g' :=
  (levelMod (coefficients V R) d).hom_ext fun i => congrArg Subtype.val (h i)

/-- **A map out of a complex with zero differential is the family of its values.** -/
theorem valueHom_bijective (hV : ∀ i, V.differential i = 0) (l : SimplexCategoryᵒᵖ) (j : J) :
    Function.Bijective fun g i => ((valueHom W ι (hV i)).app l).app j g :=
  ⟨fun _ _ h => eq_of_cellValue_eq hV fun i => congrFun h i, fun c =>
    (exists_cellValue_eq (W := W) (R := ι.obj j) (d := l) hV c).imp fun _ h => funext h⟩

/-- The values of a constant map are the scalars times the values. -/
theorem valueHom_levelHom {i : V.basis} (hi : V.differential i = 0) (l : SimplexCategoryᵒᵖ)
    (j : J) (g : V.toDGModule ⟶ W.toDGModule) :
    (((valueHom W ι hi).app l).app j
        (levelHom (SemifreeModule.baseChangeHom (fromGround (ι.obj j)).hom g) l)).1 =
      chainMap W (fromGround ((tensorForms (ι.obj j)).obj l)) (g.toLinearMap (V.gen i).val) := by
  refine (congrArg Subtype.val (valueHom_apply ι hi l j _)).trans
    ((levelHom_baseChangeHom_gen (ι.obj j) g i).trans ?_)
  exact Finsupp.ext fun i' => congrArg
    (fun h : (groundAlgebra k).obj ⟶ ((tensorForms (ι.obj j)).obj l).obj =>
      h.toAlgHom ((show W.basis →₀ (groundAlgebra k).obj.carrier from
        g.toLinearMap (V.gen i).val) i'))
    (fromGround_constIncl (ι.obj j) l)

end Family

end DerivedGeometry.RanContractible

end
