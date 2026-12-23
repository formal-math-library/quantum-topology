import Canon.DerivedGeometry.DG.ModuleFamily

/-!
# Maps out of the unit module

The maps from the unit to a semifree module `M` over the identity of a semifree algebra `R` form
the simplicial set `[m] ↦ Z₀(M ⊗ Ω(Δᵐ))` of degree-zero cycles: a map is known on the generator.
This is the sense in which the underlying space of a module is the space of maps out of the
unit.

## Main definitions

* `DerivedGeometry.unitMaps M`: the maps from the unit to `M` over the identity of the algebra;
* `DerivedGeometry.moduleCycles M`: the degree-zero cycles of `M ⊗ Ω(Δ^•)`;
* `DerivedGeometry.moduleCyclesIso M`: their isomorphism.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A module over `R`, as a tuple with one position. -/
def singleTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj) :
    SemifreeTuple k where
  alg := R
  index := FinPtd.of 1
  obj _ := M

/-- The base change of `M` to the forms on a simplex. -/
abbrev formModule (M : SemifreeModule R.1.obj) (n : SimplexCategoryᵒᵖ) :
    DGModule ((tensorForms R.1).obj n).obj :=
  (M.baseChange ((constIncl R.1).app n).hom).toDGModule

/-- The simplices of maps from the unit to `M` that lie over the identity of the algebra and of
the position. -/
def unitMaps (M : SemifreeModule R.1.obj) :
    (SimplicialCategory.sHom (singleTuple R (SemifreeModule.unit R.1.obj)).forms
      (singleTuple R M).forms).Subcomplex where
  obj _ := {F | ∀ n θ, (F.app n θ).algHom = 𝟙 _ ∧ (F.app n θ).indexHom = 𝟙 _}
  map _ _ hF := fun n _ => hF n _

/-- They are maps of tuples: they fix the forms. -/
theorem unitMaps_le (M : SemifreeModule R.1.obj) :
    unitMaps M ≤ tupleMaps (singleTuple R (SemifreeModule.unit R.1.obj)) (singleTuple R M) := by
  intro d F hF n θ
  exact (congrArg ((formsIncl R.1).app n ≫ ·) (hF n θ).1).trans (Category.comp_id _)

/-- The degree-zero cycles of `M ⊗ Ω(Δ^•)`. -/
def moduleCycles (M : SemifreeModule R.1.obj) : SSet.{u} where
  obj n := {c : (formModule M n).carrier // c ∈ (formModule M n).deg 0 ∧ (formModule M n).d c = 0}
  map {n n'} f := ↾fun c =>
    ⟨M.baseChangeMap _ _ ((tensorForms R.1).map f).hom c.1,
      SemifreeModule.baseChangeMap_mem _ _ c.2.1,
      by
        refine ((SemifreeModule.baseChangeMap_d (M := M) ((tensorForms R.1).map f).hom
          ((singleTuple R M).constIncl_comp f) c.1).symm.trans ?_)
        exact (congrArg (M.baseChangeMap _ _ _) c.2.2).trans (map_zero _)⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
    change M.baseChangeMap _ _ ((tensorForms R.1).map (𝟙 n)).hom c.1 = c.1
    rw [(tensorForms R.1).map_id]
    exact SemifreeModule.baseChangeMap_id _ _
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
    change M.baseChangeMap _ _ ((tensorForms R.1).map (f ≫ g)).hom c.1 =
      M.baseChangeMap _ _ ((tensorForms R.1).map g).hom
        (M.baseChangeMap _ _ ((tensorForms R.1).map f).hom c.1)
    rw [(tensorForms R.1).map_comp]
    exact SemifreeModule.baseChangeMap_comp _ _ _ _ _

namespace UnitMaps

variable {M : SemifreeModule R.1.obj}

/-- The coefficient of an element of a base change of the unit at its generator. -/
def coeff {n : SimplexCategoryᵒᵖ} :
    (formModule (SemifreeModule.unit R.1.obj) n).carrier →+ ((tensorForms R.1).obj n).obj.carrier :=
  Finsupp.applyAddHom PUnit.unit

/-- The coefficient is linear. -/
theorem coeff_smul {n : SimplexCategoryᵒᵖ} (r : ((tensorForms R.1).obj n).obj.carrier)
    (x : (formModule (SemifreeModule.unit R.1.obj) n).carrier) : coeff (r • x) = r * coeff x :=
  Finsupp.smul_apply r x PUnit.unit

/-- With zero differential on the generators, the differential acts on coefficients. -/
theorem extendD_apply_of_eq_zero {A : DGAlgCat.{u} k} {ι : Type u} {δ : ι → (ι →₀ A.carrier)}
    (hδ : ∀ i, δ i = 0) (z : ι →₀ A.carrier) (i : ι) :
    SemifreeModule.extendD A δ z i = A.d (z i) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single j a =>
    rw [SemifreeModule.extendD_single, hδ, smul_zero, add_zero, Finsupp.single_apply,
      Finsupp.single_apply, apply_ite A.d, map_zero]

/-- Scalar multiples of the element `c`, as a map out of the unit. -/
def scalarMap {n : SimplexCategoryᵒᵖ} (c : (formModule M n).carrier) :
    (formModule (SemifreeModule.unit R.1.obj) n).carrier →+ (formModule M n).carrier :=
  AddMonoidHom.mk' (fun x => coeff x • c) fun x y => by rw [map_add, add_smul]

/-- The coefficient of an element of degree `m` has degree `m`. -/
theorem coeff_mem {n : SimplexCategoryᵒᵖ} {m : ℤ}
    {x : (formModule (SemifreeModule.unit R.1.obj) n).carrier}
    (hx : x ∈ (formModule (SemifreeModule.unit R.1.obj) n).deg m) :
    coeff x ∈ ((tensorForms R.1).obj n).obj.deg m := by
  have h : coeff x ∈ ((tensorForms R.1).obj n).obj.deg (m - 0) := hx PUnit.unit
  rwa [sub_zero] at h

/-- The differential of the unit is the differential of the coefficient. -/
theorem coeff_d {n : SimplexCategoryᵒᵖ}
    (x : (formModule (SemifreeModule.unit R.1.obj) n).carrier) :
    coeff ((formModule (SemifreeModule.unit R.1.obj) n).d x) =
      ((tensorForms R.1).obj n).obj.d (coeff x) :=
  extendD_apply_of_eq_zero (fun _ => Finsupp.mapRange_zero (hf := map_zero _)) x PUnit.unit

/-- A scalar times a cycle has the differential of the scalar times the cycle as differential. -/
theorem d_smul_cycle {A : DGAlgCat.{u} k} (N : DGModule A) {c : N.carrier} (hc : N.d c = 0)
    (a : A.carrier) : N.d (a • c) = A.d a • c := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | @homogeneous m a => rw [N.d_smul c a.2, hc, smul_zero, smul_zero, add_zero]

/-- Scalar multiples of a cycle of degree zero commute with the differentials. -/
theorem scalarMap_d {n : SimplexCategoryᵒᵖ} {c : (formModule M n).carrier}
    (hc : (formModule M n).d c = 0)
    (x : (formModule (SemifreeModule.unit R.1.obj) n).carrier) :
    scalarMap c ((formModule (SemifreeModule.unit R.1.obj) n).d x) =
      (formModule M n).d (scalarMap c x) := by
  change coeff ((formModule (SemifreeModule.unit R.1.obj) n).d x) • c =
    (formModule M n).d (coeff x • c)
  rw [coeff_d, d_smul_cycle _ hc]

/-- Scalar multiples out of the unit are linear. -/
theorem scalarMap_smul {n : SimplexCategoryᵒᵖ} (c : (formModule M n).carrier)
    (r : ((tensorForms R.1).obj n).obj.carrier)
    (x : (formModule (SemifreeModule.unit R.1.obj) n).carrier) :
    scalarMap c (r • x) = r • scalarMap c x := by
  change coeff (r • x) • c = r • coeff x • c
  rw [coeff_smul, mul_smul]

/-- The map out of the unit given by a cycle of degree zero. -/
def ofCycle {n : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj n) :
    (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps j := MultilinearMap.ofSemilinear _ _ j (ModuleTuple.fibre_id j) _ (scalarMap c.1)
    (fun {m u} hu => by
      have h := (formModule M n).smul_mem (coeff_mem hu) c.2.1
      rwa [add_zero] at h)
    (scalarMap_smul c.1)
    (scalarMap_d c.2.2)

/-- There is no sign when the middle tuple has one position. -/
theorem crossing_single {p : ℕ} (α : Fin p → Option (Fin (singleTuple R M).index.card))
    (S : Finset (Fin p)) (e : Fin p → ℤ) : crossing α S e = 0 := by
  refine crossing_eq_zero e fun a _ b _ => ?_
  rintro ⟨-, i, i', -, -, h⟩
  exact h.ne (Subsingleton.elim (α := Fin 1) _ _)

/-- The generator of the unit over the forms on a simplex. -/
def generator (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : SimplexCategoryᵒᵖ) :
    (formModule (SemifreeModule.unit R.1.obj) n).Homog :=
  ((SemifreeModule.unit R.1.obj).baseChange ((constIncl R.1).app n).hom).gen PUnit.unit

/-- The coefficient of the generator is one. -/
theorem coeff_generator (n : SimplexCategoryᵒᵖ) : coeff (generator R n).val = 1 :=
  Finsupp.single_eq_same

/-- The generator is a cycle. -/
theorem d_generator (n : SimplexCategoryᵒᵖ) :
    (formModule (SemifreeModule.unit R.1.obj) n).d (generator R n).val = 0 := by
  refine Finsupp.ext fun i => (extendD_apply_of_eq_zero
    (fun _ => Finsupp.mapRange_zero (hf := map_zero _)) _ i).trans ?_
  cases i
  exact (congrArg _ (coeff_generator (R := R) n)).trans (DGAlgCat.d_unit _)

/-- An element of the unit is its coefficient times the generator. -/
theorem eq_coeff_smul_generator {n : SimplexCategoryᵒᵖ}
    (x : (formModule (SemifreeModule.unit R.1.obj) n).carrier) :
    x = coeff x • (generator R n).val := by
  refine Finsupp.ext fun i => ?_
  cases i
  exact ((congrArg (coeff x * ·) (coeff_generator n)).trans (mul_one _)).symm.trans
    (coeff_smul _ _).symm

/-- Restriction takes the generator to the generator. -/
theorem baseChangeMap_generator {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
    (SemifreeModule.unit R.1.obj).baseChangeMap ((constIncl R.1).app n).hom
        ((constIncl R.1).app n').hom ((tensorForms R.1).map f).hom (generator R n).val =
      (generator R n').val :=
  (Finsupp.mapRange_single (hf := map_zero _)).trans
    (congrArg (Finsupp.single _) (map_one ((tensorForms R.1).map f).hom.toAlgHom))

/-- The value of a map of tuples out of the unit at a homogeneous element. -/
def valueAt {n n' : SimplexCategoryᵒᵖ}
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n')
    (x : (formModule (SemifreeModule.unit R.1.obj) n).Homog) : (formModule M n').carrier :=
  (G.maps (0 : Fin 1)).toFun fun _ => x

/-- A map of tuples out of the unit is known by its parts and its values. -/
theorem hom_ext {n n' : SimplexCategoryᵒᵖ}
    {G G' : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n'}
    (h₁ : G.algHom = G'.algHom) (h₂ : G.indexHom = G'.indexHom)
    (h : ∀ x, valueAt G x = valueAt G' x) : G = G' := by
  refine ModuleTuple.Hom.ext h₁ h₂ fun j x => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have e : x = fun _ => x (0 : Fin 1) := funext fun a => by
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [e]
  exact h _

/-- The value of the map given by a cycle. -/
theorem valueAt_ofCycle {n : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj n)
    (x : (formModule (SemifreeModule.unit R.1.obj) n).Homog) :
    valueAt (ofCycle c) x = coeff x.val • c.1 :=
  rfl

/-- The value of a composite with a restriction of forms at the target. -/
theorem valueAt_comp_map {n n' n'' : SimplexCategoryᵒᵖ}
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n') (f : n' ⟶ n'')
    (x : (formModule (SemifreeModule.unit R.1.obj) n).Homog) :
    valueAt (G ≫ (singleTuple R M).forms.map f) x =
      M.baseChangeMap ((constIncl R.1).app n').hom ((constIncl R.1).app n'').hom
        ((tensorForms R.1).map f).hom (valueAt G x) := by
  refine (?_ : _ = ((0 : ℤ).negOnePow : ℤ) • M.baseChangeMap ((constIncl R.1).app n').hom
    ((constIncl R.1).app n'').hom ((tensorForms R.1).map f).hom (valueAt G x)).trans ?_
  · rw [← crossing_single (M := M) G.indexHom
      (fibre (G.indexHom ≫ ((singleTuple R M).forms.map f).indexHom :
        (singleTuple R (SemifreeModule.unit R.1.obj)).index ⟶ (singleTuple R M).index) (0 : Fin 1))
      (fun _ => x.degree)]
    rfl
  · rw [Int.negOnePow_zero, Units.val_one, one_smul]

/-- The value of a composite with a restriction of forms at the source, when the map lies over the
identity of positions. -/
theorem valueAt_map_comp {n n' n'' : SimplexCategoryᵒᵖ} (f : n ⟶ n')
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n' ⟶
      (singleTuple R M).forms.obj n'')
    (x : (formModule (SemifreeModule.unit R.1.obj) n).Homog) :
    valueAt ((singleTuple R (SemifreeModule.unit R.1.obj)).forms.map f ≫ G) x =
      valueAt G ⟨x.degree, _, SemifreeModule.baseChangeMap_mem (M := SemifreeModule.unit R.1.obj)
        (φ := ((constIncl R.1).app n).hom) (ψ := ((constIncl R.1).app n').hom)
        ((tensorForms R.1).map f).hom x.mem⟩ := by
  refine (?_ : _ = ((0 : ℤ).negOnePow : ℤ) • (G.maps (0 : Fin 1)).toFun
    (MultilinearMap.values ((singleTuple R (SemifreeModule.unit R.1.obj)).forms.map f).maps
      fun _ => x)).trans ?_
  · rw [← crossing_single (M := SemifreeModule.unit R.1.obj)
      ((singleTuple R (SemifreeModule.unit R.1.obj)).forms.map f).indexHom
      (fibre (((singleTuple R (SemifreeModule.unit R.1.obj)).forms.map f).indexHom ≫ G.indexHom :
        (singleTuple R (SemifreeModule.unit R.1.obj)).index ⟶ (singleTuple R M).index) (0 : Fin 1))
      (fun _ => x.degree)]
    rfl
  · rw [Int.negOnePow_zero, Units.val_one, one_smul]
    refine (G.maps (0 : Fin 1)).congr' fun a _ => DGModule.Homog.ext ?_ rfl
    exact (Finset.sum_congr (ModuleTuple.fibre_id a) fun _ _ => rfl).trans
      (Finset.sum_singleton _ _)

/-- A map with one input, over the identity of algebras, is linear without signs. -/
theorem map_smul_single {A : DGAlgCat.{u} k} {φ : A ⟶ A} (hφ : φ = 𝟙 A)
    {L : Fin 1 → DGModule A} {S : Finset (Fin 1)} {N : DGModule A}
    (f : MultilinearMap φ L S N) (hS : (0 : Fin 1) ∈ S) (y : ∀ a, (L a).Homog) {e : ℤ}
    (r : A.carrier) (hr : r ∈ A.deg e) :
    f.toFun (DGModule.slot y 0 ((y 0).smul r hr)) = r • f.toFun y := by
  subst hφ
  have h0 : before S (0 : Fin 1) (fun b => (y b).degree) = 0 :=
    Finset.sum_eq_zero fun b _ => if_neg (by omega)
  rw [f.map_smul' hS y r hr, h0, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- The maps out of the unit given by the restrictions of a cycle are natural. -/
theorem ofCycle_naturality {d n n' : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj d)
    (θ : d ⟶ n) (f : n ⟶ n') :
    (singleTuple R (SemifreeModule.unit R.1.obj)).forms.map f ≫
        ofCycle ((moduleCycles M).map (θ ≫ f) c) =
      ofCycle ((moduleCycles M).map θ c) ≫ (singleTuple R M).forms.map f := by
  refine hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl fun x => ?_
  rw [valueAt_map_comp, valueAt_comp_map, valueAt_ofCycle, valueAt_ofCycle,
    Functor.map_comp_apply]
  exact (M.baseChangeMap_smul ((tensorForms R.1).map f).hom _ _).symm

/-- The simplex of maps out of the unit given by a cycle. -/
def simplexOfCycle {d : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj d) :
    (SimplicialCategory.sHom (singleTuple R (SemifreeModule.unit R.1.obj)).forms
      (singleTuple R M).forms).obj d where
  app n θ := ofCycle ((moduleCycles M).map θ c)
  naturality f θ := ofCycle_naturality c θ f

/-- The simplex given by a cycle lies over the identity. -/
theorem simplexOfCycle_mem {d : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj d) :
    simplexOfCycle c ∈ (unitMaps M).obj d :=
  fun _ _ => ⟨rfl, rfl⟩

/-- The cycle is the value of its map at the generator. -/
theorem valueAt_simplexOfCycle {d : SimplexCategoryᵒᵖ} (c : (moduleCycles M).obj d) :
    valueAt ((simplexOfCycle c).app d (𝟙 d)) (generator R d) = c.1 := by
  refine (valueAt_ofCycle _ _).trans ?_
  rw [coeff_generator, one_smul]
  exact congrArg Subtype.val (Functor.map_id_apply (moduleCycles M) d c)

/-- A map over the identity is known on the generator. -/
theorem valueAt_eq_coeff_smul {n : SimplexCategoryᵒᵖ}
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n) (h₁ : G.algHom = 𝟙 _) (h₂ : G.indexHom = 𝟙 _)
    (x : (formModule (SemifreeModule.unit R.1.obj) n).Homog) :
    valueAt G x = coeff x.val • valueAt G (generator R n) := by
  have hS : fibre G.indexHom (0 : Fin 1) = {(0 : Fin 1)} := by
    rw [h₂]
    exact ModuleTuple.fibre_id _
  refine ((G.maps (0 : Fin 1)).congr' fun a _ => ?_).trans
    (map_smul_single (congrArg (fun f => f.hom) h₁) (G.maps (0 : Fin 1))
      ((Finset.ext_iff.1 hS _).2 (Finset.mem_singleton_self _)) (fun _ => generator R n) _
      (coeff_mem x.mem))
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (Function.update_self (β := fun _ : Fin 1 =>
    (formModule (SemifreeModule.unit R.1.obj) n).Homog) (0 : Fin 1) _ _).symm
  exact DGModule.Homog.ext (add_zero _).symm (eq_coeff_smul_generator _)

/-- A map over the identity takes the generator to an element of degree zero. -/
theorem valueAt_generator_mem {n : SimplexCategoryᵒᵖ}
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n) : valueAt G (generator R n) ∈ (formModule M n).deg 0 := by
  have h := (G.maps (0 : Fin 1)).mem' fun _ => generator R n
  have e : (∑ a ∈ fibre G.indexHom (0 : Fin 1), ((fun _ => generator R n) a).degree) = (0 : ℤ) :=
    Finset.sum_eq_zero fun _ _ => rfl
  exact (congrArg (fun z => valueAt G (generator R n) ∈ (formModule M n).deg z) e).mp h

/-- A map takes the generator to a cycle. -/
theorem d_valueAt_generator {n : SimplexCategoryᵒᵖ}
    (G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj n ⟶
      (singleTuple R M).forms.obj n) : (formModule M n).d (valueAt G (generator R n)) = 0 := by
  classical
  refine ((G.maps (0 : Fin 1)).d_apply' fun _ => generator R n).trans
    (Finset.sum_eq_zero fun a ha => ?_)
  refine (congrArg _ ?_).trans (smul_zero _)
  refine Eq.trans (congrArg (G.maps (0 : Fin 1)).toFun (congrArg (DGModule.slot _ a) ?_))
    ((G.maps (0 : Fin 1)).inSlot ha (fun _ => generator R n) ((generator R n).degree - 1)).map_zero
  exact DGModule.Homog.ext rfl (d_generator n)

end UnitMaps

open UnitMaps

variable (M : SemifreeModule R.1.obj)

/-- The simplices given by the restrictions of a cycle are the restrictions of its simplex. -/
theorem simplexOfCycle_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (c : (moduleCycles M).obj d) :
    simplexOfCycle ((moduleCycles M).map g c) =
      (SimplicialCategory.sHom (singleTuple R (SemifreeModule.unit R.1.obj)).forms
        (singleTuple R M).forms).map g (simplexOfCycle c) :=
  Functor.HomObj.ext (funext fun n => funext fun θ => by
    show ofCycle ((moduleCycles M).map θ ((moduleCycles M).map g c)) =
      ofCycle ((moduleCycles M).map (g ≫ θ) c)
    rw [Functor.map_comp_apply])

/-- A cycle gives a map out of the unit. -/
def moduleCyclesToUnitMaps : moduleCycles M ⟶ (unitMaps M : SSet.{u}) where
  app d := ↾fun c => (Subtype.mk (simplexOfCycle c) (simplexOfCycle_mem c) : ↥((unitMaps M).obj d))
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
    exact simplexOfCycle_map M g c

/-- Maps out of the unit are the degree-zero cycles. -/
theorem bijective_moduleCyclesToUnitMaps (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((moduleCyclesToUnitMaps M).app d) := by
  refine ⟨fun c c' h => Subtype.ext ?_, fun F => ?_⟩
  · exact ((valueAt_simplexOfCycle c).symm.trans (congrArg (fun G : (unitMaps M).obj d =>
      valueAt (G.1.app d (𝟙 d)) (generator R d)) h)).trans (valueAt_simplexOfCycle c')
  · let c : (moduleCycles M).obj d := ⟨valueAt (F.1.app d (𝟙 d)) (generator R d),
      valueAt_generator_mem _, d_valueAt_generator _⟩
    refine ⟨c, Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ =>
      hom_ext (F.2 n θ).1.symm (F.2 n θ).2.symm fun x => ?_))⟩
    refine (valueAt_ofCycle _ _).trans
      (Eq.trans ?_ (valueAt_eq_coeff_smul _ (F.2 n θ).1 (F.2 n θ).2 x).symm)
    refine congrArg (coeff x.val • ·) ?_
    have hn := congrArg (fun G : (singleTuple R (SemifreeModule.unit R.1.obj)).forms.obj d ⟶
      (singleTuple R M).forms.obj n => valueAt G (generator R d)) (F.1.naturality θ (𝟙 d))
    refine ((valueAt_comp_map _ θ _).symm.trans hn.symm).trans ?_
    refine (valueAt_map_comp θ _ _).trans ?_
    have e : 𝟙 d ≫ θ = θ := Category.id_comp θ
    exact congrArg₂ valueAt (congrArg (F.1.app n) e)
      (DGModule.Homog.ext rfl (baseChangeMap_generator θ))

/-- **Maps out of the unit.** The maps from the unit to `M` over the identity are the
degree-zero cycles of `M ⊗ Ω(Δ^•)`. -/
def moduleCyclesIso : moduleCycles M ≅ (unitMaps M : SSet.{u}) :=
  haveI : IsIso (moduleCyclesToUnitMaps M) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact bijective_moduleCyclesToUnitMaps M d
  asIso (moduleCyclesToUnitMaps M)

end DerivedGeometry
