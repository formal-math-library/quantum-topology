import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Lifts
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitLifts

/-!
# Free modules over simplicial algebras, naturally in the algebra

A family of sets gives over every simplicial algebra the tuple of the free modules on them in
degree zero, and over every map of algebras a strongly coCartesian map of these tuples.  For
one-point sets these are the tuples of units, for empty sets the tuples of zero modules.  The
units come with the map from the empty tuple that picks the generator, and free tuples with
their zero endomorphism.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.freeTuples ι`: the functor.
* `DerivedGeometry.SimplicialModuleTuple.isStronglyCocartesian_freeTuples`.
* `DerivedGeometry.SimplicialModuleTuple.unitEdgeHom`, with `isStronglyCocartesian_unitEdgeHom`.
* `DerivedGeometry.SimplicialModuleTuple.zeroEnd ι`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {n : ℕ} (ι : Fin n → Type u)

/-- The free module on a set in degree zero over an algebra. -/
abbrev freeModule (A : CommAlgCat.{u} k) (σ : Type u) :
    SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj :=
  SemifreeModule.free _ (fun _ : σ => (0 : ℤ))

/-- A free module on cycles over an algebra in degree zero has no differential. -/
theorem freeModule_d (A : CommAlgCat.{u} k) {σ : Type u}
    (x : (freeModule A σ).toDGModule.carrier) : (freeModule A σ).toDGModule.d x = 0 := by
  change SemifreeModule.extendD (CommDGAlgCat.ofAlgebra k A).obj
    (fun _ : σ => (0 : σ →₀ _)) x = 0
  induction (show σ →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier from x) using
    Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- A map of algebras, in degree zero. -/
def degreeZeroHom {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    CommDGAlgCat.ofAlgebra k A ⟶ CommDGAlgCat.ofAlgebra k B :=
  DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
    CommDGAlgCat.mem_degreeZeroDeg_zero φ.hom

/-- The map of coefficients of free modules along a map of algebras. -/
def coefficientMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (σ : Type u) :
    (freeModule A σ).toDGModule.carrier →+ (freeModule B σ).toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom φ.hom.toRingHom.toAddMonoidHom

/-- An algebra with the free modules on a family of sets. -/
def freeModuleTuples : CommAlgCat.{u} k ⥤ ModuleTuple.{u} k where
  obj A := ⟨CommDGAlgCat.ofAlgebra k A, FinPtd.of n, fun a => (freeModule A (ι a)).toDGModule⟩
  map {A B} φ :=
    { algHom := degreeZeroHom φ
      indexHom := 𝟙 _
      maps := fun a => MultilinearMap.ofSemilinear (degreeZeroHom φ).hom
        (fun b : Fin n => (freeModule A (ι b)).toDGModule) a (ModuleTuple.fibre_id a)
        ((freeModule B (ι a)).toDGModule) (coefficientMap φ (ι a))
        (fun hx i => (degreeZeroHom φ).hom.map_mem (hx i))
        (fun r x => Finsupp.ext fun i =>
          map_mul φ.hom r (DFunLike.coe (F := ι a →₀ A) x i))
        (fun x => (congrArg (coefficientMap φ (ι a)) (freeModule_d A x)).trans
          ((map_zero _).trans (freeModule_d B _).symm)) }
  map_id A := by
    refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun a x => ?_
    exact Finsupp.ext fun _ => rfl
  map_comp {A B C} f g := by
    refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) (Category.comp_id _).symm fun a x => ?_
    change coefficientMap (f ≫ g) (ι a) (x a).val =
      (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap g (ι a)
        (coefficientMap f (ι a) (x a).val)
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · exact Finsupp.ext fun _ => rfl
    · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
      obtain rfl : b = i := Option.some_injective _ hi
      obtain rfl : c = i' := Option.some_injective _ hi'
      exact lt_asymm hbc h

/-- The free modules on a family of sets over every simplicial algebra. -/
def freeTuples : SimplicialObject (CommAlgCat.{u} k) ⥤ SimplicialModuleTuple k :=
  ObjectProperty.lift _ ((SimplicialObject.whiskering _ _).obj (freeModuleTuples ι)) fun _ =>
    ⟨fun _ _ hi => if_neg hi, fun _ => ⟨rfl, rfl⟩, fun _ a => ⟨freeModule _ (ι a), rfl⟩⟩

/-- A map of free tuples along a map of algebras is a lift. -/
theorem isLevelLift_freeModuleTuples {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    ModuleTuple.IsLevelLift ((freeModuleTuples ι).map φ) := by
  refine ModuleTuple.isLevelLift_of_generators (fun a : Fin n => freeModule A (ι a))
    (fun a : Fin n => freeModule B (ι a)) _
    (fun j =>
      { toFun := fun b a => (cast (congrArg ι
          (Option.some_injective _ (mem_fibre.1 a.2)).symm) b : ι a.1)
        invFun := fun g => g ⟨j, mem_fibre.2 rfl⟩
        left_inv := fun b => rfl
        right_inv := fun g => funext fun a => by
          obtain ⟨a, ha⟩ := a
          obtain rfl : a = j := Option.some_injective _ (mem_fibre.1 ha)
          rfl })
    fun j b => ?_
  refine DGModule.Homog.ext ?_ ?_
  · change ∑ a ∈ fibre ((freeModuleTuples ι).map φ).indexHom j, DGModule.Homog.degree
      (genTuple (M := fun a : Fin n => freeModule A (ι a)) _ a) = (0 : ℤ)
    exact Finset.sum_eq_zero fun a ha =>
      congrArg DGModule.Homog.degree (genTuple_of_mem (k := k)
        (M := fun a : Fin n => freeModule A (ι a)) _ ha)
  · refine (congrArg (fun g => coefficientMap φ (ι j) g.val) (genTuple_of_mem
      (M := fun a : Fin n => freeModule A (ι a)) _ (a := j) (mem_fibre.2 rfl))).trans ?_
    exact (Finsupp.mapRange_single (hf := map_zero _)).trans (congrArg _ (map_one φ.hom))

/-- A map of free tuples over a map of simplicial algebras is strongly coCartesian. -/
theorem isStronglyCocartesian_freeTuples {A B : SimplicialObject (CommAlgCat.{u} k)}
    (φ : A ⟶ B) :
    (base k).IsStronglyCocartesian ((base k).map ((freeTuples ι).map φ)) ((freeTuples ι).map φ) :=
  isStronglyCocartesian_of_levelwise _ fun m => isLevelLift_freeModuleTuples ι (φ.app m)

/-- A sum over no positions vanishes. -/
theorem sum_no_positions {p : ℕ} (hp : p = 0) {G : Type*} [AddCommMonoid G] (S : Finset (Fin p))
    (g : Fin p → G) : ∑ a ∈ S, g a = 0 := by
  subst hp
  exact Finset.sum_eq_zero fun a _ => a.elim0

/-- Without positions nothing crosses. -/
theorem crossing_no_positions {p q : ℕ} (α : Fin p → Option (Fin q)) (S : Finset (Fin p))
    (d : Fin p → ℤ) (hp : p = 0) : crossing α S d = 0 := by
  subst hp
  exact crossing_eq_zero _ fun a _ => a.elim0

/-- The map to the unit from the empty tuple, picking the generator. -/
def generatorHom (A : CommAlgCat.{u} k) :
    (freeModuleTuples (fun e : Fin 0 => e.elim0)).obj A ⟶
      (freeModuleTuples fun _ : Fin 1 => PUnit.{u + 1}).obj A where
  algHom := 𝟙 _
  indexHom := fun a => a.elim0
  maps _ :=
    { toFun := fun _ => ((freeModule A PUnit.{u + 1}).gen PUnit.unit).val
      mem' := fun x => by
        rw [sum_no_positions ?_]
        · exact ((freeModule A PUnit.{u + 1}).gen PUnit.unit).mem
        · rfl
      congr' := fun _ => rfl
      map_add' := fun {a} _ => (a : Fin 0).elim0
      map_smul' := fun {a} _ => (a : Fin 0).elim0
      d_apply' := fun x => by
        refine (freeModule_d A _).trans ?_
        exact (sum_no_positions rfl _ _).symm }

/-- Picking the generator is natural in the algebra. -/
def unitEdgeHom :
    freeTuples (k := k) (fun e : Fin 0 => e.elim0) ⟶
      freeTuples (k := k) (fun _ : Fin 1 => PUnit.{u + 1}) where
  app B := ObjectProperty.homMk
    { app := fun m => generatorHom (B.obj m)
      naturality := fun m l f => by
        refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) (funext fun a => (a : Fin 0).elim0)
          fun j x => ?_
        change (Int.negOnePow (crossing _ _ _) : ℤ) •
            ((freeModule (B.obj l) PUnit.{u + 1}).gen PUnit.unit).val =
          (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap (B.map f) PUnit.{u + 1}
            ((freeModule (B.obj m) PUnit.{u + 1}).gen PUnit.unit).val
        rw [crossing_no_positions, crossing_no_positions]
        · exact congrArg _ ((Finsupp.mapRange_single (hf := map_zero _)).trans
            (congrArg _ (map_one (B.map f).hom))).symm
        all_goals rfl }
  naturality A B φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
      ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) (funext fun a => (a : Fin 0).elim0)
        fun j x => ?_))
    change (Int.negOnePow (crossing _ _ _) : ℤ) •
        ((freeModule (B.obj m) PUnit.{u + 1}).gen PUnit.unit).val =
      (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap (φ.app m) PUnit.{u + 1}
        ((freeModule (A.obj m) PUnit.{u + 1}).gen PUnit.unit).val
    rw [crossing_no_positions, crossing_no_positions]
    · exact congrArg _ ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg _ (map_one (φ.app m).hom))).symm
    all_goals rfl

/-- Picking the generator is strongly coCartesian: the unit is the empty product. -/
theorem isStronglyCocartesian_unitEdgeHom (B : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).IsStronglyCocartesian ((base k).map (unitEdgeHom.app B)) (unitEdgeHom.app B) :=
  isStronglyCocartesian_of_levelwise _ fun m =>
    ModuleTuple.isLevelLift_of_generators
      (fun a : Fin 0 => freeModule (B.obj m) ((fun e : Fin 0 => e.elim0) a))
      (fun _ : Fin 1 => freeModule (B.obj m) PUnit.{u + 1}) _
      (fun _ => ⟨fun _ a => (a.1 : Fin 0).elim0, fun _ => PUnit.unit, fun _ => rfl,
        fun _ => funext fun a => (a.1 : Fin 0).elim0⟩)
      fun j b => by
        refine DGModule.Homog.ext ?_ rfl
        simp only [MultilinearMap.value]
        rw [sum_no_positions ?_]
        all_goals rfl

/-- The zero map of free tuples over one algebra. -/
def zeroHom (A : CommAlgCat.{u} k) :
    (freeModuleTuples ι).obj A ⟶ (freeModuleTuples ι).obj A where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps _ :=
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
      map_smul' := fun _ _ _ _ _ => by rw [smul_zero, smul_zero]
      d_apply' := fun _ => by simp }

/-- The zero endomorphism of free tuples. -/
def zeroEnd : freeTuples (k := k) ι ⟶ freeTuples ι where
  app B := ObjectProperty.homMk
    { app := fun m => zeroHom ι (B.obj m)
      naturality := fun m l f => by
        refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_
        change (Int.negOnePow (crossing _ _ _) : ℤ) • (0 : (freeModule (B.obj l) (ι j)).toDGModule.carrier) =
          (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap (B.map f) (ι j) 0
        simp only [smul_zero, map_zero] }
  naturality A B φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
      ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_))
    change (Int.negOnePow (crossing _ _ _) : ℤ) •
        (0 : (freeModule (B.obj m) (ι j)).toDGModule.carrier) =
      (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap (φ.app m) (ι j) 0
    simp only [smul_zero, map_zero]

/-- Free modules on empty sets have no nonzero elements. -/
instance subsingleton_freeModule (A : CommAlgCat.{u} k) (σ : Type u) [IsEmpty σ] :
    Subsingleton (freeModule A σ).toDGModule.carrier :=
  inferInstanceAs (Subsingleton (σ →₀ A))

end DerivedGeometry.SimplicialModuleTuple

end
