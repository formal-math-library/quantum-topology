import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices

/-!
# Morphisms between one-module tuples

At one level of forms a morphism of the operator category between tuples with one module each,
over the identity of the algebra and of the position, is a map of dg modules.

## Main definitions and results

* `DerivedGeometry.ofLevelHom g`: a map of modules, as a morphism of one-module tuples.
* `DerivedGeometry.toLevelHom C`: the converse.
* `DerivedGeometry.ofLevelHom_toLevelHom`, `DerivedGeometry.toLevelHom_ofLevelHom`,
  `DerivedGeometry.ofLevelHom_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg)

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : SemifreeModule R.1.obj} {d : SimplexCategoryᵒᵖ}

/-- A map of modules over one level of forms, as a morphism of one-module tuples. -/
noncomputable def ofLevelHom (g : LevelHom M N d) :
    (oneTuple R M).level d ⟶ (oneTuple R N).level d where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear (𝟙 _) ((oneTuple R M).level d).obj a
    (ModuleTuple.fibre_id a) (((oneTuple R N).level d).obj a) g.toLinearMap.toAddMonoidHom
    (fun h => g.map_mem h) (fun r u => g.toLinearMap.map_smul r u) (fun u => g.map_d u)

@[simp] theorem ofLevelHom_apply (g : LevelHom M N d) (a : Fin 1)
    (x : ∀ b, (((oneTuple R M).level d).obj b).Homog) :
    ((ofLevelHom g).maps a).toFun x = g.toLinearMap (x a).val :=
  rfl

/-- A morphism of one-module tuples is over the identities. -/
def IsUnary (C : (oneTuple R M).level d ⟶ (oneTuple R N).level d) : Prop :=
  C.algHom = 𝟙 _ ∧ C.indexHom = 𝟙 _

theorem isUnary_ofLevelHom (g : LevelHom M N d) : IsUnary (ofLevelHom g) :=
  ⟨rfl, rfl⟩

variable (C : (oneTuple R M).level d ⟶ (oneTuple R N).level d)

/-- The value of a morphism of one-module tuples on one element. -/
noncomputable def unaryValue (z : (levelMod M d).toDGModule.Homog) :
    (levelMod N d).toDGModule.carrier :=
  (C.maps (0 : Fin 1)).toFun fun _ => z

variable {C} (hC : IsUnary C)

include hC in
theorem mem_fibre_zero : (0 : Fin 1) ∈ fibre C.indexHom (0 : Fin 1) := by
  rw [hC.2]
  exact mem_fibre.2 rfl

include hC in
theorem fibre_eq : fibre C.indexHom (0 : Fin 1) = {(0 : Fin 1)} := by
  rw [hC.2]
  exact ModuleTuple.fibre_id _

include hC in
theorem unaryValue_mem (z : (levelMod M d).toDGModule.Homog) :
    unaryValue C z ∈ (levelMod N d).toDGModule.deg z.degree := by
  have hs : (∑ a ∈ fibre C.indexHom (0 : Fin 1),
      ((fun _ => z : ∀ b, (((oneTuple R M).level d).obj b).Homog) a).degree) = z.degree :=
    (Finset.sum_congr (fibre_eq hC) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  exact hs ▸ (C.maps (0 : Fin 1)).mem' (fun _ => z)

include hC in
theorem before_zero (f : Fin 1 → ℤ) : before (fibre C.indexHom (0 : Fin 1)) (0 : Fin 1) f = 0 := by
  rw [fibre_eq hC]
  exact Finset.sum_eq_zero fun b hb => if_neg (by simp [Finset.mem_singleton.1 hb])

theorem toFun_slot (x : ∀ b, (((oneTuple R M).level d).obj b).Homog)
    (w : (levelMod M d).toDGModule.Homog) :
    (C.maps (0 : Fin 1)).toFun (DGModule.slot x (0 : Fin 1) w) = unaryValue C w :=
  (C.maps (0 : Fin 1)).congr' fun b _ => by
    obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    exact Function.update_self _ _ _

include hC in
theorem sign_before_zero (e : ℤ) (f : Fin 1 → ℤ) :
    ((e * before (fibre C.indexHom (0 : Fin 1)) (0 : Fin 1) f).negOnePow : ℤ) = 1 := by
  rw [before_zero hC, mul_zero, Int.negOnePow_zero, Units.val_one]

include hC in
/-- The value on an element is the combination of the values on the generators. -/
theorem unaryValue_eq_extend {n : ℤ} (l : (levelMod M d).basis →₀ (levelAlg R.1 d).carrier)
    (hl : l ∈ (levelMod M d).degSubgroup n) :
    unaryValue C ⟨n, l, hl⟩ = (levelMod M d).extend (levelMod N d).toDGModule
      (fun j => unaryValue C ((levelMod M d).gen j)) l := by
  classical
  have hm : ∀ j, Finsupp.single j (l j) ∈ (levelMod M d).degSubgroup n := fun j =>
    (levelMod M d).single_mem (hl j) (sub_add_cancel _ _)
  have hz : (⟨n, l, hl⟩ : (levelMod M d).toDGModule.Homog) =
      ⟨n, ∑ j ∈ l.support, Finsupp.single j (l j), sum_mem fun j _ => hm j⟩ :=
    DGModule.Homog.ext rfl l.sum_single.symm
  rw [hz, Finsupp.linearCombination_apply, Finsupp.sum]
  let z : (levelMod M d).toDGModule.Homog := ⟨n, l, hl⟩
  have hsum := (C.maps (0 : Fin 1)).map_sum (mem_fibre_zero hC) (fun _ => z) l.support
    (fun j => Finsupp.single j (l j)) hm
  refine (toFun_slot (fun _ => z) _).symm.trans (hsum.trans (Finset.sum_congr rfl fun j _ => ?_))
  refine (toFun_slot (fun _ => z) _).trans ?_
  have e : (⟨n, Finsupp.single j (l j), hm j⟩ : (levelMod M d).toDGModule.Homog) =
      ((levelMod M d).gen j).smul (l j) (hl j) := by
    refine DGModule.Homog.ext (sub_add_cancel _ _).symm ?_
    show Finsupp.single j (l j) = l j • Finsupp.single j (1 : (levelAlg R.1 d).carrier)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (congrArg (unaryValue C) e).trans ?_
  have h := (toFun_slot (fun _ => (levelMod M d).gen j) _).symm.trans
    ((C.maps (0 : Fin 1)).map_smul' (mem_fibre_zero hC)
      (fun _ => (levelMod M d).gen j) (l j) (hl j))
  refine h.trans ((congrArg (fun s : ℤ => s • _) (sign_before_zero hC _ _)).trans
    ((one_smul ℤ _).trans ?_))
  exact congrArg (fun a : (levelAlg R.1 d).carrier => a • unaryValue C ((levelMod M d).gen j))
    (congrArg (fun φ : ((oneTuple R M).level d).alg ⟶ _ => φ.hom.toAlgHom (l j)) hC.1)

include hC in
theorem unaryValue_d_gen (j : (levelMod M d).basis) :
    (levelMod N d).toDGModule.d (unaryValue C ((levelMod M d).gen j)) =
      (levelMod M d).extend (levelMod N d).toDGModule
        (fun i => unaryValue C ((levelMod M d).gen i)) ((levelMod M d).differential j) := by
  refine ((C.maps (0 : Fin 1)).d_apply' (fun _ => (levelMod M d).gen j)).trans ?_
  refine (Finset.sum_congr (fibre_eq hC) fun _ _ => rfl).trans
    ((Finset.sum_singleton _ _).trans ?_)
  refine (congrArg (fun s : ℤ => s • _)
    ((congrArg (fun e : ℤ => (e.negOnePow : ℤ)) (one_mul _).symm).trans
      (sign_before_zero hC 1 _))).trans ((one_smul ℤ _).trans ((toFun_slot _ _).trans ?_))
  refine Eq.trans ?_ (unaryValue_eq_extend hC _ fun i => (levelMod M d).differential_mem j i)
  exact congrArg (unaryValue C) (DGModule.Homog.ext rfl ((levelMod M d).d_gen j))

/-- The map of modules given by a morphism of one-module tuples. -/
noncomputable def toLevelHom : LevelHom M N d :=
  (levelMod M d).lift (fun j => unaryValue C ((levelMod M d).gen j))
    (fun j => unaryValue_mem hC ((levelMod M d).gen j)) (unaryValue_d_gen hC)

theorem toLevelHom_gen (j : (levelMod M d).basis) :
    (toLevelHom hC).toLinearMap ((levelMod M d).gen j).val =
      unaryValue C ((levelMod M d).gen j) :=
  (levelMod M d).lift_gen _ _ _ j

theorem ofLevelHom_toLevelHom : ofLevelHom (toLevelHom hC) = C := by
  refine ModuleTuple.Hom.ext hC.1.symm hC.2.symm fun a x => ?_
  obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
  rw [ofLevelHom_apply]
  have h := (C.maps (0 : Fin 1)).congr' (x := fun _ : Fin 1 => x (0 : Fin 1)) (y := x)
    fun b _ => by
      obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
      rfl
  refine Eq.trans ?_ h
  exact (unaryValue_eq_extend hC _ (x (0 : Fin 1)).mem).symm

omit hC in
theorem toLevelHom_ofLevelHom (g : LevelHom M N d) : toLevelHom (isUnary_ofLevelHom g) = g := by
  refine (levelMod M d).hom_ext fun j => ?_
  exact (levelMod M d).lift_gen _ _ _ j

omit hC in
theorem ofLevelHom_comp (g : LevelHom M N d) (h : LevelHom N P d) :
    ofLevelHom (g ≫ h) = ofLevelHom g ≫ ofLevelHom h := by
  refine ModuleTuple.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm fun a x => ?_
  change _ = (Int.negOnePow (crossing _ _ _) : ℤ) • h.toLinearMap (g.toLinearMap (x a).val)
  rw [show crossing (ofLevelHom g).indexHom _ _ = 0 from crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

end DerivedGeometry
