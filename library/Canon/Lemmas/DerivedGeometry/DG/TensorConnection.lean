import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.Horizontal
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor

/-!
# Tensor products of connections

The tensor product over `R` of semifree modules with connections along `δ` has the connection
given by the Leibniz rule, and the universal multilinear map commutes with it.

## Main definitions and results

* `DerivedGeometry.tensorConnection M S`: the tensor product with its connection.
* `DerivedGeometry.horizontalDefect_semifreeTensorMap`: the universal map is horizontal.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

open ConnectionTuples (horizontalDefect degree_slot_derive isGradedMultilinear_horizontalDefect)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R} {p : ℕ}
  (M : Fin p → ConnectionModule δ) (S : Finset (Fin p))

/-- The semifree tensor product underlying a tensor product of connections. -/
noncomputable abbrev connectionTensorModule : SemifreeModule R.obj :=
  semifreeTensor (𝟙 R.obj) (fun a => (M a).toSemifree) S

/-- The universal multilinear map to the tensor product. -/
noncomputable abbrev connectionTensorMap :
    MultilinearMap (𝟙 R.obj) (fun a => (M a).toSemifree.toDGModule) S
      (connectionTensorModule M S).toDGModule :=
  semifreeTensorMap (𝟙 R.obj) (fun a => (M a).toSemifree) S

/-- The connection of a generator of the tensor product, by the Leibniz rule. -/
noncomputable def tensorDelGen (i : (connectionTensorModule M S).basis) :
    (connectionTensorModule M S).basis →₀ R.obj.carrier :=
  ∑ a ∈ S, (connectionTensorMap M S).toFun (DGModule.slot (genTuple i) a
    ((M a).derive (genTuple (M := fun a => (M a).toSemifree) (S := S) i a)))

/-- The connection of the tensor product, on combinations of generators. -/
noncomputable def tensorDel :
    (connectionTensorModule M S).toDGModule.carrier →+ (connectionTensorModule M S).toDGModule.carrier :=
  let D : ((connectionTensorModule M S).basis →₀ R.obj.carrier) →+
      ((connectionTensorModule M S).basis →₀ R.obj.carrier) :=
    Finsupp.liftAddHom fun i => AddMonoidHom.mk'
      (fun r => Finsupp.single i (δ.toLinearMap r) + r • tensorDelGen M S i)
      fun r r' => by simp only [map_add, add_smul, Finsupp.single_add]; abel
  D

theorem tensorDel_single (i : (connectionTensorModule M S).basis) (r : R.obj.carrier) :
    (show (connectionTensorModule M S).basis →₀ R.obj.carrier from
      tensorDel M S (Finsupp.single i r : (connectionTensorModule M S).basis →₀ R.obj.carrier)) =
      Finsupp.single i (δ.toLinearMap r) + r • tensorDelGen M S i :=
  Finsupp.liftAddHom_apply_single _ i r

/-- The Leibniz rule. -/
theorem tensorDel_smul (r : R.obj.carrier) (u : (connectionTensorModule M S).toDGModule.carrier) :
    tensorDel M S (r • u) = δ.toLinearMap r • u + r • tensorDel M S u := by
  let C := (connectionTensorModule M S).basis →₀ R.obj.carrier
  let D : C →+ C := tensorDel M S
  suffices h : ∀ v : C, D (r • v) = δ.toLinearMap r • v + r • D v from h u
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp only [smul_zero, map_zero, add_zero]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel
  | single i c =>
    have hD : ∀ c, D (Finsupp.single i c) =
        Finsupp.single i (δ.toLinearMap c) + c • tensorDelGen M S i := tensorDel_single M S i
    rw [Finsupp.smul_single, smul_eq_mul, hD, hD, δ.map_mul, Finsupp.single_add, smul_add,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_smul, add_assoc]

/-- The connection has degree zero. -/
theorem tensorDel_mem {n : ℤ} {u : (connectionTensorModule M S).toDGModule.carrier}
    (hu : u ∈ (connectionTensorModule M S).toDGModule.deg n) :
    tensorDel M S u ∈ (connectionTensorModule M S).toDGModule.deg n := by
  let T := connectionTensorModule M S
  have hgen : ∀ i, tensorDelGen M S i ∈ T.toDGModule.deg (T.degree i) := fun i => by
    refine sum_mem fun a _ => ?_
    have h := (connectionTensorMap M S).mem' (DGModule.slot (genTuple i) a
      ((M a).derive (genTuple (M := fun a => (M a).toSemifree) (S := S) i a)))
    simp only [degree_slot_derive] at h
    exact (congrArg (fun z => _ ∈ T.toDGModule.deg z)
      (sum_degree_genTuple (M := fun a => (M a).toSemifree) (S := S) i)).mp h
  let C := T.basis →₀ R.obj.carrier
  let D : C →+ C := tensorDel M S
  let P : AddSubgroup C := T.degSubgroup n
  have key : ∀ (v : C), v ∈ P → D v ∈ P := fun v hv => by
    rw [← v.sum_single, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [show D (Finsupp.single i (v i)) = _ from tensorDel_single M S i (v i)]
    refine add_mem (T.single_mem (δ.map_mem (hv i)) (sub_add_cancel _ _)) ?_
    have h := T.toDGModule.smul_mem (hv i) (hgen i)
    rwa [sub_add_cancel] at h
  exact key u hu

/-- The connection of a generator. -/
theorem tensorDel_gen (i : (connectionTensorModule M S).basis) :
    tensorDel M S ((connectionTensorModule M S).gen i).val = tensorDelGen M S i := by
  refine (tensorDel_single M S i 1).trans ?_
  rw [δ.map_one, Finsupp.single_zero, one_smul, zero_add]

/-- The universal map commutes with the connections. -/
theorem horizontalDefect_semifreeTensorMap (x : ∀ a, ((M a).toSemifree.toDGModule).Homog) :
    horizontalDefect M (tensorDel M S) S (connectionTensorMap M S).toFun x = 0 := by
  refine (isGradedMultilinear_horizontalDefect (M := M) (D := tensorDel M S)
    (tensorDel_mem M S) (tensorDel_smul M S) (connectionTensorMap M S).isGradedMultilinear).eq_zero
      (fun i => sub_eq_zero.2 ?_) x
  exact (congrArg (tensorDel M S) (semifreeTensorMap_genTuple _ _ _ i)).trans (tensorDel_gen M S i)

/-- The connection of a value of the universal map. -/
theorem tensorDel_universal (x : ∀ a, ((M a).toSemifree.toDGModule).Homog) :
    tensorDel M S ((connectionTensorMap M S).toFun x) =
      ∑ a ∈ S, (connectionTensorMap M S).toFun (DGModule.slot x a ((M a).derive (x a))) :=
  sub_eq_zero.1 (horizontalDefect_semifreeTensorMap M S x)

/-- The connection commutes with the differential on generators. -/
theorem tensorDel_d_gen (i : (connectionTensorModule M S).basis) :
    tensorDel M S ((connectionTensorModule M S).toDGModule.d ((connectionTensorModule M S).gen i).val) =
      (connectionTensorModule M S).toDGModule.d (tensorDel M S ((connectionTensorModule M S).gen i).val) := by
  rw [← semifreeTensorMap_genTuple (𝟙 R.obj) (fun a => (M a).toSemifree) S i,
    MultilinearMap.d_apply', map_sum, tensorDel_universal, map_sum]
  let g := genTuple (M := fun a => (M a).toSemifree) (S := S) i
  calc
    ∑ a ∈ S, tensorDel M S (((before S a fun b => (g b).degree).negOnePow : ℤ) •
        (connectionTensorMap M S).toFun (DGModule.slot g a (g a).boundary))
      = ∑ a ∈ S, ∑ b ∈ S, ((before S a fun b => (g b).degree).negOnePow : ℤ) •
          (connectionTensorMap M S).toFun (DGModule.slot (DGModule.slot g a (g a).boundary) b
            ((M b).derive (DGModule.slot g a (g a).boundary b))) :=
        Finset.sum_congr rfl fun a _ => by rw [map_zsmul, tensorDel_universal, Finset.smul_sum]
    _ = ∑ b ∈ S, ∑ a ∈ S, ((before S a fun b => (g b).degree).negOnePow : ℤ) •
          (connectionTensorMap M S).toFun (DGModule.slot (DGModule.slot g b ((M b).derive (g b))) a
            (DGModule.slot g b ((M b).derive (g b)) a).boundary) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        congr 2
        rcases eq_or_ne a b with rfl | h
        · simp only [DGModule.slot, Function.update_self, Function.update_idem]
          refine congrArg (Function.update g a) (DGModule.Homog.ext rfl ?_)
          exact (M a).del_d (g a).val
        · simp only [DGModule.slot, Function.update_of_ne h, Function.update_of_ne h.symm,
            Function.update_comm h]
    _ = ∑ b ∈ S, (connectionTensorModule M S).toDGModule.d ((connectionTensorMap M S).toFun
          (DGModule.slot g b ((M b).derive (g b)))) :=
        Finset.sum_congr rfl fun b _ => by
          rw [MultilinearMap.d_apply']
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 3
          exact congrArg (before S a) (funext fun c => (degree_slot_derive g b c).symm)

/-- The connection commutes with the differential. -/
theorem tensorDel_d (u : (connectionTensorModule M S).toDGModule.carrier) :
    tensorDel M S ((connectionTensorModule M S).toDGModule.d u) =
      (connectionTensorModule M S).toDGModule.d (tensorDel M S u) := by
  let T := connectionTensorModule M S
  let E : T.toDGModule.carrier →+ T.toDGModule.carrier :=
    (tensorDel M S).comp T.toDGModule.d - T.toDGModule.d.comp (tensorDel M S)
  suffices h : E = 0 from sub_eq_zero.1 (DFunLike.congr_fun h u)
  have hsmul : ∀ (m : ℤ) (a : R.obj.carrier), a ∈ R.obj.deg m → ∀ v,
      E (a • v) = (m.negOnePow : ℤ) • (a • E v) := by
    intro m a ha v
    simp only [E, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
    rw [T.toDGModule.d_smul v ha, map_add, map_zsmul, tensorDel_smul, tensorDel_smul,
      tensorDel_smul, map_add, T.toDGModule.d_smul v (δ.map_mem ha),
      T.toDGModule.d_smul _ ha, δ.map_d, smul_sub, smul_sub, smul_add]
    abel
  have hgen : ∀ i, E (T.gen i).val = 0 := fun i => sub_eq_zero.2 (tensorDel_d_gen M S i)
  let E' : (T.basis →₀ R.obj.carrier) →+ (T.basis →₀ R.obj.carrier) := E
  suffices h : E' = 0 from h
  refine Finsupp.addHom_ext fun i c => ?_
  change E' (Finsupp.single i c) = 0
  induction c using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [Finsupp.single_zero, map_zero]
  | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, add_zero]
  | @homogeneous m a =>
    have h := (hsmul m a a.2 (T.gen i).val).trans (by rw [hgen, smul_zero, smul_zero])
    refine Eq.trans (congrArg E' ?_) h
    change _ = (a : R.obj.carrier) • Finsupp.single i (1 : R.obj.carrier)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The tensor product over `R` of modules with connections, with the connection given by the
Leibniz rule. -/
noncomputable def tensorConnection : ConnectionModule δ where
  toSemifree := connectionTensorModule M S
  del := tensorDel M S
  del_mem := tensorDel_mem M S
  del_smul := tensorDel_smul M S
  del_d := tensorDel_d M S

end DerivedGeometry
