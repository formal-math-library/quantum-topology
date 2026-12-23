import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Carrier

/-!
# Tensor products of complexes of comodules

The tensor product of finitely many complexes of comodules, with the coaction that multiplies the
coactions on the factors, and its universal equivariant multilinear map.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.tensor M S`, `DerivedGeometry.ComoduleComplex.tensorMap M S`;
* `DerivedGeometry.ComoduleComplex.isEquivariant_tensorMap`;
* `DerivedGeometry.ComoduleComplex.tensorDesc f`: the linear map of a multilinear map, a map of
  complexes that is equivariant if `f` is.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}
  (M : Fin p → ComoduleComplex k H) (S : Finset (Fin p))

/-- The coaction on the tensor product. -/
def tensorCoact :
    (plainTensor M S).toComod.carrier →ₗ[k] (plainTensor M S).toComod.carrier ⊗[k] H :=
  (exists_plainTensor_factor M S fun d => (evalTensor (plainTensorMap M S) d H).compLinearMap
    fun a => ((M a.1).piece (d a)).coact).choose

theorem tensorCoact_evalAt (d : {a // a ∈ S} → ℤ)
    (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) :
    tensorCoact M S (evalAt (plainTensorMap M S) d v) =
      evalTensor (plainTensorMap M S) d H fun a => ((M a.1).piece (d a)).coact (v a) :=
  (exists_plainTensor_factor M S fun d => (evalTensor (plainTensorMap M S) d H).compLinearMap
    fun a => ((M a.1).piece (d a)).coact).choose_spec d v

/-- A product of pure tensors. -/
theorem prod_tmul {ι : Type*} [Fintype ι] (r s : ι → H) :
    ∏ a, r a ⊗ₜ[k] s a = (∏ a, r a) ⊗ₜ[k] ∏ a, s a := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert a U ha ih => simp [ha, ih]

/-- Coacting twice is the extension applied to the double coactions. -/
theorem assoc_rTensor_evalTensor (d : {a // a ∈ S} → ℤ)
    (t : ∀ a : {a // a ∈ S}, (M a.1).deg (d a) ⊗[k] H) :
    TensorProduct.assoc k _ H H
        ((tensorCoact M S).rTensor H (evalTensor (plainTensorMap M S) d H t)) =
      evalTensor (plainTensorMap M S) d (H ⊗[k] H) fun a =>
        TensorProduct.assoc k _ H H (((M a.1).piece (d a)).coact.rTensor H (t a)) := by
  refine congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := ((TensorProduct.assoc k _ H H).toLinearMap ∘ₗ
      (tensorCoact M S).rTensor H).compMultilinearMap (evalTensor (plainTensorMap M S) d H))
    (g := (evalTensor (plainTensorMap M S) d (H ⊗[k] H)).compLinearMap fun a =>
      (TensorProduct.assoc k _ H H).toLinearMap ∘ₗ ((M a.1).piece (d a)).coact.rTensor H)
    fun v r => ?_)) t
  simp only [LinearMap.compMultilinearMap_apply, _root_.MultilinearMap.compLinearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, evalTensor_tmul, LinearMap.rTensor_tmul,
    tensorCoact_evalAt]
  refine congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := ((TensorProduct.assoc k _ H H).toLinearMap ∘ₗ
      (TensorProduct.mk k _ H).flip (∏ a, r a)).compMultilinearMap
        (evalTensor (plainTensorMap M S) d H))
    (g := (evalTensor (plainTensorMap M S) d (H ⊗[k] H)).compLinearMap fun a =>
      (TensorProduct.assoc k _ H H).toLinearMap ∘ₗ (TensorProduct.mk k _ H).flip (r a))
    fun w s => ?_)) fun a => ((M a.1).piece (d a)).coact (v a)
  simp only [LinearMap.compMultilinearMap_apply, _root_.MultilinearMap.compLinearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
    evalTensor_tmul, TensorProduct.assoc_tmul, prod_tmul]

/-- The position of the differential lowers its degree. -/
abbrev lowerAt (d : {a // a ∈ S} → ℤ) (a : {a // a ∈ S}) : {a // a ∈ S} → ℤ :=
  Function.update d a (d a - 1)

open Classical in
/-- The differential at one position and the identity at the others. -/
def lowerMap (d : {a // a ∈ S} → ℤ) (a b : {a // a ∈ S}) :
    (M b.1).deg (d b) →ₗ[k] (M b.1).deg (lowerAt S d a b) :=
  (Comod.Hom.toLinearMap (if b = a then (M b.1).d else 𝟙 (M b.1).toComod) ∘ₗ
      ((M b.1).deg (d b)).subtype).codRestrict _ fun v => by
    by_cases h : b = a
    · subst h
      simp only [lowerAt, Function.update_self]
      exact (M b.1).d_mem v.2
    · simp only [lowerAt, Function.update_of_ne h, if_neg h]
      exact v.2

open Classical in
theorem coact_lowerMap (d : {a // a ∈ S} → ℤ) (a b : {a // a ∈ S}) (v : (M b.1).deg (d b)) :
    ((M b.1).piece (lowerAt S d a b)).coact (lowerMap M S d a b v) =
      (lowerMap M S d a b).rTensor H (((M b.1).piece (d b)).coact v) := by
  refine (M b.1).injective_rTensor_subtype _ ?_
  rw [rTensor_subtype_piece_coact, ← LinearMap.rTensor_comp_apply, lowerMap,
    LinearMap.subtype_comp_codRestrict, LinearMap.rTensor_comp_apply,
    rTensor_subtype_piece_coact]
  exact Comod.Hom.comm_apply _ v.1

/-- The sign of the differential at one position. -/
def lowerSign (d : {a // a ∈ S} → ℤ) (a : {a // a ∈ S}) : ℤ :=
  ((before S a.1 fun b => if h : b ∈ S then d ⟨b, h⟩ else 0).negOnePow : ℤ)

/-- The differential of a value. -/
theorem diff_evalAt {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {N : ComoduleComplex k H}
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) :
    N.diff (evalAt f d v) = ∑ a : {a // a ∈ S},
      lowerSign S d a • evalAt f (lowerAt S d a) fun b => lowerMap M S d a b (v b) := by
  classical
  refine (f.d_apply' _).trans ?_
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg₂ (fun (s : ℤ) (w : N.toComod.carrier) => s • w) ?_ ?_
  · refine congrArg (fun e => ((before S a.1 e).negOnePow : ℤ)) (funext fun b => ?_)
    by_cases h : b ∈ S
    · rw [fillTuple_of_mem _ _ h, dif_pos h]
    · simp [fillTuple, h, DGModule.zeroHomog]
  · refine f.congr' fun b hb => ?_
    rw [fillTuple_of_mem _ _ hb]
    rcases eq_or_ne b a.1 with rfl | hne
    · rw [DGModule.slot, Function.update_self]
      refine DGModule.Homog.ext ?_ ?_
      · simp [DGModule.Homog.boundary, fillTuple_of_mem _ _ hb, lowerAt]
      · simp [DGModule.Homog.boundary, fillTuple_of_mem _ _ hb, lowerMap]
    · have hne' : (⟨b, hb⟩ : {a // a ∈ S}) ≠ a := fun e => hne (congrArg Subtype.val e)
      rw [DGModule.slot, Function.update_of_ne hne, fillTuple_of_mem _ _ hb]
      refine DGModule.Homog.ext ?_ ?_
      · simp [lowerAt, Function.update_of_ne hne']
      · simp [lowerMap, hne']

/-- The differential of the tensor product commutes with the coaction. -/
theorem tensorCoact_diff :
    tensorCoact M S ∘ₗ (plainTensor M S).diff =
      (plainTensor M S).diff.rTensor H ∘ₗ tensorCoact M S := by
  classical
  refine plainTensor_hom_ext M S fun d v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorCoact_evalAt, diff_evalAt, map_sum]
  have key : ∀ t : ∀ b : {a // a ∈ S}, (M b.1).deg (d b) ⊗[k] H,
      (plainTensor M S).diff.rTensor H (evalTensor (plainTensorMap M S) d H t) =
        ∑ a : {a // a ∈ S}, lowerSign S d a • evalTensor (plainTensorMap M S) (lowerAt S d a) H
          fun b => (lowerMap M S d a b).rTensor H (t b) := by
    intro t
    refine (congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
      (f := ((plainTensor M S).diff.rTensor H).compMultilinearMap
        (evalTensor (plainTensorMap M S) d H))
      (g := ∑ a : {a // a ∈ S}, lowerSign S d a •
        (evalTensor (plainTensorMap M S) (lowerAt S d a) H).compLinearMap
          fun b => (lowerMap M S d a b).rTensor H)
      fun w r => ?_)) t).trans ?_
    · simp only [LinearMap.compMultilinearMap_apply, _root_.MultilinearMap.sum_apply,
        LinearMap.rTensor_tmul, evalTensor_tmul]
      rw [diff_evalAt, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun a _ => (TensorProduct.smul_tmul' _ _ _).symm.trans
        (congrArg (lowerSign S d a • ·) (evalTensor_tmul (plainTensorMap M S) _ H
          (fun b => lowerMap M S d a b (w b)) r).symm)
    · rw [_root_.MultilinearMap.sum_apply]
      rfl
  rw [key]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, tensorCoact_evalAt]
  exact congrArg _ (congrArg _ (funext fun b => coact_lowerMap M S d a b (v b)))

/-- The coaction keeps degrees. -/
theorem tensorCoact_mem {n : ℤ} {x : (plainTensor M S).toComod.carrier}
    (hx : x ∈ (plainTensor M S).deg n) :
    tensorCoact M S x ∈ LinearMap.range (((plainTensor M S).deg n).subtype.rTensor H) := by
  let x' : TensorIndex M S →₀ k := x
  change tensorCoact M S x' ∈ _
  have e : x' = x'.support.sum fun i => x' i • Finsupp.single i (1 : k) := by
    conv_lhs => rw [← Finsupp.sum_single x', Finsupp.sum]
    simp
  rw [e]
  erw [map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  erw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain rfl : ∑ a, (i a).1 = n := by
    by_contra hne
    exact Finsupp.mem_support_iff.1 hi (eq_zero_of_mem_groundDeg k
      (show n - (tensorModel M S).degree i ≠ 0 from sub_ne_zero.2 (Ne.symm hne)) (hx i))
  rw [← evalAt_plainTensorMap_basis M S i, tensorCoact_evalAt]
  exact evalTensor_mem (plainTensorMap M S) _ H _

/-- The tensor product of finitely many complexes of comodules. -/
def tensor : ComoduleComplex k H where
  toComod :=
    { carrier := (plainTensor M S).toComod.carrier
      coact := tensorCoact M S
      coassoc := plainTensor_hom_ext M S fun d v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCoact_evalAt]
        rw [assoc_rTensor_evalTensor]
        refine Eq.trans ?_ (lTensor_evalTensor (plainTensorMap M S) d
          (Bialgebra.comulAlgHom k H) fun a => ((M a.1).piece (d a)).coact (v a)).symm
        exact congrArg _ (funext fun a => ((M a.1).piece (d a)).coassoc_apply (v a))
      counit := plainTensor_hom_ext M S fun d v => by
        rw [LinearMap.comp_apply, tensorCoact_evalAt]
        refine (lTensor_evalTensor (plainTensorMap M S) d
          (Bialgebra.counitAlgHom k H) _).trans ?_
        refine (congrArg (evalTensor (plainTensorMap M S) d k) (funext fun a =>
          LinearMap.congr_fun ((M a.1).piece (d a)).counit (v a))).trans ?_
        refine (evalTensor_tmul (plainTensorMap M S) d k v fun _ => 1).trans ?_
        rw [Finset.prod_const_one]
        rfl }
  deg := (plainTensor M S).deg
  isInternal := (plainTensor M S).isInternal
  coact_mem hx := tensorCoact_mem M S hx
  d := Comod.ofHom (plainTensor M S).diff (tensorCoact_diff M S)
  d_mem {_ x} hx := (plainTensor M S).d_mem (x := x) hx
  d_d := Comod.hom_ext (show (plainTensor M S).diff ∘ₗ (plainTensor M S).diff = 0 from
    LinearMap.ext fun x => (plainTensor M S).diff_diff x)

/-- The universal multilinear map to the tensor product. -/
def tensorMap : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).toDGModule) S
    (tensor M S).toDGModule :=
  plainTensorMap M S

/-- The universal map is equivariant. -/
theorem isEquivariant_tensorMap : IsEquivariant (tensorMap M S) :=
  (isEquivariant_iff _).2 (tensorCoact_evalAt M S)

/-- Linear maps out of the tensor product are determined on the values of the universal map. -/
theorem tensor_hom_ext {W : Type*} [AddCommGroup W] [Module k W]
    {g g' : (tensor M S).toComod.carrier →ₗ[k] W}
    (h : ∀ d v, g (evalAt (tensorMap M S) d v) = g' (evalAt (tensorMap M S) d v)) : g = g' :=
  plainTensor_hom_ext M S h

/-- A tuple of the adapted bases gives a member of a basis of the tensor product. -/
def tensorBasis : Module.Basis (TensorIndex M S) k (tensor M S).toComod.carrier :=
  Finsupp.basisSingleOne

theorem tensorBasis_apply (i : TensorIndex M S) :
    tensorBasis M S i = evalAt (tensorMap M S) (fun a => (i a).1)
      (fun a => (M a.1).basisIn (i a).1 (i a).2) :=
  (congrFun Finsupp.coe_basisSingleOne i).trans (evalAt_plainTensorMap_basis M S i).symm

variable {M S} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {N : ComoduleComplex k H}
  (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)

/-- The linear map out of the tensor product of a multilinear map. -/
def tensorDesc : (tensor M S).toComod.carrier →ₗ[k] N.toComod.carrier :=
  (exists_plainTensor_factor M S (evalAt f)).choose

theorem tensorDesc_evalAt (d : {a // a ∈ S} → ℤ) (v : ∀ a : {a // a ∈ S}, (M a.1).deg (d a)) :
    tensorDesc f (evalAt (tensorMap M S) d v) = evalAt f d v :=
  (exists_plainTensor_factor M S (evalAt f)).choose_spec d v

/-- The linear map of a multilinear map gives it back. -/
theorem tensorDesc_tensorMap (x : ∀ a, (M a).toDGModule.Homog) :
    tensorDesc f ((tensorMap M S).toFun x) = f.toFun x := by
  rw [← evalAt_apply (tensorMap M S) x, tensorDesc_evalAt, evalAt_apply]

/-- The linear map of a multilinear map keeps degrees. -/
theorem tensorDesc_mem {n : ℤ} {x : (tensor M S).toComod.carrier} (hx : x ∈ (tensor M S).deg n) :
    tensorDesc f x ∈ N.deg n := by
  let x' : TensorIndex M S →₀ k := x
  change tensorDesc f x' ∈ N.deg n
  rw [← (tensorBasis M S).linearCombination_repr x', Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul, tensorBasis_apply, tensorDesc_evalAt]
  obtain rfl : ∑ a, (i a).1 = n := by
    by_contra hne
    exact Finsupp.mem_support_iff.1 hi (eq_zero_of_mem_groundDeg k
      (show n - (tensorModel M S).degree i ≠ 0 from sub_ne_zero.2 (Ne.symm hne)) (hx i))
  exact Submodule.smul_mem _ _ (toFun_fillTuple_mem f _ _)

/-- The linear map of a multilinear map commutes with the differentials. -/
theorem tensorDesc_diff :
    tensorDesc f ∘ₗ (tensor M S).diff = N.diff ∘ₗ tensorDesc f := by
  refine tensor_hom_ext M S fun d v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorDesc_evalAt, diff_evalAt, diff_evalAt,
    map_sum]
  simp only [map_zsmul, tensorDesc_evalAt]

/-- The linear map of an equivariant multilinear map commutes with the coactions. -/
theorem coact_tensorDesc (hf : IsEquivariant f) :
    N.toComod.coact ∘ₗ tensorDesc f =
      (tensorDesc f).rTensor H ∘ₗ (tensor M S).toComod.coact := by
  refine tensor_hom_ext M S fun d v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorDesc_evalAt, (isEquivariant_iff f).1 hf,
    (isEquivariant_iff _).1 (isEquivariant_tensorMap M S)]
  exact congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := evalTensor f d H)
    (g := ((tensorDesc f).rTensor H).compMultilinearMap (evalTensor (tensorMap M S) d H))
    fun w r => by simp [evalTensor_tmul, tensorDesc_evalAt])) _

end DerivedGeometry.ComoduleComplex
