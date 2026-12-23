/-
Finite-dimensional subcomodules of the regular comodule of a coalgebra over a field.
-/
import Canon.Lemmas.Comodule.CoeffSpan
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional subcomodules of the regular comodule

Let `A` be a coalgebra over a field `k`, in any universe. The linear functionals on `A` act on
`A` by `FDComod.regAct`. A finite-dimensional subspace of `A` stable under this action is the
image of a finite-dimensional comodule, and there are enough of them.

* `FDComod.orbitSpan a`: the elements `regAct φ a`; a finite-dimensional stable subspace
  containing `a`.
* `FDComod.regularSub W hW`: the comodule of a finite-dimensional stable subspace `W`, with its
  injection `FDComod.regularSubι W` into `A`, of image `W`.
* `FDComod.coeffMap_counit_comp`: an element of `W` is the matrix coefficient of the counit at
  itself.
* `FDComod.toRegularSub`: a coefficient map with image in `W` is a map of comodules to
  `regularSub W hW`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The counit of the action of a functional on the coalgebra gives back the functional. -/
theorem counit_regAct (φ : A →ₗ[k] k) (a : A) :
    Coalgebra.counit (R := k) (regAct φ a) = φ a := by
  have h : ∀ t : A ⊗[k] A, Coalgebra.counit (R := k) (TensorProduct.rid k A (φ.lTensor A t)) =
      φ (TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [regAct_apply, h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The counit acts on the coalgebra as the identity. -/
theorem regAct_counit (a : A) : regAct (Coalgebra.counit (R := k)) a = a := by
  rw [regAct_apply, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

omit [Coalgebra k A] in
/-- Contracting two factors one after the other is contracting their tensor product. -/
theorem rid_lTensor_rid_lTensor_assoc {V : Type*} [AddCommGroup V] [Module k V]
    (φ ψ : A →ₗ[k] k) (s : (V ⊗[k] A) ⊗[k] A) :
    TensorProduct.rid k V (φ.lTensor V
        (TensorProduct.rid k (V ⊗[k] A) (ψ.lTensor (V ⊗[k] A) s))) =
      TensorProduct.rid k V ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor V
        (TensorProduct.assoc k V A A s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul t b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v a => simp [smul_smul, mul_comm]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Acting by `ψ` and then by `φ` on the coalgebra is acting by their convolution. -/
theorem regAct_regAct (φ ψ : A →ₗ[k] k) (a : A) :
    regAct φ (regAct ψ a) =
      regAct (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) a := by
  rw [regAct_apply φ, regAct_apply ψ, ← rid_lTensor_rTensor Coalgebra.comul ψ,
    rid_lTensor_rid_lTensor_assoc, Coalgebra.coassoc_apply, regAct_apply,
    ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc]

/-- The elements obtained from `a` by the action of the linear functionals. -/
def orbitSpan (a : A) : Submodule k A :=
  LinearMap.range
    ({ toFun := fun φ => regAct φ a
       map_add' := fun φ ψ => by
         simp only [regAct_apply, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
       map_smul' := fun (c : k) φ => by
         simp only [regAct_apply, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
           RingHom.id_apply] } : (A →ₗ[k] k) →ₗ[k] A)

theorem mem_orbitSpan {a b : A} : b ∈ orbitSpan (k := k) a ↔ ∃ φ : A →ₗ[k] k, regAct φ a = b :=
  Iff.rfl

/-- An element lies in the space of the elements obtained from it by the action. -/
theorem self_mem_orbitSpan (a : A) : a ∈ orbitSpan (k := k) a :=
  mem_orbitSpan.2 ⟨Coalgebra.counit, regAct_counit a⟩

/-- The elements obtained from `a` form a stable subspace. -/
theorem regAct_mem_orbitSpan (a : A) (φ : A →ₗ[k] k) {b : A} (hb : b ∈ orbitSpan (k := k) a) :
    regAct φ b ∈ orbitSpan (k := k) a := by
  obtain ⟨ψ, rfl⟩ := mem_orbitSpan.1 hb
  exact mem_orbitSpan.2 ⟨_, (regAct_regAct φ ψ a).symm⟩

/-- The elements obtained from `a` form a finite-dimensional subspace. -/
instance finite_orbitSpan (a : A) : Module.Finite k (orbitSpan (k := k) a) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) a)
  classical
  have hle : orbitSpan (k := k) a ≤ Submodule.span k ↑(S.image Prod.fst) := by
    intro b hb
    obtain ⟨φ, rfl⟩ := mem_orbitSpan.1 hb
    rw [regAct_apply, hS, map_sum, map_sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hp))
  exact Submodule.finiteDimensional_of_le hle

variable (W : Submodule k A) [Module.Finite k W]

/-- The injection into the coalgebra of the coordinate space of a finite-dimensional subspace:
the coordinate space lives in the universe of the field. -/
def regularSubι : (Fin (Module.finrank k W) → k) →ₗ[k] A :=
  W.subtype ∘ₗ (Module.finBasis k W).equivFun.symm.toLinearMap

omit [Coalgebra k A] in
theorem regularSubι_injective : Function.Injective (regularSubι W) :=
  Subtype.val_injective.comp (Module.finBasis k W).equivFun.symm.injective

omit [Coalgebra k A] in
theorem range_regularSubι : LinearMap.range (regularSubι W) = W := by
  rw [regularSubι, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

omit [Coalgebra k A] in
theorem regularSubι_mem (x : Fin (Module.finrank k W) → k) : regularSubι W x ∈ W :=
  ((Module.finBasis k W).equivFun.symm x).2

variable (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, regAct φ w ∈ W)

include hW in
/-- The comultiplication sends a stable subspace into its tensor product with the coalgebra. -/
theorem comul_regularSubι_mem (x : Fin (Module.finrank k W) → k) :
    Coalgebra.comul (R := k) (regularSubι W x) ∈
      LinearMap.range ((regularSubι W).rTensor A) := by
  have h : Coalgebra.comul (R := k) (regularSubι W x) ∈
      LinearMap.range (W.subtype.rTensor A) := by
    refine mem_range_rTensor_subtype W A (eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ => ?_)
    apply (TensorProduct.rid k (A ⧸ W)).injective
    rw [rid_lTensor_rTensor, ← regAct_apply, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hW φ _ (regularSubι_mem W x)
  obtain ⟨y, hy⟩ := h
  refine ⟨(Module.finBasis k W).equivFun.toLinearMap.rTensor A y, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, ← hy]
  congr 2
  ext w
  simp [regularSubι]

/-- The coaction on the coordinate space of a stable subspace. -/
def regularSubCoact :
    (Fin (Module.finrank k W) → k) →ₗ[k] (Fin (Module.finrank k W) → k) ⊗[k] A :=
  (LinearEquiv.ofInjective ((regularSubι W).rTensor A)
      (rTensor_injective A (regularSubι_injective W))).symm.toLinearMap ∘ₗ
    (Coalgebra.comul ∘ₗ regularSubι W).codRestrict _ (comul_regularSubι_mem W hW)

theorem rTensor_regularSubι_coact (x : Fin (Module.finrank k W) → k) :
    (regularSubι W).rTensor A (regularSubCoact W hW x) =
      Coalgebra.comul (R := k) (regularSubι W x) :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective ((regularSubι W).rTensor A)
      (rTensor_injective A (regularSubι_injective W)))
    ((Coalgebra.comul ∘ₗ regularSubι W).codRestrict _ (comul_regularSubι_mem W hW) x))

/-- A finite-dimensional subspace of the coalgebra stable under the linear functionals, as a
comodule by the comultiplication. -/
def regularSub : FDComod k A where
  carrier := Fin (Module.finrank k W) → k
  coact := regularSubCoact W hW
  coassoc := by
    refine LinearMap.ext fun x => rTensor_injective (A ⊗[k] A) (regularSubι_injective W) ?_
    have h1 : ∀ t : ((Fin (Module.finrank k W) → k) ⊗[k] A) ⊗[k] A,
        (regularSubι W).rTensor (A ⊗[k] A) (TensorProduct.assoc k _ A A t) =
          TensorProduct.assoc k A A A (((regularSubι W).rTensor A).rTensor A t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul s b =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => rfl
        | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
      | add p q hp hq => simp only [map_add, hp, hq]
    have h2 : (regularSubι W).rTensor A ∘ₗ regularSubCoact W hW =
        Coalgebra.comul ∘ₗ regularSubι W :=
      LinearMap.ext (rTensor_regularSubι_coact W hW)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, ← LinearMap.rTensor_comp_apply, h2, LinearMap.rTensor_comp_apply,
      rTensor_regularSubι_coact, rTensor_lTensor_apply, rTensor_regularSubι_coact,
      Coalgebra.coassoc_apply]
  counit := by
    refine LinearMap.ext fun x => rTensor_injective k (regularSubι_injective W) ?_
    simp only [LinearMap.comp_apply]
    rw [rTensor_lTensor_apply, rTensor_regularSubι_coact, Coalgebra.lTensor_counit_comul]
    rfl

/-- The injection of `regularSub W hW` into the coalgebra. -/
def regularSubIncl : regularSub W hW →ₗ[k] A := regularSubι W

theorem regularSubIncl_injective : Function.Injective (regularSubIncl W hW) :=
  regularSubι_injective W

theorem regularSubIncl_mem (x : regularSub W hW) : regularSubIncl W hW x ∈ W :=
  regularSubι_mem W x

theorem exists_regularSubIncl_eq {a : A} (ha : a ∈ W) :
    ∃ x : regularSub W hW, regularSubIncl W hW x = a :=
  ((range_regularSubι W).symm ▸ ha : a ∈ LinearMap.range (regularSubι W))

theorem rTensor_regularSubIncl_coact (x : regularSub W hW) :
    (regularSubIncl W hW).rTensor A ((regularSub W hW).coact x) =
      Coalgebra.comul (R := k) (regularSubIncl W hW x) :=
  rTensor_regularSubι_coact W hW x

/-- The injection of `regularSub W hW` into the coalgebra intertwines the actions. -/
theorem regularSubIncl_act (φ : A →ₗ[k] k) (x : regularSub W hW) :
    regularSubIncl W hW (act φ (regularSub W hW) x) = regAct φ (regularSubIncl W hW x) := by
  rw [act_apply, ← rid_lTensor_rTensor, rTensor_regularSubIncl_coact, regAct_apply]

/-- An element of a stable subspace is the matrix coefficient of the counit at itself. -/
theorem coeffMap_counit_comp (x : regularSub W hW) :
    coeffMap (regularSub W hW) (Coalgebra.counit ∘ₗ regularSubIncl W hW) x =
      regularSubIncl W hW x := by
  rw [coeffMap_apply, LinearMap.rTensor_comp, LinearMap.comp_apply,
    rTensor_regularSubIncl_coact, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
    one_smul]

/-- The coordinates of the elements of a stable subspace, valued in its comodule. -/
def regularSubCoord : W →ₗ[k] regularSub W hW := (Module.finBasis k W).equivFun.toLinearMap

theorem regularSubIncl_coord (w : W) : regularSubIncl W hW (regularSubCoord W hW w) = w :=
  congrArg Subtype.val ((Module.finBasis k W).equivFun.symm_apply_apply w)

/-- A coefficient map whose values lie in a stable subspace, as a map of comodules into it. -/
def toRegularSub (M : FDComod k A) (ξ : M →ₗ[k] k) (h : ∀ v, coeffMap M ξ v ∈ W) :
    M ⟶ regularSub W hW :=
  ofHom (regularSubCoord W hW ∘ₗ (coeffMap M ξ).codRestrict W h) <| by
    refine mem_homSubmodule_of_forall_act_comm _ fun φ => LinearMap.ext fun v => ?_
    apply regularSubIncl_injective W hW
    simp [regularSubIncl_act, regularSubIncl_coord, coeffMap_act]

theorem regularSubIncl_toRegularSub (M : FDComod k A) (ξ : M →ₗ[k] k)
    (h : ∀ v, coeffMap M ξ v ∈ W) (v : M) :
    regularSubIncl W hW (Hom.toLinearMap (toRegularSub W hW M ξ h) v) = coeffMap M ξ v :=
  regularSubIncl_coord W hW _

end FDComod
