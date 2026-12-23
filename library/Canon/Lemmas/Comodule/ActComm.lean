/-
Comodule maps are the linear maps that commute with the action of the linear functionals.
-/
import Canon.Lemmas.Comodule.Exact
import Canon.Lemmas.Comodule.FunctionalAction
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Comodule maps and the action of the linear functionals

Let `A` be a coalgebra over a field `k`. A linear functional `φ` on `A` acts on every
finite-dimensional right comodule `N` by `FDComod.act φ N`. Since the functionals separate the
points of `N ⊗ A`, the comodule structure can be read off from these actions:

* `FDComod.eq_zero_of_forall_rid_lTensor_eq_zero`: an element of `V ⊗ A` that every `id ⊗ φ` kills
  is zero.
* `FDComod.mem_homSubmodule_of_forall_act_comm`: a linear map between comodules that commutes
  with the action of every linear functional is a map of comodules.
* `FDComod.ofStable`, `FDComod.ofStableι`: a subspace stable under the action of all linear
  functionals is a subcomodule.
* `FDComod.eq_bot_or_eq_top_of_simple`: a simple comodule has no stable subspaces besides zero
  and itself.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

section Separation

omit [Coalgebra k A] in
/-- The linear functionals on a vector space separate its points. -/
theorem eq_zero_of_forall_dual_apply_eq_zero (a : A) (h : ∀ φ : A →ₗ[k] k, φ a = 0) : a = 0 := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  exact (Module.forall_dual_apply_eq_zero_iff k a).1 h

omit [Coalgebra k A] in
/-- An element of `V ⊗ A` that is killed by `id ⊗ φ` for every linear functional `φ` on `A` is
zero. -/
theorem eq_zero_of_forall_rid_lTensor_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    (t : V ⊗[k] A) (h : ∀ φ : A →ₗ[k] k, φ.lTensor V t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have key : ∀ (φ : A →ₗ[k] k) (s : V ⊗[k] A) (i : Module.Basis.ofVectorSpaceIndex k V),
      TensorProduct.equivFinsuppOfBasisLeft b (φ.lTensor V s) i =
        φ (TensorProduct.equivFinsuppOfBasisLeft b s i) := by
    intro φ s i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v a =>
      rw [LinearMap.lTensor_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  refine eq_zero_of_forall_dual_apply_eq_zero (k := k) _ fun φ => ?_
  rw [← key, h, map_zero, Finsupp.zero_apply]

end Separation

section ActComm

omit [Coalgebra k A] in
/-- Applying a functional to the second factor and then a linear map to the first is the same
as doing it in the other order. -/
theorem rid_lTensor_rTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (φ : A →ₗ[k] k) (t : V ⊗[k] A) :
    TensorProduct.rid k W (φ.lTensor W (f.rTensor A t)) =
      f (TensorProduct.rid k V (φ.lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A linear map between comodules that commutes with the action of every linear functional on
the coalgebra is a map of comodules. -/
theorem mem_homSubmodule_of_forall_act_comm {M N : FDComod k A} (f : M →ₗ[k] N)
    (h : ∀ φ : A →ₗ[k] k, f ∘ₗ act φ M = act φ N ∘ₗ f) : f ∈ homSubmodule M N := by
  rw [mem_homSubmodule]
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero]
  refine eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ => ?_
  rw [map_sub, sub_eq_zero]
  apply (TensorProduct.rid k N).injective
  rw [rid_lTensor_rTensor, ← act_apply, ← act_apply, ← LinearMap.comp_apply, ← h,
    LinearMap.comp_apply]

end ActComm

section Stable

variable (N : FDComod k A) (W : Submodule k N)

omit [Coalgebra k A] in
/-- Over a field, an element of `V ⊗ P` whose image in `(V / W) ⊗ P` is zero comes from
`W ⊗ P`. -/
theorem mem_range_rTensor_subtype {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (P : Type*) [AddCommMonoid P] [Module k P] {t : V ⊗[k] P} (ht : W.mkQ.rTensor P t = 0) :
    t ∈ LinearMap.range (W.subtype.rTensor P) := by
  have h := mem_range_rTensor_subtype_ker P W.mkQ ht
  rwa [Submodule.ker_mkQ] at h

/-- The coaction maps a subspace that is stable under the action of all linear functionals
into the image of `W ⊗ A`. -/
theorem coact_mem_range_rTensor_subtype
    (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) (w : W) :
    N.coact w ∈ LinearMap.range (W.subtype.rTensor A) := by
  refine mem_range_rTensor_subtype W A (eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ => ?_)
  apply (TensorProduct.rid k (N ⧸ W)).injective
  rw [rid_lTensor_rTensor, ← act_apply, map_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hW φ w w.2

/-- The coaction on a subspace stable under the action of all linear functionals. -/
noncomputable def stableCoact (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) :
    W →ₗ[k] W ⊗[k] A :=
  (LinearEquiv.ofInjective (W.subtype.rTensor A)
      (rTensor_injective A Subtype.val_injective)).symm.toLinearMap ∘ₗ
    (N.coact ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor A))
      (coact_mem_range_rTensor_subtype N W hW)

theorem rTensor_subtype_stableCoact (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) :
    W.subtype.rTensor A ∘ₗ stableCoact N W hW = N.coact ∘ₗ W.subtype := by
  refine LinearMap.ext fun v => ?_
  exact congrArg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective (W.subtype.rTensor A) (rTensor_injective A Subtype.val_injective))
    ((N.coact ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor A))
      (coact_mem_range_rTensor_subtype N W hW) v))

/-- A subspace of a comodule that is stable under the action of all linear functionals on the
coalgebra, as a comodule with the restricted coaction. -/
noncomputable def ofStable (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) : FDComod k A :=
  ofInjective N W.subtype Subtype.val_injective (stableCoact N W hW)
    (rTensor_subtype_stableCoact N W hW)

/-- The inclusion of a stable subspace is a map of comodules. -/
noncomputable def ofStableι (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) :
    ofStable N W hW ⟶ N :=
  ofInjectiveι N _ _ _ _

/-- A simple comodule has no subspaces stable under the action of all linear functionals
besides the zero subspace and the whole space. -/
theorem eq_bot_or_eq_top_of_simple [Simple N]
    (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hmono : Mono (ofStableι N W hW) := mono_of_injective Subtype.val_injective
  by_cases h0 : ofStableι N W hW = 0
  · left
    rw [eq_bot_iff]
    intro w hw
    have h1 : Hom.toLinearMap (ofStableι N W hW) = 0 := by rw [h0, toLinearMap_zero]
    exact LinearMap.congr_fun h1 (⟨w, hw⟩ : W)
  · right
    have hiso : IsIso (ofStableι N W hW) := (Simple.mono_isIso_iff_nonzero _).2 h0
    have hsurj := ((isIso_iff_bijective_toLinearMap _).1 hiso).2
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, hw⟩ := hsurj v
    rw [← hw]
    exact w.2

end Stable

end FDComod
