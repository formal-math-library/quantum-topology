/-
Tests for algebras in the category of representations of the h-adic quantum group.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Ext
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.FurtherTheory.HadicRepAlgebra
import Canon.Lemmas.FurtherTheory.AdjointAction
import Canon.Lemmas.FurtherTheory.HadicRep.Mon
import Canon.QuantumGroup.HadicLocallyFiniteRep.Sanity
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRep.Sanity

/-!
# Tests for algebras in the category of representations of the h-adic quantum group

The algebras in the sense of the definition are the monoid objects of the monoidal category of
representations that are spanned by images of representations of finite rank (`equivMon`). In terms
of generators they are the locally finite module algebras over the quantum group
(`exists_iff_isModuleAlgebra`), and over a torus the algebras graded by the weights
(`exists_iff_graded`). Those without torsion are the ones that are ind-objects of the category of
weight representations (`isTorsionFree_iff`).

Examples are every algebra with the trivial action and the tensor product of a representation and
its dual, which is the algebra of its endomorphisms with the adjoint action. Polynomials on which
the Cartan subalgebra acts by the derivative are no example, because weight vectors do not span.
-/

noncomputable section

namespace FurtherTheory.HadicRepAlgebraSanity

open PowerSeries TensorProduct QuantumGroup

universe u₁ u₂ u₃ u₄

variable {𝔥 : Type u₁} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type u₂} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Locally

variable {A : Type u₄} [AddCommGroup A] [Module ℂ⟦X⟧ A] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A}

/-- Images of vectors of weight `l` have weight `l`. -/
theorem apply_mem_weightSpace {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] A}
    (hf : IsEquivariant op W f) {l : Module.Dual ℂ 𝔥} {w : W.M}
    (hw : w ∈ HadicWeightRep.weightSpace W.H l) :
    f w ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l := by
  rw [HadicWeightRep.mem_weightSpace] at *
  intro x
  exact (LinearMap.congr_fun (hf (.inl x)) w).symm.trans
    ((congrArg f (hw x)).trans (map_smul f _ _))

variable (Λ B α op) in
/-- The span of the images of the vectors of weight `l`. -/
def weightSpan (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ A :=
  Submodule.span ℂ⟦X⟧ {a | ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A),
    IsEquivariant op W f ∧ ∃ w ∈ HadicWeightRep.weightSpace W.H l, f w = a}

theorem iSup_weightSpan (h : IsHadicRep Λ B α op) : ⨆ l, weightSpan Λ B α op l = ⊤ := by
  refine eq_top_iff.2 (le_of_eq_of_le (Eq.symm h) ?_)
  refine iSup_le fun W => iSup_le fun f => iSup_le fun hf => ?_
  rintro _ ⟨w, rfl⟩
  have hw : w ∈ ⨆ l, HadicWeightRep.weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem l w hw => exact Submodule.mem_iSup_of_mem l (Submodule.subset_span ⟨W, f, hf, w, hw, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- The images of the vectors of weight `l` span the weight space. -/
theorem weightSpace_eq_weightSpan (h : IsHadicRep Λ B α op) (l : Module.Dual ℂ 𝔥) :
    HadicWeightRep.weightSpace (fun x => op (.inl x)) l = weightSpan Λ B α op l := by
  refine (congrFun (((HadicWeightRep.iSupIndep_weightSpace
    fun x => op (.inl x)).le_iff_eq_of_iSup_eq_top (iSup_weightSpan h)).1 fun l => ?_) l).symm
  refine Submodule.span_le.2 ?_
  rintro _ ⟨W, f, hf, w, hw, rfl⟩
  exact apply_mem_weightSpace hf hw

/-- **Weight vectors** span a locally finite representation. -/
theorem iSup_weightSpace (h : IsHadicRep Λ B α op) :
    ⨆ l, HadicWeightRep.weightSpace (fun x => op (.inl x)) l = ⊤ :=
  (iSup_congr fun l => weightSpace_eq_weightSpan h l).trans (iSup_weightSpan h)

/-! ### The relations of the quantum group -/

section Relations

/-- The elements of `𝔥` act linearly. -/
theorem op_H_add (h : IsHadicRep Λ B α op) (x y : 𝔥) :
    op (.inl (x + y)) = op (.inl x) + op (.inl y) :=
  h.hom_ext fun W f hf w => by
    rw [LinearMap.add_apply, ← hf.apply, ← hf.apply, ← hf.apply, ← map_add]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (map_add W.H x y)

theorem op_H_smul (h : IsHadicRep Λ B α op) (c : ℂ) (x : 𝔥) :
    op (.inl (c • x)) = C c • op (.inl x) :=
  h.hom_ext fun W f hf w => by
    rw [LinearMap.smul_apply, ← hf.apply, ← hf.apply, ← map_smul]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (map_smulₛₗ W.H c x)

theorem op_H_comm (h : IsHadicRep Λ B α op) (x y : 𝔥) :
    op (.inl x) * op (.inl y) = op (.inl y) * op (.inl x) :=
  h.hom_ext fun W f hf w => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hf.apply, ← hf.apply, ← hf.apply,
      ← hf.apply]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (HadicWeightRep.H_mul_comm W x y)

/-- `E i` has weight `α i`. -/
theorem op_lie_H_E (h : IsHadicRep Λ B α op) (x : 𝔥) (i : ι) :
    op (.inl x) * op (.inr (.inl i)) - op (.inr (.inl i)) * op (.inl x) =
      C (α i x) • op (.inr (.inl i)) :=
  h.hom_ext fun W f hf w => by
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ← hf.apply, ← hf.apply,
      ← hf.apply, ← hf.apply, LinearMap.smul_apply, ← hf.apply, ← map_sub, ← map_smul]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (W.lie_H_E x i)

/-- `F i` has weight `-α i`. -/
theorem op_lie_H_F (h : IsHadicRep Λ B α op) (x : 𝔥) (i : ι) :
    op (.inl x) * op (.inr (.inr i)) - op (.inr (.inr i)) * op (.inl x) =
      -(C (α i x) • op (.inr (.inr i))) :=
  h.hom_ext fun W f hf w => by
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ← hf.apply, ← hf.apply,
      ← hf.apply, ← hf.apply, LinearMap.neg_apply, LinearMap.smul_apply, ← hf.apply, ← map_sub,
      ← map_smul, ← map_neg]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (W.lie_H_F x i)

/-- `(q_i - q_i⁻¹) [E i, F j]` is `K_i - K_i⁻¹` for `i = j` and else zero. -/
theorem op_lie_E_F (h : IsHadicRep Λ B α op) (i j : ι) {l : Module.Dual ℂ 𝔥} {a : A}
    (ha : a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (op (.inr (.inl i)) (op (.inr (.inr j)) a) - op (.inr (.inr j)) (op (.inr (.inl i)) a)) =
      if i = j then ((hadicPow (B l (α i)) : ℂ⟦X⟧) - (hadicPow (-B l (α i)) : ℂ⟦X⟧)) • a
      else 0 := by
  have hB : ∀ l m : Module.Dual ℂ 𝔥, HadicWeightRep.pairing B l m = B l m :=
    HadicWeightRep.pairing_eq_form (α := α)
  rw [weightSpace_eq_weightSpan h] at ha
  refine Submodule.span_induction (p := fun a _ => _ • (op (.inr (.inl i)) (op (.inr (.inr j)) a) -
    op (.inr (.inr j)) (op (.inr (.inl i)) a)) = if i = j then _ • a else 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨W, f, hf, w, hw, rfl⟩
    rw [← hf.apply, ← hf.apply, ← hf.apply, ← hf.apply, ← map_sub, ← map_smul]
    refine (congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (W.lie_E_F i j)).trans ?_
    split_ifs
    · rw [LinearMap.sub_apply, W.K_apply _ l w hw, W.K_apply _ l w hw, hB, hB, map_neg, ← sub_smul,
        map_smul]
    · rw [LinearMap.zero_apply, map_zero]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm, smul_add, hx, hy]
    split_ifs
    · rw [smul_add]
    · rw [add_zero]
  · intro s x _ hx
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, smul_comm, hx]
    split_ifs
    · rw [smul_comm]
    · rw [smul_zero]

theorem qSerre_apply {M N : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N]
    [Module ℂ⟦X⟧ N] (v : ℂ⟦X⟧ˣ) (n : ℕ) {f : M →ₗ[ℂ⟦X⟧] N} {a b : Module.End ℂ⟦X⟧ M}
    {a' b' : Module.End ℂ⟦X⟧ N} (ha : ∀ w, a' (f w) = f (a w)) (hb : ∀ w, b' (f w) = f (b w))
    (w : M) : qSerre ℂ⟦X⟧ v n a' b' (f w) = f (qSerre ℂ⟦X⟧ v n a b w) := by
  have hpow : ∀ (k : ℕ) (w : M), (a' ^ k) (f w) = f ((a ^ k) w) := by
    intro k
    induction k with
    | zero => exact fun w => rfl
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ha, ih]
  simp only [qSerre, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
    map_smul, hpow, hb]

/-- The quantum Serre relations. -/
theorem op_serre_E (h : IsHadicRep Λ B α op) (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (op (.inr (.inl i))) (op (.inr (.inl j))) = 0 :=
  h.hom_ext fun W f hf w => by
    rw [← HadicWeightRep.pairing_eq_form (α := α)] at hn
    rw [qSerre_apply _ n (fun w => (hf.apply (.inr (.inl i)) w).symm)
      fun w => (hf.apply (.inr (.inl j)) w).symm]
    exact (congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (W.serre_E i j hij n hn)).trans
      (map_zero f)

theorem op_serre_F (h : IsHadicRep Λ B α op) (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (op (.inr (.inr i))) (op (.inr (.inr j))) = 0 :=
  h.hom_ext fun W f hf w => by
    rw [← HadicWeightRep.pairing_eq_form (α := α)] at hn
    rw [qSerre_apply _ n (fun w => (hf.apply (.inr (.inr i)) w).symm)
      fun w => (hf.apply (.inr (.inr j)) w).symm]
    exact (congrArg (fun P : Module.End ℂ⟦X⟧ W.M => f (P w)) (W.serre_F i j hij n hn)).trans
      (map_zero f)

/-- The weights lie in `Λ`. -/
theorem mem_of_weightSpace_ne_bot (h : IsHadicRep Λ B α op) (l : Module.Dual ℂ 𝔥)
    (hl : HadicWeightRep.weightSpace (fun x => op (.inl x)) l ≠ ⊥) : l ∈ Λ := by
  rw [weightSpace_eq_weightSpan h, weightSpan, Ne, Submodule.span_eq_bot] at hl
  push Not at hl
  obtain ⟨_, ⟨W, f, -, w, hw, rfl⟩, hne⟩ := hl
  refine W.mem_of_weightSpace_ne_bot l fun h0 => hne ?_
  rw [h0, Submodule.mem_bot] at hw
  rw [hw, map_zero]

/-- There is an operator that multiplies the vectors of weight `l` by `q ^ (l, μ)`. -/
theorem exists_opK (h : IsHadicRep Λ B α op) (μ : Module.Dual ℂ 𝔥) :
    ∃ K : Module.End ℂ⟦X⟧ A, ∀ l, ∀ a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l,
      K a = (hadicPow (HadicWeightRep.pairing B l μ) : ℂ⟦X⟧) • a := by
  classical
  have hint : DirectSum.IsInternal (HadicWeightRep.weightSpace fun x => op (.inl x)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨HadicWeightRep.iSupIndep_weightSpace _, iSup_weightSpace h⟩
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (HadicWeightRep.weightSpace fun x => op (.inl x))) hint
  refine ⟨e.toLinearMap ∘ₗ DirectSum.lmap (fun l =>
    (hadicPow (HadicWeightRep.pairing B l μ) : ℂ⟦X⟧) • LinearMap.id) ∘ₗ e.symm.toLinearMap,
    fun l a ha => ?_⟩
  have he : e.symm a = DirectSum.lof ℂ⟦X⟧ _
      (fun l => HadicWeightRep.weightSpace (fun x => op (.inl x)) l) l ⟨a, ha⟩ := by
    rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
    exact (DirectSum.coeLinearMap_of
      (HadicWeightRep.weightSpace fun x => op (.inl x)) l ⟨a, ha⟩).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, he,
    DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul]
  refine congrArg _ ?_
  rw [DirectSum.lof_eq_of]
  exact DirectSum.coeLinearMap_of _ l ⟨a, ha⟩

/-- A locally finite representation on a free module of finite rank is a weight representation. -/
def toWeightRep {A : Type} [AddCommGroup A] [Module ℂ⟦X⟧ A] [Module.Free ℂ⟦X⟧ A]
    [Module.Finite ℂ⟦X⟧ A] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A} (h : IsHadicRep Λ B α op) :
    HadicWeightRep Λ B α where
  M := A
  H := ⟨⟨fun x => op (.inl x), op_H_add h⟩, op_H_smul h⟩
  E i := op (.inr (.inl i))
  F i := op (.inr (.inr i))
  K μ := (exists_opK h μ).choose
  iSup_weightSpace := iSup_weightSpace h
  mem_of_weightSpace_ne_bot := mem_of_weightSpace_ne_bot h
  K_apply μ := (exists_opK h μ).choose_spec
  lie_H_E := op_lie_H_E h
  lie_H_F := op_lie_H_F h
  lie_E_F i j := by
    refine HadicWeightRep.ext_of_iSup_weightSpace (iSup_weightSpace h) fun l a ha => ?_
    refine (op_lie_E_F h i j ha).trans ?_
    split_ifs
    · rw [LinearMap.sub_apply, (exists_opK h _).choose_spec l a ha,
        (exists_opK h _).choose_spec l a ha, HadicWeightRep.pairing_eq_form (α := α),
        HadicWeightRep.pairing_eq_form (α := α), map_neg, sub_smul]
    · rfl
  serre_E i j hij n hn := op_serre_E h i j hij n (by
    rwa [HadicWeightRep.pairing_eq_form (α := α)] at hn)
  serre_F i j hij n hn := op_serre_F h i j hij n (by
    rwa [HadicWeightRep.pairing_eq_form (α := α)] at hn)

end Relations

end Locally

section ModuleAlgebra

variable {A : Type u₄} [Ring A] [Algebra ℂ⟦X⟧ A]

/-- **Module algebras**, in the generators: `h (a b)` is the product of `Δ h` applied to `a ⊗ b`,
for `Δ x = x ⊗ 1 + 1 ⊗ x`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, where
`K_i` multiplies a vector of weight `l` by `q ^ (l, α i)`, and `h 1` is `ε h` times `1`. -/
structure IsModuleAlgebra (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
    (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A) : Prop where
  map_one : ∀ g, op g 1 = 0
  H_mul : ∀ x a b, op (.inl x) (a * b) = op (.inl x) a * b + a * op (.inl x) b
  E_mul : ∀ i l a, ∀ b ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l,
    op (.inr (.inl i)) (a * b) = (hadicPow (B l (α i)) : ℂ⟦X⟧) • (op (.inr (.inl i)) a * b) +
      a * op (.inr (.inl i)) b
  F_mul : ∀ i l, ∀ a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l, ∀ b,
    op (.inr (.inr i)) (a * b) = op (.inr (.inr i)) a * b +
      (hadicPow (-B l (α i)) : ℂ⟦X⟧) • (a * op (.inr (.inr i)) b)

variable {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A}

/-- The product of a locally finite representation is a morphism if and only if the rules for the
products of elements hold. -/
theorem isModuleAlgebra_iff (h : IsHadicRep Λ B α op) :
    IsModuleAlgebra B α op ↔ (∀ g, op g 1 = 0) ∧
      ∀ (W W' : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A) (f' : W'.M →ₗ[ℂ⟦X⟧] A),
        IsEquivariant op W f → IsEquivariant op W' f' →
          IsEquivariant op (W.tensorObj W') (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') := by
  have hB : ∀ l m : Module.Dual ℂ 𝔥, HadicWeightRep.pairing B l m = B l m :=
    HadicWeightRep.pairing_eq_form (α := α)
  constructor
  · refine fun hA => ⟨hA.map_one, fun W W' f f' hf hf' g => TensorProduct.ext' fun w w' => ?_⟩
    have h := LinearMap.congr_fun (hf g) w
    have h' := LinearMap.congr_fun (hf' g) w'
    obtain x | i | i := g
    · exact (congrArg₂ (· * f' w' + f w * ·) h h').trans (hA.H_mul x _ _).symm
    · clear h'
      revert w'
      refine LinearMap.congr_fun (HadicWeightRep.ext_of_iSup_weightSpace W'.iSup_weightSpace
        (f := (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') ∘ₗ (W.tensorObj W').E i ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ W.M W'.M w)
        (g := op (.inr (.inl i)) ∘ₗ (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ W.M W'.M w) fun l w' hw' => ?_)
      change f (W.E i w) * f' (W'.K (α i) w') + f w * f' (W'.E i w') =
        op (.inr (.inl i)) (f w * f' w')
      rw [hA.E_mul i l _ _ (apply_mem_weightSpace hf' hw'), W'.K_apply (α i) l w' hw', map_smul, hB,
        mul_smul_comm]
      exact congrArg₂ (fun a b => (hadicPow (B l (α i)) : ℂ⟦X⟧) • (a * f' w') + f w * b) h
        (LinearMap.congr_fun (hf' (.inr (.inl i))) w')
    · clear h
      revert w
      refine LinearMap.congr_fun (HadicWeightRep.ext_of_iSup_weightSpace W.iSup_weightSpace
        (f := (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') ∘ₗ (W.tensorObj W').F i ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ W.M W'.M).flip w')
        (g := op (.inr (.inr i)) ∘ₗ (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f') ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ W.M W'.M).flip w') fun l w hw => ?_)
      change f (W.F i w) * f' w' + f (W.K (-α i) w) * f' (W'.F i w') =
        op (.inr (.inr i)) (f w * f' w')
      rw [hA.F_mul i l _ (apply_mem_weightSpace hf hw), W.K_apply (-α i) l w hw, map_smul, hB,
        map_neg, smul_mul_assoc]
      exact congrArg₂ (fun a b => a * f' w' + (hadicPow (-B l (α i)) : ℂ⟦X⟧) • (f w * b))
        (LinearMap.congr_fun (hf (.inr (.inr i))) w) h'
  · rintro ⟨h1, hmul⟩
    have hm : ∀ {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] A} {f' : W'.M →ₗ[ℂ⟦X⟧] A},
        IsEquivariant op W f → IsEquivariant op W' f' → ∀ g w w',
          (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f')
            (generatorOp (W.tensorObj W') g (w ⊗ₜ w')) = op g (f w * f' w') :=
      fun hf hf' g w w' => LinearMap.congr_fun (hmul _ _ _ _ hf hf' g) (w ⊗ₜ w')
    refine ⟨h1, fun x a b => ?_, fun i l a b hb => ?_, fun i l a ha b => ?_⟩
    · revert a
      refine LinearMap.congr_fun (h.hom_ext (T := op (.inl x) ∘ₗ
        LinearMap.mulRight ℂ⟦X⟧ b) (T' := LinearMap.mulRight ℂ⟦X⟧ b ∘ₗ op (.inl x) +
          LinearMap.mulRight ℂ⟦X⟧ (op (.inl x) b)) fun W f hf w => ?_)
      revert b
      refine LinearMap.congr_fun (h.hom_ext (T := op (.inl x) ∘ₗ
        LinearMap.mulLeft ℂ⟦X⟧ (f w)) (T' := LinearMap.mulLeft ℂ⟦X⟧ (op (.inl x) (f w)) +
          LinearMap.mulLeft ℂ⟦X⟧ (f w) ∘ₗ op (.inl x)) fun W' f' hf' w' => ?_)
      refine (hm hf hf' (.inl x) w w').symm.trans ?_
      exact congrArg₂ (· * f' w' + f w * ·) (LinearMap.congr_fun (hf (.inl x)) w)
        (LinearMap.congr_fun (hf' (.inl x)) w')
    · rw [weightSpace_eq_weightSpan h] at hb
      refine Submodule.span_induction (p := fun b _ => op (.inr (.inl i)) (a * b) =
        (hadicPow (B l (α i)) : ℂ⟦X⟧) • (op (.inr (.inl i)) a * b) + a * op (.inr (.inl i)) b)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨W', f', hf', w', hw', rfl⟩
        revert a
        refine LinearMap.congr_fun (h.hom_ext
          (T := op (.inr (.inl i)) ∘ₗ LinearMap.mulRight ℂ⟦X⟧ (f' w'))
          (T' := (hadicPow (B l (α i)) : ℂ⟦X⟧) • (LinearMap.mulRight ℂ⟦X⟧ (f' w') ∘ₗ
            op (.inr (.inl i))) + LinearMap.mulRight ℂ⟦X⟧ (op (.inr (.inl i)) (f' w')))
          fun W f hf w => ?_)
        refine (hm hf hf' (.inr (.inl i)) w w').symm.trans ?_
        change f (W.E i w) * f' (W'.K (α i) w') + f w * f' (W'.E i w') = _
        rw [W'.K_apply (α i) l w' hw', map_smul, hB, mul_smul_comm]
        exact congrArg₂ (fun a b => (hadicPow (B l (α i)) : ℂ⟦X⟧) • (a * f' w') + f w * b)
          (LinearMap.congr_fun (hf (.inr (.inl i))) w)
          (LinearMap.congr_fun (hf' (.inr (.inl i))) w')
      · simp
      · intro x y _ _ hx hy
        rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add, smul_add]
        abel
      · intro s x _ hx
        rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm, mul_smul_comm, smul_add,
          smul_comm s]
    · rw [weightSpace_eq_weightSpan h] at ha
      refine Submodule.span_induction (p := fun a _ => op (.inr (.inr i)) (a * b) =
        op (.inr (.inr i)) a * b + (hadicPow (-B l (α i)) : ℂ⟦X⟧) • (a * op (.inr (.inr i)) b))
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨W, f, hf, w, hw, rfl⟩
        revert b
        refine LinearMap.congr_fun (h.hom_ext
          (T := op (.inr (.inr i)) ∘ₗ LinearMap.mulLeft ℂ⟦X⟧ (f w))
          (T' := LinearMap.mulLeft ℂ⟦X⟧ (op (.inr (.inr i)) (f w)) +
            (hadicPow (-B l (α i)) : ℂ⟦X⟧) • (LinearMap.mulLeft ℂ⟦X⟧ (f w) ∘ₗ op (.inr (.inr i))))
          fun W' f' hf' w' => ?_)
        refine (hm hf hf' (.inr (.inr i)) w w').symm.trans ?_
        change f (W.F i w) * f' w' + f (W.K (-α i) w) * f' (W'.F i w') = _
        rw [W.K_apply (-α i) l w hw, map_smul, hB, map_neg, smul_mul_assoc]
        exact congrArg₂ (fun a b => a * f' w' + (hadicPow (-B l (α i)) : ℂ⟦X⟧) • (f w * b))
          (LinearMap.congr_fun (hf (.inr (.inr i))) w)
          (LinearMap.congr_fun (hf' (.inr (.inr i))) w')
      · simp
      · intro x y _ _ hx hy
        rw [add_mul, map_add, hx, hy, map_add, add_mul, add_mul, smul_add]
        abel
      · intro s x _ hx
        rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc, smul_mul_assoc, smul_add,
          smul_comm s]

end ModuleAlgebra

/-! ### Monoid objects -/

section MonoidObjects

open CategoryTheory MonoidalCategory MonObj

/-- The tensor product of two representations of finite rank is their tensor product as weight
representations. -/
theorem tensor_ofRep (W W' : HadicWeightRep Λ B α) :
    HadicRep.ofRep W ⊗ HadicRep.ofRep W' = HadicRep.ofRep (W ⊗ W') := by
  have e (z : W.M ⊗[ℂ⟦X⟧] W'.M) : TensorProduct.map .id .id z = z :=
    LinearMap.congr_fun TensorProduct.map_id z
  have h : (fun g => HadicRep.tensorOp (.ofRep W) (.ofRep W') g 0 1) =
      generatorOp (W.tensorObj W') := funext fun g => LinearMap.ext fun z =>
    (congrArg (HadicRep.tensorOp (.ofRep W) (.ofRep W') g 0 1) (e z)).symm.trans
      ((LinearMap.congr_fun (HadicRep.isEquivariant_map (M := .ofRep W) (N := .ofRep W')
        (f := .id) (f' := .id) (fun _ => rfl) (fun _ => rfl) g) z).symm.trans (e _))
  change HadicRep.tensor _ _ = HadicRep.ofRep (W.tensorObj W')
  rw [HadicRep.tensor, HadicRep.ofRep]
  congr

/-- **Algebras are monoid objects**: the algebras in the sense of the definition are the monoid
objects of the monoidal category of representations of the quantum group. -/
def equivMon : HadicRepAlgebra.{u₁, u₂, 0} Λ B α ≃ Mon (HadicRep Λ B α) where
  toFun := HadicRepAlgebra.toMon
  invFun := .ofMon
  left_inv := by
    rintro @⟨A, r, a, op, h, h₁, h₂⟩
    have hr : (HadicRepAlgebra.toMon ⟨A, op, h, h₁, h₂⟩).X.monRing = r := Ring.ext rfl rfl
    have key {r' : Ring A} (hr : r' = r) {a' : @Algebra ℂ⟦X⟧ A _ r'.toSemiring}
        (ha : ∀ s, @algebraMap _ _ _ _ a' s = @algebraMap _ _ _ _ a s) : HEq a' a := by
      subst hr
      exact heq_of_eq (Algebra.algebra_ext a' a ha)
    rw [HadicRepAlgebra.toMon, HadicRepAlgebra.ofMon]
    congr
    · exact key hr fun s => (congrArg (s • ·) (map_one (algebraMap ℂ⟦X⟧ A))).trans
        (Algebra.algebraMap_eq_smul_one s).symm
    all_goals exact proof_irrel_heq _ _
  right_inv := by
    rintro ⟨M, hM⟩
    exact congrArg (@Mon.mk _ _ _ M) (MonObj.ext _ _
      (HadicRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)))

end MonoidObjects

/-! ### Module algebras and graded algebras -/

/-- The image of a locally finite representation is locally finite. -/
theorem isHadicRep_map {A A' : Type*} [AddCommGroup A] [Module ℂ⟦X⟧ A] [AddCommGroup A']
    [Module ℂ⟦X⟧ A'] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A} {op' : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A'}
    (h : IsHadicRep Λ B α op) (p : A →ₗ[ℂ⟦X⟧] A') (hp : Function.Surjective p)
    (hop : ∀ g a, p (op g a) = op' g (p a)) : IsHadicRep Λ B α op' := by
  refine eq_top_iff.2 ((LinearMap.range_eq_top.2 hp).ge.trans ?_)
  rw [LinearMap.range_eq_map, ← (show _ = _ from h), Submodule.map_iSup]
  refine iSup_le fun W => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun f => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hf => ?_
  rw [← LinearMap.range_comp]
  exact le_iSup_of_le W (le_iSup₂_of_le (p ∘ₗ f) (fun g => LinearMap.ext fun w =>
    (congrArg p (LinearMap.congr_fun (hf g) w)).trans (hop g (f w))) le_rfl)

section Rules

variable (X : HadicRepAlgebra Λ B α)

/-- An algebra in the sense of the definition is a module algebra. -/
theorem isModuleAlgebra : IsModuleAlgebra B α X.op :=
  (isModuleAlgebra_iff X.iSup_range).2 ⟨X.op_one, X.isEquivariant_mul⟩

/-- The unit has weight zero. -/
theorem one_mem_weightSpace : (1 : X) ∈ HadicWeightRep.weightSpace (fun x => X.op (.inl x)) 0 :=
  HadicWeightRep.mem_weightSpace.2 fun x => by
    rw [X.op_one, LinearMap.zero_apply, map_zero, zero_smul]

/-- **Weights add**: the algebra is graded by `Λ`. -/
theorem mul_mem_weightSpace {l m : Module.Dual ℂ 𝔥} {a b : X}
    (ha : a ∈ HadicWeightRep.weightSpace (fun x => X.op (.inl x)) l)
    (hb : b ∈ HadicWeightRep.weightSpace (fun x => X.op (.inl x)) m) :
    a * b ∈ HadicWeightRep.weightSpace (fun x => X.op (.inl x)) (l + m) := by
  rw [HadicWeightRep.mem_weightSpace] at *
  intro x
  rw [(isModuleAlgebra X).H_mul, ha x, hb x, smul_mul_assoc, mul_smul_comm, ← add_smul,
    LinearMap.add_apply, map_add]

end Rules

/-- **Module algebras**: the algebras in the sense of the definition are the locally finite module
algebras over the quantum group. -/
theorem exists_iff_isModuleAlgebra {A : Type u₄} [Ring A] [Algebra ℂ⟦X⟧ A]
    (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A) :
    (∃ (X : HadicRepAlgebra.{u₁, u₂, u₄} Λ B α) (e : A ≃ₐ[ℂ⟦X⟧] X),
      ∀ g a, e (op g a) = X.op g (e a)) ↔
      IsHadicRep Λ B α op ∧ IsModuleAlgebra B α op := by
  constructor
  · rintro ⟨X, e, he⟩
    have hX := isModuleAlgebra X
    have hw : ∀ {l a}, a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l →
        e a ∈ HadicWeightRep.weightSpace (fun x => X.op (.inl x)) l := fun ha =>
      HadicWeightRep.mem_weightSpace.2 fun x => by
        rw [← he, HadicWeightRep.mem_weightSpace.1 ha x, map_smul]
    refine ⟨isHadicRep_map X.iSup_range e.symm.toLinearMap e.symm.surjective
      fun g a => ?_, fun g => ?_, fun x a b => ?_, fun i l a b hb => ?_, fun i l a ha b => ?_⟩
    · exact e.symm_apply_eq.2 ((congrArg _ (e.apply_symm_apply a).symm).trans (he g _).symm)
    · exact e.injective (by rw [he, map_one, hX.map_one, map_zero])
    · exact e.injective (by simp only [he, map_mul, map_add, hX.H_mul])
    · exact e.injective (by simp only [he, map_mul, map_add, map_smul, hX.E_mul i l _ _ (hw hb)])
    · exact e.injective (by simp only [he, map_mul, map_add, map_smul, hX.F_mul i l _ (hw ha)])
  · rintro ⟨h, hA⟩
    exact ⟨⟨A, op, h, hA.map_one, ((isModuleAlgebra_iff h).1 hA).2⟩, AlgEquiv.refl, fun _ _ => rfl⟩

/-- **Graded algebras**: for a torus, a datum without simple roots, the algebras in the sense of the
definition are the algebras graded by `Λ`, on which `x` in `𝔥` multiplies an element of degree `l`
by `l x`. -/
theorem exists_iff_graded [IsEmpty ι] [DecidableEq Λ] {A : Type u₄} [Ring A] [Algebra ℂ⟦X⟧ A]
    (H : 𝔥 → Module.End ℂ⟦X⟧ A) :
    (∃ (X : HadicRepAlgebra.{u₁, u₂, u₄} Λ B α) (e : A ≃ₐ[ℂ⟦X⟧] X),
      ∀ x a, e (H x a) = X.op (.inl x) (e a)) ↔
      ∃ 𝒜 : Λ → Submodule ℂ⟦X⟧ A, Nonempty (GradedAlgebra 𝒜) ∧
        ∀ l, ∀ a ∈ 𝒜 l, ∀ x, H x a = C ((l : Module.Dual ℂ 𝔥) x) • a := by
  let op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A := Sum.elim H 0
  refine Iff.trans
    (exists_congr fun X => exists_congr fun e => ⟨fun h => ?_, fun h x => h (.inl x)⟩)
    ((exists_iff_isModuleAlgebra op).trans ⟨?_, ?_⟩)
  · rintro (x | i | i)
    exacts [h x, isEmptyElim i, isEmptyElim i]
  · rintro ⟨h, hA⟩
    have hl : ∀ l ∉ Λ, HadicWeightRep.weightSpace H l = ⊥ := fun l hl =>
      not_not.1 fun h0 => hl (mem_of_weightSpace_ne_bot h l h0)
    have hI : DirectSum.IsInternal fun l : Λ => HadicWeightRep.weightSpace H l := by
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨(HadicWeightRep.iSupIndep_weightSpace H).comp Subtype.val_injective, ?_⟩
      refine eq_top_iff.2 ((iSup_weightSpace h).ge.trans (iSup_le fun l => ?_))
      by_cases hlΛ : l ∈ Λ
      · exact le_iSup (fun l : Λ => HadicWeightRep.weightSpace H l) ⟨l, hlΛ⟩
      · exact (hl l hlΛ).le.trans bot_le
    refine ⟨fun l => HadicWeightRep.weightSpace H l, ⟨{ hI.chooseDecomposition with
      one_mem := ?_, mul_mem := fun l m a b ha hb => ?_ }⟩,
      fun l a ha x => HadicWeightRep.mem_weightSpace.1 ha x⟩
    · exact HadicWeightRep.mem_weightSpace.2 fun x => by
        rw [show H x 1 = 0 from hA.map_one (.inl x), AddSubgroup.coe_zero, LinearMap.zero_apply,
          map_zero, zero_smul]
    · rw [HadicWeightRep.mem_weightSpace] at *
      intro x
      rw [show H x (a * b) = _ from hA.H_mul x a b, show op (.inl x) a = _ from ha x,
        show op (.inl x) b = _ from hb x, smul_mul_assoc, mul_smul_comm, ← add_smul,
        AddSubgroup.coe_add, LinearMap.add_apply, map_add]
  · rintro ⟨𝒜, ⟨_⟩, h⟩
    have hH : ∀ x a b, H x (a * b) = H x a * b + a * H x b := fun x a b => by
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul, add_mul]; abel
      | @homogeneous l a =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add, mul_add]; abel
        | @homogeneous m b =>
          rw [h _ _ (SetLike.mul_mem_graded a.2 b.2), h l a a.2, h m b b.2, smul_mul_assoc,
            mul_smul_comm, ← add_smul, AddSubgroup.coe_add, LinearMap.add_apply, map_add]
    refine ⟨eq_top_iff.2 fun a _ => ?_, ?_, hH, isEmptyElim, isEmptyElim⟩
    · induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
      | @homogeneous l a =>
        refine Submodule.mem_iSup_of_mem (HadicWeightRep.charRep l.1 l.2 isEmptyElim)
          (Submodule.mem_iSup_of_mem (LinearMap.toSpanSingleton ℂ⟦X⟧ A a)
            (Submodule.mem_iSup_of_mem ?_ ⟨(1 : ℂ⟦X⟧), one_smul _ _⟩))
        rintro (x | i | i)
        · refine LinearMap.ext_ring ?_
          change (C (l.1 x) • (1 : ℂ⟦X⟧)) • (a : A) = H x ((1 : ℂ⟦X⟧) • (a : A))
          rw [one_smul, h l a a.2, smul_eq_mul, mul_one]
        all_goals exact isEmptyElim i
    · rintro (x | i | i)
      · refine (h 0 1 SetLike.GradedOne.one_mem x).trans ?_
        rw [AddSubgroup.coe_zero, LinearMap.zero_apply, map_zero, zero_smul]
      all_goals exact isEmptyElim i

/-! ### Ind-objects -/

/-- **Ind-objects**: finitely many elements of a locally finite representation lie in the image of
one weight representation of finite rank. -/
theorem exists_le_range {A : Type*} [AddCommGroup A] [Module ℂ⟦X⟧ A]
    {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A} (h : IsHadicRep Λ B α op) {N : Submodule ℂ⟦X⟧ A}
    (hN : N.FG) : ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A),
      IsEquivariant op W f ∧ N ≤ LinearMap.range f := by
  induction N, hN using Submodule.fg_induction with
  | singleton a =>
    obtain ⟨W, f, w, hf, rfl⟩ := h.exists_apply_eq a
    exact ⟨W, f, hf, (Submodule.span_singleton_le_iff_mem _ _).2 ⟨w, rfl⟩⟩
  | sup N N' _ _ hN hN' =>
    obtain ⟨W, f, hf, hN⟩ := hN
    obtain ⟨W', f', hf', hN'⟩ := hN'
    exact ⟨_, _, hf.coprod hf', (LinearMap.range_coprod f f').symm ▸ sup_le_sup hN hN'⟩

/-- **Without torsion**: an algebra in the sense of the definition has no `ħ`-torsion if and only if
it is an ind-object of the category of representations of finite rank: finitely many elements lie in
a subrepresentation that is free of finite rank. -/
theorem isTorsionFree_iff (X : HadicRepAlgebra.{u₁, u₂, 0} Λ B α) :
    Module.IsTorsionFree ℂ⟦X⟧ X ↔ ∀ N : Submodule ℂ⟦X⟧ X, N.FG →
      ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] X), IsEquivariant X.op W f ∧
        Function.Injective f ∧ N ≤ LinearMap.range f := by
  refine ⟨fun _ N hN => ?_, fun h => ?_⟩
  · obtain ⟨W, f, hf, hN⟩ := exists_le_range X.iSup_range hN
    have hr : ∀ g, ∀ a ∈ LinearMap.range f, X.op g a ∈ LinearMap.range f := by
      rintro g _ ⟨w, rfl⟩
      exact ⟨_, LinearMap.congr_fun (hf g) w⟩
    have hlf : IsHadicRep Λ B α fun g => (X.op g).restrict (hr g) := by
      refine eq_top_iff.2 ((LinearMap.range_rangeRestrict f).ge.trans ?_)
      exact le_iSup_of_le W (le_iSup₂_of_le f.rangeRestrict (fun g => LinearMap.ext fun w =>
        Subtype.ext (LinearMap.congr_fun (hf g) w)) le_rfl)
    refine ⟨toWeightRep hlf, (LinearMap.range f).subtype, ?_, Subtype.val_injective, ?_⟩
    · rintro (x | i | i) <;> rfl
    · exact hN.trans (Submodule.range_subtype _).ge
  · refine Module.IsTorsionFree.of_smul_eq_zero fun r a hra => ?_
    obtain ⟨W, f, -, hf, ha⟩ := h _ (Submodule.fg_span_singleton a)
    obtain ⟨w, rfl⟩ := ha (Submodule.mem_span_singleton_self a)
    rw [← map_smul, map_eq_zero_iff f hf, smul_eq_zero] at hra
    exact hra.imp_right fun hw => by rw [hw, map_zero]

/-- **The category `Rep_ħ G`**: without torsion the representation of an algebra in the sense of the
definition is an object of the category `QuantumGroup.HadicLocallyFiniteRep`. -/
theorem exists_hadicLocallyFiniteRep [Module.Finite ℂ 𝔥] (X : HadicRepAlgebra.{u₁, u₂, 0} Λ B α)
    [h : Module.IsTorsionFree ℂ⟦X⟧ X] :
    ∃ (M : HadicLocallyFiniteRep Λ B α) (e : M.M ≃ₗ[ℂ⟦X⟧] X),
      (∀ x m, e (M.H x m) = X.op (.inl x) (e m)) ∧
      (∀ i m, e (M.E i m) = X.op (.inr (.inl i)) (e m)) ∧
      ∀ i m, e (M.F i m) = X.op (.inr (.inr i)) (e m) := by
  refine ⟨⟨X, fun x => X.op (.inl x), fun i => X.op (.inr (.inl i)),
    fun i => X.op (.inr (.inr i)), fun v => ?_⟩, LinearEquiv.refl ℂ⟦X⟧ X, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, f, hf, hinj, hv⟩ := (isTorsionFree_iff X).1 h _ (Submodule.fg_span_singleton v)
  exact ⟨_, hv (Submodule.mem_span_singleton_self v), HadicLocallyFiniteRep.isFiniteSubmodule_range
    W W.mem_of_weightSpace_ne_bot f hinj (fun x => hf (.inl x)) (fun i => hf (.inr (.inl i)))
    fun i => hf (.inr (.inr i))⟩

/-! ### Examples -/

/-- The **endomorphisms of a representation** `W`, with the adjoint action: `x` in `𝔥` sends `a` to
`x a - a x`, `E i` sends `a` to `(E i a - a E i) K i⁻¹` and `F i` sends `a` to
`F i a - K i⁻¹ a K i F i`. -/
def endAlgebra (W : HadicWeightRep Λ B α) : HadicRepAlgebra Λ B α where
  A := Module.End ℂ⟦X⟧ W.M
  op := HadicWeightRep.adjointOp W
  iSup_range := HadicWeightRep.iSup_range_adjointOp W
  op_one := HadicWeightRep.adjointOp_one W
  isEquivariant_mul := HadicWeightRep.adjointOp_mul

/-- **The tensor product of a representation and its dual** is an algebra with the product
`(v ⊗ φ) (v' ⊗ φ') = φ v' • v ⊗ φ'`. -/
theorem exists_tensor_dual (W : HadicWeightRep Λ B α) :
    ∃ (X : HadicRepAlgebra.{u₁, u₂, 0} Λ B α) (e : (W.tensorObj W.dual).M ≃ₗ[ℂ⟦X⟧] X),
      (∀ g v, e (generatorOp (W.tensorObj W.dual) g v) = X.op g (e v)) ∧
      ∀ (v v' : W.M) (φ φ' : Module.Dual ℂ⟦X⟧ W.M),
        e (v ⊗ₜ[ℂ⟦X⟧] φ : W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M) *
          e (v' ⊗ₜ[ℂ⟦X⟧] φ' : W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M) =
          φ v' • e (v ⊗ₜ[ℂ⟦X⟧] φ' : W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M) :=
  ⟨endAlgebra W, TensorProduct.comm ℂ⟦X⟧ W.M (Module.Dual ℂ⟦X⟧ W.M) ≪≫ₗ
    dualTensorHomEquiv ℂ⟦X⟧ W.M W.M,
    fun g => LinearMap.congr_fun (HadicWeightRep.rankOne_comp W g),
    fun v v' φ φ' => LinearMap.ext fun w => by
      change φ (φ' w • v') • v = φ v' • φ' w • v
      rw [map_smul, smul_eq_mul, smul_smul, mul_comm]⟩

/-- **The trivial action**: an algebra over `ℂ⟦X⟧` on which the generators act by zero, such as the
unit object `ℂ⟦X⟧`. -/
def trivialAlgebra (A : Type*) [Ring A] [Algebra ℂ⟦X⟧ A] : HadicRepAlgebra Λ B α where
  A := A
  op _ := 0
  iSup_range := by
    refine eq_top_iff.2 fun a _ => Submodule.mem_iSup_of_mem (HadicWeightRep.trivialRep Λ B α)
      (Submodule.mem_iSup_of_mem (LinearMap.toSpanSingleton ℂ⟦X⟧ A a)
        (Submodule.mem_iSup_of_mem ?_ ⟨(1 : ℂ⟦X⟧), one_smul _ _⟩))
    rintro (x | i | i)
    all_goals exact LinearMap.ext fun r => map_zero (LinearMap.toSpanSingleton ℂ⟦X⟧ A a)
  op_one _ := rfl
  isEquivariant_mul W W' f f' hf hf' := by
    have h : ∀ g w, f (generatorOp W g w) = 0 := fun g => LinearMap.congr_fun (hf g)
    have h' : ∀ g w, f' (generatorOp W' g w) = 0 := fun g => LinearMap.congr_fun (hf' g)
    intro g
    refine TensorProduct.ext' fun w w' => ?_
    obtain x | i | i := g
    · change f (W.H x w) * f' w' + f w * f' (W'.H x w') = 0
      rw [show f (W.H x w) = 0 from h (.inl x) w, show f' (W'.H x w') = 0 from h' (.inl x) w',
        zero_mul, mul_zero, add_zero]
    · change f (W.E i w) * f' (W'.K (α i) w') + f w * f' (W'.E i w') = 0
      rw [show f (W.E i w) = 0 from h (.inr (.inl i)) w,
        show f' (W'.E i w') = 0 from h' (.inr (.inl i)) w', zero_mul, mul_zero, add_zero]
    · change f (W.F i w) * f' w' + f (W.K (-α i) w) * f' (W'.F i w') = 0
      rw [show f (W.F i w) = 0 from h (.inr (.inr i)) w,
        show f' (W'.F i w') = 0 from h' (.inr (.inr i)) w', zero_mul, mul_zero, add_zero]

/-- **Infinite rank**: polynomials with the trivial action. -/
theorem exists_polynomial :
    ∃ (X : HadicRepAlgebra.{0, 0, 0} HadicWeightRep.gl3Lattice HadicWeightRep.gl3Form
        HadicWeightRep.gl3Root)
      (_ : Polynomial ℂ⟦X⟧ ≃ₐ[ℂ⟦X⟧] X), ∀ g, X.op g = 0 :=
  ⟨trivialAlgebra (Polynomial ℂ⟦X⟧), AlgEquiv.refl, fun _ => rfl⟩

/-- The endomorphisms of the vector representation of `GL₃` with the adjoint action. -/
theorem exists_end_gl3Vector :
    ∃ (X : HadicRepAlgebra.{0, 0, 0} HadicWeightRep.gl3Lattice HadicWeightRep.gl3Form
        HadicWeightRep.gl3Root)
      (e : Module.End ℂ⟦X⟧ HadicWeightRep.gl3Vector.M ≃ₐ[ℂ⟦X⟧] X),
      ∀ g a, e (HadicWeightRep.gl3Vector.adjointOp g a) = X.op g (e a) :=
  ⟨endAlgebra HadicWeightRep.gl3Vector, AlgEquiv.refl, fun _ _ => rfl⟩

/-! ### What is not an algebra in the sense of the definition -/

/-- **Weight vectors span**: polynomials on which `x` in `𝔥` acts by a multiple of the derivative
are not an algebra in the sense of the definition, since the only weight vectors are constant. -/
theorem not_exists_derivative :
    ¬ ∃ (X : HadicRepAlgebra.{0, 0, 0} HadicWeightRep.gl3Lattice HadicWeightRep.gl3Form
        HadicWeightRep.gl3Root)
      (e : Polynomial ℂ⟦X⟧ ≃ₐ[ℂ⟦X⟧] X),
      (∀ x p, e (C (x 0) • Polynomial.derivative p) = X.op (.inl x) (e p)) ∧
      ∀ i p, X.op (.inr i) (e p) = 0 := by
  rintro ⟨X, e, he, -⟩
  have := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟦X⟧).injective
  have hle : ⨆ l, HadicWeightRep.weightSpace (fun x => X.op (.inl x)) l ≤
      LinearMap.range (Algebra.linearMap ℂ⟦X⟧ X) := iSup_le fun l a ha => by
    obtain ⟨p, rfl⟩ := e.surjective a
    have h := HadicWeightRep.mem_weightSpace.1 ha (Pi.single 0 1)
    rw [← he, Pi.single_eq_same, map_one, one_smul] at h
    have h : Polynomial.derivative p = C (l (Pi.single 0 1)) • p :=
      e.injective (h.trans (map_smul e _ _).symm)
    have hp : p.natDegree = 0 := by
      by_contra hp
      have hlt := Polynomial.natDegree_derivative_lt hp
      obtain h0 | h0 := eq_or_ne (l (Pi.single 0 1)) 0
      · rw [h0, map_zero, zero_smul] at h
        exact hp (Polynomial.derivative_eq_zero.1 h)
      · rw [h, Polynomial.natDegree_smul _ fun h' => h0 (C_injective (h'.trans (map_zero C).symm))]
          at hlt
        exact lt_irrefl _ hlt
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    exact ⟨p.coeff 0, (e.commutes _).symm⟩
  rw [iSup_weightSpace X.iSup_range] at hle
  obtain ⟨r, hr⟩ := hle (Submodule.mem_top (x := e Polynomial.X))
  have h := congrArg Polynomial.natDegree (e.injective ((e.commutes r).trans hr))
  rw [Polynomial.natDegree_X, Polynomial.algebraMap_apply, Polynomial.natDegree_C] at h
  exact zero_ne_one h

end FurtherTheory.HadicRepAlgebraSanity

end
