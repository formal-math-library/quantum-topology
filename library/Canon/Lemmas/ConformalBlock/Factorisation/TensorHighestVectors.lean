/-
Highest vectors in a tensor product of representations of two copies of sl_N.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Isotypic
import Canon.Lemmas.ConformalBlock.Factorisation.NodeForms
import Canon.Lemmas.ConformalBlock.Factorisation.Separating
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Highest vectors in a tensor product

In the tensor product of a representation of each of two copies of `sl_N` the vectors of highest
weight `(μ, ν)` are the tensor products of those of weight `μ` and of weight `ν`.  Hence the
invariants of the diagonal in a finite-dimensional such product, and the forms on one killed by
the diagonal, are the sum over the weights `μ` of highest vectors of weight `μ` tensored with
those of the dual weight.  This is the algebra of factorisation at a separating node.

## Main definitions

* `LieAlgebra.SpecialLinear.highestSpace`: the highest vectors of a weight.

## Main results

* `LieAlgebra.SpecialLinear.dualPairSpace_factorsAction`.
* `LieAlgebra.SpecialLinear.exists_dualAnnihilator_diagRelations_equiv_pi`.
* `LieAlgebra.SpecialLinear.pow_succ_apply_eq_zero_of_mem_highestSpace`.
-/

noncomputable section

open scoped TensorProduct
open Function Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TensorProduct

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {α β : Type*} (f : α → Module.End k M) (h : β → Module.End k N)

/-- A tensor killed by endomorphisms of the first factor has its first factors killed by them. -/
theorem eq_rTensor_of_forall_rTensor_eq_zero {p : Module.End k M}
    (hp : ∀ m ∈ ⨅ i, LinearMap.ker (f i), p m = m) {x : M ⊗[k] N}
    (hx : ∀ i, (f i).rTensor N x = 0) : p.rTensor N x = x := by
  classical
  set e := equivFinsuppOfBasisRight (M := M) (Module.Basis.ofVectorSpace k N)
  have he : ∀ (u : Module.End k M) (z : M ⊗[k] N) j, e (u.rTensor N z) j = u (e z j) := by
    intro u z j
    induction z with
    | zero => simp
    | tmul m n => simp [e]
    | add a b ha hb => simp [ha, hb]
  refine e.injective (Finsupp.ext fun j => ?_)
  rw [he]
  refine hp _ (Submodule.mem_iInf _ |>.2 fun i => ?_)
  rw [LinearMap.mem_ker, ← he, hx, map_zero, Finsupp.zero_apply]

/-- The tensors killed by endomorphisms of the two factors are the tensors of vectors killed. -/
theorem iInf_ker_rTensor_inf_iInf_ker_lTensor :
    (⨅ i, LinearMap.ker ((f i).rTensor N)) ⊓ (⨅ j, LinearMap.ker ((h j).lTensor M)) =
      LinearMap.range (map (⨅ i, LinearMap.ker (f i)).subtype
        (⨅ j, LinearMap.ker (h j)).subtype) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    obtain ⟨p, hp⟩ := (⨅ i, LinearMap.ker (f i)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    obtain ⟨q, hq⟩ := (⨅ j, LinearMap.ker (h j)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    set P := (⨅ i, LinearMap.ker (f i)).subtype ∘ₗ p
    set Q := (⨅ j, LinearMap.ker (h j)).subtype ∘ₗ q
    have hP : P.rTensor N x = x := eq_rTensor_of_forall_rTensor_eq_zero f
      (fun m hm => congrArg Subtype.val (LinearMap.congr_fun hp ⟨m, hm⟩)) hx.1
    have hc : ∀ (u : Module.End k N) (z : M ⊗[k] N),
        TensorProduct.comm k M N (u.lTensor M z) = u.rTensor M (TensorProduct.comm k M N z) := by
      intro u z
      induction z with
      | zero => simp
      | tmul m n => simp
      | add a b ha hb => simp [ha, hb]
    have hQ : Q.lTensor M x = x := (TensorProduct.comm k M N).injective (by
      rw [hc]
      refine eq_rTensor_of_forall_rTensor_eq_zero h
        (fun m hm => congrArg Subtype.val (LinearMap.congr_fun hq ⟨m, hm⟩)) fun j => ?_
      rw [← hc, hx.2 j, map_zero])
    refine ⟨map p q x, ?_⟩
    rw [← LinearMap.comp_apply, ← map_comp, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hQ, hP]
  · rintro _ ⟨z, rfl⟩
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    induction z with
    | zero => simp
    | tmul s t =>
      exact ⟨fun i => by simp [LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 s.2 i)],
        fun j => by simp [LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 t.2 j)]⟩
    | add a b ha hb => exact ⟨fun i => by simp [ha.1 i, hb.1 i], fun j => by simp [ha.2 j, hb.2 j]⟩

end TensorProduct

namespace LieAlgebra.SpecialLinear

open AffineLaurent

variable {n : ℕ} {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (A : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (B : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ N)

/-- The conditions on a highest vector of weight `a`: the upper root matrices and the coroots less
their values. -/
def highestConditions (a : Fin (n + 1) → ℕ) :
    {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2} ⊕ Fin (n + 1) → Module.End ℂ M :=
  Sum.elim (fun p => A (single p.1.1 p.1.2 p.2.ne (1 : ℂ)))
    fun i => A (singleSubSingle i.castSucc i.succ (1 : ℂ)) - (a i : ℂ) • 1

/-- The highest vectors of weight `a`. -/
def highestSpace (a : Fin (n + 1) → ℕ) : Submodule ℂ M :=
  ⨅ c, LinearMap.ker (highestConditions A a c)

variable {A B}

/-- The highest vectors, spelled out. -/
theorem mem_highestSpace {a : Fin (n + 1) → ℕ} {w : M} :
    w ∈ highestSpace A a ↔
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j → A (single i j h (1 : ℂ)) w = 0) ∧
        ∀ i : Fin (n + 1), A (singleSubSingle i.castSucc i.succ (1 : ℂ)) w = (a i : ℂ) • w := by
  simp only [highestSpace, Submodule.mem_iInf, Sum.forall, LinearMap.mem_ker, highestConditions,
    Sum.elim_inl, Sum.elim_inr, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero]
  exact and_congr_left fun _ => ⟨fun h i j _ hij => h ⟨(i, j), hij⟩, fun h p => h _ _ _ p.2⟩

/-- **In finite dimension the simple lowering matrices kill a power of themselves on highest
vectors.** -/
theorem pow_succ_apply_eq_zero_of_mem_highestSpace [FiniteDimensional ℂ M] {a : Fin (n + 1) → ℕ}
    {w : M} (hw : w ∈ highestSpace A a) (i : Fin (n + 1)) :
    (A (single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ)) ^ (a i + 1)) w = 0 := by
  set e : sl (Fin (n + 2)) ℂ := single i.castSucc i.succ Fin.castSucc_lt_succ.ne (1 : ℂ)
  set f : sl (Fin (n + 2)) ℂ := single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ)
  have hef : ⁅e, f⁆ = singleSubSingle i.castSucc i.succ (1 : ℂ) := by
    ext1
    simp [e, f, LieRing.of_associative_ring_bracket]
  have hd := lie_single_of_mem_diagonalPart (singleSubSingle_mem_diagonalPart i.castSucc i.succ)
    (Fin.castSucc_lt_succ (i := i)).ne'
  have hval : (singleSubSingle i.castSucc i.succ (1 : ℂ)).1 i.succ i.succ -
      (singleSubSingle i.castSucc i.succ (1 : ℂ)).1 i.castSucc i.castSucc = -2 := by
    simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
    norm_num
  rw [hval, neg_smul] at hd
  have hh : ⁅⁅e, f⁆, f⁆ = -((2 : ℂ) • f) := by rw [hef]; exact hd
  have he : A e w = 0 := (mem_highestSpace.1 hw).1 _ _ _ Fin.castSucc_lt_succ
  have hv : A ⁅e, f⁆ w = (a i : ℂ) • w := by rw [hef]; exact (mem_highestSpace.1 hw).2 i
  set u := (A f ^ (a i + 1)) w
  by_contra hu
  have heu : A e u = 0 := by
    rw [lower_apply_pow_succ A hh he hv, sub_self, mul_zero, zero_smul]
  have hwt : ∀ j : ℕ, A ⁅e, f⁆ ((A f ^ j) w) = ((a i : ℂ) - 2 * j) • (A f ^ j) w := fun j => by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      have h := rep_lie_apply A ⁅e, f⁆ f ((A f ^ j) w)
      rw [hh, ih, map_neg, map_smul, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        eq_sub_iff_add_eq] at h
      rw [pow_succ', Module.End.mul_apply, ← h, Nat.cast_add, Nat.cast_one]
      module
  obtain ⟨m, hm⟩ := Module.End.exists_pow_eq_zero_of_lie_eq_smul (H := A ⁅e, f⁆) (E := A f)
    (show (-2 : ℂ) ≠ 0 by norm_num) (by
      rw [← LieHom.map_lie, hh, map_neg, map_smul, neg_smul])
  obtain ⟨j, hj⟩ := exists_natCast_of_pow_apply_eq_zero A hh hu heu (hwt _)
    ⟨m, by rw [hm, LinearMap.zero_apply]⟩
  have h : (j : ℂ) + a i + 2 = 0 := by rw [← hj]; push_cast; ring
  norm_cast at h

variable (A B)

/-- **The highest vectors of dual weights in a tensor product** are tensor products of highest
vectors. -/
theorem dualPairSpace_factorsAction (a : Fin (n + 1) → ℕ) :
    dualPairSpace (CFT.factorsAction A B) a =
      LinearMap.range (TensorProduct.map (highestSpace A a).subtype
        (highestSpace B fun i => a i.rev).subtype) := by
  rw [highestSpace, highestSpace, ← TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor]
  have hr : ∀ x, CFT.factorsAction A B (x, 0) = (A x).rTensor N := fun x =>
    TensorProduct.ext' fun s t => by simp [CFT.factorsAction_tmul]
  have hl : ∀ x, CFT.factorsAction A B (0, x) = (B x).lTensor M := fun x =>
    TensorProduct.ext' fun s t => by simp [CFT.factorsAction_tmul]
  ext w
  simp only [mem_dualPairSpace, mem_raised, IsPairWeight, hr, hl, Submodule.mem_inf,
    Submodule.mem_iInf, Sum.forall, LinearMap.mem_ker, highestConditions, Sum.elim_inl,
    Sum.elim_inr, LinearMap.rTensor_sub, LinearMap.lTensor_sub, LinearMap.rTensor_smul,
    LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.lTensor_id,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨fun h => ⟨⟨fun p => (h.1 _ _ _ p.2).1, fun i => (h.2 i).1⟩,
      ⟨fun p => (h.1 _ _ _ p.2).2, fun i => (h.2 i).2⟩⟩,
    fun h => ⟨fun i j _ hij => ⟨h.1.1 ⟨(i, j), hij⟩, h.2.1 ⟨(i, j), hij⟩⟩,
      fun i => ⟨h.1.2 i, h.2.2 i⟩⟩⟩

/-- The highest vectors of dual weights in a tensor product, as a tensor product. -/
theorem nonempty_dualPairSpace_equiv_tensor (a : Fin (n + 1) → ℕ) :
    Nonempty (dualPairSpace (CFT.factorsAction A B) a ≃ₗ[ℂ]
      highestSpace A a ⊗[ℂ] highestSpace B fun i => a i.rev) := by
  obtain ⟨p, hp⟩ := (highestSpace A a).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨q, hq⟩ := (highestSpace B fun i => a i.rev).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hinj : Function.Injective (TensorProduct.map (highestSpace A a).subtype
      (highestSpace B fun i => a i.rev).subtype) := fun x y h => by
    have := congrArg (TensorProduct.map p q) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hq,
      TensorProduct.map_id] at this
  exact ⟨(LinearEquiv.ofEq _ _ (dualPairSpace_factorsAction A B a)).trans
    (LinearEquiv.ofInjective _ hinj).symm⟩

/-- **The forms on a tensor product killed by the diagonal** are the sum over the weights of the
tensor products of highest forms of dual weights. -/
theorem exists_dualAnnihilator_diagRelations_equiv_pi [FiniteDimensional ℂ M]
    [FiniteDimensional ℂ N] :
    ∃ s : Finset (Fin (n + 1) → ℕ),
      (∀ a, a ∈ s ↔ highestSpace A.contragredient a ≠ ⊥ ∧
        highestSpace B.contragredient (fun i => a i.rev) ≠ ⊥) ∧
      Nonempty ((CFT.diagRelations (CFT.factorsAction A B)).dualAnnihilator ≃ₗ[ℂ]
        ∀ a : s, highestSpace A.contragredient a.1 ⊗[ℂ]
          highestSpace B.contragredient fun i => a.1 i.rev) := by
  set F := CFT.factorsAction A.contragredient B.contragredient
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_diagInvariants_equiv_pi F
  let D := TensorProduct.dualDistribEquiv ℂ M N
  have hD : ∀ x t, D (F (x, x) t) = -(D t ∘ₗ CFT.factorsAction A B (x, x)) := by
    intro x t
    induction t with
    | zero => simp
    | tmul φ ψ =>
      refine TensorProduct.ext' fun u v => ?_
      simp [D, F, CFT.factorsAction_tmul, TensorProduct.dualDistribEquiv,
        TensorProduct.dualDistribEquivOfBasis, LieHom.contragredient_apply]
      ring
    | add t t' h h' => simp [h, h', LinearMap.add_comp]; abel
  have hmap : (diagInvariants F).map D.toLinearMap =
      (CFT.diagRelations (CFT.factorsAction A B)).dualAnnihilator := by
    ext φ
    obtain ⟨t, rfl⟩ := D.surjective φ
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_diagInvariants,
      CFT.diagRelations, Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf,
      ← LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.mem_ker]
    refine forall_congr' fun x => ?_
    rw [← D.map_eq_zero_iff, hD, neg_eq_zero]
    rfl
  refine ⟨s, fun a => ?_, ⟨((D.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)).symm.trans
    (e.trans (LinearEquiv.piCongrRight fun a =>
      (nonempty_dualPairSpace_equiv_tensor A.contragredient B.contragredient a.1).some))⟩⟩
  rw [hs]
  obtain ⟨E⟩ := nonempty_dualPairSpace_equiv_tensor A.contragredient B.contragredient a
  rw [← Submodule.nontrivial_iff_ne_bot, E.toEquiv.nontrivial_congr]
  constructor
  · intro h
    constructor <;> intro h0
    · rw [← Submodule.subsingleton_iff_eq_bot] at h0
      exact not_subsingleton _ (inferInstance : Subsingleton
        (highestSpace A.contragredient a ⊗[ℂ] highestSpace B.contragredient fun i => a i.rev))
    · rw [← Submodule.subsingleton_iff_eq_bot] at h0
      exact not_subsingleton _ (inferInstance : Subsingleton
        (highestSpace A.contragredient a ⊗[ℂ] highestSpace B.contragredient fun i => a i.rev))
  · rintro ⟨h1, h2⟩
    refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos (Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.1 h))
      (Nat.pos_of_ne_zero fun h => h2 (Submodule.finrank_eq_zero.1 h))

end LieAlgebra.SpecialLinear
