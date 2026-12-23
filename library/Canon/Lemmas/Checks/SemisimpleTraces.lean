/-
Semisimple modules of finite dimension are determined by their traces, and every module has the
determinants of a semisimple one.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple modules and traces

Let `A` be an algebra over a field `K`.  Two semisimple `A`-modules of finite dimension on which
every element of `A` has the same trace are isomorphic if `K` has characteristic zero, and every
`A`-module of finite dimension has the same determinants as a semisimple one, the sum of the factors
of a composition series.

## Main results

* `Checks.SemisimpleTraces.nonempty_linearEquiv_of_trace_eq`: the trace determines a semisimple
  module.
* `Checks.SemisimpleTraces.exists_isSemisimpleModule`: the semisimple module with the same
  determinants.
-/

open Module Matrix

namespace Checks.SemisimpleTraces

universe u

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

section Maps

variable {M N : Type*} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]

omit [Module K M] [IsScalarTower K A M] [Module K N] [IsScalarTower K A N] in
/-- A product of two semisimple modules is semisimple. -/
theorem isSemisimpleModule_prod [IsSemisimpleModule A M] [IsSemisimpleModule A N] :
    IsSemisimpleModule A (M × N) := by
  have h := IsSemisimpleModule.sup (.range (LinearMap.inl A M N)) (.range (LinearMap.inr A M N))
  rw [LinearMap.sup_range_inl_inr] at h
  exact .congr Submodule.topEquiv.symm

/-- If there are no nonzero maps between two semisimple modules of finite dimension then some
element of the algebra is the identity on the first and zero on the second. -/
theorem exists_smul_eq [FiniteDimensional K M] [FiniteDimensional K N] [IsSemisimpleModule A M]
    [IsSemisimpleModule A N] (h1 : ∀ f : M →ₗ[A] N, f = 0) (h2 : ∀ f : N →ₗ[A] M, f = 0) :
    ∃ a : A, (∀ m : M, a • m = m) ∧ ∀ x : N, a • x = 0 := by
  classical
  let p : End (End A (M × N)) (M × N) :=
    { toFun := fun x => (x.1, 0)
      map_add' := fun x y => by simp
      map_smul' := fun e x => by
        have e1 : (e (x.1, 0)).2 = 0 :=
          LinearMap.congr_fun (h1 (LinearMap.snd A M N ∘ₗ e ∘ₗ LinearMap.inl A M N)) x.1
        have e2 : (e (0, x.2)).1 = 0 :=
          LinearMap.congr_fun (h2 (LinearMap.fst A M N ∘ₗ e ∘ₗ LinearMap.inr A M N)) x.2
        have e3 : e x = e (x.1, 0) + e (0, x.2) := by rw [← map_add]; simp
        change ((e x).1, 0) = e (x.1, 0)
        rw [e3]
        exact Prod.ext (by simp [e2]) e1.symm }
  let b := Module.finBasis K (M × N)
  have : IsSemisimpleModule A (M × N) := isSemisimpleModule_prod
  obtain ⟨a, ha⟩ := jacobson_density p (Finset.univ.image b)
  have key : LinearMap.inl K M N ∘ₗ LinearMap.fst K M N = Algebra.lsmul K K (M × N) a :=
    b.ext fun i => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨a, fun m => (congrArg Prod.fst (LinearMap.congr_fun key (m, 0))).symm,
    fun x => (congrArg Prod.snd (LinearMap.congr_fun key (0, x))).symm⟩

/-- A nonzero map between semisimple modules gives isomorphic nonzero direct summands. -/
theorem exists_summand [IsSemisimpleModule A M] [IsSemisimpleModule A N] {f : M →ₗ[A] N}
    (hf : f ≠ 0) : ∃ (P P' : Submodule A M) (Q Q' : Submodule A N), IsCompl P P' ∧ IsCompl Q Q' ∧
      P ≠ ⊥ ∧ Nonempty (P ≃ₗ[A] Q) := by
  obtain ⟨P, hP⟩ := exists_isCompl (LinearMap.ker f)
  obtain ⟨Q', hQ⟩ := exists_isCompl (LinearMap.range f)
  refine ⟨P, LinearMap.ker f, LinearMap.range f, Q', hP.symm, hQ, fun h => hf ?_,
    ⟨(Submodule.quotientEquivOfIsCompl _ _ hP).symm.trans f.quotKerEquivRange⟩⟩
  rw [h] at hP
  exact LinearMap.ker_eq_top.1 (by simpa using hP.sup_eq_top)

/-- The trace on a direct sum. -/
theorem trace_lsmul_of_isCompl [FiniteDimensional K M] {P P' : Submodule A M} (h : IsCompl P P')
    (a : A) : LinearMap.trace K M (Algebra.lsmul K K M a) =
      LinearMap.trace K P (Algebra.lsmul K K P a) +
        LinearMap.trace K P' (Algebra.lsmul K K P' a) := by
  have : FiniteDimensional K P := inferInstanceAs (FiniteDimensional K (P.restrictScalars K))
  have : FiniteDimensional K P' := inferInstanceAs (FiniteDimensional K (P'.restrictScalars K))
  let e := (Submodule.prodEquivOfIsCompl P P' h).restrictScalars K
  rw [← LinearMap.trace_prodMap', ← LinearMap.trace_conj' _ e]
  refine congrArg _ (LinearMap.ext fun m => ?_)
  obtain ⟨x, rfl⟩ := e.surjective m
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact ((Submodule.prodEquivOfIsCompl P P' h).map_smul a x).symm

end Maps

/-- **The traces determine a semisimple module of finite dimension**, in characteristic zero. -/
theorem nonempty_linearEquiv_of_trace_eq [CharZero K] {M N : Type u} [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [AddCommGroup N] [Module K N] [Module A N]
    [IsScalarTower K A N] [FiniteDimensional K M] [FiniteDimensional K N] [IsSemisimpleModule A M]
    [IsSemisimpleModule A N] (h : ∀ a : A, LinearMap.trace K M (Algebra.lsmul K K M a) =
      LinearMap.trace K N (Algebra.lsmul K K N a)) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨d, hd⟩ : ∃ d, finrank K M = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing M N with
  | _ d ih =>
    have hrank : finrank K M = finrank K N := by
      have h1 := h 1
      rw [map_one (Algebra.lsmul K K M), map_one (Algebra.lsmul K K N), LinearMap.trace_one,
        LinearMap.trace_one] at h1
      exact_mod_cast h1
    by_cases hf : (∀ f : M →ₗ[A] N, f = 0) ∧ ∀ f : N →ₗ[A] M, f = 0
    · obtain ⟨a, h1, h2⟩ := exists_smul_eq (K := K) hf.1 hf.2
      have h3 := h a
      rw [show Algebra.lsmul K K M a = 1 from LinearMap.ext h1,
        show Algebra.lsmul K K N a = 0 from LinearMap.ext h2, LinearMap.trace_one, map_zero] at h3
      have hM : finrank K M = 0 := by exact_mod_cast h3
      have := finrank_zero_iff.1 hM
      have := finrank_zero_iff.1 (hrank ▸ hM)
      exact ⟨0⟩
    obtain ⟨P, P', Q, Q', hP, hQ, hne, ⟨e⟩⟩ : ∃ (P P' : Submodule A M) (Q Q' : Submodule A N),
        IsCompl P P' ∧ IsCompl Q Q' ∧ P ≠ ⊥ ∧ Nonempty (P ≃ₗ[A] Q) := by
      rw [not_and_or, not_forall, not_forall] at hf
      rcases hf with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact exists_summand hf
      · obtain ⟨Q, Q', P, P', hQ, hP, hne, ⟨e⟩⟩ := exists_summand hf
        refine ⟨P, P', Q, Q', hP, hQ, fun h => hne ?_, ⟨e.symm⟩⟩
        subst h
        exact (Submodule.subsingleton_iff_eq_bot).1 e.toEquiv.subsingleton
    have : FiniteDimensional K P' := inferInstanceAs (FiniteDimensional K (P'.restrictScalars K))
    have : FiniteDimensional K Q' := inferInstanceAs (FiniteDimensional K (Q'.restrictScalars K))
    have hlt : finrank K P' < d := by
      rw [← hd]
      refine Submodule.finrank_lt (s := P'.restrictScalars K) fun htop => hne ?_
      have h1 : P' = ⊤ := Submodule.restrictScalars_injective K A M htop
      rw [h1] at hP
      simpa using hP.inf_eq_bot
    have htr : ∀ a : A, LinearMap.trace K P' (Algebra.lsmul K K P' a) =
        LinearMap.trace K Q' (Algebra.lsmul K K Q' a) := fun a => by
      have h1 := h a
      have h2 : LinearMap.trace K Q (Algebra.lsmul K K Q a) =
          LinearMap.trace K P (Algebra.lsmul K K P a) := by
        rw [← LinearMap.trace_conj' _ (e.restrictScalars K)]
        refine congrArg _ (LinearMap.ext fun m => ?_)
        obtain ⟨x, rfl⟩ := e.surjective m
        have := LinearEquiv.conj_apply_apply (e.restrictScalars K) (Algebra.lsmul K K P a) (e x)
        rw [this]
        simp
      rw [trace_lsmul_of_isCompl hP, trace_lsmul_of_isCompl hQ, h2] at h1
      exact add_left_cancel h1
    obtain ⟨e'⟩ := ih _ hlt htr rfl
    exact ⟨(Submodule.prodEquivOfIsCompl P P' hP).symm.trans
      ((e.prodCongr e').trans (Submodule.prodEquivOfIsCompl Q Q' hQ))⟩

/-- The determinant on a module is the product of those on a submodule and the quotient. -/
theorem det_lsmul_eq_mul {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [FiniteDimensional K M] (W : Submodule A M) (a : A) :
    LinearMap.det (Algebra.lsmul K K M a) =
      LinearMap.det (Algebra.lsmul K K W a) * LinearMap.det (Algebra.lsmul K K (M ⧸ W) a) := by
  have h := LinearMap.det_eq_det_mul_det (W.restrictScalars K) (Algebra.lsmul K K M a)
    fun x hx => W.smul_mem a hx
  rw [h]
  congr 1

/-- **Every module of finite dimension has the determinants of a semisimple module.** -/
theorem exists_isSemisimpleModule (M : Type u) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [FiniteDimensional K M] :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module K N) (_ : Module A N) (_ : IsScalarTower K A N),
      FiniteDimensional K N ∧ IsSemisimpleModule A N ∧ finrank K N = finrank K M ∧
      ∀ a : A, LinearMap.det (Algebra.lsmul K K N a) = LinearMap.det (Algebra.lsmul K K M a) := by
  obtain ⟨d, hd⟩ : ∃ d, finrank K M = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing M with
  | _ d ih =>
    by_cases hM : IsSemisimpleModule A M
    · exact ⟨M, _, _, _, ‹_›, ‹_›, hM, rfl, fun _ => rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Submodule A M, ¬ ∃ W', IsCompl W W' :=
      not_forall.1 fun h => hM ((isSemisimpleModule_iff A M).2 ⟨h⟩)
    have hbot : W ≠ ⊥ := fun h => hW ⟨⊤, h ▸ isCompl_bot_top⟩
    have htop : W ≠ ⊤ := fun h => hW ⟨⊥, h ▸ isCompl_top_bot⟩
    have : FiniteDimensional K W := inferInstanceAs (FiniteDimensional K (W.restrictScalars K))
    have e := Submodule.Quotient.restrictScalarsEquiv K W
    have : FiniteDimensional K (M ⧸ W) := e.finiteDimensional
    have hsum : finrank K (M ⧸ W) + finrank K W = d := by
      rw [← hd, ← e.finrank_eq]
      exact Submodule.finrank_quotient_add_finrank (W.restrictScalars K)
    have h1 : finrank K W ≠ 0 := fun h => hbot (Submodule.subsingleton_iff_eq_bot.1
      (finrank_zero_iff.1 h))
    have h2 : finrank K (M ⧸ W) ≠ 0 := fun h => htop (Submodule.Quotient.subsingleton_iff.1
      (finrank_zero_iff.1 h))
    obtain ⟨P, _, _, _, _, _, _, hP, hPdet⟩ := ih _ (by omega) W rfl
    obtain ⟨Q, _, _, _, _, _, _, hQ, hQdet⟩ := ih _ (by omega) (M ⧸ W) rfl
    refine ⟨P × Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      isSemisimpleModule_prod, ?_, fun a => ?_⟩
    · rw [Module.finrank_prod, hP, hQ, hd, add_comm, hsum]
    · rw [det_lsmul_eq_mul W, ← hPdet, ← hQdet, ← LinearMap.det_prodMap]
      rfl

/-- Modules of finite dimension with the same determinants have the same traces. -/
theorem trace_eq_of_det_eq [Infinite K] {M N : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]
    [FiniteDimensional K M] [FiniteDimensional K N]
    (h : ∀ a : A, LinearMap.det (Algebra.lsmul K K M a) = LinearMap.det (Algebra.lsmul K K N a))
    (a : A) : LinearMap.trace K M (Algebra.lsmul K K M a) =
      LinearMap.trace K N (Algebra.lsmul K K N a) := by
  have key : (Algebra.lsmul K K M a).charpoly = (Algebra.lsmul K K N a).charpoly := by
    refine Polynomial.funext fun t => ?_
    rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly]
    have h1 := h (algebraMap K A t - a)
    rwa [map_sub (Algebra.lsmul K K M), map_sub (Algebra.lsmul K K N), AlgHom.commutes,
      AlgHom.commutes] at h1
  rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K M), trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix, LinearMap.trace_eq_matrix_trace K (Module.finBasis K N),
    trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix, key]

end Checks.SemisimpleTraces
