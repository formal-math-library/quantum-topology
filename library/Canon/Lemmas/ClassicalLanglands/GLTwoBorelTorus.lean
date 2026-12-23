/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.Hopf.GeneralLinearTwoBorel
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.Algebra.DualNumber

/-!
# The upper triangular pair of `GL₂` as a Borel subgroup with torus

`GL₂` over an algebraically closed field with the upper triangular matrices and the diagonal
torus, whose roots are `±(1, -1)`, as a lemma file for counterexamples to statements about
pinnings and based root data.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra HopfPoint HopfAlgebra.IsOppositeBorelPair WithConv

namespace HopfAlgebra.GLTwoBorelTorus

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The coordinate ring of `GL₂` over `k`, written as a base change from `k` to itself. -/
abbrev G : Type := k ⊗[k] GLTwo k

/-- The character of the diagonal torus that reads the `i`-th diagonal entry. -/
def e (i : Fin 2) : ℤ × ℤ := if i = 0 then (1, 0) else (0, 1)

/-- The entries of the generic diagonal matrix. -/
def diagEntry (i j : Fin 2) : AddMonoidAlgebra k (ℤ × ℤ) :=
  if i = j then single (e i) 1 else 0

/-- The diagonal torus on functions, as an algebra map. -/
def diagAlgHom : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ) :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    (GLTwo.lift (diagEntry k) (by
      refine IsUnit.of_mul_eq_one (single ((-1, -1) : ℤ × ℤ) 1) ?_
      simp [diagEntry, e, single_mul_single, one_def, ← Prod.zero_eq_mk]))
    fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
theorem diagAlgHom_x (i j : Fin 2) :
    diagAlgHom k ((1 : k) ⊗ₜ[k] GLTwo.x i j) = diagEntry k i j := by
  simp [diagAlgHom, ← one_def]

/-- The diagonal torus of `GL₂`. -/
def diagTorus : G k →ₐc[k] AddMonoidAlgebra k (ℤ × ℤ) :=
  BialgHom.ofAlgHom (diagAlgHom k)
    (GLTwo.baseChange_ext fun i j => by
      rw [AlgHom.comp_apply, diagAlgHom_x, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, GLTwo.counit_x]
      fin_cases i <;> fin_cases j <;> simp [diagEntry])
    (GLTwo.baseChange_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, GLTwo.comul_one_tmul_x, diagAlgHom_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, diagAlgHom_x, diagEntry])

omit [IsAlgClosed k] in
theorem diagTorus_surjective : Function.Surjective (diagTorus k) := by
  have hrange : ∀ p : ℤ × ℤ, single p (1 : k) ∈ (diagAlgHom k).range := by
    have h1 : ∀ i, single (e i) (1 : k) ∈ (diagAlgHom k).range := fun i =>
      ⟨(1 : k) ⊗ₜ[k] GLTwo.x i i, by simp [diagAlgHom_x, diagEntry]⟩
    have hd : single ((-1, -1) : ℤ × ℤ) (1 : k) ∈ (diagAlgHom k).range := by
      refine ⟨(1 : k) ⊗ₜ[k] (GLTwo.dinv : GLTwo k), ?_⟩
      have h := congrArg (fun a : GLTwo k => diagAlgHom k ((1 : k) ⊗ₜ[k] a))
        (GLTwo.det_mul_dinv (k := k))
      have hmul : ∀ a b : GLTwo k, diagAlgHom k ((1 : k) ⊗ₜ[k] (a * b)) =
          diagAlgHom k (1 ⊗ₜ a) * diagAlgHom k (1 ⊗ₜ b) := fun a b => by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [hmul, TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one,
        diagAlgHom_x] at h
      simp only [diagEntry, e, zero_ne_one, one_ne_zero, reduceIte, single_mul_single,
        mul_zero, sub_zero, one_mul, Prod.mk_add_mk, zero_add, add_zero] at h
      have h' := congrArg (fun f => single ((-1, -1) : ℤ × ℤ) (1 : k) * f) h
      simpa [← mul_assoc, single_mul_single, ← Prod.zero_eq_mk, ← one_def] using h'
    have hmem : ∀ {p q : ℤ × ℤ}, single p (1 : k) ∈ (diagAlgHom k).range →
        single q (1 : k) ∈ (diagAlgHom k).range → single (p + q) (1 : k) ∈ (diagAlgHom k).range :=
      fun hp hq => by simpa [single_mul_single] using Subalgebra.mul_mem _ hp hq
    let S : AddSubmonoid (ℤ × ℤ) :=
      { carrier := {p | single p (1 : k) ∈ (diagAlgHom k).range}
        zero_mem' := one_mem (diagAlgHom k).range
        add_mem' := hmem }
    have ha : ((1, 0) : ℤ × ℤ) ∈ S := h1 0
    have hb : ((0, 1) : ℤ × ℤ) ∈ S := h1 1
    have hc : ((-1, -1) : ℤ × ℤ) ∈ S := hd
    intro p
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ p.1 + n ∧ 0 ≤ p.2 + n :=
      ⟨p.1.natAbs + p.2.natAbs, by omega, by omega⟩
    have key : p = (p.1 + n).toNat • ((1, 0) : ℤ × ℤ) + (p.2 + n).toNat • (0, 1) +
        n • ((-1, -1) : ℤ × ℤ) := by
      ext <;> simp [hn.1, hn.2]
    show p ∈ S
    rw [key]
    exact S.add_mem (S.add_mem (S.nsmul_mem ha _) (S.nsmul_mem hb _)) (S.nsmul_mem hc _)
  intro f
  suffices f ∈ (diagAlgHom k).range from this
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single p c =>
    have h := Subalgebra.smul_mem _ (hrange p) c
    rwa [smul_single, smul_eq_mul, mul_one] at h

/-- The ideal of the upper triangular matrices. -/
abbrev upper : Ideal (G k) :=
  (Ideal.span {(GLTwo.x 1 0 : GLTwo k)}).map
    (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k)

/-- The ideal of the upper unitriangular matrices. -/
abbrev upperUnipotent : Ideal (G k) :=
  (Ideal.span {(GLTwo.x 1 0 : GLTwo k), GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}).map
    (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k)

/-- The ideal of the diagonal matrices. -/
abbrev diag : Ideal (G k) :=
  (GLTwo.entryIdeal k fun i j => i = j).map
    (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k)

theorem ker_diagTorus :
    RingHom.ker (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) = diag k := by
  refine le_antisymm (fun c hc => ?_) ?_
  · have := GLTwo.smooth_quotient_map_entryIdeal (k := k) k (fun i j : Fin 2 => i = j)
    refine mem_of_forall_algHom_eq_zero (K := k) fun h hh => ?_
    have hoff : ∀ i j : Fin 2, i ≠ j → h ((1 : k) ⊗ₜ[k] GLTwo.x i j) = 0 := fun i j hij => by
      rw [(GLTwo.forall_mem_map_entryIdeal_iff h).1 hh i j hij, if_neg hij]
    have hd : IsUnit (h ((1 : k) ⊗ₜ[k] GLTwo.x 0 0) * h ((1 : k) ⊗ₜ[k] GLTwo.x 1 1)) := by
      have hu : IsUnit ((GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0 : GLTwo k)) :=
        IsUnit.of_mul_eq_one _ GLTwo.det_mul_dinv
      have := (hu.map (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k)).map h
      simp only [map_sub, map_mul, Algebra.TensorProduct.includeRight_apply, hoff 0 1 (by decide),
        zero_mul, sub_zero] at this
      exact this
    obtain ⟨a, ha⟩ := (isUnit_of_mul_isUnit_left hd)
    obtain ⟨b, hb⟩ := (isUnit_of_mul_isUnit_right hd)
    let s : Multiplicative (ℤ × ℤ) →* k :=
      (Units.coeHom k).comp
        { toFun := fun p => a ^ p.toAdd.1 * b ^ p.toAdd.2
          map_one' := by simp
          map_mul' := fun p q => by simp [zpow_add]; ac_rfl }
    have key : h = (lift k k (ℤ × ℤ) s).comp (diagAlgHom k) := GLTwo.baseChange_ext fun i j => by
      rw [AlgHom.comp_apply, diagAlgHom_x]
      fin_cases i <;> fin_cases j <;>
        simp [diagEntry, e, s, lift_single, hoff, ha, hb]
    rw [key, AlgHom.comp_apply, show diagAlgHom k c = 0 from hc, map_zero]
  · rw [diag, GLTwo.entryIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
    show diagAlgHom k ((1 : k) ⊗ₜ[k] _) = 0
    rw [TensorProduct.tmul_sub, map_sub, if_neg hij, TensorProduct.tmul_zero, map_zero,
      diagAlgHom_x, diagEntry, if_neg hij, sub_zero]

omit [IsAlgClosed k] in
/-- A pattern of entries closed under products cuts out a smooth connected subgroup. -/
theorem isSmoothConnected_entryIdeal (F : Fin 2 → Fin 2 → Prop) [DecidableRel F]
    (hF : ∀ i j l, F i l → F l j → F i j) :
    IsSmoothConnected k ((GLTwo.entryIdeal k F).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k)) :=
  ⟨GLTwo.isHopfIdeal_map_entryIdeal hF, GLTwo.smooth_quotient_map_entryIdeal k F,
    GLTwo.connectedSpace_quotient_map_entryIdeal k F⟩

omit [IsAlgClosed k] in
/-- The upper triangular matrices form a smooth connected subgroup. -/
theorem isSmoothConnected_upper : IsSmoothConnected k (upper k) := by
  rw [upper, GLTwo.span_upper]
  exact isSmoothConnected_entryIdeal k _ (by decide)

omit [IsAlgClosed k] in
theorem isTorus_diag : IsTorus k (diag k) := by
  have h := isSmoothConnected_entryIdeal k
    (fun i j => i = j) (fun i j l h1 h2 => h1.trans h2)
  have := h.1
  exact ⟨h, this, GLTwo.span_isGroupLikeElem_of_eq _ rfl⟩

/-- The diagonal matrices form a maximal torus. -/
theorem diag_le_of_isTorus {J : Ideal (G k)} (hJ : IsTorus k J) (hle : J ≤ diag k) :
    diag k ≤ J := by
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one k
  have ht1 : t ≠ 1 := fun h => ht (by rw [h, one_pow])
  obtain ⟨hHopf, hspan⟩ := hJ.2
  have := hJ.1.2.1
  refine map_span_le_of_forall_algHom fun h hh => ?_
  let g : (WithConv (G k →ₐ[k] k))ˣ :=
    HopfPoint.ofAlgHom (GLTwo.ofMatrix (k := k) (K := k) (MatrixTwo.mk t 0 0 1 (by simpa using ht0)))
  have hg : ∀ b ∈ diag k, g.val.ofConv b = 0 :=
    (GLTwo.forall_mem_map_entryIdeal_iff _).2 fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [g, HopfPoint.ofAlgHom_apply]
  have hc := mul_comm_of_span_isGroupLikeElem J hspan g (HopfPoint.ofAlgHom h) (fun b hb => hg b (hle hb)) hh
  rintro _ ⟨i, j, hij, rfl⟩
  have hx := congrArg (fun u : (WithConv (G k →ₐ[k] k))ˣ => u.val.ofConv (1 ⊗ₜ GLTwo.x i j)) hc
  simp only [GLTwo.mul_apply_one_tmul_x, Fin.sum_univ_two] at hx
  rw [if_neg hij, sub_zero]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij hx ⊢
  · exact absurd trivial hij
  · simp [g, HopfPoint.ofAlgHom_apply] at hx
    exact (mul_eq_zero.mp (show (t - 1) * _ = 0 by linear_combination hx)).resolve_left
      (sub_ne_zero.mpr ht1)
  · simp [g, HopfPoint.ofAlgHom_apply] at hx
    exact (mul_eq_zero.mp (show (t - 1) * _ = 0 by linear_combination -hx)).resolve_left
      (sub_ne_zero.mpr ht1)
  · exact absurd trivial hij

/-- `GL₂` with its upper triangular Borel subgroup, diagonal torus and upper unitriangular
subgroup. -/
def glTwo : BorelTorus k (G k) (ℤ × ℤ) where
  borel := upper k
  torus := diagTorus k
  radical := upperUnipotent k
  torus_surjective := diagTorus_surjective k
  borel_le_ker_torus := by
    rw [ker_diagTorus]
    refine Ideal.map_mono ?_
    rw [GLTwo.entryIdeal, Ideal.span_le]
    rintro _ rfl
    exact Ideal.subset_span ⟨1, 0, by decide, by simp⟩
  isBorel := ⟨⟨isSmoothConnected_upper k,
      GLTwo.isSolvable_closure_upper k k⟩, fun J hJ hle =>
    have := hJ.1.2.1
    GLTwo.map_span_upper_le_of_isSolvable hle hJ.2⟩
  isMaximalTorus := by
    rw [ker_diagTorus]
    exact ⟨isTorus_diag k, fun J hJ hle => diag_le_of_isTorus k hJ hle⟩
  isUnipotentRadical := by
    refine ⟨⟨Ideal.map_mono (Ideal.span_mono (by simp)), ?_,
      fun R _ _ g h hg hh => GLTwo.conj_mem_upperUnipotent g h hg hh,
      fun h hh => GLTwo.exists_pow_sub_one_eq_zero_of_unipotent (by decide) h hh⟩,
      fun I hI => have := hI.2.1.2.1; GLTwo.map_span_upperUnipotent_le hI.1 hI.2.2.2⟩
    rw [upperUnipotent, GLTwo.span_upperUnipotent]
    exact isSmoothConnected_entryIdeal k _ (by decide)

section Lie

open PointDerivation

variable {k}

/-- The value of a point derivation of `GL₂` at the matrix entry `(i, j)`. -/
def entry (i j : Fin 2) (ξ : PointDerivation k (G k)) : k :=
  toForm k (G k) ξ ((1 : k) ⊗ₜ[k] GLTwo.x i j)

omit [IsAlgClosed k] in
/-- The algebra map `k[GL₂] → k[ε]` of a tangent vector. -/
def tangentHom (ξ : PointDerivation k (G k)) : G k →ₐ[k] DualNumber k where
  toFun a := (Coalgebra.counit (R := k) a, toForm k (G k) ξ a)
  map_one' := Prod.ext Bialgebra.counit_one (toForm_one ξ)
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact Bialgebra.counit_mul a b
    · show toForm k (G k) ξ (a * b) = _
      rw [toForm_mul]
      show _ = Coalgebra.counit (R := k) a * toForm k (G k) ξ b +
        toForm k (G k) ξ a * Coalgebra.counit (R := k) b
      rfl
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)
  commutes' c := by
    refine Prod.ext (Bialgebra.counit_algebraMap c) ?_
    show toForm k (G k) ξ (algebraMap k (G k) c) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, toForm_one, smul_zero]

omit [IsAlgClosed k] in
/-- A point derivation of `GL₂` is determined by its four entries. -/
theorem ext_entry {ξ η : PointDerivation k (G k)} (h : ∀ i j, entry i j ξ = entry i j η) :
    ξ = η := by
  have key : tangentHom ξ = tangentHom η := GLTwo.baseChange_ext fun i j =>
    Prod.ext rfl (h i j)
  exact PointDerivation.ext fun a =>
    congrArg (fun f : G k →ₐ[k] DualNumber k => (f a).snd) key

/-- The point `1 + ε M` of `GL₂` over the dual numbers. -/
def dualPoint (M : Matrix (Fin 2) (Fin 2) k) : G k →ₐ[k] DualNumber k :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    (GLTwo.lift (fun i j => TrivSqZeroExt.inl (if i = j then 1 else 0) +
        TrivSqZeroExt.inr (M i j)) (by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simp))
    fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
theorem fst_dualPoint (M : Matrix (Fin 2) (Fin 2) k) (a : G k) :
    (dualPoint M a).fst = Coalgebra.counit (R := k) a := by
  have key : (TrivSqZeroExt.fstHom k k k).comp (dualPoint M) =
      Bialgebra.counitAlgHom k (G k) := GLTwo.baseChange_ext fun i j => by
    simp [dualPoint, GLTwo.counit_x]
  exact congrArg (fun f => f a) key

/-- The tangent vector of `GL₂` at the unit with matrix `M`. -/
def ofTangent (M : Matrix (Fin 2) (Fin 2) k) : PointDerivation k (G k) :=
  PointDerivation.mk ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ (dualPoint M).toLinearMap)
    fun a b => by
      simp [fst_dualPoint, mul_comm]

omit [IsAlgClosed k] in
theorem entry_ofTangent (M : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
    entry i j (ofTangent M) = M i j := by
  simp [entry, ofTangent, dualPoint]

omit [IsAlgClosed k] in
theorem entry_lie (ξ η : PointDerivation k (G k)) (i j : Fin 2) :
    entry i j ⁅ξ, η⁆ = ∑ l, (entry i l ξ * entry l j η - entry i l η * entry l j ξ) := by
  simp only [entry, toForm_lie, LinearMap.convMul_apply, GLTwo.comul_one_tmul_x, map_sum,
    TensorProduct.map_tmul, LinearMap.mul'_apply, Finset.sum_sub_distrib]

/-- The adjoint action of a diagonal point scales the entry `(i, j)` by `s(eᵢ) s(eⱼ)⁻¹`. -/
theorem entry_adjoint (s : Multiplicative (ℤ × ℤ) →* k) (ξ : PointDerivation k (G k))
    (i j : Fin 2) :
    entry i j (adjoint ((glTwo k).torusPoint s) ξ) =
      s (Multiplicative.ofAdd (e i - e j)) * entry i j ξ := by
  have hpt : ∀ a b, (glTwo k).torusPoint s ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      if a = b then s (Multiplicative.ofAdd (e a)) else 0 := by
    intro a b
    show lift k k (ℤ × ℤ) s (diagAlgHom k _) = _
    rw [diagAlgHom_x, diagEntry]
    split_ifs <;> simp
  have hinv : ∀ a b, pointInv ((glTwo k).torusPoint s) ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      if a = b then s (Multiplicative.ofAdd (-e a)) else 0 := by
    intro a b
    have h := congrArg (fun f : WithConv (G k →ₐ[k] k) => f.ofConv ((1 : k) ⊗ₜ[k] GLTwo.x a b))
      (show toConv ((glTwo k).torusPoint s) * toConv (pointInv ((glTwo k).torusPoint s)) = 1 from
        mul_inv_cancel _)
    simp only [AlgHom.convMul_apply, AlgHom.convOne_def, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, GLTwo.comul_one_tmul_x, map_sum,
      Algebra.TensorProduct.lift_tmul, hpt] at h
    simp only [Fin.sum_univ_two] at h
    have hu : s (Multiplicative.ofAdd (-e a)) * s (Multiplicative.ofAdd (e a)) = 1 := by
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    have hu0 : s (Multiplicative.ofAdd (e a)) ≠ 0 := right_ne_zero_of_mul_eq_one hu
    refine mul_left_cancel₀ hu0 ?_
    rw [mul_ite, mul_zero, mul_comm _ (s (Multiplicative.ofAdd (-e a))), hu]
    fin_cases a <;> fin_cases b <;> simp [GLTwo.counit_x] at h hu0 ⊢ <;> exact h
  have hs : ∀ a b : ℤ × ℤ, s (Multiplicative.ofAdd a) * s (Multiplicative.ofAdd (-b)) =
      s (Multiplicative.ofAdd (a - b)) := fun a b => by
    rw [← map_mul, ← ofAdd_add, sub_eq_add_neg]
  have hR : ∀ (f : G k →ₐ[k] k) (a b : Fin 2), rightShift f ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      ∑ l, f (1 ⊗ₜ GLTwo.x l b) • ((1 : k) ⊗ₜ[k] GLTwo.x a l) := by
    intro f a b
    rw [rightShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      GLTwo.comul_one_tmul_x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by simp
  have hL : ∀ (f : G k →ₐ[k] k) (a b : Fin 2), leftShift f ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      ∑ l, f (1 ⊗ₜ GLTwo.x a l) • ((1 : k) ⊗ₜ[k] GLTwo.x l b) := by
    intro f a b
    rw [leftShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      GLTwo.comul_one_tmul_x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by simp
  rw [entry, adjoint_apply, entry, pointConjugation, AlgHom.comp_apply, hR, ← hs]
  simp only [Fin.sum_univ_two, map_add, map_smul, hL, hpt, hinv, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem mem_weightSpace_iff {α : ℤ × ℤ} {ξ : PointDerivation k (G k)} [CharZero k] :
    ξ ∈ (glTwo k).weightSpace α ↔ ∀ i j, entry i j ξ ≠ 0 → e i - e j = α := by
  have hsmul : ∀ (c : k) i j, entry i j (c • ξ) = c * entry i j ξ := fun c i j => by
    simp [entry]
  rw [BorelTorus.mem_weightSpace]
  constructor
  · intro h i j hij
    refine BorelTorus.eq_of_forall_character (k := k) fun s => ?_
    have := congrArg (entry i j) (h s)
    rw [entry_adjoint, hsmul] at this
    exact mul_right_cancel₀ hij this
  · intro h s
    refine ext_entry fun i j => ?_
    rw [entry_adjoint, hsmul]
    by_cases hij : entry i j ξ = 0
    · simp [hij]
    · rw [h i j hij]

theorem mem_borelLie_iff {ξ : PointDerivation k (G k)} :
    ξ ∈ (glTwo k).borelLie ↔ entry 1 0 ξ = 0 := by
  rw [BorelTorus.mem_borelLie]
  refine ⟨fun h => h _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)), fun h a ha => ?_⟩
  have ha' : a ∈ Ideal.span {(1 : k) ⊗ₜ[k] (GLTwo.x 1 0 : GLTwo k)} := by
    simpa [glTwo, upper, Ideal.map_span, Set.image_singleton] using ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha'
  rw [toForm_mul, show toForm k (G k) ξ ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) = 0 from h]
  simp [GLTwo.counit_x]

/-- The tangent vector with a single non-zero entry `1` at `(i, j)`. -/
def unitTangent (i j : Fin 2) : PointDerivation k (G k) :=
  ofTangent (Matrix.single i j 1)

omit [IsAlgClosed k] in
theorem entry_unitTangent (a b i j : Fin 2) :
    entry a b (unitTangent (k := k) i j) = if i = a ∧ j = b then 1 else 0 := by
  simp [unitTangent, entry_ofTangent, Matrix.single_apply]

variable [CharZero k]

theorem unitTangent_mem_weightSpace (i j : Fin 2) :
    unitTangent i j ∈ (glTwo k).weightSpace (e i - e j) :=
  mem_weightSpace_iff.mpr fun a b h => by
    rw [entry_unitTangent] at h
    split_ifs at h with hc
    · rw [hc.1, hc.2]
    · exact absurd rfl h

omit [IsAlgClosed k] [CharZero k] in
theorem unitTangent_ne_zero (i j : Fin 2) : unitTangent (k := k) i j ≠ 0 := fun h => by
  have := congrArg (entry i j) h
  rw [entry_unitTangent] at this
  simp [entry] at this

theorem exists_entry_ne_zero {α : ℤ × ℤ} {ξ : PointDerivation k (G k)} (hξ : ξ ≠ 0)
    (h : ξ ∈ (glTwo k).weightSpace α) : ∃ i j, entry i j ξ ≠ 0 ∧ e i - e j = α := by
  by_contra hc
  push Not at hc
  refine hξ (ext_entry fun i j => ?_)
  by_contra hij
  have hij' : entry i j ξ ≠ 0 := by simpa [entry] using hij
  exact hc i j hij' (mem_weightSpace_iff.mp h i j hij')

/-- The roots of `GL₂` are `±(1, -1)`. -/
theorem roots_eq : (glTwo k).roots = {(1, -1), (-1, 1)} := by
  ext α
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨i, j, _, rfl⟩ := exists_entry_ne_zero hξ0 hξ
    fin_cases i <;> fin_cases j <;> simp [e] at h0 ⊢
  · rintro (rfl | rfl)
    · exact ⟨by simp, (Submodule.ne_bot_iff _).mpr ⟨unitTangent 0 1,
        by simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1, unitTangent_ne_zero 0 1⟩⟩
    · exact ⟨by simp, (Submodule.ne_bot_iff _).mpr ⟨unitTangent 1 0,
        by simpa [e] using unitTangent_mem_weightSpace (k := k) 1 0, unitTangent_ne_zero 1 0⟩⟩

/-- The positive root of `GL₂` is `(1, -1)`. -/
theorem positiveRoots_eq : (glTwo k).positiveRoots = {(1, -1)} := by
  ext α
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨i, j, hij, rfl⟩ := exists_entry_ne_zero hξ0 hξ.1
    fin_cases i <;> fin_cases j <;> simp [e] at h0 ⊢
    exact hij (mem_borelLie_iff.mp hξ.2)
  · rintro rfl
    refine ⟨by simp, (Submodule.ne_bot_iff _).mpr ⟨unitTangent 0 1,
      ⟨by simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1, ?_⟩,
      unitTangent_ne_zero 0 1⟩⟩
    exact mem_borelLie_iff.mpr (by simp [entry_unitTangent])


omit [CharZero k] in
/-- A cocharacter on the entries of its tangent vector. -/
theorem entry_cocharacterDerivation (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) :
    entry i j ((glTwo k).cocharacterDerivation l) = if i = j then (l (e i) : k) else 0 := by
  show BorelTorus.cocharacterForm l (diagAlgHom k _) = _
  rw [diagAlgHom_x, diagEntry]
  split_ifs <;> simp [BorelTorus.cocharacterForm_single]

/-- The coroot of `(1, -1)` is `(a, b) ↦ a - b`. -/
theorem isCoroot_upper :
    (glTwo k).IsCoroot ((1, -1) : ℤ × ℤ) (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) := by
  refine ⟨by rw [roots_eq]; left; rfl, rfl,
    Submodule.subset_span ⟨unitTangent 0 1, ?_, unitTangent 1 0, ?_, ?_⟩⟩
  · simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1
  · simpa [e] using unitTangent_mem_weightSpace (k := k) 1 0
  · refine ext_entry fun i j => ?_
    simp only [entry_lie, entry_unitTangent, entry_cocharacterDerivation, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e]

/-- The coroot of `(-1, 1)` is `(a, b) ↦ b - a`. -/
theorem isCoroot_lower :
    (glTwo k).IsCoroot ((-1, 1) : ℤ × ℤ) (-(AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)) := by
  refine ⟨by rw [roots_eq]; right; rfl, rfl,
    Submodule.subset_span ⟨unitTangent 1 0, ?_, unitTangent 0 1, ?_, ?_⟩⟩
  · simpa [e] using unitTangent_mem_weightSpace (k := k) 1 0
  · simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1
  · refine ext_entry fun i j => ?_
    simp only [entry_lie, entry_unitTangent, entry_cocharacterDerivation, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e]

/-- The only simple root is `(1, -1)`. -/
theorem simple_iff {α : ℤ × ℤ} : (α ∈ (glTwo k).positiveRoots ∧
    ∀ β ∈ (glTwo k).positiveRoots, ∀ γ ∈ (glTwo k).positiveRoots, β + γ ≠ α) ↔ α = (1, -1) := by
  simp only [positiveRoots_eq, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  subst h
  decide

end Lie

end HopfAlgebra.GLTwoBorelTorus

end
