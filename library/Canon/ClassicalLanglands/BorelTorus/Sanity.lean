import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.SemidirectWeights
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.LanglandsStatement.WeightParity
import Canon.Lemmas.FurtherNotions.Coroot.IsCoroot
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning
import Canon.RingTheory.HopfAlgebra.OppositeBorel.Sanity
import Mathlib.Algebra.DualNumber

/-!
# The upper triangular Borel subgroup and diagonal torus of `GL₂`

`GL₂` over an algebraically closed field, with the upper triangular matrices, the diagonal torus
with character lattice `ℤ × ℤ` and the upper unitriangular matrices: the roots are `±(1, -1)`, the
positive one is `(1, -1)`, the coroot is `(1, -1)`, dominance is `n₁ ≥ n₂` and the dominance
order moves along `(1, -1)`.

In characteristic zero every connected reductive group has such a triple, `T` maps isomorphically
onto `B / N`, the roots, coroots and positive roots are those of a reduced root datum with a base,
every such datum occurs, and so does its dual. The coroots are the cocharacters of the diagonal
matrices under the homomorphisms from `SL₂` that belong to the roots.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra HopfPoint HopfAlgebra.IsOppositeBorelPair WithConv


namespace HopfAlgebra.BorelTorusSanity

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

theorem diagTorus_x (i j : Fin 2) :
    diagTorus k ((1 : k) ⊗ₜ[k] GLTwo.x i j) = diagEntry k i j :=
  diagAlgHom_x k i j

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
theorem isTorus_diag : IsTorus k (diag k) := by
  have h := OppositeBorelSanity.isSmoothConnected_map_entryIdeal k k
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
    HopfPoint.ofAlgHom (GLTwo.ofMatrix (k := k) (K := k)
      (MatrixTwo.mk t 0 0 1 (by simpa using ht0)))
  have hg : ∀ b ∈ diag k, g.val.ofConv b = 0 :=
    (GLTwo.forall_mem_map_entryIdeal_iff _).2 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [g, HopfPoint.ofAlgHom_apply]
  have hc := mul_comm_of_span_isGroupLikeElem J hspan g (HopfPoint.ofAlgHom h)
    (fun b hb => hg b (hle hb)) hh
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
  isBorel := ⟨⟨OppositeBorelSanity.isSmoothConnected_upper_glTwo k k,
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
    exact OppositeBorelSanity.isSmoothConnected_map_entryIdeal k k _ (by decide)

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
theorem roots_glTwo : (glTwo k).roots = {(1, -1), (-1, 1)} := by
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
theorem positiveRoots_glTwo : (glTwo k).positiveRoots = {(1, -1)} := by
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

/-- `2ρ = (1, -1)` for `GL₂`. -/
theorem twoRho_glTwo : (glTwo k).twoRho = (1, -1) := by
  rw [BorelTorus.twoRho, positiveRoots_glTwo]
  exact finsum_mem_singleton

/-- The cocharacter `(a, b) ↦ a - b`, the coroot of `GL₂`. -/
def coroot : ℤ × ℤ →+ ℤ :=
  AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

omit [CharZero k] in
theorem entry_cocharacterDerivation (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) :
    entry i j ((glTwo k).cocharacterDerivation l) = if i = j then (l (e i) : k) else 0 := by
  show BorelTorus.cocharacterForm l (diagAlgHom k _) = _
  rw [diagAlgHom_x, diagEntry]
  split_ifs <;> simp [BorelTorus.cocharacterForm_single]

omit [CharZero k] in
theorem lie_unitTangent :
    ⁅unitTangent (k := k) 0 1, unitTangent 1 0⁆ = (glTwo k).cocharacterDerivation coroot := by
  refine ext_entry fun i j => ?_
  simp only [entry_lie, entry_unitTangent, entry_cocharacterDerivation, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [coroot, e]

/-- The cocharacter `(1, -1)` is the one coroot of the root `(1, -1)`. -/
theorem isCoroot_glTwo_iff {l : ℤ × ℤ →+ ℤ} :
    (glTwo k).IsCoroot (1, -1) l ↔ l = coroot := by
  refine ⟨fun ⟨_, h2, hspan⟩ => ?_, ?_⟩
  · have hsum : entry 0 0 ((glTwo k).cocharacterDerivation l) +
        entry 1 1 ((glTwo k).cocharacterDerivation l) = 0 := by
      generalize (glTwo k).cocharacterDerivation l = ζ at hspan ⊢
      induction hspan using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        simp only [entry_lie, Fin.sum_univ_two]
        ring
      | zero => simp [entry]
      | add x y _ _ hx hy =>
        simp only [entry, map_add, LinearMap.add_apply] at hx hy ⊢
        linear_combination hx + hy
      | smul c x _ hx =>
        simp only [entry, map_smul, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination c * hx
    simp only [entry_cocharacterDerivation, reduceIte] at hsum
    have h0 : l (e 0) + l (e 1) = 0 := by exact_mod_cast hsum
    have hl : l ((1, -1) : ℤ × ℤ) = l (e 0) - l (e 1) := by
      rw [← map_sub]; simp [e]
    have ha : l (e 0) = 1 := by omega
    have hb : l (e 1) = -1 := by omega
    refine AddMonoidHom.ext fun p => ?_
    have hp : p = p.1 • (e 0) + p.2 • (e 1) := by ext <;> simp [e]
    conv_lhs => rw [hp, map_add, map_zsmul, map_zsmul, ha, hb]
    simp [coroot]
    ring
  · rintro rfl
    refine ⟨by rw [roots_glTwo]; simp, by simp [coroot], ?_⟩
    rw [← lie_unitTangent]
    exact Submodule.subset_span ⟨_, by simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1,
      _, by simpa [e] using unitTangent_mem_weightSpace (k := k) 1 0, rfl⟩

/-- The root `(-1, 1)` has the opposite coroot `(-1, 1)`. -/
theorem isCoroot_glTwo_neg : (glTwo k).IsCoroot (-1, 1) (-coroot) := by
  refine ⟨by rw [roots_glTwo]; simp, by simp [coroot], ?_⟩
  have hneg : (glTwo k).cocharacterDerivation (-coroot) =
      ⁅unitTangent (k := k) 1 0, unitTangent 0 1⁆ := ext_entry fun i j => by
    simp only [entry_lie, entry_unitTangent, entry_cocharacterDerivation, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [coroot, e]
  rw [hneg]
  exact Submodule.subset_span ⟨_, by simpa [e] using unitTangent_mem_weightSpace (k := k) 1 0,
    _, by simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1, rfl⟩

/-- The positive coroot of `GL₂`. -/
theorem positiveCoroots_glTwo : (glTwo k).positiveCoroots = {coroot} := by
  ext l
  simp [BorelTorus.positiveCoroots, positiveRoots_glTwo, isCoroot_glTwo_iff]

/-- A cocharacter of `GL₂` is dominant when its first entry is at least the second. -/
theorem isDominant_glTwo_iff (l : ℤ × ℤ →+ ℤ) :
    (glTwo k).IsDominant l ↔ l (0, 1) ≤ l (1, 0) := by
  have h : ((1, -1) : ℤ × ℤ) = (1, 0) - (0, 1) := by simp
  simp [BorelTorus.IsDominant, positiveRoots_glTwo, h, map_sub, -Prod.mk_sub_mk]

/-- The dominance order of `GL₂`. -/
theorem dominanceLE_glTwo_iff (l m : ℤ × ℤ →+ ℤ) :
    (glTwo k).DominanceLE l m ↔ ∃ n : ℕ, m = l + n • coroot := by
  rw [BorelTorus.DominanceLE, positiveCoroots_glTwo, AddSubmonoid.mem_closure_singleton]
  exact exists_congr fun n => by rw [eq_comm, sub_eq_iff_eq_add']

omit [CharZero k] in
/-- The whole of `GL₂` is not solvable, so it is the Borel subgroup of no triple. -/
theorem borel_ne_bot_glTwo (P : BorelTorus k (G k) (ℤ × ℤ)) : P.borel ≠ ⊥ := fun h => by
  have := P.isBorel.1.2
  rw [h] at this
  exact GLTwo.not_isSolvable_closure_bot k k this

end Lie

/-- The unipotent radical is determined by the Borel subgroup. -/
theorem radical_unique {H : Type} [CommRing H] [HopfAlgebra k H] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P Q : BorelTorus k H X) (h : P.borel = Q.borel) :
    P.radical = Q.radical :=
  (h ▸ P.isUnipotentRadical).unique Q.isUnipotentRadical

section Checks

/-- The upper triangular matrices with their unitriangular radical are the Borel subgroup and the
unipotent radical of a triple. -/
theorem exists_upperTriangular_triple (k : Type) [Field k] [IsAlgClosed k] :
    ∃ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ),
      P.borel = (Ideal.span {(GLTwo.x 1 0 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] k ⊗[k] GLTwo k) ∧
      P.radical = (Ideal.span {(GLTwo.x 1 0 : GLTwo k), GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] k ⊗[k] GLTwo k) :=
  ⟨glTwo k, rfl, rfl⟩

/-- In `GL₂` some triple has positive root `(1, -1)`, with coroot `(1, -1)`, and the dominant
cocharacter `(1, 0)`. -/
theorem exists_standard_root_values (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ), P.positiveRoots = {(1, -1)} ∧
      P.IsCoroot (1, -1) (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) ∧
      P.IsDominant (AddMonoidHom.fst ℤ ℤ) :=
  ⟨glTwo k, positiveRoots_glTwo, isCoroot_glTwo_iff.mpr rfl,
    (isDominant_glTwo_iff _).mpr (by simp)⟩

/-- In `GL₂` some triple has the roots `±(1, -1)`, of which one is positive and makes up `2ρ`,
and the opposite coroots `±(1, -1)`, of which one is positive and spans the dominance order. -/
theorem exists_positive_half_values (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ),
      P.roots = {(1, -1), (-1, 1)} ∧ P.positiveRoots = {(1, -1)} ∧ P.twoRho = (1, -1) ∧
      P.IsCoroot (-1, 1) (-(AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)) ∧
      P.positiveCoroots = {AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ} ∧
      P.DominanceLE 0 (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) ∧
      ¬ P.DominanceLE (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) 0 :=
  ⟨glTwo k, roots_glTwo, positiveRoots_glTwo, twoRho_glTwo, isCoroot_glTwo_neg,
    positiveCoroots_glTwo, (dominanceLE_glTwo_iff _ _).mpr ⟨1, by simp [coroot]⟩, fun h => by
      obtain ⟨n, hn⟩ := (dominanceLE_glTwo_iff _ _).mp h
      have := congrArg (fun f : ℤ × ℤ →+ ℤ => f (1, 0)) hn
      simp [coroot] at this
      omega⟩

/-- In `GL₂` the zero cocharacter is dominant and `(a, b) ↦ b`, negative on the positive root,
is not. -/
theorem exists_dominant_values (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ),
      P.positiveRoots = {(1, -1)} ∧ P.IsDominant 0 ∧ ¬ P.IsDominant (AddMonoidHom.snd ℤ ℤ) :=
  ⟨glTwo k, positiveRoots_glTwo, (isDominant_glTwo_iff 0).mpr (by simp), fun h => by
    simpa using (isDominant_glTwo_iff _).mp h⟩

/-- The trivial torus is not a maximal torus of `GL₂`. -/
theorem not_nonempty_trivialTorus : ∀ (k : Type) [Field k] [IsAlgClosed k],
    ¬ Nonempty (BorelTorus k (k ⊗[k] GLTwo k) PUnit.{1}) := by
  intro k _ _ ⟨P⟩
  have hcounit : ∀ a, P.torus a = AddMonoidAlgebra.single PUnit.unit
      (Coalgebra.counit (R := k) a) := fun a => by
    rw [← CoalgHomClass.counit_comp_apply P.torus a]
    induction P.torus a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, AddMonoidAlgebra.single_add, ← hf, ← hg]
    | single p c => simp
  have hle :
      diag k ≤ RingHom.ker (P.torus : k ⊗[k] GLTwo k →ₐ[k] AddMonoidAlgebra k PUnit.{1}) := by
    rw [diag, GLTwo.entryIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
    show P.torus _ = 0
    simp [hcounit, GLTwo.counit_x, hij]
  have h := P.isMaximalTorus.2 (isTorus_diag k) hle
  have hmem : (1 : k) ⊗ₜ[k] (GLTwo.x 0 0 - 1 : GLTwo k) ∈ diag k := h (by
    show P.torus _ = 0
    simp [hcounit, GLTwo.counit_x])
  rw [← ker_diagTorus] at hmem
  have := congrArg (fun f : AddMonoidAlgebra k (ℤ × ℤ) => f.coeff (1, 0))
    (show diagTorus k _ = 0 from hmem)
  simp [TensorProduct.tmul_sub, diagTorus_x, diagEntry, e, ← Algebra.TensorProduct.one_def,
    AddMonoidAlgebra.one_def] at this

/-- The diagonal matrices are not a Borel subgroup of `GL₂`. -/
theorem borel_ne_diag : ∀ (k : Type) [Field k] [IsAlgClosed k],
    ∀ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ), P.borel ≠ diag k := by
  intro k _ _ P hP
  have hle : upper k ≤ diag k := by
    refine Ideal.map_mono ?_
    rw [GLTwo.entryIdeal, Ideal.span_le]
    rintro _ rfl
    exact Ideal.subset_span ⟨1, 0, by decide, by simp⟩
  have hb := P.isBorel.2 ⟨OppositeBorelSanity.isSmoothConnected_upper_glTwo k k,
    GLTwo.isSolvable_closure_upper k k⟩ (hP ▸ hle)
  rw [hP] at hb
  let u : k ⊗[k] GLTwo k →ₐ[k] k :=
    GLTwo.ofMatrix (k := k) (K := k) (R := k) (MatrixTwo.mk 1 1 0 1 (by simp))
  have hu : ∀ b ∈ upper k, u b = 0 :=
    (forall_mem_map_span_iff _ u).2 (by rintro _ rfl; simp [u])
  have hm : (1 : k) ⊗ₜ[k] (GLTwo.x 0 1 : GLTwo k) ∈ diag k :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, 1, by decide, by simp⟩)
  have := hu _ (hb hm)
  simp [u] at this

/-- The torus of a triple with upper triangular Borel subgroup is upper triangular. -/
theorem torusPoint_lower_entry (k : Type) [Field k] [IsAlgClosed k] :
    ∀ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ),
      P.borel = (Ideal.span {(GLTwo.x 1 0 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] k ⊗[k] GLTwo k) →
      ∀ s : Multiplicative (ℤ × ℤ) →* k, P.torusPoint s ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) = 0 := by
  intro P hP s
  have h : P.torus ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) = 0 :=
    P.borel_le_ker_torus (hP ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  show AddMonoidAlgebra.lift k k (ℤ × ℤ) s (P.torus _) = 0
  rw [h, map_zero]

/-- In `𝔾ₘ ⋉ 𝔾ₐ²` with weights `1` and `2` the positive roots are `1` and `2`, with sum `3`. -/
theorem twoRho_weightTwo : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    (SemidirectWeights.borelTorus k (w := ![1, 2]) (by decide)).positiveRoots = {1, 2} ∧
      (SemidirectWeights.borelTorus k (w := ![1, 2]) (by decide)).twoRho = 3 := by
  intro k _ _ _
  have h : (SemidirectWeights.borelTorus k (w := ![1, 2]) (by decide)).positiveRoots = {1, 2} := by
    rw [SemidirectWeights.positiveRoots_eq, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.singleton_union]
  refine ⟨h, ?_⟩
  rw [BorelTorus.twoRho, h, finsum_mem_pair (by decide)]
  rfl

/-- In `GL₂` with the upper triangular Borel subgroup and the diagonal torus the roots are the two
characters `±(1, -1)`, of which `(1, -1)` is positive. -/
theorem roots_of_diagonalTorus : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    ∀ P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ),
      P.borel = (Ideal.span {(GLTwo.x 1 0 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] k ⊗[k] GLTwo k) →
      (∀ i j, P.torus ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
        if i = j then single (if i = 0 then (1, 0) else (0, 1)) 1 else 0) →
      P.roots = {(1, -1), (-1, 1)} ∧ P.positiveRoots = {(1, -1)} := by
  intro k _ _ _ P hb ht
  have htorus : P.torus = diagTorus k := BialgHom.ext fun a => DFunLike.congr_fun
    (GLTwo.baseChange_ext (f := (P.torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)))
      (g := (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)))
      fun i j => (ht i j).trans (diagTorus_x k i j).symm) a
  have hr := radical_unique k P (glTwo k) hb
  have hP : P = glTwo k := by
    cases P
    cases hb
    cases htorus
    cases hr
    rfl
  rw [hP]
  exact ⟨roots_glTwo, positiveRoots_glTwo⟩

end Checks

section Reductive

universe u

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group has a Borel subgroup with a maximal torus. -/
theorem exists_of_isReductive (hH : IsReductive k H) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X),
      Nonempty (BorelTorus k H X) := by
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  exact ⟨X, _, ‹_›, ‹_›, ⟨P.toBorelTorus⟩⟩

/-- In a connected reductive group every point of `B`, over any algebra, is the product of a
point of `T` and a point of `N`, and the first one is unique: `T` maps isomorphically onto the
quotient of `B` by `N`. -/
theorem existsUnique_torus_mul_radical (P : BorelTorus k H X) (hH : IsReductive k H) (R : Type u)
    [CommRing R] [Algebra k R] (g : (WithConv (H →ₐ[k] R))ˣ)
    (hg : ∀ a ∈ P.borel, g.val.ofConv a = 0) :
    ∃! s : Multiplicative X →* R, ∃ t n : (WithConv (H →ₐ[k] R))ˣ,
      (∀ a, t.val.ofConv a = AddMonoidAlgebra.lift k R X s (P.torus a)) ∧
        (∀ a ∈ P.radical, n.val.ofConv a = 0) ∧ g = t * n := by
  classical
  have := hH.1
  have : P.borel.IsHopfIdeal k := P.isBorel.1.1.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  obtain ⟨b, rfl⟩ := exists_subgroupPoints_eq P.borel hg
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hr b
  refine ⟨_, ⟨_, _, fun a => rfl, fun a ha => subgroupPoints_vanish P.radical n ha, hn⟩, ?_⟩
  rintro s ⟨t, n', ht, hn', h⟩
  obtain ⟨n', rfl⟩ := exists_subgroupPoints_eq P.radical hn'
  have e : t = HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) s :=
    Units.ext (WithConv.ext (AlgHom.ext ht))
  subst e
  ext x
  have := P.pointHom_eq_lift (r := (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel)) hr h
    (AddMonoidAlgebra.single x 1)
  simpa using this.symm

/-- The roots and coroots of a connected reductive group are those of a reduced root datum on the
characters and the cocharacters of `T`, paired by evaluation, and the positive roots are those of
a base. -/
theorem exists_rootDatum (P : BorelTorus k H X) (hH : IsReductive k H) :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (X →+ ℤ)) (b : R.Base),
      R.IsReduced ∧ (∀ x l, R.toLinearMap x l = l x) ∧ P.roots = Set.range R.root ∧
        (∀ α l, P.IsCoroot α l ↔ ∃ i, R.root i = α ∧ R.coroot i = l) ∧
          P.positiveRoots = R.root '' {i | b.IsPos i} := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, -, -, -, hred, hev, -, -, -, hP, hpos⟩ := P.exists_cellDatum hH
  have h : ∀ i, P.IsCoroot (D.P.root i) (D.P.coroot i) := fun i => by
    convert hP.isCoroot i using 1
    exact AddMonoidHom.ext fun x => (hev x _).symm
  refine ⟨ι, inferInstance, D.P, b, hred, hev, hP.range_root.symm, fun α l => ⟨fun hl => ?_, ?_⟩,
    hpos⟩
  · obtain ⟨i, rfl⟩ := hP.range_root.symm ▸ hl.1
    exact ⟨i, rfl, BorelTorus.IsCoroot.unique P (h i) hl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact h i

/-- The coroots of a connected reductive group are the cocharacters of the diagonal matrices under
the homomorphisms from `SL₂` whose restrictions to the unitriangular matrices are root homomorphisms
of a character and of its negative. -/
theorem isCoroot_iff_exists_hom (P : BorelTorus k H X) (hH : IsReductive k H) (α : X)
    (l : X →+ ℤ) : P.IsCoroot α l ↔
      ∃ (F : ∀ (R : Type u) [CommRing R] [Algebra k R],
            Matrix.SpecialLinearGroup (Fin 2) R →* Points k H R)
        (u v : H →ₐ[k] Polynomial k), IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u ∧
          IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (-α) v ∧
            ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Matrix.SpecialLinearGroup (Fin 2) R),
              (∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
                pointsMap k H f (F R g) = F S (Matrix.SpecialLinearGroup.map (f : R →+* S) g)) ∧
              (g 0 0 = 1 → g 1 0 = 0 → F R g = rootPoint u (g 0 1)) ∧
              (g 0 0 = 1 → g 0 1 = 0 → F R g = rootPoint v (g 1 0)) ∧
              ∀ t : Rˣ, g 0 0 = t → g 0 1 = 0 → g 1 0 = 0 →
                F R g = HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
                  (cocharacterPoint l.toIntLinearMap t) :=
  FurtherNotions.Coroot.isCoroot_iff_exists_hom P hH α l

/-- The roots of a connected reductive group are the positive roots and their negatives. -/
theorem roots_eq_union_neg (P : BorelTorus k H X) (hH : IsReductive k H) :
    P.roots = P.positiveRoots ∪ -P.positiveRoots ∧
      Disjoint P.positiveRoots (-P.positiveRoots) := by
  obtain ⟨ι, _, R, b, -, -, hR, -, hpos⟩ := exists_rootDatum P hH
  let := R.indexNeg
  have hneg : ∀ i, R.root (-i) = -R.root i := fun i => by simp
  rw [hR, hpos]
  constructor
  · ext α
    constructor
    · rintro ⟨i, rfl⟩
      rcases RootPairing.Base.IsPos.or_neg b i with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨-i, h, hneg i⟩
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, h⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨-i, by rw [hneg, h, neg_neg]⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    have : j = -i := R.root.injective (h.trans (hneg i).symm)
    exact (RootPairing.Base.IsPos.neg_iff_not b i).1 (this ▸ hj) hi

/-- Every reduced root datum with a base is that of a connected reductive group with a Borel
subgroup and a maximal torus. -/
theorem exists_of_rootDatum (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {ι X Y : Type u}
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (R : RootDatum ι X Y) [R.IsReduced] (b : R.Base) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), IsReductive k H ∧
      ConnectedSpace (PrimeSpectrum H) ∧ ∃ P : BorelTorus k H X,
        P.roots = Set.range R.root ∧ P.positiveRoots = R.root '' {i | b.IsPos i} ∧
          ∀ i, P.IsCoroot (R.root i) (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom := by
  have := Fintype.ofFinite ι
  have hconn : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) :=
    RootPairing.Base.FunctionRing.connectedSpace
  let T := RootPairing.Base.FunctionRing.triangularFrame k b
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  have hF := F.hasBasedRootDatum_toPinning F.minimal_isTorus_ker b
  exact ⟨b.FunctionRing k, _, _, T.isReductive, hconn, F.toBorelTorus F.minimal_isTorus_ker b,
    hF.range_root.symm,
    RootDecomposition.positiveRoots_eq (P := F.toBorelTorus F.minimal_isTorus_ker b) F rfl,
    hF.isCoroot⟩

/-- A connected reductive group has a dual one, whose roots and positive roots are the coroots and
the positive coroots of the first. -/
theorem exists_dual (P : BorelTorus k H X) (hH : IsReductive k H) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H'), IsReductive k H' ∧
      ConnectedSpace (PrimeSpectrum H') ∧ ∃ P' : BorelTorus k H' (X →+ ℤ),
        P'.roots = {l | ∃ α, P.IsCoroot α l} ∧ P'.positiveRoots = P.positiveCoroots := by
  obtain ⟨ι, _, R, b, _, -, hR, hcor, hpos⟩ := exists_rootDatum P hH
  obtain ⟨H', _, _, hH', hconn, P', hroots, hposr, -⟩ := exists_of_rootDatum k R.flip b.flip
  refine ⟨H', _, _, hH', hconn, P', hroots.trans ?_, hposr.trans ?_⟩
  · ext l
    simp [hcor]
  · ext l
    simp only [BorelTorus.positiveCoroots, hcor, hpos, RootPairing.Base.isPos_flip_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, i, rfl, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, j, hj, rfl⟩
      exact ⟨i, hi, congrArg R.coroot (R.root.injective hj.symm)⟩

end Reductive

end HopfAlgebra.BorelTorusSanity

end
