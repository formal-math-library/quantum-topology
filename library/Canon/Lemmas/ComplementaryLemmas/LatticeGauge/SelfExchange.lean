/-
The exchange relation of the matrix entries of the connection on one link.
-/
import Canon.Hopf.LatticeAlgebra
import Canon.Lemmas.Hopf.GaugeData.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The exchange relation on one link

In a lattice gauge theory the products of the matrix entries of the quantum connection on one link
are given by the Clebsch–Gordan maps of its two ends.  If the labels are irreducible and pairwise
inequivalent and the phases of the normalised Clebsch–Gordan maps are symmetric, these products
imply the exchange relation `U₁ U₂ = R U₂ U₁ (R')⁻¹` of the entries, where `R` acts at the source of
the link and the flipped R-matrix `R'` at its target.

## Main results

* `ComplementaryLemmas.LatticeGauge.self_exchange`: the exchange relation on one link.
* `ComplementaryLemmas.LatticeGauge.mul_comm_of_rMatrix_eq_one`: for trivial R-matrices the entries
  commute.
* `ComplementaryLemmas.LatticeGauge.phase_eq_one`: for trivial R-matrices the phases are `1`.
-/

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {S ι : Type*} {G : S → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type*}
  [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)] (D : GaugeData G n)

/-- The representation of a two-tensor at a vertex on the product of two labels. -/
abbrev pairRep (x : S) (I J : ι) : G x ⊗[ℂ] G x →ₐ[ℂ] Matrix (n I × n J) (n I × n J) ℂ :=
  tensorMatrix (D.rep x I) (D.rep x J)

theorem pairRep_comm (x : S) (I J : ι) (u : G x ⊗[ℂ] G x) :
    pairRep D x J I (TensorProduct.comm ℂ (G x) (G x) u) =
      (pairRep D x I J u).submatrix Prod.swap Prod.swap := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, Matrix.submatrix_zero, Pi.zero_apply, Pi.zero_apply]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, Matrix.submatrix_add]; rfl
  | tmul a b =>
    rw [TensorProduct.comm_tmul, tensorMatrix_tmul, tensorMatrix_tmul]
    ext p q
    exact mul_comm _ _

/-- The Clebsch–Gordan maps at a vertex, entry by entry, are orthogonal for the R-matrix. -/
theorem cg_mul_pairRep_mul (x : S) (I J K L : ι) (a : Fin (D.mult I J K)) (b : Fin (D.mult I J L))
    (c : n K) (d : n L) :
    (D.cg x I J K a * pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x)) *
      (D.cg x I J L b).conjTranspose) c d =
      open Classical in if (⟨K, a, c⟩ : Σ K, Fin (D.mult I J K) × n K) = ⟨L, b, d⟩ then
        (D.phase I J K : ℂ) else 0 := by
  have h := D.cg_normalised x I J ⟨K, a, c⟩ ⟨L, b, d⟩
  split_ifs with hq
  · exact h.1 hq
  · exact h.2 hq

/-- The Clebsch–Gordan maps at a vertex are complete. -/
theorem sum_conjTranspose_mul_cg (x : S) (I J : ι) :
    ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ((D.phase I J K : ℂ))⁻¹ •
      (pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x)) *
        (D.cg x I J K a).conjTranspose * D.cg x I J K a) = 1 := by
  set R' := pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x)) with hR'
  set M := ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ((D.phase I J K : ℂ))⁻¹ •
      (R' * (D.cg x I J K a).conjTranspose * D.cg x I J K a) with hM
  have hcoef : ∀ L (b : Fin (D.mult I J L)) K (a : Fin (D.mult I J K)) (d : n L) (p : n I × n J),
      (D.cg x I J L b * (((D.phase I J K : ℂ))⁻¹ •
        (R' * (D.cg x I J K a).conjTranspose * D.cg x I J K a))) d p =
      ∑ e, (D.phase I J K : ℂ)⁻¹ * ((D.cg x I J L b * R' * (D.cg x I J K a).conjTranspose) d e *
        D.cg x I J K a e p) := by
    intro L b K a d p
    rw [Matrix.mul_smul, Matrix.smul_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  have key : ∀ L (b : Fin (D.mult I J L)), D.cg x I J L b * M = D.cg x I J L b := by
    intro L b
    ext d p
    rw [hM, Matrix.mul_sum, Matrix.sum_apply, Finset.sum_eq_single L]
    · rw [Matrix.mul_sum, Matrix.sum_apply, Finset.sum_eq_single b]
      · rw [hcoef, Finset.sum_eq_single d]
        · rw [cg_mul_pairRep_mul, if_pos rfl, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _),
            one_mul]
        · intro d' _ hd'
          rw [cg_mul_pairRep_mul, if_neg, zero_mul, mul_zero]
          exact fun h => hd' (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).symm
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        rw [hcoef]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [cg_mul_pairRep_mul, if_neg, zero_mul, mul_zero]
        exact fun h => hb' (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).symm
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro K _ hK
      rw [Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hcoef]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [cg_mul_pairRep_mul, if_neg, zero_mul, mul_zero]
      exact fun h => hK (congrArg Sigma.fst h).symm
    · intro hL
      rw [Finsupp.notMem_support_iff] at hL
      exact (hL ▸ b).elim0
  refine Matrix.ext_of_mulVec_single fun p => (D.cg_decompose x I J).1 (funext fun q => ?_)
  change (D.cg x I J q.1 q.2.1).mulVec _ q.2.2 = (D.cg x I J q.1 q.2.1).mulVec _ q.2.2
  rw [Matrix.mulVec_mulVec, key, Matrix.one_mulVec]

/-- The Clebsch–Gordan map of the labels in the other order, on the product in the first order. -/
def swapCg (x : S) (I J K : ι) (b : Fin (D.mult J I K)) : Matrix (n K) (n I × n J) ℂ :=
  (D.cg x J I K b).submatrix id Prod.swap

/-- The swapped Clebsch–Gordan maps intertwine the opposite coproduct. -/
theorem rep_mul_swapCg (x : S) (I J K : ι) (b : Fin (D.mult J I K)) (ξ : G x) :
    D.rep x K ξ * swapCg D x I J K b =
      swapCg D x I J K b * pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (comul ξ)) := by
  have h := congrArg (fun M => M.submatrix id (Prod.swap : n I × n J → _))
    (D.cg_intertwine x J I K b ξ)
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (n K)) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm (n I) (n J)) _] at h
  rw [pairRep_comm]
  exact h

/-- The swapped Clebsch–Gordan maps at a vertex are complete. -/
theorem sum_conjTranspose_mul_swapCg (x : S) (I J : ι) :
    ∑ K ∈ (D.mult J I).support, ∑ b : Fin (D.mult J I K), ((D.phase J I K : ℂ))⁻¹ •
      (pairRep D x I J (D.rMatrix x) * (swapCg D x I J K b).conjTranspose *
        swapCg D x I J K b) = 1 := by
  have hK : ∀ K (b : Fin (D.mult J I K)),
      pairRep D x I J (D.rMatrix x) * (swapCg D x I J K b).conjTranspose * swapCg D x I J K b =
        (pairRep D x J I (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x)) *
          (D.cg x J I K b).conjTranspose * D.cg x J I K b).submatrix Prod.swap Prod.swap := by
    intro K b
    rw [pairRep_comm, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (n K)) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm (n I) (n J)) _, Equiv.coe_prodComm,
      Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id]
    rfl
  ext p q
  have h := congrFun₂ (sum_conjTranspose_mul_cg D x J I) p.swap q.swap
  simp only [Matrix.sum_apply, Matrix.smul_apply, hK, Matrix.submatrix_apply] at h ⊢
  rw [h, Matrix.one_apply, Matrix.one_apply]
  exact if_congr Prod.swap_inj rfl rfl

/-- A swapped Clebsch–Gordan map times the adjoint of a Clebsch–Gordan map intertwines. -/
theorem rep_mul_swapCg_mul (x : S) (I J K L : ι) (b : Fin (D.mult J I K)) (a : Fin (D.mult I J L))
    (ξ : G x) :
    D.rep x K ξ * (swapCg D x I J K b * (D.cg x I J L a).conjTranspose) =
      swapCg D x I J K b * (D.cg x I J L a).conjTranspose * D.rep x L ξ := by
  rw [← Matrix.mul_assoc, rep_mul_swapCg, Matrix.mul_assoc, Matrix.mul_assoc, D.cg_adjoint]

/-- The labels are irreducible and pairwise inequivalent at a vertex: a matrix that intertwines two
of them is a number if they are equal and zero otherwise. -/
structure IsSimpleAt (x : S) : Prop where
  exists_smul : ∀ K (M : Matrix (n K) (n K) ℂ), (∀ ξ, D.rep x K ξ * M = M * D.rep x K ξ) →
    ∃ c : ℂ, M = c • 1
  eq_zero : ∀ K L (M : Matrix (n K) (n L) ℂ), K ≠ L →
    (∀ ξ, D.rep x K ξ * M = M * D.rep x L ξ) → M = 0

variable {D} in
/-- At a vertex with irreducible labels the swapped Clebsch–Gordan maps are combinations of the
Clebsch–Gordan maps times the R-matrix. -/
theorem IsSimpleAt.exists_swapCg_eq {y : S} (h : IsSimpleAt D y) (I J : ι) :
    ∃ m : ∀ K, Fin (D.mult J I K) → Fin (D.mult I J K) → ℂ, ∀ K b,
      swapCg D y I J K b = ∑ a, ((D.phase I J K : ℂ)⁻¹ * m K b a) • (D.cg y I J K a *
        pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y))) := by
  choose m hm using fun K (b : Fin (D.mult J I K)) (a : Fin (D.mult I J K)) =>
    h.exists_smul K _ (rep_mul_swapCg_mul D y I J K K b a)
  refine ⟨m, fun K b => ?_⟩
  have hc := sum_conjTranspose_mul_cg D y I J
  simp only [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_sum] at hc
  rw [mul_eq_one_comm] at hc
  rw [← Matrix.mul_one (swapCg D y I J K b), ← hc, ← Matrix.mul_assoc, Matrix.mul_sum,
    Finset.sum_eq_single K]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hm]
    simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  · intro L _ hL
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      h.eq_zero K L _ hL.symm (rep_mul_swapCg_mul D y I J K L b a), Matrix.zero_mul, smul_zero]
  · intro hK
    rw [Finsupp.notMem_support_iff] at hK
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun a _ => (hK ▸ a).elim0

/-- The coefficients of the swapped Clebsch–Gordan maps are the same at every vertex. -/
theorem swapCg_eq_of_vertex (x : S) {y : S} {I J K : ι} {b : Fin (D.mult J I K)}
    {m : Fin (D.mult I J K) → ℂ} (h : swapCg D y I J K b = ∑ a, m a • (D.cg y I J K a *
      pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y)))) :
    swapCg D x I J K b = ∑ a, m a • (D.cg x I J K a *
      pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x))) := by
  obtain ⟨e, F, ⟨-, hR, -⟩, hrep, hcg⟩ := D.twist x y
  have hu : ∀ u : G x ⊗[ℂ] G x, pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) u) =
      pairRep D y I J (Algebra.TensorProduct.comm ℂ (G y) (G y)
        (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
        tensorMatrix_tmul, tensorMatrix_tmul, hrep, hrep]
      rfl
  have hF : Algebra.TensorProduct.comm ℂ (G y) (G y) (TensorProduct.comm ℂ (G y) (G y)
      (↑F⁻¹ : G y ⊗[ℂ] G y)) = (↑F⁻¹ : G y ⊗[ℂ] G y) :=
    TensorProduct.comm_comm ..
  have hs : swapCg D x I J K b = swapCg D y I J K b *
      pairRep D y I J (Algebra.TensorProduct.comm ℂ (G y) (G y) F) := by
    rw [swapCg, hcg, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm (n I) (n J)) _]
    exact congrArg _ (pairRep_comm D y J I F).symm
  rw [hs, h, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hu, hR, map_mul (Algebra.TensorProduct.comm ℂ (G y) (G y)),
    map_mul (Algebra.TensorProduct.comm ℂ (G y) (G y)), hF, hcg, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← map_mul, ← map_mul, mul_assoc, Units.mul_inv_cancel_left]
  rfl

section Coefficients

variable {D} {x : S} {I J : ι} {m : ∀ K, Fin (D.mult J I K) → Fin (D.mult I J K) → ℂ}
  (hm : ∀ K b, swapCg D x I J K b = ∑ a, ((D.phase I J K : ℂ)⁻¹ * m K b a) • (D.cg x I J K a *
    pairRep D x I J (TensorProduct.comm ℂ (G x) (G x) (D.rMatrix x))))

include hm

theorem swapCg_mul_self (K : ι) (b : Fin (D.mult J I K)) (a : Fin (D.mult I J K)) :
    swapCg D x I J K b * (D.cg x I J K a).conjTranspose = m K b a • 1 := by
  ext c d
  rw [hm, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, cg_mul_pairRep_mul, Matrix.one_apply]
    by_cases hcd : c = d
    · rw [if_pos (by rw [hcd]), if_pos hcd, smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (m K b a),
        mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
    · rw [if_neg, if_neg hcd, smul_zero, smul_zero]
      exact fun h => hcd (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  · intro a' _ ha'
    rw [Matrix.smul_mul, Matrix.smul_apply, cg_mul_pairRep_mul, if_neg, smul_zero]
    exact fun h => ha' (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  · exact fun h => absurd (Finset.mem_univ _) h

theorem swapCg_mul_of_ne {K L : ι} (hKL : K ≠ L) (b : Fin (D.mult J I K)) (a : Fin (D.mult I J L)) :
    swapCg D x I J K b * (D.cg x I J L a).conjTranspose = 0 := by
  ext c d
  rw [hm, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, cg_mul_pairRep_mul, if_neg, smul_zero]
  exact fun h => hKL (congrArg Sigma.fst h)

theorem sum_smul_conjTranspose_swapCg (K : ι) (a : Fin (D.mult I J K)) :
    ∑ b, m K b a • (pairRep D x I J (D.rMatrix x) * (swapCg D x I J K b).conjTranspose) =
      (D.phase J I K : ℂ) • (D.cg x I J K a).conjTranspose := by
  have h := congrArg (fun M => M * (D.cg x I J K a).conjTranspose)
    (sum_conjTranspose_mul_swapCg D x I J)
  rw [Matrix.one_mul, Matrix.sum_mul, Finset.sum_eq_single K] at h
  · rw [← h, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, swapCg_mul_self hm, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]
  · intro L _ hL
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, swapCg_mul_of_ne hm hL, Matrix.mul_zero, smul_zero]
  · intro hK
    rw [Finsupp.notMem_support_iff] at hK
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun b _ => (hK ▸ b).elim0

end Coefficients

/-- The phases of the Clebsch–Gordan maps that occur are symmetric in the two labels. -/
def HasSymmetricPhases : Prop :=
  ∀ I J K, Fin (D.mult I J K) → Fin (D.mult J I K) → n K → D.phase I J K = D.phase J I K

theorem comm_one {H : Type*} [Ring H] [Algebra ℂ H] :
    TensorProduct.comm ℂ H H (1 : H ⊗[ℂ] H) = 1 := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]

variable {D} in
/-- If the R-matrix of a vertex is trivial, the phases that occur are `1`. -/
theorem phase_eq_one {x : S} (hR : D.rMatrix x = 1) {I J K : ι} (a : Fin (D.mult I J K)) (c : n K) :
    D.phase I J K = 1 := by
  have h := cg_mul_pairRep_mul D x I J K K a a c c
  rw [hR, comm_one, map_one, Matrix.mul_one, if_pos rfl, Matrix.mul_apply] at h
  have h' : (∑ p, D.cg x I J K a c p * (D.cg x I J K a).conjTranspose p c) =
      ((∑ p, ‖D.cg x I J K a c p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h'] at h
  have h0 : 0 ≤ ∑ p, ‖D.cg x I J K a c p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h1 := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg h0, Circle.norm_coe] at h1
  rw [h1, Complex.ofReal_one] at h
  exact Circle.ext h.symm

variable {D} in
theorem hasSymmetricPhases_of_rMatrix_eq_one {x : S} (hR : D.rMatrix x = 1) :
    HasSymmetricPhases D :=
  fun _ _ _ a b c => (phase_eq_one hR a c).trans (phase_eq_one hR b c).symm

/-- The exchange of the Clebsch–Gordan maps of two labels, if the phases are symmetric. -/
theorem IsSimpleAt.sum_swapCg {D : GaugeData G n} {z : S} (hz : IsSimpleAt D z)
    (hphase : HasSymmetricPhases D) (x y : S) {I J K : ι} (s t : n I × n J) (c d : n K) :
    ∑ b, (pairRep D x I J (D.rMatrix x) * (swapCg D x I J K b).conjTranspose) s c *
      (swapCg D y I J K b *
        (pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y)))⁻¹) d t =
      ∑ a, (D.cg x I J K a).conjTranspose s c * D.cg y I J K a d t := by
  obtain ⟨m, hm⟩ := hz.exists_swapCg_eq I J
  have hx := fun K b => swapCg_eq_of_vertex D x (hm K b)
  have hy := fun K b => swapCg_eq_of_vertex D y (hm K b)
  have hunit : IsUnit (pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y))).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (((D.isUniversal y).isUnit.map
      (Algebra.TensorProduct.comm ℂ (G y) (G y))).map (pairRep D y I J))
  have hb : ∀ b, (swapCg D y I J K b *
      (pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y)))⁻¹) d t =
        ∑ a, ((D.phase I J K : ℂ)⁻¹ * m K b a) * D.cg y I J K a d t := by
    intro b
    rw [hy, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hunit, Matrix.smul_apply,
      smul_eq_mul]
  simp only [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun₂ (sum_smul_conjTranspose_swapCg hx K a) s c
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have hcg : (D.phase J I K : ℂ) * (D.cg x I J K a).conjTranspose s c =
      (D.phase I J K : ℂ) * (D.cg x I J K a).conjTranspose s c := by
    rcases isEmpty_or_nonempty (Fin (D.mult J I K)) with _ | ⟨⟨b⟩⟩
    · rw [Fintype.sum_empty] at h
      rw [(mul_eq_zero.1 h.symm).resolve_left (Circle.coe_ne_zero _), mul_zero, mul_zero]
    · rw [hphase I J K a b c]
  rw [hcg] at h
  calc _ = (D.phase I J K : ℂ)⁻¹ * (∑ b, (m K b a • (pairRep D x I J (D.rMatrix x) *
        (swapCg D x I J K b).conjTranspose)) s c) * D.cg y I J K a d t := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        ring
    _ = _ := by rw [h, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

section Link

/-- A sum over two pairs of indices of one kind as a sum over two mixed pairs. -/
theorem sum_sum_mixed {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    (f : A × B → A × B → M) :
    ∑ γ : B × B, ∑ δ : A × A, f (δ.1, γ.1) (δ.2, γ.2) = ∑ p, ∑ q, f p q := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x : (B × B) × A × A => ((x.2.1, x.1.1), (x.2.2, x.1.2))
      invFun := fun y => ((y.1.2, y.2.2), (y.1.1, y.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

variable {D} {L B : Type*} [Ring B] [Algebra ℂ B]
  {Γ : Combinatorics.CiliatedLinkGraph S L} {i : L} {u : ∀ I, n I × n I → B}
  (hfus : ∀ (I J : ι) (α : n I × n I) (β : n J × n J), u I α * u J β =
    ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ∑ γ,
      D.edgeCg Γ i I J K a γ (α, β) • u K γ)

include hfus

/-- The products on one link, with the sum over any finite set of labels that contains those that
occur. -/
theorem mul_eq_sum_of_subset {I J : ι} {T : Finset ι} (hT : (D.mult I J).support ⊆ T)
    (α : n I × n I) (β : n J × n J) :
    u I α * u J β = ∑ K ∈ T, ∑ γ : n K × n K,
      (∑ a, (D.cg (Γ.target (Γ.reverse i)) I J K a).conjTranspose (α.1, β.1) γ.1 *
        D.cg (Γ.target i) I J K a γ.2 (α.2, β.2)) • u K γ := by
  rw [hfus]
  refine (Finset.sum_subset hT fun K _ hK => ?_).trans (Finset.sum_congr rfl fun K _ => ?_)
  · rw [Finsupp.notMem_support_iff] at hK
    exact Finset.sum_eq_zero fun a _ => (hK ▸ a).elim0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    rfl

/-- The exchange relation of the entries of the connection on one link follows from the products on
the link, if the labels are irreducible and the phases are symmetric. -/
theorem self_exchange {z : S} (hz : IsSimpleAt D z) (hphase : HasSymmetricPhases D) (I J : ι)
    (α : n I × n I) (β : n J × n J) :
    u I α * u J β = ∑ γ : n J × n J, ∑ δ : n I × n I,
      (pairRep D (Γ.target (Γ.reverse i)) I J (D.rMatrix _) (α.1, β.1) (δ.1, γ.1) *
        (pairRep D (Γ.target i) I J (TensorProduct.comm ℂ _ _ (D.rMatrix _)))⁻¹ (δ.2, γ.2)
          (α.2, β.2)) • (u J γ * u I δ) := by
  classical
  set x := Γ.target (Γ.reverse i)
  set y := Γ.target i
  let T := (D.mult I J).support ∪ (D.mult J I).support
  set Rx := pairRep D x I J (D.rMatrix x)
  set Ry := (pairRep D y I J (TensorProduct.comm ℂ (G y) (G y) (D.rMatrix y)))⁻¹
  let f : n I × n J → n I × n J → B := fun p q => (Rx (α.1, β.1) p * Ry q (α.2, β.2)) •
    ∑ K ∈ T, ∑ ε : n K × n K, (∑ b, (swapCg D x I J K b).conjTranspose p ε.1 *
      swapCg D y I J K b ε.2 q) • u K ε
  have hf : ∀ (γ : n J × n J) (δ : n I × n I), (Rx (α.1, β.1) (δ.1, γ.1) *
      Ry (δ.2, γ.2) (α.2, β.2)) • (u J γ * u I δ) = f (δ.1, γ.1) (δ.2, γ.2) := fun γ δ =>
    congrArg _ (mul_eq_sum_of_subset hfus (Finset.subset_union_right : _ ⊆ T) γ δ)
  have hcoef : ∀ (K : ι) (ε : n K × n K), ∑ p, ∑ q, Rx (α.1, β.1) p * Ry q (α.2, β.2) *
      ∑ b, (swapCg D x I J K b).conjTranspose p ε.1 * swapCg D y I J K b ε.2 q =
      ∑ a, (D.cg x I J K a).conjTranspose (α.1, β.1) ε.1 * D.cg y I J K a ε.2 (α.2, β.2) := by
    intro K ε
    rw [← hz.sum_swapCg hphase x y]
    simp only [Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [hf]
  rw [sum_sum_mixed f, mul_eq_sum_of_subset hfus (Finset.subset_union_left : _ ⊆ T)]
  simp only [f, Finset.smul_sum, smul_smul]
  refine .trans ?_ ((Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun K _ => ?_
  refine .trans ?_ ((Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [← Finset.sum_smul, hcoef]
  rfl

/-- If the R-matrices of the ends of a link are trivial and the labels are irreducible, the entries
of the connection on the link commute. -/
theorem mul_comm_of_rMatrix_eq_one {z : S} (hz : IsSimpleAt D z)
    (hx : D.rMatrix (Γ.target (Γ.reverse i)) = 1) (hy : D.rMatrix (Γ.target i) = 1) (I J : ι)
    (α : n I × n I) (β : n J × n J) : u I α * u J β = u J β * u I α := by
  rw [self_exchange hfus hz (hasSymmetricPhases_of_rMatrix_eq_one hx) I J α β, hx, hy, comm_one,
    map_one, map_one, inv_one, Finset.sum_eq_single β, Finset.sum_eq_single α]
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, one_smul]
  · intro δ _ hδ
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs with h₁ h₂
    · exact absurd (Prod.ext (Prod.mk.inj h₁).1.symm (Prod.mk.inj h₂).1) hδ
    · rw [mul_zero, zero_smul]
    · rw [zero_mul, zero_smul]
    · rw [zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro γ _ hγ
    refine Finset.sum_eq_zero fun δ _ => ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs with h₁ h₂
    · exact absurd (Prod.ext (Prod.mk.inj h₁).2.symm (Prod.mk.inj h₂).2) hγ
    · rw [mul_zero, zero_smul]
    · rw [zero_mul, zero_smul]
    · rw [zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end Link

end ComplementaryLemmas.LatticeGauge
