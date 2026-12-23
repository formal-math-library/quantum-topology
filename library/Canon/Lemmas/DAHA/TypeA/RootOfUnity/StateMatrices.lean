/-
The matrices of refined Chern–Simons theory on the states of SU(N).
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.SectorMatrices
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The matrices of the states

The states of `SU(N)` at level `k` have Macdonald polynomials, and on them the matrices `S` and `T`
of refined Chern–Simons theory are invertible: a state in the kernel of `S` has the Fourier
transforms of its sectors equal to zero, so its coordinates in the space of the torus are zero.

## Main results

* `DAHA.TypeA.isUnit_refinedS`: the matrix `S` is invertible.
* `DAHA.TypeA.exists_stateMatrices`: the states with both matrices and the operator of a polynomial.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k β : ℕ} {r v z : ℂˣ}

/-- A family of vectors whose Fourier transform is zero is zero. -/
theorem eq_zero_of_sum_zpow_smul_eq_zero {L : ℕ} [NeZero L] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (hz : IsPrimitiveRoot (z ^ 2) L) {w : ZMod L → V}
    (h : ∀ c : ℤ, ∑ x : ZMod L, ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) • w x = 0) (y : ZMod L) :
    w y = 0 := by
  obtain _ | m := L
  · exact absurd rfl (NeZero.ne 0)
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  refine congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun x => φ (w x))
    (f := fun x : Fin (m + 1) => (((z ^ 2)⁻¹ ^ x.val : ℂˣ) : ℂ)) (fun a b hab =>
      Fin.ext (hz.inv.pow_inj a.2 b.2 (Units.ext hab))) fun c => ?_) y
  have h1 := congrArg φ (h c)
  rw [map_zero, map_sum] at h1
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h1
  rw [map_smul, smul_eq_mul, mul_comm, ← Units.val_pow_eq_pow_val]
  congr 2
  simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul]
  congr 1
  simp [ZMod.val]
  ring

open Classical in
/-- **The matrix `S` of the states is invertible.** -/
theorem isUnit_refinedS (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) {B : Finset YoungDiagram}
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) {Q : B → symmetricLaurent ℂ n}
    (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n)) {S : Matrix B B ℂ}
    (hS : ∀ i j,
      S i j = refinedSMatrix hQ (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i) :
    IsUnit S := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hE
  obtain ⟨F, hF⟩ := exists_fourier_unit hL.beta_pos hL.lt_order hq hL.sq_root hE
  refine Matrix.mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero S.mulVecLin).2
    fun u hu => funext fun i => ?_)
  have hi := (hB i).1 i.2
  have h1 (x : ZMod ((n + 1) * (k + β * (n + 1)))) : F.val (sectorMap k β r v Q x u) = 0 := by
    refine eq_zero_of_sum_zpow_smul_eq_zero hζ (w := fun x => F.val (sectorMap k β r v Q x u))
      (fun c => ?_) x
    have h1 := sectorMap_refinedS hL hE hF hz hζ hB hQ hS u c
    rw [← Matrix.mulVecLin_apply, hu, map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.2 (NeZero.ne _)) (pointWeight_rhoPoint_ne_zero hL.lt_order hq)))
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_sub hL
    (hi.2.trans (Nat.le_add_left _ (i.1.rowLen n))) 0
  obtain ⟨P, hP, hv, -⟩ := exists_isMacdonaldSpecialization hL (hi.1.trans n.le_succ)
    (hi.2.trans (Nat.le_add_left _ _))
  have h2 := sectorMap_coord_label hL hB hQ he ⟨_, image_mem_admissibleSets hσ⟩ i
    (s := 0) (by have := hL.level_pos; omega) (by simp [← image_image]) u
  have h3 : sectorMap k β r v Q ((i.1.card + 0 * (n + 1) : ℕ) : ZMod _) u = 0 := by
    have h3 := congrArg F⁻¹.val (h1 ((i.1.card + 0 * (n + 1) : ℕ) : ZMod _))
    rwa [← Module.End.mul_apply, Units.inv_mul, map_zero] at h3
  rw [h3, map_zero, Pi.zero_apply, (hQ i).unique hP] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_right hv.2.1

open Classical in
/-- The states of `SU(N)` with their Macdonald polynomials, the invertible matrices `S` and `T` and
the operator of a polynomial. -/
theorem exists_stateMatrices (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (P : Laurent ℂ n) :
    ∃ (B : Finset YoungDiagram) (Q : B → symmetricLaurent ℂ n)
      (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n)) (o : B)
      (S T : (Matrix B B ℂ)ˣ) (O : Matrix B B ℂ),
      (∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ∧ o.1 = ⊥ ∧
      (∀ i j, S.val i j =
        refinedSMatrix hQ (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i) ∧
      T.val = refinedTMatrix hQ (Or.inr hz) 1 ∧
      ∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset YoungDiagram, ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k := by
    obtain ⟨B, _, b, hb⟩ := exists_isTorusBasis hL
    have := hL.beta_pos
    refine ⟨B.filter fun i => i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k, fun i => ?_⟩
    rw [mem_filter, hb.mem_iff hL, and_iff_right_iff_imp]
    omega
  have hP (i : B) : ∃ Q : symmetricLaurent ℂ n, IsMacdonaldSpecialization r v i (Q : Laurent ℂ n) :=
    let ⟨Q, hQ, hs, _⟩ := exists_isMacdonaldSpecialization hL (((hB i).1 i.2).1.trans n.le_succ)
      (((hB i).1 i.2).2.trans (Nat.le_add_left _ _))
    ⟨⟨Q, mem_symmetricLaurent.2 hs.1⟩, hQ⟩
  choose Q hQ using hP
  obtain ⟨S, hS⟩ := isUnit_refinedS hL hz hζ hB hQ fun _ _ => rfl
  obtain ⟨T, hT⟩ : IsUnit (refinedTMatrix hQ (Or.inr hz) 1) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => Units.isUnit _)
  refine ⟨B, Q, hQ, ⟨⊥, (hB ⊥).2 (by simp [colLen_bot, rowLen_bot])⟩, S, T, S⁻¹.val *
    Matrix.diagonal (fun i : B => valueAtWeight r v z i P) * S.val, hB, rfl, fun i j => by rw [hS],
    hT, fun i j => ?_⟩
  rw [mul_assoc, Units.mul_inv_cancel_left, Matrix.diagonal_mul]

end DAHA.TypeA

end
