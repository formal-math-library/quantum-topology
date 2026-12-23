import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.HermitianSignature
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.SplitAlgebra
import Mathlib.Algebra.Central.Matrix

/-!
# Involutions of the second kind at a complex embedding

Let `A` be a central simple algebra over `K` with an involution that acts on `K` as complex
conjugation for the embedding `τ : K → ℂ`. Then `A` has a representation by complex matrices that
is `τ` on `K` and carries the involution to the adjoint `x ↦ I_{r,s} xᴴ I_{r,s}`.
-/

open Module Matrix

namespace ComplementaryLemmas.ShimuraClassical

/-- Let the values of `ρ` span all matrices. The matrices `H` with `M(a) H = H ρ(a)` for all `a` are
the multiples of any invertible one. -/
theorem exists_eq_smul_of_intertwining {A N : Type*} [Fintype N] [DecidableEq N]
    {ρ M : A → Matrix N N ℂ} (hs : Submodule.span ℂ (Set.range ρ) = ⊤) {P Q H : Matrix N N ℂ}
    (hPQ : P * Q = 1) (hP : ∀ a, M a * P = P * ρ a) (hH : ∀ a, M a * H = H * ρ a) :
    ∃ μ : ℂ, H = μ • P := by
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have h1 : ∀ a, Q * M a = ρ a * Q := fun a => by
    have h := congrArg (fun X => Q * X * Q) (hP a)
    simpa only [Matrix.mul_assoc, hPQ, Matrix.mul_one, ← Matrix.mul_assoc Q P, hQP,
      Matrix.one_mul] using h
  have h2 : Q * H ∈ Subalgebra.center ℂ (Matrix N N ℂ) := by
    refine Subalgebra.mem_center_iff.2 fun X => ?_
    have hX : X ∈ Submodule.span ℂ (Set.range ρ) := hs ▸ trivial
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, hH, Matrix.mul_assoc]
    | zero => rw [zero_mul, mul_zero]
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | smul z x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  obtain ⟨μ, hμ⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out h2)
  refine ⟨μ, ?_⟩
  rw [← Matrix.one_mul H, ← hPQ, Matrix.mul_assoc, ← hμ, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one]

variable {K A : Type*} [Field K] [Ring A] [StarRing A] [Algebra K A] [IsSimpleRing A]
  [Algebra.IsCentral K A] [FiniteDimensional K A]

/-- For an involution of the second kind on `A` and an embedding `τ` of its centre `K` that carries
the involution to complex conjugation, there is a hermitian form: an invertible hermitian matrix `H`
with `ρ(a★)ᴴ H = H ρ(a)` for a representation `ρ` that is `τ` on `K`. -/
theorem exists_hermitian_of_involution {τ : K →+* ℂ} {c : K → K}
    (hc : ∀ k, star (algebraMap K A k) = algebraMap K A (c k))
    (hτ : ∀ k, τ (c k) = starRingEnd ℂ (τ k)) {n : ℕ} (hn : n ^ 2 = finrank K A)
    (ρ : A →+* Matrix (Fin n) (Fin n) ℂ) (hρ : ∀ k, ρ (algebraMap K A k) = τ k • 1)
    (hs : Submodule.span ℂ (Set.range ρ) = ⊤) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ IsUnit H ∧
      ∀ a, (ρ (star a))ᴴ * H = H * ρ a := by
  let ρ' : A →+* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => (ρ (star a))ᴴ
      map_one' := by rw [star_one, map_one, conjTranspose_one]
      map_mul' := fun a b => by rw [star_mul, map_mul, conjTranspose_mul]
      map_zero' := by rw [star_zero, map_zero, conjTranspose_zero]
      map_add' := fun a b => by rw [star_add, map_add, conjTranspose_add] }
  have hρ' : ∀ k, ρ' (algebraMap K A k) = τ k • 1 := fun k => by
    change (ρ (star (algebraMap K A k)))ᴴ = _
    rw [hc, hρ, conjTranspose_smul, conjTranspose_one, hτ]
    simp
  have hn : Fintype.card (Fin n) ^ 2 = finrank K A := by rw [Fintype.card_fin, hn]
  obtain ⟨P, Q, hPQ, hQP, hP⟩ := exists_conj_of_complexMatrixRep hn hn ρ ρ' hρ hρ'
  have hP1 : ∀ a, (ρ (star a))ᴴ * P = P * ρ a := hP
  have hP2 : ∀ a, (ρ (star a))ᴴ * Pᴴ = Pᴴ * ρ a := fun a => by
    have h := congrArg conjTranspose (hP1 (star a))
    rw [star_star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_intertwining hs hPQ hP1 hP2
  have hunit : ∀ z : ℂ, z ≠ 0 → IsUnit (z • P) := fun z hz =>
    IsUnit.smul (Units.mk0 z hz) ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  by_cases hμ1 : 1 + μ = 0
  · refine ⟨Complex.I • P, ?_, hunit _ Complex.I_ne_zero, fun a => ?_⟩
    · rw [IsHermitian, conjTranspose_smul, hμ, eq_neg_of_add_eq_zero_right hμ1]
      simp
    · rw [Matrix.mul_smul, Matrix.smul_mul, hP1]
  · refine ⟨P + Pᴴ, ?_, ?_, fun a => ?_⟩
    · rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    · have h := hunit _ hμ1
      rwa [add_smul, one_smul, ← hμ] at h
    · rw [mul_add, add_mul, hP1, hP2]

/-- **Involutions of the second kind at a place.** Let `A` be central simple over `K` with an
involution that is complex conjugation on `K` for the embedding `τ`. Then there are `r` and `s` and
a representation of `A` by complex matrices, with values spanning all matrices, that is `τ` on `K`
and carries the involution to `x ↦ I_{r,s} xᴴ I_{r,s}`. -/
theorem exists_unitaryRep {τ : K →+* ℂ} {c : K → K}
    (hc : ∀ k, star (algebraMap K A k) = algebraMap K A (c k))
    (hτ : ∀ k, τ (c k) = starRingEnd ℂ (τ k)) :
    ∃ (r s : ℕ) (ρ : A →+* Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ),
      (∀ k, ρ (algebraMap K A k) = τ k • 1) ∧ Submodule.span ℂ (Set.range ρ) = ⊤ ∧
        (r + s) ^ 2 = finrank K A ∧
          ∀ a, ρ (star a) = diagonal (Sum.elim 1 (-1)) * (ρ a)ᴴ * diagonal (Sum.elim 1 (-1)) := by
  obtain ⟨n, ρ, hρ, hs, hn⟩ := exists_complexMatrixRep (A := A) τ
  obtain ⟨H, hH, hu, hHρ⟩ := exists_hermitian_of_involution hc hτ hn ρ hρ hs
  obtain ⟨r, s, S, T, hST, hTS, rfl⟩ := exists_signature hH hu
  set D : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ := diagonal (Sum.elim 1 (-1)) with hD
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases i with i | i <;> simp
  let ρ₁ : A →+* Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
    { toFun := fun a => S * ρ a * T
      map_one' := by rw [map_one, Matrix.mul_one, hST]
      map_mul' := fun a b => by
        rw [map_mul, Matrix.mul_assoc _ T, ← Matrix.mul_assoc T, ← Matrix.mul_assoc T, hTS,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      map_zero' := by rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul] }
  have h1 : ∀ a, ρ₁ a = S * ρ a * T := fun _ => rfl
  refine ⟨r, s, ρ₁, fun k => ?_, eq_top_iff.2 fun M _ => ?_, ?_, fun a => ?_⟩
  · rw [h1, hρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hST]
  · have h2 : ∀ N ∈ Submodule.span ℂ (Set.range ρ), S * N * T ∈ Submodule.span ℂ (Set.range ρ₁) :=
      fun N hN => by
        induction hN using Submodule.span_induction with
        | mem _ h => obtain ⟨a, rfl⟩ := h; exact Submodule.subset_span ⟨a, rfl⟩
        | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
        | smul z x _ hx =>
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ z hx
    have h3 := h2 (T * M * S) (hs ▸ trivial)
    rwa [Matrix.mul_assoc T, ← Matrix.mul_assoc S, hST, Matrix.one_mul, Matrix.mul_assoc, hST,
      Matrix.mul_one] at h3
  · have h2 := Matrix.square_of_invertible S T hST hTS
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h2
    rw [h2, hn]
  · have h2 := congrArg (fun M => D * (Tᴴ * M * T)) (hHρ (star a))
    have h3 : Tᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul, hST, conjTranspose_one]
    simp only [star_star, Matrix.mul_assoc, hST, Matrix.mul_one] at h2
    rw [← Matrix.mul_assoc Tᴴ Sᴴ, h3, Matrix.one_mul, ← Matrix.mul_assoc D D, hDD,
      Matrix.one_mul] at h2
    rw [← hD, h1, h1, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, ← h2]
    simp only [Matrix.mul_assoc]

end ComplementaryLemmas.ShimuraClassical
