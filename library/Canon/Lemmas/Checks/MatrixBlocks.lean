import Canon.Algebra.MultiMatrix
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The `*`-algebras of complex matrices are the sums of full matrix algebras

A set of complex matrices of size `N` is a unital `*`-algebra exactly when it consists of the block
diagonal matrices with given blocks, each repeated a given number of times, conjugated by a fixed
unitary (`exists_eq_range_twistedBlocks`, `exists_starSubalgebra`). In particular every such algebra
is `*`-isomorphic to a `MultiMatrixAlgebra` (`exists_starAlgEquiv`).
-/

namespace Checks.MatrixBlocks

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {N m : ℕ} {d : Fin m → ℕ}

/-- A Hermitian matrix with a power that is zero is zero. -/
theorem eq_zero_of_isHermitian_of_pow {h : Matrix (Fin N) (Fin N) ℂ} (hh : h.IsHermitian) {n : ℕ}
    (hn : h ^ n = 0) : h = 0 := by
  have key : ∀ k : ℕ, h ^ 2 ^ k = 0 → h = 0 := by
    intro k
    induction k with
    | zero => intro h0; simpa using h0
    | succ k ih =>
      intro h0
      refine ih (conjTranspose_mul_self_eq_zero.1 ?_)
      rw [(hh.pow _).eq, ← pow_add, ← two_mul, ← pow_succ', h0]
  exact key n (pow_eq_zero_of_le (Nat.lt_two_pow_self).le hn)

/-- A unital `*`-algebra of matrices is semisimple. -/
theorem isSemisimpleRing (A : StarSubalgebra ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    IsSemisimpleRing A := by
  have : FiniteDimensional ℂ A :=
    FiniteDimensional.finiteDimensional_submodule A.toSubalgebra.toSubmodule
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have h1 : (star x * x) ^ n = 0 := by
    have := Ideal.pow_mem_pow (Ideal.mul_mem_left _ (star x) hx) n
    rwa [hn] at this
  have h2 : ((x : Matrix (Fin N) (Fin N) ℂ)ᴴ * x) ^ n = 0 := congrArg Subtype.val h1
  exact Subtype.ext (conjTranspose_mul_self_eq_zero.1
    (eq_zero_of_isHermitian_of_pow (isHermitian_conjTranspose_mul_self _) h2))

/-- Conjugation by a suitable invertible matrix makes the `i`-th component of an isomorphism of
algebras compatible with the stars. -/
theorem exists_conj {A : StarSubalgebra ℂ (Matrix (Fin N) (Fin N) ℂ)}
    (φ : A ≃ₐ[ℂ] MultiMatrixAlgebra d) (i : Fin m) [NeZero (d i)] :
    ∃ g : ConjAct (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ, ∀ a : A,
      g • φ (star a) i = (g • φ a i)ᴴ := by
  let E : Matrix (Fin (d i)) (Fin (d i)) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    A.subtype.toAlgHom.toLinearMap ∘ₗ φ.symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) i
  have hE (a : A) (M) : (a : Matrix (Fin N) (Fin N) ℂ) * E M = E (φ a i * M) := by
    have : a * φ.symm (Pi.single i M) = φ.symm (Pi.single i (φ a i * M)) := by
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
      funext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    exact congrArg Subtype.val this
  have hE0 : E (single 0 0 1) ≠ 0 := fun h => by
    have h1 : φ.symm (Pi.single i (single 0 0 1)) = 0 := Subtype.ext h
    have h2 := congrFun (congrFun (congrFun ((map_eq_zero_iff _ φ.symm.injective).1 h1) i) 0) 0
    simp at h2
  obtain ⟨p, q, hpq⟩ : ∃ p q, E (single 0 0 1) p q ≠ 0 := by
    by_contra! h
    exact hE0 (Matrix.ext h)
  let T : Matrix (Fin N) (Fin (d i)) ℂ := of fun p j => E (single j 0 1) p q
  have hT (a : A) : (a : Matrix (Fin N) (Fin N) ℂ) * T = T * φ a i := by
    ext r j
    have h1 : φ a i * single j 0 1 = ∑ k, φ a i k j • single k (0 : Fin (d i)) (1 : ℂ) := by
      ext s t
      simp [Matrix.mul_apply, Matrix.sum_apply, single_apply, ite_and]
    calc ((a : Matrix (Fin N) (Fin N) ℂ) * T) r j
        = ((a : Matrix (Fin N) (Fin N) ℂ) * E (single j 0 1)) r q := by
          simp [T, Matrix.mul_apply]
      _ = (T * φ a i) r j := by
          rw [hE, h1, map_sum]
          simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            T, of_apply, mul_comm]
  have hinj : Function.Injective T.mulVec := by
    refine (injective_iff_map_eq_zero T.mulVecLin).2 fun x hx => funext fun j => ?_
    by_contra hxj
    have h1 := hT (φ.symm (Pi.single i (single 0 j 1)))
    rw [φ.apply_symm_apply, Pi.single_eq_same] at h1
    have h2 := congrFun (congrArg (fun M : Matrix (Fin N) (Fin (d i)) ℂ => M *ᵥ x) h1) p
    simp only [← mulVec_mulVec] at h2
    rw [show T *ᵥ x = 0 from hx, mulVec_zero] at h2
    have h3 : single (0 : Fin (d i)) j (1 : ℂ) *ᵥ x = x j • Pi.single 0 1 := by
      ext k
      simp [mulVec, dotProduct, single_apply, ite_and, Pi.single_apply, eq_comm]
    rw [h3, mulVec_smul, mulVec_single_one] at h2
    exact (mul_ne_zero hxj hpq) h2.symm
  obtain ⟨y, hy, hyT⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (PosDef.conjTranspose_mul_self T hinj).isStrictlyPositive
  lift y to (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ using hy
  refine ⟨ConjAct.toConjAct y, fun a => ?_⟩
  have h1 : Tᴴ * T * φ (star a) i = (φ a i)ᴴ * (Tᴴ * T) := by
    rw [Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, ← hT,
      conjTranspose_mul]
    rfl
  rw [hyT, star_eq_conjTranspose] at h1
  have h2 : ((y⁻¹ : (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ) : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ *
      (y : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ = 1 := by
    rw [← conjTranspose_mul, y.mul_inv, conjTranspose_one]
  rw [ConjAct.units_smul_def, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
    conjTranspose_mul, conjTranspose_mul]
  calc _ = ((y⁻¹ : (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ) : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ *
        ((y : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ * y * φ (star a) i) *
        (y⁻¹ : (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ) := by
          simp only [← Matrix.mul_assoc]
          rw [h2, Matrix.one_mul]
    _ = _ := by
      rw [h1]
      simp only [Matrix.mul_assoc]
      rw [y.mul_inv, Matrix.mul_one]

/-- Every unital `*`-algebra of complex matrices is `*`-isomorphic to a finite direct sum of full
matrix algebras of positive sizes. -/
theorem exists_starAlgEquiv (A : StarSubalgebra ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧ Nonempty (A ≃⋆ₐ[ℂ] MultiMatrixAlgebra n) := by
  have := isSemisimpleRing A
  have : FiniteDimensional ℂ A :=
    FiniteDimensional.finiteDimensional_submodule A.toSubalgebra.toSubmodule
  obtain ⟨k, n, hn, ⟨φ⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  choose g hg using exists_conj φ
  exact ⟨k, n, hn, ⟨.ofAlgEquiv (φ.trans (.piCongrRight fun i =>
    MulSemiringAction.toAlgEquiv ℂ (Matrix (Fin (n i)) (Fin (n i)) ℂ) (g i)))
      fun a => funext fun i => hg i a⟩⟩

/-- A projection matrix is `V Vᴴ` for a matrix `V` with orthonormal columns. -/
theorem exists_isometry {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    ∃ (r : ℕ) (V : Matrix (Fin N) (Fin r) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let L := Matrix.toEuclideanLin P
  let b := stdOrthonormalBasis ℂ (LinearMap.range L)
  let V : Matrix (Fin N) (Fin (Module.finrank ℂ (LinearMap.range L))) ℂ :=
    of fun p s => (b s : EuclideanSpace ℂ (Fin N)) p
  have h1 : Vᴴ * V = 1 := by
    ext s t
    have := orthonormal_iff_ite.1 b.orthonormal s t
    rw [Submodule.coe_inner, PiLp.inner_apply] at this
    rw [Matrix.one_apply, ← this, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have h2 : P * V = V := by
    ext p s
    obtain ⟨x, hx⟩ := (b s).2
    have h3 : L (b s) = b s := by
      rw [← hx]
      simp only [L, toLpLin_apply, mulVec_mulVec, hPP]
    exact congrArg (fun w : EuclideanSpace ℂ (Fin N) => w p) h3
  have h3 : V * Vᴴ * P = P := by
    ext p q
    let w : LinearMap.range L := ⟨L (EuclideanSpace.single q 1), _, rfl⟩
    have hw (r) : (w : EuclideanSpace ℂ (Fin N)) r = P r q := by
      simp [w, L, toLpLin_apply]
    have h4 := congrArg (fun w : LinearMap.range L => (w : EuclideanSpace ℂ (Fin N)) p)
      (b.sum_repr' w)
    rw [hw] at h4
    rw [← h4, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, Submodule.coe_inner, PiLp.inner_apply, hw, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    exact congrArg (· * _) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  refine ⟨_, V, h1, ?_⟩
  calc V * Vᴴ = V * (P * V)ᴴ := by rw [h2]
    _ = P := by rw [conjTranspose_mul, hP.eq, ← Matrix.mul_assoc, h3]

/-- The block embedding with multiplicities `r i`, twisted by the matrix `U`: the block diagonal
matrix with `r i` copies of the block `a i`, conjugated by `U`. -/
def twistedBlocks {n r : Fin m → ℕ} (e : (Σ i, Fin (n i) × Fin (r i)) ≃ Fin N)
    (U : Matrix (Fin N) (Fin N) ℂ) (a : MultiMatrixAlgebra n) : Matrix (Fin N) (Fin N) ℂ :=
  U * reindex e e (blockDiagonal' fun i => a i ⊗ₖ (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)) * Uᴴ

/-- Every unital `*`-algebra of complex matrices is given by blocks, each repeated a number of times
and all twisted by a unitary. -/
theorem exists_eq_range_twistedBlocks (A : StarSubalgebra ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ (k : ℕ) (n r : Fin k → ℕ) (e : (Σ i, Fin (n i) × Fin (r i)) ≃ Fin N)
      (U : Matrix (Fin N) (Fin N) ℂ), (∀ i, 0 < n i ∧ 0 < r i) ∧ U ∈ unitaryGroup (Fin N) ℂ ∧
        (A : Set (Matrix (Fin N) (Fin N) ℂ)) = Set.range (twistedBlocks e U) := by
  obtain ⟨k, n, hn, ⟨ψ⟩⟩ := exists_starAlgEquiv A
  let F : MultiMatrixAlgebra n →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    A.subtype.toAlgHom.comp ψ.symm.toAlgEquiv.toAlgHom
  let u (i : Fin k) (a b : Fin (n i)) : Matrix (Fin N) (Fin N) ℂ := F (Pi.single i (single a b 1))
  have hmul (i) (a b c e) : u i a b * u i c e = if b = c then u i a e else 0 := by
    rw [← map_mul, ← Pi.single_mul]
    split_ifs with h
    · rw [h, single_mul_single_same, one_mul]
    · rw [single_mul_single_of_ne _ _ _ _ h, Pi.single_zero, map_zero]
  have hne {i j} (h : i ≠ j) (a b c e) : u i a b * u j c e = 0 := by
    rw [← map_mul, show Pi.single i (single a b (1 : ℂ)) * Pi.single j (single c e (1 : ℂ)) =
      (0 : MultiMatrixAlgebra n) from ?_, map_zero]
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp [h]
    · simp [hl]
  have hstar (i) (a b) : (u i a b)ᴴ = u i b a := by
    have : star (ψ.symm (Pi.single i (single a b 1))) = ψ.symm (Pi.single i (single b a 1)) := by
      rw [← map_star, ← Pi.single_star]
      simp [star_eq_conjTranspose]
    exact congrArg Subtype.val this
  have hF (y : MultiMatrixAlgebra n) (i) (b c) : F y * u i b c = ∑ a, y i a b • u i a c := by
    simp only [u, ← map_mul, ← map_smul, ← map_sum]
    congr 1
    funext j
    ext s t
    rcases eq_or_ne j i with rfl | hj
    · simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
    · simp [hj]
  have hone : ∑ i, ∑ a, u i a a = 1 := by
    simp only [u, ← map_sum]
    rw [← map_one F]
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm]) (by simp)]
    simp [Matrix.sum_single_one]
  choose r V hV hVP using fun i => exists_isometry (P := u i 0 0) (hstar i 0 0) (by simp [hmul])
  let K := Σ i, Fin (n i) × Fin (r i)
  let W : Matrix (Fin N) K ℂ := of fun p x => (u x.1 x.2.1 0 * V x.1) p x.2.2
  have hVV (i j) (a b) :
      (u i a 0 * V i)ᴴ * (u j b 0 * V j) = (V i)ᴴ * (u i 0 a * u j b 0) * V j := by
    rw [conjTranspose_mul, hstar]
    simp only [Matrix.mul_assoc]
  have hW : Wᴴ * W = 1 := by
    ext ⟨i, a, s⟩ ⟨j, b, t⟩
    have h1 : (Wᴴ * W) ⟨i, a, s⟩ ⟨j, b, t⟩ = ((V i)ᴴ * (u i 0 a * u j b 0) * V j) s t := by
      rw [← hVV]
      rfl
    rw [h1]
    rcases eq_or_ne i j with rfl | hij
    · rw [hmul]
      split_ifs with hab
      · rw [← hVP, ← Matrix.mul_assoc, hV, Matrix.one_mul, hV]
        simp [Matrix.one_apply, hab]
      · simp [hab]
    · simp [hne hij, hij]
  have hW' : W * Wᴴ = 1 := by
    ext p q
    have h1 (i a) : (u i a 0 * V i) * (u i a 0 * V i)ᴴ = u i a a := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V i), hVP, hstar, hmul,
        if_pos rfl, hmul, if_pos rfl]
    rw [← hone, Matrix.mul_apply]
    simp only [← h1, K, Fintype.sum_sigma, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  have hFW (y : MultiMatrixAlgebra n) : F y * W =
      W * blockDiagonal' fun i => y i ⊗ₖ (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ) := by
    ext p ⟨i, b, s⟩
    have h1 : (F y * W) p ⟨i, b, s⟩ = (F y * u i b 0 * V i) p s := by
      rw [Matrix.mul_assoc]
      rfl
    rw [h1, hF, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
    simp only [K, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [blockDiagonal'_apply_ne _ _ _ hj]) (by simp)]
    simp [W, Matrix.one_apply, mul_comm]
  have hcard : Fintype.card K = N := by
    have := Matrix.trace_mul_comm W Wᴴ
    rw [hW, hW', trace_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this.symm
  let e : K ≃ Fin N := Fintype.equivFinOfCardEq hcard
  have hU (y : MultiMatrixAlgebra n) : twistedBlocks e (W.submatrix id e.symm) y = F y := by
    rw [twistedBlocks, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id, ← hFW, Matrix.mul_assoc, hW', Matrix.mul_one]
  refine ⟨k, n, r, e, W.submatrix id e.symm, fun i => ⟨Nat.pos_of_ne_zero (hn i).out, ?_⟩, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    have : IsEmpty (Fin (r i)) := by rw [h0]; infer_instance
    have h1 : F (Pi.single i (single 0 0 1)) = F 0 := by
      rw [map_zero]
      change u i 0 0 = 0
      rw [← hVP i]
      ext p q
      simp [Matrix.mul_apply]
    have h2 := congrFun (congrFun (congrFun
      ((Subtype.val_injective.comp ψ.symm.injective) h1) i) 0) 0
    simp at h2
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      hW', submatrix_id_id]
  · ext x
    simp only [Set.mem_range, hU]
    exact ⟨fun hx => ⟨ψ ⟨x, hx⟩, congrArg Subtype.val (ψ.symm_apply_apply _)⟩,
      fun ⟨y, hy⟩ => hy ▸ (ψ.symm y).2⟩

/-- Conversely the blocks, repeated and twisted by a unitary, form a unital `*`-algebra. -/
theorem exists_starSubalgebra {n r : Fin m → ℕ} (e : (Σ i, Fin (n i) × Fin (r i)) ≃ Fin N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ∃ A : StarSubalgebra ℂ (Matrix (Fin N) (Fin N) ℂ),
      (A : Set (Matrix (Fin N) (Fin N) ℂ)) = Set.range (twistedBlocks e U) := by
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hU2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  let G (a : MultiMatrixAlgebra n) : Matrix (Fin N) (Fin N) ℂ :=
    reindexAlgEquiv ℂ ℂ e (blockDiagonal' fun i => a i ⊗ₖ (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ))
  have hG (a) : twistedBlocks e U a = U * G a * Uᴴ := rfl
  have hone : twistedBlocks e U 1 = 1 := by
    simp [twistedBlocks, hU2, ← Pi.one_def]
  have hmul (a b) : twistedBlocks e U a * twistedBlocks e U b = twistedBlocks e U (a * b) := by
    have : G (a * b) = G a * G b := by
      rw [← map_mul, ← blockDiagonal'_mul]
      simp only [G, Pi.mul_apply, ← mul_kronecker_mul, Matrix.one_mul]
    rw [hG, hG, hG, this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
  have hadd (a b) : twistedBlocks e U a + twistedBlocks e U b = twistedBlocks e U (a + b) := by
    have : G (a + b) = G a + G b := by
      rw [← map_add, ← blockDiagonal'_add]
      simp only [G, Pi.add_apply, add_kronecker]
      rfl
    rw [hG, hG, hG, this, Matrix.mul_add, Matrix.add_mul]
  have hsmul (c : ℂ) (a) : c • twistedBlocks e U a = twistedBlocks e U (c • a) := by
    have : G (c • a) = c • G a := by
      rw [← map_smul, ← blockDiagonal'_smul]
      simp only [G, Pi.smul_apply, smul_kronecker]
      rfl
    rw [hG, hG, this, Matrix.mul_smul, Matrix.smul_mul]
  have hstar (a) : star (twistedBlocks e U a) = twistedBlocks e U (star a) := by
    have : G (star a) = (G a)ᴴ := by
      simp only [G, coe_reindexAlgEquiv, conjTranspose_reindex, blockDiagonal'_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one, Pi.star_apply, star_eq_conjTranspose]
    rw [hG, hG, this, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨{ carrier := Set.range (twistedBlocks e U)
            mul_mem' := ?_
            add_mem' := ?_
            algebraMap_mem' := fun c => ⟨c • 1, ?_⟩
            star_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (hmul a b).symm⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (hadd a b).symm⟩
  · rw [← hsmul, hone, Algebra.algebraMap_eq_smul_one]
  · rintro _ ⟨a, rfl⟩
    exact ⟨star a, (hstar a).symm⟩

/-- Without repeated blocks the description would miss some `*`-algebras: the scalar matrices of
size two are no sum of full matrix algebras whose sizes add up to two. -/
theorem isEmpty_bot_algEquiv (n : Fin m → ℕ) (hn : ∑ i, n i = 2) :
    IsEmpty ((⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ≃ₐ[ℂ] MultiMatrixAlgebra n) := by
  refine ⟨fun φ => ?_⟩
  have h1 := φ.toLinearEquiv.finrank_eq
  rw [Subalgebra.finrank_bot, Module.finrank_pi_fintype] at h1
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
  have h2 : ∑ i, n i ≤ ∑ i, n i * n i := Finset.sum_le_sum fun i _ => Nat.le_mul_self _
  omega

end Checks.MatrixBlocks
