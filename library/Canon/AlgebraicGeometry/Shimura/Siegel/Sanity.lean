import Canon.AlgebraicGeometry.Shimura.Siegel
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open CategoryTheory Matrix TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)

namespace SiegelSanity

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `2 × 2` matrix `(a b; c d)` in `g × g` blocks, `g = 1`. -/
def m2 (a b c d : R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
  fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)

theorem m2_mul (a b c d a' b' c' d' : R) : m2 a b c d * m2 a' b' c' d' =
    m2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (i | i) (j | j) <;> simp [m2, Matrix.mul_apply, Fintype.sum_sum_type]

omit [CommRing R] in
theorem m2_transpose (a b c d : R) : (m2 a b c d)ᵀ = m2 a c b d := by
  ext (i | i) (j | j) <;> rfl

theorem m2_smul (r a b c d : R) : r • m2 a b c d = m2 (r * a) (r * b) (r * c) (r * d) := by
  ext (i | i) (j | j) <;> simp [m2]

theorem m2_map (f : R →+* S) (a b c d : R) : (m2 a b c d).map f = m2 (f a) (f b) (f c) (f d) := by
  ext (i | i) (j | j) <;> rfl

theorem one_eq_m2 : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) = m2 1 0 0 1 := by
  ext (i | i) (j | j) <;> simp [m2, Matrix.one_apply, Subsingleton.elim i j]

theorem J_eq_m2 : J (Fin 1) R = m2 0 (-1) 1 0 := by
  ext (i | i) (j | j) <;> simp [J, m2, Subsingleton.elim i j]

theorem P_eq_m2 : (fromBlocks 1 0 0 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) = m2 1 0 0 0 := by
  ext (i | i) (j | j) <;> simp [m2, Subsingleton.elim i j]

theorem N_eq_m2 : (fromBlocks 0 1 0 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) = m2 0 1 0 0 := by
  ext (i | i) (j | j) <;> simp [m2, Subsingleton.elim i j]

theorem det_m2 (a b d : R) : (m2 a b 0 d).det = a * d := by
  rw [show m2 a b 0 d = fromBlocks (of fun _ _ => a) (of fun _ _ => b) 0 (of fun _ _ => d) by
    ext (i | i) (j | j) <;> rfl, det_fromBlocks_zero₂₁]
  simp [det_unique]

/-- The element `((a b; c d), u)` of `GSp_2`, given its inverse and the similitude equation. -/
def el (a b c d a' b' c' d' : R) (u : Rˣ) (h1 : m2 a b c d * m2 a' b' c' d' = 1)
    (h2 : m2 a' b' c' d' * m2 a b c d = 1)
    (h : (m2 a b c d)ᵀ * J (Fin 1) R * m2 a b c d = (u : R) • J (Fin 1) R) :
    symplecticSimilitudeGroup (Fin 1) R :=
  ⟨(⟨m2 a b c d, m2 a' b' c' d', h1, h2⟩, u), h⟩

/-- `(1 1; 0 1)` with multiplier `1`. -/
def gUpper : symplecticSimilitudeGroup (Fin 1) ℤ :=
  el 1 1 0 1 1 (-1) 0 1 1 (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)

/-- `(1 0; 1 1)` with multiplier `1`. -/
def gLower : symplecticSimilitudeGroup (Fin 1) ℤ :=
  el 1 0 1 1 1 0 (-1) 1 1 (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)

/-- `(1 0; 0 -1)` with multiplier `-1`. -/
def gDiag : symplecticSimilitudeGroup (Fin 1) ℤ :=
  el 1 0 0 (-1) 1 0 0 (-1) (-1) (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [m2_mul, one_eq_m2]; norm_num)
    (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)

/-- Reduction modulo `3`. -/
abbrev ρ3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)

end SiegelSanity

open SiegelSanity

namespace Matrix

/-- `ψ(e_i, e_{g+i}) = 1`: the source's sign, opposite to Mathlib's `J`. -/
theorem splitSymplecticForm_inl_inr (g : ℕ) (i : Fin g) :
    splitSymplecticForm g ℚ (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) = 1 := by
  simp [splitSymplecticForm, Matrix.toBilin'_single, J]

/-- `ψ` is alternating: `ψ(x, x) = 0` for every `x ∈ ℚ^{2g}` (tests the whole Gram matrix, not only
its upper-right block). -/
theorem splitSymplecticForm_self (g : ℕ) (x : Fin g ⊕ Fin g → ℚ) :
    splitSymplecticForm g ℚ x x = 0 := by
  simp [splitSymplecticForm, Matrix.toBilin'_apply', J, dotProduct, mulVec,
    Fintype.sum_sum_type, fromBlocks, Matrix.one_apply, mul_comm]

/-- Degenerate case `g = 0`: `V = 0`, so `ψ = 0` and `Λ = V`. -/
theorem splitSymplecticForm_zero (R : Type*) [CommRing R] :
    splitSymplecticForm 0 R = 0 ∧ splitSymplecticLattice 0 = ⊤ := by
  refine ⟨LinearMap.ext₂ fun x y => ?_, eq_top_iff.2 fun x _ =>
    Submodule.mem_pi.2 fun i _ => by rcases i with i | i <;> exact i.elim0⟩
  rw [Subsingleton.elim x 0, map_zero]; rfl

/-- `e_1 ∈ Λ`. -/
theorem single_mem_splitSymplecticLattice :
    (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℚ) ∈ splitSymplecticLattice 1 := by
  refine Submodule.mem_pi.2 fun j _ => Submodule.mem_one.2 ?_
  rcases eq_or_ne j (Sum.inl 0) with rfl | h
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

/-- `e_1 / 2 ∉ Λ`. -/
theorem half_not_mem_splitSymplecticLattice :
    (Pi.single (Sum.inl 0) (1 / 2) : Fin 1 ⊕ Fin 1 → ℚ) ∉ splitSymplecticLattice 1 := by
  intro h
  obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_pi.1 h (Sum.inl 0) (Set.mem_univ _))
  have h2 : ((2 * y : ℤ) : ℚ) = 1 := by
    push_cast
    simp only [Pi.single_eq_same, algebraMap_int_eq, eq_intCast] at hy
    rw [hy]; norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega

/-- `(1 1; 0 1)` is a similitude of `ψ` (but not of the split symmetric form). -/
theorem upper_mem_symplecticSimilitudeGroup :
    ((⟨m2 1 1 0 1, m2 1 (-1) 0 1, by rw [m2_mul, one_eq_m2]; norm_num,
      by rw [m2_mul, one_eq_m2]; norm_num⟩ : GL (Fin 1 ⊕ Fin 1) ℤ), (1 : ℤˣ)) ∈
      symplecticSimilitudeGroup (Fin 1) ℤ := by
  show (m2 1 1 0 1)ᵀ * J (Fin 1) ℤ * m2 1 1 0 1 = ((1 : ℤˣ) : ℤ) • J (Fin 1) ℤ
  rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num

/-- `(1 0; 0 -1)` is in `GSp_2(ℤ)` with multiplier `-1` but is not in Mathlib's `Sp_2(ℤ)`. -/
theorem diag_mem_gsp_not_mem_sp : gDiag.1 ∈ symplecticSimilitudeGroup (Fin 1) ℤ ∧
    (m2 (1 : ℤ) 0 0 (-1)) ∉ symplecticGroup (Fin 1) ℤ := by
  refine ⟨gDiag.2, fun h => ?_⟩
  rw [SymplecticGroup.mem_iff, J_eq_m2, m2_transpose, m2_mul, m2_mul] at h
  have := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  norm_num [m2] at this

/-- `GSp_0 = 𝔾_m`: `(1, 2) ∈ GSp_0(ℚ)`. -/
theorem one_two_mem_symplecticSimilitudeGroup_empty :
    ((1 : GL (Empty ⊕ Empty) ℚ), Units.mk0 (2 : ℚ) two_ne_zero) ∈
      symplecticSimilitudeGroup Empty ℚ := by
  show _ = _
  ext (i | i) <;> exact i.elim

/-- `(A, c) ∈ GSp` iff `(x ↦ A x, c)` is a similitude of `ψ = toBilin' (-J)`. -/
theorem mem_symplecticSimilitudeGroup_iff_toLin {l R : Type} [Fintype l] [DecidableEq l]
    [CommRing R] (A : GL (l ⊕ l) R) (c : Rˣ) :
    (A, c) ∈ symplecticSimilitudeGroup l R ↔ (GeneralLinearGroup.toLin A, c) ∈
      LinearMap.BilinForm.similitudeGroup (Matrix.toBilin' (-J l R)) := by
  have key : (∀ u v, Matrix.toBilin' (-J l R) ((GeneralLinearGroup.toLin A :
      (l ⊕ l → R) →ₗ[R] l ⊕ l → R) u) ((GeneralLinearGroup.toLin A :
      (l ⊕ l → R) →ₗ[R] l ⊕ l → R) v) = (c : R) * Matrix.toBilin' (-J l R) u v) ↔
      Matrix.toBilin' ((A : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * -J l R *
        (A : Matrix (l ⊕ l) (l ⊕ l) R)) =
        Matrix.toBilin' ((c : R) • -J l R) := by
    rw [← Matrix.toBilin'_comp, LinearEquiv.map_smul]
    constructor
    · intro h
      refine LinearMap.ext₂ fun u v => ?_
      simpa [GeneralLinearGroup.coe_toLin, Matrix.toLin'_apply'] using h u v
    · intro h u v
      have := LinearMap.congr_fun₂ h u v
      simpa [GeneralLinearGroup.coe_toLin, Matrix.toLin'_apply'] using this
  change _ = _ ↔ ∀ u v, _ = _
  rw [key, Matrix.toBilin'.injective.eq_iff, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj]

/-- `GSp_2g(R)` is the library's `LinearMap.BilinForm.similitudeGroup` of `ψ = toBilin' (-J)`. -/
def symplecticSimilitudeGroupEquiv (l R : Type) [Fintype l] [DecidableEq l] [CommRing R] :
    symplecticSimilitudeGroup l R ≃*
      LinearMap.BilinForm.similitudeGroup (Matrix.toBilin' (-J l R)) :=
  ((GeneralLinearGroup.toLin.prodCongr (MulEquiv.refl Rˣ)).subgroupMap _).trans
    (MulEquiv.subgroupCongr (by
      ext ⟨B, c⟩
      constructor
      · rintro ⟨⟨A, c'⟩, hA, he⟩
        have he' : (GeneralLinearGroup.toLin A, c') = (B, c) := he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        exact (mem_symplecticSimilitudeGroup_iff_toLin A c').1 hA
      · intro h
        refine ⟨⟨GeneralLinearGroup.toLin.symm B, c⟩, ?_, ?_⟩
        · change (GeneralLinearGroup.toLin.symm B, c) ∈ symplecticSimilitudeGroup l R
          rw [mem_symplecticSimilitudeGroup_iff_toLin, MulEquiv.apply_symm_apply]; exact h
        · exact Prod.ext (MulEquiv.apply_symm_apply _ _) rfl))

/-- No multiplier makes `diag(2, 1, 1, 1)` a similitude: `(diag(2, 1, 1, 1), c) ∉ GSp_4(ℚ)`. -/
theorem diag_not_mem_symplecticSimilitudeGroup (c : ℚˣ) :
    (GeneralLinearGroup.mkOfDetNeZero (diagonal (Sum.elim ![2, 1] ![1, 1]))
      (by simp [Fin.prod_univ_two]), c) ∉ symplecticSimilitudeGroup (Fin 2) ℚ := by
  intro h
  have h0 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  have h1 := congrFun (congrFun h (Sum.inl 1)) (Sum.inr 1)
  simp [J, diagonal_transpose, diagonal_mul, mul_diagonal] at h0 h1
  linarith

/-- `Γ0(p^0) = Γ1(p^0) = Γ(p^0) = GSp_2g(ℤ_p)`. -/
theorem gamma_pow_zero_eq_top (g p : ℕ) [Fact p.Prime] :
    symplecticSimilitudeGroup.gammaZero (Fin g) (PadicInt.toZModPow (p := p) 0) = ⊤ ∧
    symplecticSimilitudeGroup.gammaOne (Fin g) (PadicInt.toZModPow (p := p) 0) = ⊤ ∧
    symplecticSimilitudeGroup.gamma (Fin g) (PadicInt.toZModPow (p := p) 0) = ⊤ := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  refine ⟨eq_top_iff.2 fun x _ => ⟨?_, ?_⟩, eq_top_iff.2 fun x _ => ⟨⟨?_, ?_⟩, ?_⟩,
    eq_top_iff.2 fun x _ => ?_⟩
  · intro i j _; exact Subsingleton.elim _ _
  · exact Units.ext (Subsingleton.elim _ _)
  · exact Matrix.ext fun _ _ => Subsingleton.elim _ _
  · exact Matrix.ext fun _ _ => Subsingleton.elim _ _
  · exact Units.ext (Subsingleton.elim _ _)
  · exact Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _))
      (Units.ext (Subsingleton.elim _ _)))

/-- `(1 0; 1 1) ∉ Γ0(3)`: the lower-left block must vanish. -/
theorem lower_not_mem_gammaZero : gLower ∉ symplecticSimilitudeGroup.gammaZero (Fin 1) ρ3 := by
  rintro ⟨h, -⟩
  have h3 := h (show Sum.isRight (Sum.inl (0 : Fin 1)) < Sum.isRight (Sum.inr (0 : Fin 1)) by
    decide)
  change ρ3 1 = 0 at h3
  simp at h3

/-- `(1 0; 0 -1) ∉ Γ0(3)`: `det ≡ -1`. -/
theorem diag_not_mem_gammaZero : gDiag ∉ symplecticSimilitudeGroup.gammaZero (Fin 1) ρ3 := by
  rintro ⟨-, h⟩
  have h1 : GeneralLinearGroup.det (symplecticSimilitudeGroup.reduce (Fin 1) ρ3 gDiag) = 1 := h
  have h' : ((m2 (1 : ℤ) 0 0 (-1)).map ρ3).det = 1 := congrArg Units.val h1
  rw [m2_map, map_zero, det_m2] at h'
  revert h'; decide

/-- `(1 0; 0 -1) ∉ Γ1(3)`: the lower-right block must be `≡ 1`. -/
theorem diag_not_mem_gammaOne : gDiag ∉ symplecticSimilitudeGroup.gammaOne (Fin 1) ρ3 := by
  rintro ⟨⟨-, h⟩, -⟩
  have h2 : (m2 (1 : ℤ) 0 0 (-1)).map ρ3 * fromBlocks 0 1 0 0 * (m2 (1 : ℤ) 0 0 (-1)).map ρ3 =
      fromBlocks 0 1 0 0 := h
  rw [m2_map, N_eq_m2, m2_mul, m2_mul] at h2
  have h3 := congrFun (congrFun h2 (Sum.inl 0)) (Sum.inr 0)
  revert h3; decide

/-- `(1 1; 0 1) ∈ Γ1(3) \ Γ(3)`. -/
theorem upper_mem_gammaOne_not_mem_gamma :
    gUpper ∈ symplecticSimilitudeGroup.gammaOne (Fin 1) ρ3 ∧
      gUpper ∉ symplecticSimilitudeGroup.gamma (Fin 1) ρ3 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun h => ?_⟩
  · show (m2 (1 : ℤ) 1 0 1).map ρ3 * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0
    rw [m2_map, P_eq_m2, m2_mul]; simp
  · show (m2 (1 : ℤ) 1 0 1).map ρ3 * fromBlocks 0 1 0 0 * (m2 (1 : ℤ) (-1) 0 1).map ρ3 =
      fromBlocks 0 1 0 0
    rw [m2_map, m2_map, N_eq_m2, m2_mul, m2_mul]; simp
  · exact Units.ext (map_one ρ3)
  · have h1 := congrArg (fun u : symplecticSimilitudeGroup (Fin 1) (ZMod 3) => u.1.1) h
    have h3 := congrFun (congrFun (congrArg
      (fun u : GL (Fin 1 ⊕ Fin 1) (ZMod 3) => (u : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3)))
      h1) (Sum.inl 0)) (Sum.inr 0)
    change ρ3 1 =
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3)) (Sum.inl 0) (Sum.inr 0) at h3
    simp at h3

/-- Degenerate case `g = 0` (`GSp_0 = 𝔾_m`): `(1, -1) ∈ GSp_0(ℤ)` lies neither in `Γ1(3)` nor in
`Γ(3)`, since its multiplier `-1` is not `≡ 1 mod 3`. -/
theorem negOne_not_mem_gammaOne_gamma_empty :
    (⟨(1, -1), by show _ = _; ext (i | i) <;> exact i.elim⟩ : symplecticSimilitudeGroup Empty ℤ) ∉
        symplecticSimilitudeGroup.gammaOne Empty ρ3 ∧
      (⟨(1, -1), by show _ = _; ext (i | i) <;> exact i.elim⟩ :
        symplecticSimilitudeGroup Empty ℤ) ∉ symplecticSimilitudeGroup.gamma Empty ρ3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ρ3 (-1) = 1 := congrArg Units.val h.2
    revert h1; decide
  · have h1 : ρ3 (-1) = 1 :=
      congrArg (fun u : symplecticSimilitudeGroup Empty (ZMod 3) => (u.1.2 : ZMod 3)) h
    revert h1; decide

/-- Instance: for `N ≥ 3` prime to `p`, `Γ(N) ⊆ GSp_2g(𝔸_f^p)` is an admissible level. -/
theorem gamma_isAdmissiblePrimeToPLevel (g p N : ℕ) (hN : 3 ≤ N) (hNp : N.Coprime p) :
    symplecticSimilitudeGroup.IsAdmissiblePrimeToPLevel g p
      ((symplecticSimilitudeGroup.gamma (Fin g)
        (Ideal.Quotient.mk (Ideal.span {(N : Rat.finiteIntegralAdelesAwayFrom p)}))).map
        (symplecticSimilitudeGroup.map (Fin g)
          (Rat.finiteIntegralAdelesAwayFrom.toFiniteAdeleRing p))) :=
  ⟨N, N, by omega, hNp, hN, hNp, le_rfl, le_rfl⟩

/-- Non-instance: `1` is not an admissible level (it is not open): `Γ(M)` is never trivial. -/
theorem bot_not_isAdmissiblePrimeToPLevel (p : ℕ) (hp : 0 < p) :
    ¬ symplecticSimilitudeGroup.IsAdmissiblePrimeToPLevel 1 p ⊥ := by
  rintro ⟨M, N, hM, -, -, -, hle, -⟩
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(q : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hq), by simp [hq.ne_zero]⟩
  have hv : v ∈ ({v : IsDedekindDomain.HeightOneSpectrum ℤ | (p : ℤ) ∈ v.asIdeal}ᶜ) := by
    intro h
    have h' : (q : ℤ) ∣ p := Ideal.mem_span_singleton.1 h
    have := Nat.le_of_dvd hp (by exact_mod_cast h')
    omega
  let γ : symplecticSimilitudeGroup (Fin 1) (Rat.finiteIntegralAdelesAwayFrom p) :=
    el 1 M 0 1 1 (-M) 0 1 1 (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)
  have hγ : γ ∈ symplecticSimilitudeGroup.gamma (Fin 1)
      (Ideal.Quotient.mk (Ideal.span {(M : Rat.finiteIntegralAdelesAwayFrom p)})) := by
    have h0 : Ideal.Quotient.mk (Ideal.span {(M : Rat.finiteIntegralAdelesAwayFrom p)}) M = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext (map_one _)))
    change (m2 1 (M : Rat.finiteIntegralAdelesAwayFrom p) 0 1).map _ = 1
    rw [m2_map, map_one, map_zero, h0, one_eq_m2]
  have h1 := hle ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_bot] at h1
  have h2 := congrArg (fun x : symplecticSimilitudeGroup (Fin 1) (Rat.finiteAdeleRingAwayFrom p) =>
    ((x.1.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (Rat.finiteAdeleRingAwayFrom p))
      (Sum.inl 0) (Sum.inr 0)).1 ⟨v, hv⟩) h1
  change ((M : Rat.finiteIntegralAdelesAwayFrom p) ⟨v, hv⟩ : v.adicCompletion ℚ) = 0 at h2
  have h3 : algebraMap ℚ (v.adicCompletion ℚ) (M : ℚ) = algebraMap ℚ (v.adicCompletion ℚ) 0 := by
    rw [map_natCast, map_zero]; simpa using h2
  have h4 : (M : ℚ) = 0 := (algebraMap ℚ (v.adicCompletion ℚ)).injective h3
  exact hM.ne' (by exact_mod_cast h4)

/-- `γ ∈ K^p K_p` iff its component away from `p` lies in `K^p` and its component at `p` lies in
`K_p`. -/
theorem mem_prodLevel_iff (g p : ℕ) (hp : p ≠ 0)
    (Kp : Subgroup (symplecticSimilitudeGroup (Fin g) (Rat.finiteAdeleRingAwayFrom p)))
    (Kp' : Subgroup (symplecticSimilitudeGroup (Fin g) (Rat.finiteAdeleRingAt p)))
    (γ : symplecticSimilitudeGroup (Fin g) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)) :
    γ ∈ symplecticSimilitudeGroup.prodLevel g p hp Kp Kp' ↔
      symplecticSimilitudeGroup.map (Fin g)
          ((RingHom.fst _ _).comp (Rat.finiteAdeleRingEquivProd p hp).toRingHom) γ ∈ Kp ∧
        symplecticSimilitudeGroup.map (Fin g)
          ((RingHom.snd _ _).comp (Rat.finiteAdeleRingEquivProd p hp).toRingHom) γ ∈ Kp' := by
  rw [symplecticSimilitudeGroup.prodLevel, Subgroup.mem_map_equiv, Subgroup.mem_prod]
  rfl

/-- Degenerate case: the product of the full levels is all of `GSp_2g(𝔸_f)`. -/
theorem prodLevel_top (g p : ℕ) (hp : p ≠ 0) :
    symplecticSimilitudeGroup.prodLevel g p hp ⊤ ⊤ = ⊤ := by
  rw [symplecticSimilitudeGroup.prodLevel, Subgroup.top_prod_top]
  exact Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)

/-- For `p` prime, `(p)` is the only finite place dividing `p`, so `𝔸_{f,p} = ℚ_p`. -/
theorem existsUnique_place_dvd (p : ℕ) (hp : p.Prime) :
    ∃! v : IsDedekindDomain.HeightOneSpectrum ℤ, (p : ℤ) ∈ v.asIdeal := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  refine ⟨⟨Ideal.span {(p : ℤ)}, hmax.isPrime, by simp [hp.ne_zero]⟩,
    Ideal.mem_span_singleton_self _, fun v hv => ?_⟩
  exact IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le v.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 hv)).symm

end Matrix

namespace Module.Grassmannian

/-- Field points of `Fl`: the `g`-dimensional `ψ`-isotropic subspaces of `K^{2g}`. -/
theorem exists_mem_lagrangian_iff {g : ℕ} (K : Type) [Field K] [Algebra ℚ K]
    (W : Submodule K (K ⊗[ℚ] (Fin g ⊕ Fin g → ℚ))) :
    (∃ N ∈ (lagrangian g).obj (CommAlgCat.of ℚ K), N.toSubmodule = W) ↔
      Module.finrank K W = g ∧
        ∀ x ∈ W, ∀ y ∈ W, (splitSymplecticForm g ℚ).baseChange K x y = 0 := by
  have hV : Module.finrank K (K ⊗[ℚ] (Fin g ⊕ Fin g → ℚ)) = g + g := by
    rw [Module.finrank_baseChange]; simp
  have hW := Submodule.finrank_quotient_add_finrank W
  constructor
  · rintro ⟨N, hN, rfl⟩
    refine ⟨?_, hN⟩
    have h := N.rankAtStalk_eq (IsLocalRing.closedPoint K)
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    simp only [Pi.natCast_apply, Nat.cast_id] at h
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨W, inferInstance, inferInstance, fun p => ?_⟩, h2, rfl⟩
    rw [Module.rankAtStalk_eq_finrank_of_free]
    simp only [Pi.natCast_apply, Nat.cast_id]
    omega

/-- The line `ℚ e_1 ⊆ ℚ^2` is a `ℚ`-point of `Fl` (`g = 1`). -/
theorem span_single_mem_lagrangian :
    ∃ N ∈ (lagrangian 1).obj (CommAlgCat.of ℚ ℚ), N.toSubmodule =
      Submodule.span ℚ {(1 : ℚ) ⊗ₜ[ℚ] (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℚ)} := by
  rw [exists_mem_lagrangian_iff]
  refine ⟨finrank_span_singleton fun h => ?_, fun x hx y hy => ?_⟩
  · have := congrArg (TensorProduct.lid ℚ (Fin 1 ⊕ Fin 1 → ℚ)) h
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at this
    exact one_ne_zero (congrFun this (Sum.inl 0))
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [splitSymplecticForm, Matrix.toBilin'_single, J]

/-- `0` is not a point of `Fl(ℚ)` for `g = 1`: Lagrangians have dimension `g`. -/
theorem bot_not_mem_lagrangian :
    ¬ ∃ N ∈ (lagrangian 1).obj (CommAlgCat.of ℚ ℚ), N.toSubmodule = ⊥ := by
  rw [exists_mem_lagrangian_iff]
  rintro ⟨h, -⟩
  simp at h

/-- The hyperbolic plane `⟨e_1, e_3⟩ ⊆ ℚ^4` is not a point of `Fl(ℚ)` (`g = 2`). -/
theorem hyperbolic_not_mem_lagrangian :
    ¬ ∃ N ∈ (lagrangian 2).obj (CommAlgCat.of ℚ ℚ), N.toSubmodule =
      Submodule.span ℚ {(1 : ℚ) ⊗ₜ[ℚ] (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℚ),
        (1 : ℚ) ⊗ₜ[ℚ] (Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → ℚ)} := by
  rw [exists_mem_lagrangian_iff]
  rintro ⟨-, h⟩
  have := h ((1 : ℚ) ⊗ₜ[ℚ] (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℚ))
    (Submodule.subset_span (Set.mem_insert _ _))
    ((1 : ℚ) ⊗ₜ[ℚ] (Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → ℚ))
    (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [LinearMap.BilinForm.baseChange_tmul, splitSymplecticForm_inl_inr] at this
  simp at this

/-- `ω_Fl` is a line bundle on field points: its fibre at a `K`-point is one-dimensional. -/
theorem finrank_tautologicalFiber {g : ℕ} (K : Type) [Field K] [Algebra ℚ K]
    (W : (lagrangian g).obj (CommAlgCat.of ℚ K)) :
    Module.finrank K (lagrangian.tautologicalFiber W) = 1 := by
  let W' : G(g, K ⊗[ℚ] (Fin g ⊕ Fin g → ℚ); K) := W.1
  have hW := ((exists_mem_lagrangian_iff K W'.toSubmodule).1 ⟨W.1, W.2, rfl⟩).1
  have key : ∀ S : Submodule K (K ⊗[ℚ] (Fin g ⊕ Fin g → ℚ)), Module.finrank K S = g →
      Module.finrank K (Module.Dual K (⋀[K]^g S)) = 1 := fun S hS => by
    have : Module.Free K S := Module.Free.of_basis (Module.Basis.ofVectorSpace K S)
    rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, hS, Nat.choose_self]
  exact key _ hW

end Module.Grassmannian

namespace SiegelModularVariety

/-- `H_1^±` is not a point: `1` and `diag(2, 1)` are not conjugate-stabiliser equivalent. -/
theorem doubleHalfSpace_one_nontrivial :
    ∃ a b : doubleHalfSpace 1, a ≠ b := by
  let h0 : symplecticSimilitudeGroup (Fin 1) ℝ :=
    el 0 (-1) 1 0 0 1 (-1) 0 1 (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)
  let γ : symplecticSimilitudeGroup (Fin 1) ℝ :=
    el 2 0 0 1 (1 / 2) 0 0 1 (Units.mk0 2 two_ne_zero) (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [m2_mul, one_eq_m2]; norm_num)
      (by rw [J_eq_m2, m2_transpose, m2_mul, m2_mul, m2_smul]; norm_num)
  refine ⟨QuotientGroup.mk 1, QuotientGroup.mk γ, fun h => ?_⟩
  rw [QuotientGroup.eq, inv_one, one_mul, Subgroup.mem_centralizer_iff] at h
  have := congrArg (fun p : symplecticSimilitudeGroup (Fin 1) ℝ =>
    (p.1.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (Sum.inl 0) (Sum.inr 0))
    (h h0 ⟨J_eq_m2.symm, rfl⟩)
  change (m2 (0 : ℝ) (-1) 1 0 * m2 2 0 0 1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Sum.inl 0) (Sum.inr 0) =
    (m2 (2 : ℝ) 0 0 1 * m2 0 (-1) 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Sum.inl 0) (Sum.inr 0) at this
  rw [m2_mul, m2_mul] at this
  norm_num [m2] at this

/-- At level `K = GSp_2g(𝔸_f)`, `[x, a] = [x, 1]`. -/
theorem complexPoints_top_mk (g : ℕ) (x : doubleHalfSpace g)
    (a : (symplecticSimilitudeFunctor (Fin g)).obj 𝔸f) :
    (Quot.mk _ (x, a) : complexPoints g ⊤) = Quot.mk _ (x, 1) :=
  Quot.sound ⟨1, a⁻¹, Subgroup.mem_top _, (MulAction.one_smul (self := MulAction.compHom
    (doubleHalfSpace g) (symplecticSimilitudeGroup.map (Fin g) (algebraMap ℚ ℝ))) x).symm,
    by simp⟩

/-- Degenerate case: `H_0^± = GSp_0(ℝ)/Z(h₀)` is a point (`GSp_0 = 𝔾_m` is abelian). -/
theorem doubleHalfSpace_zero_subsingleton : Subsingleton (doubleHalfSpace 0) := by
  constructor
  intro a b
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [QuotientGroup.eq, Subgroup.mem_centralizer_iff]
  intro h _
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact Units.ext (Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0)
  · exact mul_comm _ _

end SiegelModularVariety

namespace AlgebraicGeometry

/-- Degenerate: the compactification of the empty scheme is empty. -/
theorem CompactificationWithExtension.isEmpty {B : Scheme} {X : Over B} {ω : X.left.Modules}
    (M : CompactificationWithExtension X ω) (hX : IsEmpty X.left) :
    IsEmpty M.compactification.left := by
  have h := M.denseRange.closure_range
  rw [Set.range_eq_empty_iff.2 hX, closure_empty] at h
  exact Set.univ_eq_empty_iff.1 h.symm

/-- A proper `X` is its own compactification: `j : X ⟶ X*` is an isomorphism (a dense open
immersion that is universally closed). -/
theorem CompactificationWithExtension.isIso_j_of_isProper {B : Scheme} {X : Over B}
    [IsProper X.hom] {ω : X.left.Modules} (c : CompactificationWithExtension X ω) :
    IsIso c.j.left := by
  have := c.isOpenImmersion
  have := c.isProper
  have hw : c.j.left ≫ c.compactification.hom = X.hom := Over.w c.j
  have : UniversallyClosed (c.j.left ≫ c.compactification.hom) := by rw [hw]; infer_instance
  have : UniversallyClosed c.j.left := .of_comp_of_isSeparated _ c.compactification.hom
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨?_⟩⟩
  have hc : IsClosed (Set.range c.j.left.base) := c.j.left.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← hc.closure_eq]
  exact c.denseRange.closure_range

/-- `ω*` is a line bundle: on a nonempty `X*` it is not the zero sheaf. -/
theorem CompactificationWithExtension.not_isZero_ωstar {B : Scheme} {X : Over B}
    {ω : X.left.Modules} (c : CompactificationWithExtension X ω)
    [Nonempty c.compactification.left] : ¬ Limits.IsZero c.ωstar := by
  intro hL
  obtain ⟨U, hx, ⟨e⟩⟩ := c.locallyTrivial (Classical.arbitrary _)
  have hu := (Functor.map_isZero (Scheme.Modules.restrictFunctor U.ι) hL).of_iso e.symm
  let V : Scheme := U
  let O : V.Modules := SheafOfModules.unit V.ringCatSheaf
  have hu' : Limits.IsZero O := hu
  have : Nonempty (⊤ : V.Opens) := ⟨⟨⟨_, hx⟩, trivial⟩⟩
  let one : Γ(O, ⊤) := (1 : Γ(V, ⊤))
  have h1 := congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤).hom one) (hu'.eq_of_src (𝟙 _) 0)
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
  exact one_ne_zero (α := Γ(V, ⊤)) h1

end AlgebraicGeometry

namespace SiegelSanity

open AlgebraicGeometry

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℤ[x₀, x₁]` by total degree. -/
abbrev grZ2 : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℤ

local instance : IsScalarTower ℤ (grZ2 0) (MvPolynomial (Fin 2) ℤ) :=
  ⟨fun n a b => by
    change ((n • a : grZ2 0) : MvPolynomial (Fin 2) ℤ) * b =
      n • ((a : MvPolynomial (Fin 2) ℤ) * b)
    rw [AddSubgroupClass.coe_zsmul, smul_mul_assoc]⟩

local instance : Algebra.FiniteType (grZ2 0) (MvPolynomial (Fin 2) ℤ) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _

theorem X_mem_grZ2_one (i : Fin 2) : MvPolynomial.X i ∈ grZ2 1 :=
  MvPolynomial.isHomogeneous_X ℤ i

/-- The open immersion `𝔸¹ = Spec ℤ[x₀, x₁]_(x₀) ⟶ ℙ¹_ℤ = Proj ℤ[x₀, x₁]` onto `D₊(x₀)`. -/
abbrev affineLineι : Spec (.of <| HomogeneousLocalization.Away grZ2 (MvPolynomial.X 0)) ⟶
    Proj grZ2 :=
  Proj.awayι grZ2 (MvPolynomial.X 0) (X_mem_grZ2_one 0) one_pos

/-- The generic point `(0)` of `ℙ¹_ℤ`. -/
def projLineGenericPoint : ProjectiveSpectrum grZ2 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    show (⊥ : Ideal (MvPolynomial (Fin 2) ℤ)).IsPrime
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : MvPolynomial.X 0 ∈ HomogeneousIdeal.irrelevant grZ2 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne grZ2 (X_mem_grZ2_one 0) one_ne_zero]
    exact MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 2) (h hX)

/-- `𝔸¹` is dense in `ℙ¹_ℤ`: `D₊(x₀)` contains the generic point. -/
theorem denseRange_affineLineι : DenseRange affineLineι.base := by
  have hrange : Set.range affineLineι.base =
      (Proj.basicOpen grZ2 (MvPolynomial.X 0) : Set (Proj grZ2)) := by
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
  have hη : projLineGenericPoint ∈
      (Proj.basicOpen grZ2 (MvPolynomial.X 0) : Set (Proj grZ2)) := by
    show MvPolynomial.X 0 ∉ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))
    exact MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 2)
  rw [DenseRange, hrange]
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ⟨projLineGenericPoint, ?_, hη⟩
  have : projLineGenericPoint ⤳ x := specializes_iff_mem_closure.2
    ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show (⊥ : HomogeneousIdeal grZ2) ≤ x.asHomogeneousIdeal from bot_le))
  exact this.mem_open hU hx

/-- Shape-only model of `CompactificationWithExtension`: the affine line `D₊(x₀) ↪ ℙ¹_ℤ =
Proj ℤ[x₀, x₁]`, proper over `Spec ℤ[x₀, x₁]₀`, with `ω* = 𝒪_{ℙ¹}` (not ample, so not the source's
bundle) and `𝒪_{ℙ¹}|_{𝔸¹} ≅ 𝒪_{𝔸¹}`: the shape of `Y(1) = 𝔸¹_j ↪ X(1) = ℙ¹_j` (one cusp).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1.
Catalogue: nt-def-baily-borel-satake-compactification-2. -/
def affineLineCompactification :
    CompactificationWithExtension (Over.mk (affineLineι ≫ Proj.toSpecZero grZ2))
      (SheafOfModules.unit _) where
  compactification := Over.mk (Proj.toSpecZero grZ2)
  j := Over.homMk affineLineι rfl
  isOpenImmersion := inferInstanceAs (IsOpenImmersion affineLineι)
  denseRange := denseRange_affineLineι
  isProper := inferInstanceAs (IsProper (Proj.toSpecZero grZ2))
  ωstar := SheafOfModules.unit _
  locallyTrivial _ := ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  restrict := (Scheme.Modules.restrictFunctorIsoPullback affineLineι).symm.app _ ≪≫
    Scheme.Modules.restrictUnitIso affineLineι

open Limits

/-- `ℙ¹_ℤ`. -/
abbrev P1 : Scheme := Proj grZ2

/-- The chart `D₊(x₀)`. -/
abbrev U0 : P1.Opens := Proj.basicOpen grZ2 (MvPolynomial.X 0)

/-- The chart `D₊(x₁)`. -/
abbrev U1 : P1.Opens := Proj.basicOpen grZ2 (MvPolynomial.X 1)

/-- The overlap `D₊(x₀x₁)`. -/
abbrev U01 : P1.Opens := Proj.basicOpen grZ2 (MvPolynomial.X 0 * MvPolynomial.X 1)

theorem U01_le_U0 : U01 ≤ U0 := by rw [U01, Proj.basicOpen_mul]; exact inf_le_left
theorem U01_le_U1 : U01 ≤ U1 := by rw [U01, Proj.basicOpen_mul]; exact inf_le_right

/-- `j_* 𝒪_U` for an open `U` of `ℙ¹`. -/
abbrev pushUnit (U : P1.Opens) : P1.Modules :=
  (Scheme.Modules.pushforward U.ι).obj (SheafOfModules.unit _)

/-- The restriction `j_* 𝒪_U ⟶ j_* 𝒪_{U'}` for `U' ≤ U`. -/
def pushRestrict {U U' : P1.Opens} (h : U' ≤ U) : pushUnit U ⟶ pushUnit U' :=
  (Scheme.Modules.pushforward U.ι).map
      ((Scheme.Modules.restrictAdjunction (P1.homOfLE h)).unit.app _ ≫
        (Scheme.Modules.pushforward (P1.homOfLE h)).map
          (Scheme.Modules.restrictUnitIso (P1.homOfLE h)).hom) ≫
    (Scheme.Modules.pushforwardComp (P1.homOfLE h) U.ι).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (P1.homOfLE_ι h)).hom.app _

theorem X0X1_mem : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ grZ2 2 :=
  SetLike.mul_mem_graded (X_mem_grZ2_one 0) (X_mem_grZ2_one 1)

theorem X_sq_mem (i : Fin 2) : MvPolynomial.X i ^ 2 ∈ grZ2 (1 • 2) := by
  simpa using SetLike.pow_mem_graded 2 (X_mem_grZ2_one i)

/-- The cocycle `x₁/x₀ = x₁²/(x₀x₁)`, a unit of `ℤ[x₀, x₁]_(x₀x₁), 0` (inverse `x₀²/(x₀x₁)`). -/
def tUnit : (HomogeneousLocalization.Away grZ2 (MvPolynomial.X 0 * MvPolynomial.X 1))ˣ where
  val := HomogeneousLocalization.Away.mk grZ2 X0X1_mem 1 _ (X_sq_mem 1)
  inv := HomogeneousLocalization.Away.mk grZ2 X0X1_mem 1 _ (X_sq_mem 0)
  val_inv := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  inv_val := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩

/-- `ℤ[x₀, x₁]_(x₀x₁), 0 ⟶ Γ(D₊(x₀x₁), W)`. -/
def toSections (W : (U01 : Scheme).Opens) :
    CommRingCat.of (HomogeneousLocalization.Away grZ2 (MvPolynomial.X 0 * MvPolynomial.X 1)) ⟶
      Γ((U01 : Scheme), W) :=
  Proj.awayToSection grZ2 _ ≫ U01.topIso.inv ≫ (U01 : Scheme).presheaf.map (homOfLE le_top).op

/-- The cocycle `x₁/x₀` as a section of `𝒪_{D₊(x₀x₁)}`. -/
def tSection : (SheafOfModules.unit (U01 : Scheme).ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk (fun W => (toSections W.unop).hom (tUnit : _)) (by
    intro W W' g
    change ((toSections W.unop ≫ (U01 : Scheme).presheaf.map g)).hom _ = _
    rw [toSections, toSections, Category.assoc, Category.assoc, ← Functor.map_comp]
    rfl)

/-- Multiplication by `x₁/x₀` on `𝒪_{D₊(x₀x₁)}`. -/
def mulT : SheafOfModules.unit (U01 : Scheme).ringCatSheaf ⟶
    SheafOfModules.unit (U01 : Scheme).ringCatSheaf :=
  (SheafOfModules.unit _).unitHomEquiv.symm tSection

theorem isIso_mulT_app (W : (U01 : Scheme).Opens) :
    IsIso (mulT.val.app (Opposite.op W)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑(mulT.val.app (Opposite.op W)) =
      fun x : Γ((U01 : Scheme), W) => x * (Units.map (toSections W).hom.toMonoidHom tUnit : _) :=
    rfl
  rw [h]
  exact (Units.mulRight (Units.map (toSections W).hom.toMonoidHom tUnit)).bijective

theorem isIso_map_of_eq {X : Scheme} (M : X.Modules) {W W' : X.Opens} (h : W ≤ W')
    (e : W = W') : IsIso (M.presheaf.map (homOfLE h).op) := by
  subst e
  rw [Subsingleton.elim (homOfLE h) (𝟙 _), CategoryTheory.op_id,
    CategoryTheory.Functor.map_id]
  infer_instance

theorem isIso_app_of_iso {X : Scheme} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    IsIso (e.hom.app U) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance U

/-- `pushRestrict` is an isomorphism on the sections over `V` when `U ∩ V ⊆ U'`. -/
theorem isIso_pushRestrict_app {U U' : P1.Opens} (h : U' ≤ U) (V : P1.Opens)
    (hV : U ⊓ V ≤ U') : IsIso ((pushRestrict h).app V) := by
  have e : P1.homOfLE h ''ᵁ P1.homOfLE h ⁻¹ᵁ (U.ι ⁻¹ᵁ V) = U.ι ⁻¹ᵁ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.opensRange_homOfLE]
    refine inf_eq_right.2 fun x hx => hV ⟨?_, hx⟩
    rw [← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  simp only [pushRestrict, Scheme.Modules.Hom.comp_app]
  have := isIso_map_of_eq (SheafOfModules.unit (U : Scheme).ringCatSheaf)
    (Scheme.Hom.image_preimage_le _ (U.ι ⁻¹ᵁ V)) e
  have i2 := isIso_app_of_iso
    ((Scheme.Modules.pushforwardComp (P1.homOfLE h) U.ι).app (SheafOfModules.unit _)) V
  have i3 := isIso_app_of_iso
    ((Scheme.Modules.pushforwardCongr (P1.homOfLE_ι h)).app (SheafOfModules.unit _)) V
  have i4 := isIso_app_of_iso ((Scheme.Modules.pushforward (P1.homOfLE h)).mapIso
    (Scheme.Modules.restrictUnitIso (P1.homOfLE h))) (U.ι ⁻¹ᵁ V)
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' i2 i3)
  erw [Scheme.Modules.pushforward_map_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  exact IsIso.comp_isIso' this i4

/-- The gluing map on `D₊(x₀)`: restriction to `D₊(x₀x₁)`. -/
def pMap : pushUnit U0 ⟶ pushUnit U01 := pushRestrict U01_le_U0

/-- The gluing map on `D₊(x₁)`: restriction to `D₊(x₀x₁)`, then multiplication by `x₁/x₀`. -/
def qMap : pushUnit U1 ⟶ pushUnit U01 :=
  pushRestrict U01_le_U1 ≫ (Scheme.Modules.pushforward U01.ι).map mulT

/-- Serre's twisting sheaf `𝒪(1)` on `ℙ¹_ℤ`. -/
def O1 : P1.Modules := pullback pMap qMap

theorem isIso_val_app {X : Scheme} {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens)
    (h : IsIso (φ.app V)) : IsIso (φ.val.app (Opposite.op V)) := by
  have : IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map (φ.val.app (Opposite.op V))) := h
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat _) AddCommGrpCat)

theorem isIso_app_of_val {X : Scheme} {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens)
    (h : IsIso (φ.val.app (Opposite.op V))) : IsIso (φ.app V) := by
  have := h
  exact (inferInstance :
    IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map (φ.val.app (Opposite.op V))))

section
variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat}
  {A B D : SheafOfModules R} (p : A ⟶ D) (q : B ⟶ D) (X : Cᵒᵖ)

theorem isIso_pullback_fst_val_app (h : IsIso (q.val.app X)) :
    IsIso ((pullback.fst p q).val.app X) := by
  let G := SheafOfModules.evaluation R X
  have : IsIso (G.map q) := h
  change IsIso (G.map (pullback.fst p q))
  rw [← PreservesPullback.iso_hom_fst G p q]
  infer_instance

theorem isIso_pullback_snd_val_app (h : IsIso (p.val.app X)) :
    IsIso ((pullback.snd p q).val.app X) := by
  let G := SheafOfModules.evaluation R X
  have : IsIso (G.map p) := h
  change IsIso (G.map (pullback.snd p q))
  rw [← PreservesPullback.iso_hom_snd G p q]
  infer_instance

end

theorem isIso_fst_app (V : P1.Opens) (h : IsIso (qMap.app V)) :
    IsIso ((pullback.fst pMap qMap).app V) :=
  isIso_app_of_val _ _ (isIso_pullback_fst_val_app _ _ _ (isIso_val_app _ _ h))

theorem isIso_snd_app (V : P1.Opens) (h : IsIso (pMap.app V)) :
    IsIso ((pullback.snd pMap qMap).app V) :=
  isIso_app_of_val _ _ (isIso_pullback_snd_val_app _ _ _ (isIso_val_app _ _ h))

theorem U01_eq : U01 = U0 ⊓ U1 := Proj.basicOpen_mul _ _ _

theorem isIso_qMap_app (V : P1.Opens) (hV : V ≤ U0) : IsIso (qMap.app V) := by
  have h1 := isIso_pushRestrict_app U01_le_U1 V (by
    rw [U01_eq]; exact le_inf (inf_le_right.trans hV) inf_le_left)
  have h2 : IsIso (((Scheme.Modules.pushforward U01.ι).map mulT).app V) := by
    erw [Scheme.Modules.pushforward_map_app]
    exact isIso_app_of_val mulT _ (isIso_mulT_app (U01.ι ⁻¹ᵁ V))
  exact IsIso.comp_isIso' h1 h2

theorem isIso_pMap_app (V : P1.Opens) (hV : V ≤ U1) : IsIso (pMap.app V) :=
  isIso_pushRestrict_app U01_le_U0 V (by
    rw [U01_eq]; exact le_inf inf_le_left (inf_le_right.trans hV))

/-- `𝒪(1)|_{D₊(x₀)} ⟶ 𝒪_{D₊(x₀)}`, adjoint to the first projection. -/
def triv0 : (Scheme.Modules.restrictFunctor U0.ι).obj O1 ⟶ SheafOfModules.unit _ :=
  ((Scheme.Modules.restrictAdjunction U0.ι).homEquiv _ _).symm (pullback.fst pMap qMap)

/-- `𝒪(1)|_{D₊(x₁)} ⟶ 𝒪_{D₊(x₁)}`, adjoint to the second projection. -/
def triv1 : (Scheme.Modules.restrictFunctor U1.ι).obj O1 ⟶ SheafOfModules.unit _ :=
  ((Scheme.Modules.restrictAdjunction U1.ι).homEquiv _ _).symm (pullback.snd pMap qMap)

theorem isIso_triv0 : IsIso triv0 := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun W => ?_
  have h1 := isIso_fst_app _ (isIso_qMap_app (U0.ι ''ᵁ W) (Scheme.Opens.ι_image_le _ _))
  have h2 := isIso_app_of_iso
    ((Scheme.Modules.restrictFunctorAdjCounitIso U0.ι).app (SheafOfModules.unit _)) W
  exact IsIso.comp_isIso' h1 h2

theorem isIso_triv1 : IsIso triv1 := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun W => ?_
  have h1 := isIso_snd_app _ (isIso_pMap_app (U1.ι ''ᵁ W) (Scheme.Opens.ι_image_le _ _))
  have h2 := isIso_app_of_iso
    ((Scheme.Modules.restrictFunctorAdjCounitIso U1.ι).app (SheafOfModules.unit _)) W
  exact IsIso.comp_isIso' h1 h2

theorem adjoin_range_X_grZ2 :
    Algebra.adjoin (grZ2 0) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro x hx'
  clear hx'
  have hx : x ∈ Algebra.adjoin ℤ
      (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)) := by
    rw [MvPolynomial.adjoin_range_X]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap r =>
    exact (eq_intCast (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) r).symm ▸ intCast_mem _ r
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

/-- `D₊(x₀)` and `D₊(x₁)` cover `ℙ¹_ℤ`. -/
theorem mem_U0_or_U1 (x : P1) : x ∈ U0 ∨ x ∈ U1 := by
  have h := Proj.iSup_basicOpen_eq_top' grZ2 (ι := Fin 2) MvPolynomial.X
    (fun i => ⟨1, X_mem_grZ2_one i⟩) adjoin_range_X_grZ2
  have hx : x ∈ (⨆ i, Proj.basicOpen grZ2 (MvPolynomial.X i) : P1.Opens) := by
    rw [h]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

/-- `D₊(x₀)` is dense in `ℙ¹_ℤ`: it contains the generic point. -/
theorem denseRange_U0 : DenseRange U0.ι.base := by
  have hη : projLineGenericPoint ∈ (U0 : Set P1) := by
    show MvPolynomial.X 0 ∉ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))
    exact MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 2)
  have hrange : Set.range U0.ι.base = (U0 : Set P1) := Scheme.Opens.range_ι U0
  rw [DenseRange, hrange]
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ⟨projLineGenericPoint, ?_, hη⟩
  have : projLineGenericPoint ⤳ x := specializes_iff_mem_closure.2
    ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show (⊥ : HomogeneousIdeal grZ2) ≤ x.asHomogeneousIdeal from bot_le))
  exact this.mem_open hU hx

/-- Model of `CompactificationWithExtension`: `Y(1) = 𝔸¹_j ↪ X(1)* = ℙ¹_j` with `ω* = 𝒪(1)`, over
`ℤ`: the chart `D₊(x₀) ↪ ℙ¹_ℤ = Proj ℤ[x₀, x₁]`, proper over `Spec ℤ[x₀, x₁]₀`, with `ω*` Serre's
twisting sheaf `O1` (glued from `𝒪` on `D₊(x₀)`, `D₊(x₁)` by the cocycle `x₁/x₀`; the ample
generator of `Pic ℙ¹`, with `Γ = ℤx₀ ⊕ ℤx₁`; neither ampleness nor `O1 ≇ 𝒪` is proved here), and
`𝒪(1)|_{𝔸¹} ≅ 𝒪_{𝔸¹}` through its trivialisation `triv0` on `D₊(x₀)`. This is the shape of
`X*` for `g = 1` and full level, where `ω^{⊗12} = 𝒪(1)` (trivialised by `Δ` on `Y(1)`).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1.
Catalogue: nt-def-baily-borel-satake-compactification-2. -/
def projLineO1Compactification :
    CompactificationWithExtension (Over.mk (U0.ι ≫ Proj.toSpecZero grZ2))
      (SheafOfModules.unit _) where
  compactification := Over.mk (Proj.toSpecZero grZ2)
  j := Over.homMk U0.ι rfl
  isOpenImmersion := inferInstanceAs (IsOpenImmersion U0.ι)
  denseRange := denseRange_U0
  isProper := inferInstanceAs (IsProper (Proj.toSpecZero grZ2))
  ωstar := O1
  locallyTrivial x := by
    rcases mem_U0_or_U1 x with hx | hx
    · exact ⟨U0, hx, ⟨@asIso _ _ _ _ triv0 isIso_triv0⟩⟩
    · exact ⟨U1, hx, ⟨@asIso _ _ _ _ triv1 isIso_triv1⟩⟩
  restrict := (Scheme.Modules.restrictFunctorIsoPullback U0.ι).symm.app O1 ≪≫
    @asIso _ _ _ _ triv0 isIso_triv0

end ProjectiveLine

end SiegelSanity
