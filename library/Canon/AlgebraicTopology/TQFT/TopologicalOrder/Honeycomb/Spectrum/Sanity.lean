import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix

open Complex Matrix

noncomputable section

namespace HoneycombSpectrumSanity

variable {G : Type*} [AddCommGroup G]

/-- Unit hopping `c_s ↦ c_{s+g}` on the cells `G`, one position type. -/
def hop [DecidableEq G] (g : G) : Matrix (G × Unit) (G × Unit) ℝ :=
  of fun p q => if q.1 = p.1 + g then 1 else 0

/-- The on-site pairing `A_{sλ,tµ} = δ_{st} J_{λµ}`, `J = [[0, 1], [-1, 0]]`. -/
def onsitePair (G : Type*) [DecidableEq G] : Matrix (G × Fin 2) (G × Fin 2) ℝ :=
  of fun p q => if p.1 = q.1 then !![0, 1; -1, 0] p.2 q.2 else 0

/-- Unit hopping is translationally invariant. -/
theorem hop_isTranslationInvariant [DecidableEq G] (g : G) : (hop g).IsTranslationInvariant := by
  intro s t a b
  simp [hop, sub_eq_iff_eq_add']

/-- A potential at the single cell `0` of `ℤ` is not translationally invariant. -/
theorem not_isTranslationInvariant_point :
    ¬ (of fun p q : ℤ × Unit => if p.1 = 0 ∧ q.1 = 0 then (1 : ℝ) else 0).IsTranslationInvariant := by
  intro h
  have := h 1 1 () ()
  simp at this

/-- The Bloch transform of the hopping by `g` is the phase `e^{i(q, r_g)} = χ g`. -/
theorem blochTransform_hop [DecidableEq G] (g : G) (χ : AddChar G ℂ) :
    blochTransform (hop g) χ () () = χ g := by
  simp only [blochTransform, hop, of_apply, zero_add]
  rw [tsum_eq_single g (fun t ht => by simp [ht])]
  simp

/-- The Bloch transform of the on-site pairing is `J` at every momentum. -/
theorem blochTransform_onsitePair [DecidableEq G] (χ : AddChar G ℂ) :
    blochTransform (onsitePair G) χ = !![0, 1; -1, 0] := by
  ext a b
  simp only [blochTransform, onsitePair, of_apply]
  rw [tsum_eq_single 0 (fun t ht => by simp [Ne.symm ht])]
  fin_cases a <;> fin_cases b <;> simp

/-- For real skew-symmetric translation-invariant `A` on finitely many cells and a unitary
momentum, `i Ã(q)` is Hermitian: the double spectrum is real. -/
theorem isHermitian_I_smul_blochTransform {Λ : Type*} [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hA : Aᵀ = -A) (hT : A.IsTranslationInvariant) (χ : AddChar G ℂ)
    (hχ : ∀ t, star (χ t) = χ (-t)) : (I • blochTransform A χ).IsHermitian := by
  apply IsHermitian.ext
  intro a b
  have key : ∀ t, A (0, b) (t, a) = -A (0, a) (-t, b) := by
    intro t
    have h1 := congrFun (congrFun hA (t, a)) (0, b)
    simp only [transpose_apply, Matrix.neg_apply] at h1
    rw [h1, hT t 0 a b, zero_sub]
  have hI : star I = -I := Complex.conj_I
  have hr : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [blochTransform, of_apply, tsum_fintype]
  rw [star_mul', star_sum, ← Equiv.sum_comp (Equiv.neg G) (fun t => χ t * (A (0, a) (t, b) : ℂ))]
  simp only [star_mul', key, hI, hχ, hr, ofReal_neg, star_neg, mul_neg, Finset.sum_neg_distrib,
    neg_mul, neg_neg, Equiv.neg_apply]

/-- On one cell with one Majorana operator `c`, `a = c/√2` satisfies `{a, a†} = 1`: the
normalisation `(2N)^{-1/2}`. -/
theorem momentumMode_unit_anticomm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (c : Unit × Unit → A) (hc : IsMajoranaFamily c) (χ : AddChar Unit ℂ) :
    momentumMode c χ () * star (momentumMode c χ ()) +
      star (momentumMode c χ ()) * momentumMode c χ () = 1 := by
  have h1 : χ (-()) = 1 := χ.map_zero_eq_one
  have ha : momentumMode c χ () = ((√2 : ℝ) : ℂ)⁻¹ • c ((), ()) := by
    simp [momentumMode, h1]
  have hs : star (momentumMode c χ ()) = ((√2 : ℝ) : ℂ)⁻¹ • c ((), ()) := by
    rw [ha, star_smul, hc.star_eq]
    simp
  rw [hs, ha, smul_mul_smul_comm, hc.mul_self, ← add_smul]
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2]
  norm_num

/-- `a†_{q,λ} = a_{-q,λ}` for Hermitian `c` and a unitary momentum. -/
theorem star_momentumMode {Λ A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Fintype G] (c : G × Λ → A) (hc : ∀ p, star (c p) = c p) (χ : AddChar G ℂ)
    (hχ : ∀ t, (starRingEnd ℂ) (χ t) = χ (-t)) (a : Λ) :
    star (momentumMode c χ a) = momentumMode c χ⁻¹ a := by
  simp [momentumMode, star_sum, star_smul, hc, hχ]

/-- Translating the cells by `t` multiplies the mode of momentum `q` by the phase
`e^{i(q, r_t)} = χ t`: the sign of the exponent in `a_{q,λ}`. -/
theorem momentumMode_translate {Λ A : Type*} [AddCommGroup A] [Module ℂ A] [Fintype G]
    (c : G × Λ → A) (χ : AddChar G ℂ) (t : G) (a : Λ) :
    momentumMode (fun p => c (p.1 + t, p.2)) χ a = χ t • momentumMode c χ a := by
  simp only [momentumMode]
  rw [smul_comm (χ t) _ (∑ s, χ (-s) • c (s, a)), Finset.smul_sum (r := χ t)]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun s => ?_
  have h : χ t * χ (-(s + t)) = χ (-s) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [Equiv.coe_addRight, smul_smul, h]

/-- The canonical anticommutation relations `a_{p,µ} a†_{q,λ} + a†_{q,λ} a_{p,µ} = δ_{pq} δ_{µλ}`
on any finite group of cells. -/
theorem momentumMode_anticomm {Λ A : Type*} [DecidableEq Λ] [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Fintype G] (c : G × Λ → A) (hc : IsMajoranaFamily c)
    (χ ψ : AddChar G ℂ) (a b : Λ) :
    momentumMode c ψ b * star (momentumMode c χ a) +
      star (momentumMode c χ a) * momentumMode c ψ b = if ψ = χ ∧ b = a then 1 else 0 := by
  classical
  -- the adjoint mode
  have hstar : star (momentumMode c χ a) =
      ((√(2 * Fintype.card G) : ℝ) : ℂ)⁻¹ • ∑ s, χ s • c (s, a) := by
    simp only [momentumMode, star_smul, star_sum, hc.star_eq]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [AddChar.map_neg_eq_conj]
      simp
  -- the anticommutator of two Majorana operators
  have hcc : ∀ p q : G × Λ, c p * c q + c q * c p = if p = q then 2 else 0 := by
    intro p q
    split_ifs with h
    · subst h
      rw [hc.mul_self, one_add_one_eq_two]
    · rw [hc.anticomm p q h, neg_add_cancel]
  have hchar : ∑ s, ψ (-s) * χ s = if ψ = χ then (Fintype.card G : ℂ) else 0 := by
    have h := AddChar.sum_eq_ite (χ - ψ)
    simp only [AddChar.sub_apply, sub_eq_zero, @eq_comm _ χ ψ, mul_comm (χ _)] at h
    exact h
  set κ : ℂ := ((√(2 * Fintype.card G) : ℝ) : ℂ)⁻¹ with hκ
  have hκ2 : κ * κ = (2 * (Fintype.card G : ℂ))⁻¹ := by
    rw [hκ, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hsum : (∑ s, ψ (-s) • c (s, b)) * (∑ t, χ t • c (t, a)) +
      (∑ t, χ t • c (t, a)) * (∑ s, ψ (-s) • c (s, b)) =
      ∑ t, ∑ s, (ψ (-s) * χ t) • (if (s, b) = (t, a) then (2 : A) else 0) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (χ t), ← smul_add, hcc]
  rw [hstar]
  simp only [momentumMode]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hκ2, hsum]
  by_cases hab : b = a
  · subst hab
    have h2 : ∑ t, ∑ s, (ψ (-s) * χ t) • (if (s, b) = (t, b) then (2 : A) else 0) =
        (∑ s, ψ (-s) * χ s) • (2 : A) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Prod.mk.injEq]
    rw [h2, hchar]
    by_cases hψ : ψ = χ
    · have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h2A : (2 : A) = (2 : ℂ) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
      rw [if_pos hψ, if_pos ⟨hψ, rfl⟩, h2A, smul_smul, smul_smul,
        show (2 * (Fintype.card G : ℂ))⁻¹ * (Fintype.card G : ℂ) * 2 = 1 by field_simp,
        one_smul]
    · simp [hψ]
  · simp [hab]

/-- The Bloch form of the Hamiltonian, `H = (1/2) Σ_{q,λ,µ} i Ã_{λµ}(q) a_{-q,λ} a_{q,µ}`, for a
translation-invariant coefficient matrix on any finite group of cells.  It ties the sign of the
exponent and the normalisation of `a_{q,λ}` to those of `Ã(q)`. -/
theorem quadraticMajoranaHamiltonian_eq_sum_momentumMode {Λ A : Type*} [Fintype Λ] [DecidableEq Λ]
    [DecidableEq G] [Ring A] [Algebra ℂ A] [Fintype G] (c : G × Λ → A)
    (M : LieAlgebra.Orthogonal.so (G × Λ) ℝ) (hM : (M : Matrix (G × Λ) (G × Λ) ℝ).IsTranslationInvariant) :
    quadraticMajoranaHamiltonian c M =
      (1 / 2 : ℂ) • ∑ χ : AddChar G ℂ, ∑ a, ∑ b,
        (I * blochTransform (M : Matrix (G × Λ) (G × Λ) ℝ) χ a b) •
          (momentumMode c χ⁻¹ a * momentumMode c χ b) := by
  classical
  set κ : ℂ := ((√(2 * Fintype.card G) : ℝ) : ℂ)⁻¹ with hκ
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hκ2 : κ * κ = (2 * (Fintype.card G : ℂ))⁻¹ := by
    rw [hκ, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  -- the product of two modes
  have hprod : ∀ (χ : AddChar G ℂ) (a b : Λ), momentumMode c χ⁻¹ a * momentumMode c χ b =
      ∑ s, ∑ u, (κ * κ * (χ s * χ (-u))) • (c (s, a) * c (u, b)) := by
    intro χ a b
    simp only [momentumMode, AddChar.inv_apply, neg_neg]
    rw [smul_mul_smul_comm, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_smul_comm, smul_smul]
  -- orthogonality of characters
  have hscal : ∀ (a b : Λ) (s u : G),
      ∑ χ : AddChar G ℂ, I * blochTransform (M : Matrix (G × Λ) (G × Λ) ℝ) χ a b *
        (κ * κ * (χ s * χ (-u))) =
      I / 2 * ((M : Matrix (G × Λ) (G × Λ) ℝ) (s, a) (u, b) : ℂ) := by
    intro a b s u
    simp only [blochTransform, of_apply, tsum_fintype]
    have h1 : ∀ χ : AddChar G ℂ,
        I * (∑ t, χ t * ((M : Matrix (G × Λ) (G × Λ) ℝ) (0, a) (t, b) : ℂ)) *
          (κ * κ * (χ s * χ (-u))) =
        ∑ t, I * (κ * κ) * ((M : Matrix (G × Λ) (G × Λ) ℝ) (0, a) (t, b) : ℂ) *
          χ (t + s - u) := by
      intro χ
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    rw [Finset.sum_eq_single (u - s)]
    · rw [if_pos (by abel), hM s u a b, hκ2]
      field_simp
    · intro t _ ht
      rw [if_neg, mul_zero]
      intro h
      exact ht (by rw [eq_sub_iff_add_eq, ← sub_eq_zero]; exact h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ∑ χ : AddChar G ℂ, ∑ a, ∑ b,
      (I * blochTransform (M : Matrix (G × Λ) (G × Λ) ℝ) χ a b) •
        ∑ s, ∑ u, (κ * κ * (χ s * χ (-u))) • (c (s, a) * c (u, b)) =
      ∑ a, ∑ b, ∑ s, ∑ u, (I / 2 * ((M : Matrix (G × Λ) (G × Λ) ℝ) (s, a) (u, b) : ℂ)) •
        (c (s, a) * c (u, b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, hscal]
  simp only [quadraticMajoranaHamiltonian, hprod]
  rw [hR]
  simp only [Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ring

lemma cfc_sign_of_sq {m : Type*} [Fintype m] [DecidableEq m] (u : Matrix m m ℂ)
    (hsa : IsSelfAdjoint u) (hsq : u ^ 2 = 1) : cfc Real.sign u = u := by
  have h0 : cfc (fun x : ℝ => x ^ 2) u = cfc (1 : ℝ → ℝ) u := by
    rw [cfc_pow_id u 2 hsa, cfc_one ℝ u hsa, hsq]
  have hspec : (spectrum ℝ u).EqOn Real.sign id := by
    intro x hx
    have hx2 : x ^ 2 = 1 := by simpa using (cfc_eq_cfc_iff_eqOn (ha := hsa)).mp h0 hx
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp this with h | h
    · obtain rfl : x = 1 := by linarith
      simp
    · obtain rfl : x = -1 := by linarith
      simp [Real.sign_of_neg]
  rw [cfc_congr hspec, cfc_id ℝ u hsa]

/-- For a flat band (`H² = 1`) the occupied projector is `(1 - H)/2`. -/
theorem occupiedProjector_of_sq {m : Type*} [Fintype m] [DecidableEq m] (u : Matrix m m ℂ)
    (hsa : IsSelfAdjoint u) (hsq : u ^ 2 = 1) : occupiedProjector u = (1 / 2 : ℝ) • (1 - u) := by
  have h0 : cfc (fun x : ℝ => x ^ 2) u = cfc (1 : ℝ → ℝ) u := by
    rw [cfc_pow_id u 2 hsa, cfc_one ℝ u hsa, hsq]
  have hspec : (spectrum ℝ u).EqOn (Set.indicator (Set.Iio (0 : ℝ)) (1 : ℝ → ℝ))
      fun x : ℝ => (1 / 2 : ℝ) * (1 - x) := by
    intro x hx
    have hx2 : x ^ 2 = 1 := by simpa using (cfc_eq_cfc_iff_eqOn (ha := hsa)).mp h0 hx
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp this with h | h
    · obtain rfl : x = 1 := by linarith
      simp
    · obtain rfl : x = -1 := by linarith
      norm_num [Set.indicator_apply]
  rw [occupiedProjector, cfc_congr hspec, cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ => 1 - x) u,
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x) u, cfc_const_one ℝ u hsa, cfc_id' ℝ u hsa]

/-- The zero Hamiltonian has no occupied states: zero modes are unoccupied. -/
theorem occupiedProjector_zero : occupiedProjector (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have hspec : (spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)).EqOn
      (Set.indicator (Set.Iio (0 : ℝ)) (1 : ℝ → ℝ)) 0 := by
    intro x hx
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
    subst hx
    simp
  rw [occupiedProjector, cfc_congr hspec, cfc_zero]

/-- The on-site pairing has `P̃(q) = (1 + σʸ)/2` at every momentum (its Bloch vector is `ŷ`). -/
theorem fourierSpectralProjector_onsitePair [DecidableEq G] (χ : AddChar G ℂ) :
    fourierSpectralProjector (onsitePair G) χ = !![1 / 2, -I / 2; I / 2, 1 / 2] := by
  rw [fourierSpectralProjector, blochTransform_onsitePair]
  have hsa : IsSelfAdjoint (I • !![(0 : ℂ), 1; -1, 0]) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : (I • !![(0 : ℂ), 1; -1, 0]) ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  rw [cfc_sign_of_sq _ hsa hsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Degenerate case `A = 0` (gapless): `sgn 0 = 0`, so `P̃(q) = 1/2`. -/
theorem fourierSpectralProjector_zero (χ : AddChar G ℂ) :
    fourierSpectralProjector (0 : Matrix (G × Fin 2) (G × Fin 2) ℝ) χ = (1 / 2 : ℂ) • 1 := by
  have h0 : I • blochTransform (0 : Matrix (G × Fin 2) (G × Fin 2) ℝ) χ = 0 := by
    ext i j; simp [blochTransform]
  have hspec : (spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)).EqOn Real.sign 0 := by
    intro x hx
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
    subst hx; simp
  rw [fourierSpectralProjector, h0, cfc_congr hspec, cfc_zero, sub_zero]

/-- The Bloch vector recovers `m` from `P = (1 + m · σ)/2`. -/
theorem blochVector_pauli (m : Fin 3 → ℝ) :
    blochVector !![(((1 + m 2) / 2 : ℝ) : ℂ), ((m 0 / 2 : ℝ) : ℂ) - ((m 1 / 2 : ℝ) : ℂ) * I;
      ((m 0 / 2 : ℝ) : ℂ) + ((m 1 / 2 : ℝ) : ℂ) * I, (((1 - m 2) / 2 : ℝ) : ℂ)] = m := by
  funext k
  fin_cases k <;> simp [blochVector, trace_fin_two]
  ring

/-- The half-filled degenerate projector `1/2` has Bloch vector `0`. -/
theorem blochVector_half :
    blochVector !![((1 / 2 : ℝ) : ℂ), 0; 0, ((1 / 2 : ℝ) : ℂ)] = 0 := by
  funext k
  fin_cases k <;> simp [blochVector, trace_fin_two]

/-- A constant family of matrices has Chern number `0`. -/
theorem spectralChernNumber_const {m : Type*} [Fintype m] (P : Matrix m m ℂ) :
    spectralChernNumber (fun _ => P) = 0 := by
  have h0 : (of fun _ _ => (0 : ℂ) : Matrix m m ℂ) = 0 := by ext; simp
  simp [spectralChernNumber, h0]

/-- The linearised Dirac-cone family `(1 + x σˣ + y σʸ + σᶻ)/2`, entrywise affine in `(x, y)`. -/
def diracCone (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => !![(1 : ℂ), 0; 0, 0] i j + (q.1 : ℂ) * !![0, 1 / 2; 1 / 2, 0] i j +
    (q.2 : ℂ) * !![0, -I / 2; I / 2, 0] i j

/-- The Dirac-cone family has `Tr(P[∂ₓP, ∂ᵧP]) = i/2` everywhere, so
`ν = (2πi)⁻¹ (2π)² i/2 = π`: the orientation and normalisation of Eq. (54). -/
theorem spectralChernNumber_diracCone : spectralChernNumber diracCone = Real.pi := by
  have hdx : ∀ (a b c : ℂ) (x : ℝ), deriv (fun x' : ℝ => a + (x' : ℂ) * b + c) x = b := by
    intro a b c x
    have h := HasDerivAt.add_const c (HasDerivAt.const_add a
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id x)) b))
    simpa using HasDerivAt.deriv h
  have hdy : ∀ (a b c : ℂ) (y : ℝ), deriv (fun y' : ℝ => a + c + (y' : ℂ) * b) y = b := by
    intro a b c y
    have h := HasDerivAt.const_add (a + c)
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id y)) b)
    simpa using HasDerivAt.deriv h
  rw [spectralChernNumber,
    intervalIntegral.integral_congr (g := fun _ => ∫ _ in (0 : ℝ)..2 * Real.pi, I / 2) ?h]
  case h =>
    intro x _
    try dsimp only
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    try dsimp only
    simp only [diracCone, of_apply, hdx, hdy]
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two]
    try ring_nf
    try simp [I_sq]
    try ring_nf
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  try push_cast
  field_simp
  try ring

/-- `H = 1` (all energies positive): no occupied states. -/
theorem occupiedSubspace_one : occupiedSubspace (1 : Matrix (Fin 2) (Fin 2) ℂ) = ⊥ := by
  refine iSup₂_eq_bot.mpr fun ε hε => ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [Module.End.mem_eigenspace_iff, toLin'_one, LinearMap.id_apply] at hv
  have h : ((1 : ℂ) - ε) • v = 0 := by rw [sub_smul, one_smul, ← hv, sub_self]
  have hne : (1 : ℂ) - ε ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp at this
    linarith
  exact (smul_eq_zero.mp h).resolve_left hne

/-- `H = 0`: zero modes are not occupied. -/
theorem occupiedSubspace_zero : occupiedSubspace (0 : Matrix (Fin 2) (Fin 2) ℂ) = ⊥ := by
  refine iSup₂_eq_bot.mpr fun ε hε => ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply] at hv
  have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne
  exact (smul_eq_zero.mp hv.symm).resolve_left hne

/-- `H = -1` (all energies negative): every state is occupied. -/
theorem occupiedSubspace_neg_one : occupiedSubspace (-1 : Matrix (Fin 2) (Fin 2) ℂ) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine Submodule.mem_iSup_of_mem (-1 : ℝ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
  rw [Module.End.mem_eigenspace_iff]
  simp

section Occupied

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A function of a Hermitian matrix acts on an eigenvector through the eigenvalue:
`f(H) v = f(ε) v` when `H v = ε v`. -/
lemma cfc_mulVec_of_mulVec_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) {ε : ℝ}
    {v : n → ℂ} (hv : H *ᵥ v = (ε : ℂ) • v) : cfc f H *ᵥ v = (f ε : ℂ) • v := by
  have hUU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * hH.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have hUU' : (hH.eigenvectorUnitary : Matrix n n ℂ) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self _
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcfc := hH.cfc_eq f
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at hcfc
  rw [hcfc]
  generalize (hH.eigenvectorUnitary : Matrix n n ℂ) = U at hUU hUU' hspec
  generalize hH.eigenvalues = lam at hspec
  rw [hspec] at hv
  have hD : diagonal (RCLike.ofReal ∘ lam) *ᵥ (star U *ᵥ v) = (ε : ℂ) • (star U *ᵥ v) := by
    rw [← mulVec_smul, ← hv, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (star U) U, hUU,
      one_mulVec]
  have hDf : diagonal (RCLike.ofReal ∘ f ∘ lam) *ᵥ (star U *ᵥ v) =
      (f ε : ℂ) • (star U *ᵥ v) := by
    funext i
    have hi := congrFun hD i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
    by_cases hw : (star U *ᵥ v) i = 0
    · rw [hw, mul_zero, mul_zero]
    · have hε : ((lam i : ℝ) : ℂ) = (ε : ℂ) := mul_right_cancel₀ hw hi
      have hε' : lam i = ε := by exact_mod_cast hε
      rw [Function.comp_apply, hε']
      rfl
  rw [← mulVec_mulVec, ← mulVec_mulVec, hDf, mulVec_smul, mulVec_mulVec, hUU', one_mulVec]

/-- The occupied projector of a Hermitian matrix fixes every occupied state. -/
theorem occupiedProjector_mulVec_of_mem {H : Matrix n n ℂ} (hH : H.IsHermitian) {v : n → ℂ}
    (hv : v ∈ occupiedSubspace H) : occupiedProjector H *ᵥ v = v := by
  have hle : occupiedSubspace H ≤
      LinearMap.eqLocus (toLin' (occupiedProjector H)) LinearMap.id := by
    refine iSup₂_le fun ε hε w hw => ?_
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hw
    rw [LinearMap.mem_eqLocus, toLin'_apply, LinearMap.id_apply, occupiedProjector,
      cfc_mulVec_of_mulVec_eq hH _ hw, Set.indicator_of_mem (Set.mem_Iio.2 hε)]
    simp
  simpa [LinearMap.mem_eqLocus] using hle hv

/-- The occupied projector of a Hermitian matrix is a projection onto the occupied subspace: its
range is the span of the eigenvectors with negative eigenvalues. -/
theorem range_occupiedProjector {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    LinearMap.range (toLin' (occupiedProjector H)) = occupiedSubspace H := by
  refine le_antisymm ?_ fun v hv => ⟨v, by rw [toLin'_apply, occupiedProjector_mulVec_of_mem hH hv]⟩
  rintro _ ⟨v, rfl⟩
  rw [toLin'_apply, occupiedProjector, hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mulVec_diagonal, IsHermitian.eigenvectorUnitary_transpose_apply, op_smul_eq_smul]
  by_cases hi : hH.eigenvalues i < 0
  · have hmem : (⇑(hH.eigenvectorBasis i) : n → ℂ) ∈
        Module.End.eigenspace (toLin' H) ((hH.eigenvalues i : ℝ) : ℂ) := by
      rw [Module.End.mem_eigenspace_iff, toLin'_apply, hH.mulVec_eigenvectorBasis]
      rfl
    have hle : Module.End.eigenspace (toLin' H) ((hH.eigenvalues i : ℝ) : ℂ) ≤
        occupiedSubspace H :=
      le_iSup₂ (f := fun (ε : ℝ) (_ : ε < 0) => Module.End.eigenspace (toLin' H) (ε : ℂ))
        (hH.eigenvalues i) hi
    exact Submodule.smul_mem _ _ (hle hmem)
  · rw [Function.comp_apply, Function.comp_apply,
      Set.indicator_of_notMem (by simpa using hi)]
    simp

/-- The occupied projector of a Hermitian matrix is idempotent. -/
theorem occupiedProjector_mul_self {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    occupiedProjector H * occupiedProjector H = occupiedProjector H := by
  have hsa : IsSelfAdjoint H := hH
  have hc : ContinuousOn (Set.indicator (Set.Iio 0) 1 : ℝ → ℝ) (spectrum ℝ H) :=
    H.finite_real_spectrum.continuousOn _
  rw [occupiedProjector, ← cfc_mul _ _ H hc hc]
  refine cfc_congr fun x _ => ?_
  by_cases hx : x ∈ Set.Iio (0 : ℝ) <;> simp [hx]

/-- The occupied projector of a Hermitian matrix is Hermitian. -/
theorem occupiedProjector_isHermitian (H : Matrix n n ℂ) : (occupiedProjector H).IsHermitian :=
  (cfc_predicate (Set.indicator (Set.Iio 0) 1 : ℝ → ℝ) H : IsSelfAdjoint _)

/-- The Pauli matrix `σᶻ = diag(1, -1)`: one positive and one negative energy. The occupied
projector is `diag(0, 1)`, the projection onto the second basis vector. -/
theorem occupiedProjector_pauliZ :
    occupiedProjector (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 0, 1] := by
  have hsa : IsSelfAdjoint (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 1 := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [occupiedProjector_of_sq _ hsa hsq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- For `σᶻ = diag(1, -1)` the occupied subspace is the line spanned by the second basis vector,
the eigenvector of energy `-1`. -/
theorem occupiedSubspace_pauliZ :
    occupiedSubspace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
      Submodule.span ℂ {![0, 1]} := by
  have hH : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← range_occupiedProjector hH, occupiedProjector_pauliZ]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨v 1, ?_⟩
    rw [toLin'_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨![0, 1], ?_⟩
    rw [toLin'_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Pauli matrix `σˣ`, which is not diagonal: the occupied projector is
`(1 - σˣ)/2`. -/
theorem occupiedProjector_pauliX :
    occupiedProjector (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
  have hsa : IsSelfAdjoint (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 1 := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [occupiedProjector_of_sq _ hsa hsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- For `σˣ` the occupied subspace is the line spanned by `(1, -1)`, the eigenvector of energy
`-1`; the states of energy `+1`, spanned by `(1, 1)`, are not occupied. -/
theorem occupiedSubspace_pauliX :
    occupiedSubspace (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Submodule.span ℂ {![1, -1]} ∧
    ![1, 1] ∉ occupiedSubspace (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hH : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h1 : occupiedSubspace (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Submodule.span ℂ {![1, -1]} := by
    rw [← range_occupiedProjector hH, occupiedProjector_pauliX]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(v 0 - v 1) / 2, ?_⟩
      rw [toLin'_apply]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, -1], ?_⟩
      rw [toLin'_apply]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨h1, fun h => ?_⟩
  have h2 := occupiedProjector_mulVec_of_mem hH h
  rw [occupiedProjector_pauliX] at h2
  have h3 := congrFun h2 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h3
  norm_num at h3

/-- The occupied subspace of `σˣ` is a line: one of the two bands is filled. -/
theorem finrank_occupiedSubspace_pauliX :
    Module.finrank ℂ (occupiedSubspace (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  rw [occupiedSubspace_pauliX.1]
  exact finrank_span_singleton fun h => by simpa using congrFun h 0

end Occupied

/-- A flat-band Bloch Hamiltonian (`H(θ)² = 1`) has TKNN invariant the Chern number of
`(1 - H(θ))/2`. -/
theorem occupiedChern_of_sq {m : Type*} [Fintype m] [DecidableEq m] (H : ℝ × ℝ → Matrix m m ℂ)
    (hsa : ∀ θ, IsSelfAdjoint (H θ)) (hsq : ∀ θ, H θ ^ 2 = 1) :
    spectralChernNumber (fun θ => occupiedProjector (H θ)) = spectralChernNumber fun θ => (1 / 2 : ℝ) • (1 - H θ) := by
  congr 1
  funext θ
  exact occupiedProjector_of_sq _ (hsa θ) (hsq θ)

/-- A momentum-independent Bloch Hamiltonian has TKNN invariant `0`. -/
theorem occupiedChern_const {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℂ) :
    spectralChernNumber (fun _ => occupiedProjector H) = 0 :=
  spectralChernNumber_const _

/-- Particle-hole symmetry `τˣ H(θ)* τˣ = -H(-θ)` of the Bogolyubov–Nambu matrix, for Hermitian
`h` and pairing with `Δ(-θ)ᵀ = -Δ(θ)`. -/
theorem bogoliubovNambuMatrix_particleHole {m : Type*} [Fintype m] [DecidableEq m]
    (h Δ : ℝ × ℝ → Matrix m m ℂ) (hh : ∀ θ, (h θ).IsHermitian) (hΔ : ∀ θ, (Δ (-θ))ᵀ = -Δ θ)
    (θ : ℝ × ℝ) :
    (bogoliubovNambuMatrix h Δ θ).map (starRingEnd ℂ) =
      -reindex (Equiv.sumComm m m) (Equiv.sumComm m m) (bogoliubovNambuMatrix h Δ (-θ)) := by
  have hh' : ∀ θ i j, (starRingEnd ℂ) (h θ i j) = h θ j i := fun θ i j =>
    congrFun (congrFun (hh θ) j) i
  have hΔ' : ∀ i j, Δ (-θ) j i = -Δ θ i j := fun i j => congrFun (congrFun (hΔ θ) i) j
  ext (i | i) (j | j) <;> simp [bogoliubovNambuMatrix, hh', hΔ']

/-- The Bogolyubov–Nambu matrix is Hermitian when `h` is. -/
theorem bogoliubovNambuMatrix_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    (h Δ : ℝ × ℝ → Matrix m m ℂ) (hh : ∀ θ, (h θ).IsHermitian) (θ : ℝ × ℝ) :
    (bogoliubovNambuMatrix h Δ θ).IsHermitian := by
  have hh' : ∀ θ i j, (starRingEnd ℂ) (h θ j i) = h θ i j := fun θ i j =>
    congrFun (congrFun (hh θ) i) j
  apply IsHermitian.ext
  rintro (i | i) (j | j) <;> simp [bogoliubovNambuMatrix, hh']

/-- A flat-band Bogolyubov–Nambu matrix has Chern number that of `(1 - H(θ))/2`. -/
theorem bogoliubovNambuChernNumber_of_sq {m : Type*} [Fintype m] [DecidableEq m]
    (h Δ : ℝ × ℝ → Matrix m m ℂ) (hsa : ∀ θ, IsSelfAdjoint (bogoliubovNambuMatrix h Δ θ))
    (hsq : ∀ θ, bogoliubovNambuMatrix h Δ θ ^ 2 = 1) :
    bogoliubovNambuChernNumber h Δ =
      spectralChernNumber fun θ => (1 / 2 : ℝ) • (1 - bogoliubovNambuMatrix h Δ θ) :=
  occupiedChern_of_sq _ hsa hsq

/-- Momentum-independent `h` and `Δ` give Chern number `0`. -/
theorem bogoliubovNambuChernNumber_const {m : Type*} [Fintype m] [DecidableEq m]
    (h₀ Δ₀ : Matrix m m ℂ) : bogoliubovNambuChernNumber (fun _ => h₀) (fun _ => Δ₀) = 0 :=
  occupiedChern_const _

section Gap

open HoneycombLattice

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

/-- Eq. (50): `Δ = Δ(q*) = 6√3 κ`. -/
theorem gapParameter_eq (κ : ℝ) : gapParameter κ = 6 * √3 * κ := by
  have h2 : Real.sin (-(4 * Real.pi / 3)) = √3 / 2 := by
    rw [Real.sin_neg, sin_four_pi_div_three, neg_neg]
  have h3 : Real.sin (4 * Real.pi / 3 - 2 * Real.pi / 3) = √3 / 2 := by
    rw [show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring, sin_two_pi_div_three]
  simp only [gapParameter, gapFunction, diracPoint, sin_two_pi_div_three, h2, h3]
  ring

/-- `Δ(q)` is odd in `q`. -/
theorem gapFunction_neg (κ : ℝ) (θ : ℝ × ℝ) : gapFunction κ (-θ) = -gapFunction κ θ := by
  simp only [gapFunction, Prod.fst_neg, Prod.snd_neg, neg_neg, Real.sin_neg]
  rw [show -θ.2 - -θ.1 = -(θ.2 - θ.1) by ring, Real.sin_neg]
  ring

/-- Eq. (50): `Δ(-q*) = -Δ`. -/
theorem gapFunction_neg_diracPoint (κ : ℝ) : gapFunction κ (-diracPoint) = -gapParameter κ :=
  gapFunction_neg κ diracPoint

/-- `q*` is a zero of `f(q) = 2J (e^{i(q, n₁)} + e^{i(q, n₂)} + 1)` (Eq. (34)). -/
theorem diracPoint_isZero :
    Complex.exp ((diracPoint.1 : ℂ) * I) + Complex.exp ((diracPoint.2 : ℂ) * I) + 1 = 0 := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Complex.one_re, Complex.zero_re]
    simp only [diracPoint, cos_two_pi_div_three, cos_four_pi_div_three]
    norm_num
  · rw [Complex.add_im, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Complex.one_im, Complex.zero_im]
    simp only [diracPoint, sin_two_pi_div_three, sin_four_pi_div_three]
    ring

end Gap

/-- Row `0` couples to row `1` by `iγ = -2i h_z`. -/
theorem edgeCouplingMatrix_zero_one (J κ hz qx : ℝ) :
    HoneycombLattice.edgeCouplingMatrix J κ hz qx 0 1 = -2 * hz * I := by
  simp [HoneycombLattice.edgeCouplingMatrix]
  try ring

/-- Appendix B at `κ = 0`: row `2` of `iA(q_x) ψ` vanishes for `ψ(1) = 1`,
`ψ(3) = -2 cos(q_x/2)`, i.e. `-is + ir (-2 cos(q_x/2)) = 0` (the other entries of row `2` are
`±α, β, 0`, all zero at `κ = 0`). -/
theorem edgeCouplingMatrix_nullVector_row_two (J hz qx : ℝ) :
    HoneycombLattice.edgeCouplingMatrix J 0 hz qx 2 1 +
      HoneycombLattice.edgeCouplingMatrix J 0 hz qx 2 3 * ((-2 * Real.cos (qx / 2) : ℝ) : ℂ) = 0 := by
  simp [HoneycombLattice.edgeCouplingMatrix]
  try ring

section Zeeman

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- On the all-up configuration (`σᶻ = +1` everywhere) `V` has diagonal entry `-N h_z`. -/
theorem magneticPerturbation_allUp (h : Fin 3 → ℝ) :
    HoneycombLattice.magneticPerturbation h (fun _ : HoneycombLattice.Vertex L M => (0 : Fin 2))
      (fun _ => 0) = -((Fintype.card (HoneycombLattice.Vertex L M) : ℂ) * h 2) := by
  simp only [HoneycombLattice.magneticPerturbation, HoneycombLattice.magneticPerturbationPoly,
    map_neg, map_sum, map_smul, pauliEval, FreeAlgebra.lift_ι_apply]
  simp [pauliAt, Fin.sum_univ_three, Matrix.sum_apply]
  try ring

/-- On the all-down configuration `V` has diagonal entry `+N h_z`. -/
theorem magneticPerturbation_allDown (h : Fin 3 → ℝ) :
    HoneycombLattice.magneticPerturbation h (fun _ : HoneycombLattice.Vertex L M => (1 : Fin 2))
      (fun _ => 1) = (Fintype.card (HoneycombLattice.Vertex L M) : ℂ) * h 2 := by
  simp only [HoneycombLattice.magneticPerturbation, HoneycombLattice.magneticPerturbationPoly,
    map_neg, map_sum, map_smul, pauliEval, FreeAlgebra.lift_ι_apply]
  simp [pauliAt, Fin.sum_univ_three, Matrix.sum_apply]
  try ring

end Zeeman

/-- `∫₀^{2π} sin(x/2) dx = 4`. -/
lemma integral_sin_half : ∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (x / 2) = 4 := by
  rw [intervalIntegral.integral_comp_div (f := Real.sin) two_ne_zero, integral_sin]
  norm_num

/-- The `θ₁`-derivative of an entry of `(1 + m · σ)/2` for the hemisphere map `m`. -/
lemma deriv_hemisphere_fst (c₀ cz cx cy : ℂ) (x y : ℝ) :
    deriv (fun x' : ℝ => (1 / 2 : ℂ) * (c₀ + (Real.cos (x' / 2) : ℂ) * cz +
      ((Real.sin (x' / 2) * Real.cos y : ℝ) : ℂ) * cx +
      ((Real.sin (x' / 2) * Real.sin y : ℝ) : ℂ) * cy)) x =
      (1 / 2 : ℂ) * (((-Real.sin (x / 2) / 2 : ℝ) : ℂ) * cz +
        ((Real.cos (x / 2) / 2 * Real.cos y : ℝ) : ℂ) * cx +
        ((Real.cos (x / 2) / 2 * Real.sin y : ℝ) : ℂ) * cy) := by
  have h1 : HasDerivAt (fun x' : ℝ => Real.cos (x' / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).cos
  have h2 : HasDerivAt (fun x' : ℝ => Real.sin (x' / 2) * Real.cos y)
      (Real.cos (x / 2) * (1 / 2) * Real.cos y) x :=
    (((hasDerivAt_id' x).div_const 2).sin).mul_const _
  have h3 : HasDerivAt (fun x' : ℝ => Real.sin (x' / 2) * Real.sin y)
      (Real.cos (x / 2) * (1 / 2) * Real.sin y) x :=
    (((hasDerivAt_id' x).div_const 2).sin).mul_const _
  have h := ((((h1.ofReal_comp.mul_const cz).const_add c₀).add
    (h2.ofReal_comp.mul_const cx)).add (h3.ofReal_comp.mul_const cy)).const_mul (1 / 2 : ℂ)
  refine h.deriv.trans ?_
  push_cast
  ring

/-- The `θ₂`-derivative of an entry of `(1 + m · σ)/2` for the hemisphere map `m`. -/
lemma deriv_hemisphere_snd (c₀ cz cx cy : ℂ) (x y : ℝ) :
    deriv (fun y' : ℝ => (1 / 2 : ℂ) * (c₀ + (Real.cos (x / 2) : ℂ) * cz +
      ((Real.sin (x / 2) * Real.cos y' : ℝ) : ℂ) * cx +
      ((Real.sin (x / 2) * Real.sin y' : ℝ) : ℂ) * cy)) y =
      (1 / 2 : ℂ) * (((-(Real.sin (x / 2) * Real.sin y) : ℝ) : ℂ) * cx +
        ((Real.sin (x / 2) * Real.cos y : ℝ) : ℂ) * cy) := by
  have h2 : HasDerivAt (fun y' : ℝ => Real.sin (x / 2) * Real.cos y')
      (Real.sin (x / 2) * -Real.sin y) y :=
    (Real.hasDerivAt_cos y).const_mul _
  have h3 : HasDerivAt (fun y' : ℝ => Real.sin (x / 2) * Real.sin y')
      (Real.sin (x / 2) * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul _
  have h := (((hasDerivAt_const y (c₀ + (Real.cos (x / 2) : ℂ) * cz)).add
    (h2.ofReal_comp.mul_const cx)).add (h3.ofReal_comp.mul_const cy)).const_mul (1 / 2 : ℂ)
  refine h.deriv.trans ?_
  push_cast
  ring

/-- The Pauli matrix `σˣ` on `ℂ ⊕ ℂ`. -/
def sumPauliX : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := fromBlocks 0 1 1 0

/-- The Pauli matrix `σʸ` on `ℂ ⊕ ℂ`. -/
def sumPauliY : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := fromBlocks 0 (-I • 1) (I • 1) 0

/-- The Pauli matrix `σᶻ` on `ℂ ⊕ ℂ`. -/
def sumPauliZ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := fromBlocks 1 0 0 (-1)

/-- The flat-band hemisphere Bloch Hamiltonian `H(θ) = -m(θ) · σ` with
`m(θ) = (sin(θ₁/2) cos θ₂, sin(θ₁/2) sin θ₂, cos(θ₁/2))`: as `θ` runs over `[0, 2π]²`, `m` wraps
the square once around the unit sphere (north pole at `θ₁ = 0`, south pole at `θ₁ = 2π`). It is
smooth but not periodic in `θ₁`. -/
def hemisphereHamiltonian (θ : ℝ × ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  -((Real.cos (θ.1 / 2) : ℂ) • sumPauliZ +
    ((Real.sin (θ.1 / 2) * Real.cos θ.2 : ℝ) : ℂ) • sumPauliX +
    ((Real.sin (θ.1 / 2) * Real.sin θ.2 : ℝ) : ℂ) • sumPauliY)

/-- The projector `(1 + m(θ) · σ)/2` onto the negative-energy line of the hemisphere
Hamiltonian, entrywise. -/
def hemisphereProjector (θ : ℝ × ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  of fun i j => (1 / 2 : ℂ) * ((1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) i j +
    (Real.cos (θ.1 / 2) : ℂ) * sumPauliZ i j +
    ((Real.sin (θ.1 / 2) * Real.cos θ.2 : ℝ) : ℂ) * sumPauliX i j +
    ((Real.sin (θ.1 / 2) * Real.sin θ.2 : ℝ) : ℂ) * sumPauliY i j)

/-- The hemisphere Hamiltonian is self-adjoint. -/
theorem hemisphereHamiltonian_isSelfAdjoint (θ : ℝ × ℝ) :
    IsSelfAdjoint (hemisphereHamiltonian θ) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose]
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [hemisphereHamiltonian, sumPauliX, sumPauliY, sumPauliZ, -ofReal_cos, -ofReal_sin]

/-- The hemisphere Hamiltonian is a flat band: `H(θ)² = 1`. -/
theorem hemisphereHamiltonian_sq (θ : ℝ × ℝ) : hemisphereHamiltonian θ ^ 2 = 1 := by
  have hx := Real.sin_sq_add_cos_sq (θ.1 / 2)
  have hy := Real.sin_sq_add_cos_sq θ.2
  rw [sq]
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [hemisphereHamiltonian, sumPauliX, sumPauliY, sumPauliZ, mul_apply,
      Fintype.sum_sum_type, -ofReal_cos, -ofReal_sin] <;> apply Complex.ext <;>
    simp [-ofReal_cos, -ofReal_sin] <;>
    first
    | ring1
    | linear_combination hx + Real.sin (θ.1 / 2) ^ 2 * hy

/-- `(1 - H(θ))/2` is the hemisphere projector. -/
theorem hemisphereProjector_eq (θ : ℝ × ℝ) :
    (1 / 2 : ℝ) • (1 - hemisphereHamiltonian θ) = hemisphereProjector θ := by
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [hemisphereHamiltonian, hemisphereProjector, sumPauliX, sumPauliY, sumPauliZ,
      -ofReal_cos, -ofReal_sin] <;> ring

/-- The Berry-curvature integrand `Tr(P [∂₁P, ∂₂P])` of the hemisphere projector is
`(i/4) sin(θ₁/2)`. -/
theorem hemisphereProjector_integrand (x y : ℝ) :
    trace (hemisphereProjector (x, y) *
      ((of fun i j => deriv (fun x' => hemisphereProjector (x', y) i j) x) *
        (of fun i j => deriv (fun y' => hemisphereProjector (x, y') i j) y) -
       (of fun i j => deriv (fun y' => hemisphereProjector (x, y') i j) y) *
        (of fun i j => deriv (fun x' => hemisphereProjector (x', y) i j) x))) =
      I / 4 * (Real.sin (x / 2) : ℂ) := by
  have hX : (of fun i j => deriv (fun x' => hemisphereProjector (x', y) i j) x) =
      of fun i j => (1 / 2 : ℂ) * (((-Real.sin (x / 2) / 2 : ℝ) : ℂ) * sumPauliZ i j +
        ((Real.cos (x / 2) / 2 * Real.cos y : ℝ) : ℂ) * sumPauliX i j +
        ((Real.cos (x / 2) / 2 * Real.sin y : ℝ) : ℂ) * sumPauliY i j) := by
    ext i j
    simp only [of_apply, hemisphereProjector]
    exact deriv_hemisphere_fst _ _ _ _ x y
  have hY : (of fun i j => deriv (fun y' => hemisphereProjector (x, y') i j) y) =
      of fun i j => (1 / 2 : ℂ) *
        (((-(Real.sin (x / 2) * Real.sin y) : ℝ) : ℂ) * sumPauliX i j +
        ((Real.sin (x / 2) * Real.cos y : ℝ) : ℂ) * sumPauliY i j) := by
    ext i j
    simp only [of_apply, hemisphereProjector]
    exact deriv_hemisphere_snd _ _ _ _ x y
  have hx := Real.sin_sq_add_cos_sq (x / 2)
  have hy := Real.sin_sq_add_cos_sq y
  rw [hX, hY]
  simp [trace, mul_apply, Fintype.sum_sum_type, hemisphereProjector, sumPauliX, sumPauliY,
    sumPauliZ, -ofReal_cos, -ofReal_sin]
  apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin]
  · ring
  · linear_combination (Real.sin (x / 2) * (Real.sin y ^ 2 + Real.cos y ^ 2) / 4) * hx +
      (Real.sin (x / 2) / 4) * hy

/-- The hemisphere family `H(θ) = -m(θ) · σ` (a degree-one map of the square onto the sphere)
has TKNN invariant `1`: this pins the value away from the fallback `0` (an empty integral, a zero
projector, a junk `cfc`). The family is smooth but not periodic in `θ₁`; the value is the
Berry-curvature integral `(2πi)⁻¹ ∫∫ (i/4) sin(θ₁/2) = 1`.
Catalogue: qt-con-berry-bloch-bundle-chern-number-tknn-invariant. -/
theorem occupiedChern_hemisphere : spectralChernNumber (fun θ => occupiedProjector (hemisphereHamiltonian θ)) = 1 := by
  rw [occupiedChern_of_sq _ hemisphereHamiltonian_isSelfAdjoint hemisphereHamiltonian_sq]
  simp only [hemisphereProjector_eq]
  rw [spectralChernNumber, intervalIntegral.integral_congr
    (g := fun x => ((2 * Real.pi : ℝ) : ℂ) * (I / 4 * (Real.sin (x / 2) : ℂ))) ?h]
  case h =>
    intro x _
    dsimp only
    rw [intervalIntegral.integral_congr (g := fun _ => I / 4 * (Real.sin (x / 2) : ℂ))
      (fun y _ => hemisphereProjector_integrand x y), intervalIntegral.integral_const]
    simp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_sin_half]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- At every momentum the occupied projector of the hemisphere family is the rank-one projector
`(1 + m(θ) · σ)/2`. -/
theorem occupiedProjector_hemisphere (θ : ℝ × ℝ) :
    occupiedProjector (hemisphereHamiltonian θ) = hemisphereProjector θ := by
  rw [occupiedProjector_of_sq _ (hemisphereHamiltonian_isSelfAdjoint θ)
    (hemisphereHamiltonian_sq θ), hemisphereProjector_eq]

/-- The TKNN invariant of the hemisphere family written out: the Chern number of its family of
occupied projectors is `1`. -/
theorem spectralChernNumber_occupiedProjector_hemisphere :
    spectralChernNumber (fun θ => occupiedProjector (hemisphereHamiltonian θ)) = 1 :=
  occupiedChern_hemisphere

/-- The occupied states of the hemisphere family form a line bundle: at every momentum the
occupied subspace has dimension `1`, the trace of the projector `(1 + m(θ) · σ)/2`. -/
theorem finrank_occupiedSubspace_hemisphere (θ : ℝ × ℝ) :
    Module.finrank ℂ (occupiedSubspace (hemisphereHamiltonian θ)) = 1 := by
  have hH : (hemisphereHamiltonian θ).IsHermitian := hemisphereHamiltonian_isSelfAdjoint θ
  have hproj : LinearMap.IsProj (occupiedSubspace (hemisphereHamiltonian θ))
      (toLin' (occupiedProjector (hemisphereHamiltonian θ))) :=
    ⟨fun v => by rw [← range_occupiedProjector hH]; exact LinearMap.mem_range_self _ v,
      fun v hv => by rw [toLin'_apply, occupiedProjector_mulVec_of_mem hH hv]⟩
  have htr := hproj.trace
  rw [Matrix.trace_toLin'_eq, occupiedProjector_hemisphere] at htr
  have h1 : (hemisphereProjector θ).trace = 1 := by
    simp [hemisphereProjector, Matrix.trace, Fintype.sum_sum_type, sumPauliX, sumPauliY, sumPauliZ,
      -ofReal_cos, -ofReal_sin]
    ring
  rw [h1] at htr
  exact_mod_cast htr.symm

/-- One-orbital kinetic term `h(θ) = θ₁` (a test object). -/
def rampKinetic (θ : ℝ × ℝ) : Matrix Unit Unit ℂ := of fun _ _ => (θ.1 : ℂ)

/-- Constant one-orbital pairing `Δ(θ) = i` (a test object). -/
def constPairing (_ : ℝ × ℝ) : Matrix Unit Unit ℂ := of fun _ _ => I

/-- The Bogolyubov–Nambu matrix of `h(θ) = θ₁`, `Δ = i` at `θ = (1, 0)` is `[[1, i], [-i, 1]]`:
every entry differs from the fallback zero matrix, the `(2,1)` entry checks `Δ†` (not `Δ`) and
the `(2,2)` entry checks `-h(-θ)ᵀ` (not `-h(θ)ᵀ`).
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuMatrix_rampKinetic :
    bogoliubovNambuMatrix rampKinetic constPairing (1, 0) (.inl ()) (.inl ()) = 1 ∧
      bogoliubovNambuMatrix rampKinetic constPairing (1, 0) (.inl ()) (.inr ()) = I ∧
      bogoliubovNambuMatrix rampKinetic constPairing (1, 0) (.inr ()) (.inl ()) = -I ∧
      bogoliubovNambuMatrix rampKinetic constPairing (1, 0) (.inr ()) (.inr ()) = 1 := by
  simp [bogoliubovNambuMatrix, rampKinetic, constPairing]

/-- One-orbital kinetic term `h(θ) = -cos(θ₁/2)` of the hemisphere family (a test object). -/
def hemisphereKinetic (θ : ℝ × ℝ) : Matrix Unit Unit ℂ := of fun _ _ => -(Real.cos (θ.1 / 2) : ℂ)

/-- One-orbital pairing `Δ(θ) = -sin(θ₁/2) e^{-iθ₂}` of the hemisphere family (a test object; it
does not satisfy `Δ(-θ)ᵀ = -Δ(θ)`, which the module's definition does not assume). -/
def hemispherePairing (θ : ℝ × ℝ) : Matrix Unit Unit ℂ :=
  of fun _ _ => -((Real.sin (θ.1 / 2) * Real.cos θ.2 : ℝ) : ℂ) +
    ((Real.sin (θ.1 / 2) * Real.sin θ.2 : ℝ) : ℂ) * I

/-- The Bogolyubov–Nambu matrix of the hemisphere data is the hemisphere Hamiltonian. -/
theorem bogoliubovNambuMatrix_hemisphere :
    bogoliubovNambuMatrix hemisphereKinetic hemispherePairing = hemisphereHamiltonian := by
  have hc : ∀ t : ℝ, Real.cos (t * (-1 / 2)) = Real.cos (t * (1 / 2)) := fun t => by
    rw [show t * (-1 / 2) = -(t * (1 / 2)) by ring, Real.cos_neg]
  funext θ
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [bogoliubovNambuMatrix, hemisphereKinetic, hemispherePairing, hemisphereHamiltonian,
      sumPauliX, sumPauliY, sumPauliZ, -ofReal_cos, -ofReal_sin] <;>
    first
    | ring1
    | exact hc θ.1
    | (ring_nf; exact hc θ.1)

/-- The Bogolyubov–Nambu data `h(θ) = -cos(θ₁/2)`, `Δ(θ) = -sin(θ₁/2) e^{-iθ₂}` has Chern number
`1`, not the fallback `0`: its Bogolyubov–Nambu matrix is the hemisphere Hamiltonian.
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_hemisphere :
    bogoliubovNambuChernNumber hemisphereKinetic hemispherePairing = 1 := by
  rw [bogoliubovNambuChernNumber, bogoliubovNambuMatrix_hemisphere, occupiedChern_hemisphere]

/-- The bulk diagonal of `iA(q_x)` alternates in sign: `+α` on row `1` and `-α` on row `2`, with
`α = 4κ sin q_x`.
Catalogue: qt-con-row-coupling-matrix-ia-qx-for-the-honeycomb-lattice-edge. -/
theorem edgeCouplingMatrix_diag_one_two (J κ hz qx : ℝ) :
    HoneycombLattice.edgeCouplingMatrix J κ hz qx 1 1 = ((4 * κ * Real.sin qx : ℝ) : ℂ) ∧
      HoneycombLattice.edgeCouplingMatrix J κ hz qx 2 2 = -((4 * κ * Real.sin qx : ℝ) : ℂ) := by
  simp [HoneycombLattice.edgeCouplingMatrix]

/-- Bulk entries of `iA(q_x)` off the diagonal: `-β` at `(1, 3)` and `+β` at `(2, 4)`, with
`β = 4κ sin(q_x/2)`; `is` at `(1, 2)` and its complex conjugate `-is` at `(2, 1)`, with
`s = -4J cos(q_x/2)`.
Catalogue: qt-con-row-coupling-matrix-ia-qx-for-the-honeycomb-lattice-edge. -/
theorem edgeCouplingMatrix_bulk_offDiag (J κ hz qx : ℝ) :
    HoneycombLattice.edgeCouplingMatrix J κ hz qx 1 3 = -((4 * κ * Real.sin (qx / 2) : ℝ) : ℂ) ∧
      HoneycombLattice.edgeCouplingMatrix J κ hz qx 2 4 = ((4 * κ * Real.sin (qx / 2) : ℝ) : ℂ) ∧
      HoneycombLattice.edgeCouplingMatrix J κ hz qx 1 2 =
        I * ((-4 * J * Real.cos (qx / 2) : ℝ) : ℂ) ∧
      HoneycombLattice.edgeCouplingMatrix J κ hz qx 2 1 =
        -I * ((-4 * J * Real.cos (qx / 2) : ℝ) : ℂ) := by
  simp [HoneycombLattice.edgeCouplingMatrix]

/-- The chiral hopping on two position types, `A_{(s,0),(s+g,1)} = 1`, `A_{(s+g,1),(s,0)} = -1` and
all other entries `0`: for a momentum with `χ(g)* = χ(-g)`, `i Ã(q)` is Hermitian and squares to
`1`, so `P̃(q) = (1 - i Ã(q))/2 = [[1/2, -i χ(g)/2], [i χ(-g)/2, 1/2]]`: the projector carries the
phase `χ(g)` of the momentum.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem fourierSpectralProjector_chiralHop [DecidableEq G] (g : G) (χ : AddChar G ℂ)
    (hχ : star (χ g) = χ (-g)) :
    fourierSpectralProjector (of fun p q : G × Fin 2 =>
        if p.2 = 0 ∧ q.2 = 1 ∧ q.1 = p.1 + g then (1 : ℝ)
        else if p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1 + g then -1 else 0) χ =
      !![1 / 2, -I * χ g / 2; I * χ (-g) / 2, 1 / 2] := by
  have hm : χ g * χ (-g) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [fourierSpectralProjector, show blochTransform _ χ = !![0, χ g; -χ (-g), 0] from ?hB]
  case hB =>
    ext a b
    simp only [blochTransform, of_apply]
    fin_cases a <;> fin_cases b
    · simp
    · rw [tsum_eq_single g (fun t ht => by simp [ht])]
      simp
    · have hne : ∀ t : G, t ≠ -g → (0 : G) ≠ t + g := fun t ht h =>
        ht (eq_neg_of_add_eq_zero_left h.symm)
      rw [tsum_eq_single (-g) (fun t ht => by simp [hne t ht])]
      simp
    · simp
  generalize χ g = u at hχ hm ⊢
  generalize χ (-g) = v at hχ hm ⊢
  have hv : star v = u := by rw [← hχ, star_star]
  have hu' : (starRingEnd ℂ) u = v := hχ
  have hv' : (starRingEnd ℂ) v = u := hv
  have hsa : IsSelfAdjoint (I • !![(0 : ℂ), u; -v, 0]) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu', hv']
  have hsq : (I • !![(0 : ℂ), u; -v, 0]) ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · linear_combination (-(u * v)) * I_sq + hm
    · linear_combination (-(u * v)) * I_sq + hm
  rw [cfc_sign_of_sq _ hsa hsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For the symmetric on-site coupling `A_{sλ,tµ} = δ_{st} [[0, 1], [1, 0]]_{λµ}`, `i Ã(q) = i σˣ`
is not Hermitian, so the sign is the `cfc` default `0` and `P̃(q) = (1/2) • 1`; the sign of
`Ã(q) = σˣ` itself would give `(1 - σˣ)/2`.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem fourierSpectralProjector_onsiteSym [DecidableEq G] (χ : AddChar G ℂ) :
    fourierSpectralProjector (of fun p q : G × Fin 2 =>
        if p.1 = q.1 then !![(0 : ℝ), 1; 1, 0] p.2 q.2 else 0) χ = (1 / 2 : ℂ) • 1 := by
  have hns : ¬ IsSelfAdjoint (I • !![(0 : ℂ), 1; 1, 0]) := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp at h01
    have h2 := congrArg Complex.im h01
    norm_num at h2
  rw [fourierSpectralProjector, show blochTransform _ χ = !![0, 1; 1, 0] from ?hB,
    cfc_apply_of_not_predicate _ hns, sub_zero]
  case hB =>
    ext a b
    simp only [blochTransform, of_apply]
    rw [tsum_eq_single 0 (fun t ht => by simp [Ne.symm ht])]
    fin_cases a <;> fin_cases b <;> simp

/-- `Δ(π/2, π/2) = 0` and `Δ(π/2, π) = 8κ`: the three sines of Eq. (49) enter as
`sin θ₁ + sin(-θ₂) + sin(θ₂ - θ₁)`.
Catalogue: qt-def-energy-gap-parameter-at-the-former-dirac-points. -/
theorem gapFunction_two_points (κ : ℝ) :
    HoneycombLattice.gapFunction κ (Real.pi / 2, Real.pi / 2) = 0 ∧
      HoneycombLattice.gapFunction κ (Real.pi / 2, Real.pi) = 8 * κ := by
  constructor
  · simp only [HoneycombLattice.gapFunction]
    rw [sub_self, Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · simp only [HoneycombLattice.gapFunction]
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_neg, Real.sin_pi,
      Real.sin_pi_div_two]
    ring

/-- The gap at the former Dirac point opens exactly when `κ ≠ 0`: `Δ = 0 ↔ κ = 0`.
Catalogue: qt-def-energy-gap-parameter-at-the-former-dirac-points. -/
theorem gapParameter_eq_zero_iff (κ : ℝ) : HoneycombLattice.gapParameter κ = 0 ↔ κ = 0 := by
  rw [gapParameter_eq]
  have h6 : (6 * √3 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left h6
  · rintro rfl
    ring

/-- The hemisphere projector family `(1 + m(θ) · σ)/2` has spectral Chern number `1`.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem spectralChernNumber_hemisphereProjector : spectralChernNumber hemisphereProjector = 1 := by
  have h := occupiedChern_hemisphere
  rw [occupiedChern_of_sq _ hemisphereHamiltonian_isSelfAdjoint hemisphereHamiltonian_sq] at h
  simpa only [hemisphereProjector_eq] using h

/-- The Dirac-cone family with its two coordinates exchanged, `θ ↦ P(θ₂, θ₁)`, has spectral Chern
number `-π`, the negative of the value `π` at `P` itself.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem spectralChernNumber_diracCone_swap :
    spectralChernNumber (fun q : ℝ × ℝ => diracCone (q.2, q.1)) = -Real.pi := by
  have hdx : ∀ (a b c : ℂ) (x : ℝ), deriv (fun x' : ℝ => a + (x' : ℂ) * b + c) x = b := by
    intro a b c x
    have h := HasDerivAt.add_const c (HasDerivAt.const_add a
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id x)) b))
    simpa using HasDerivAt.deriv h
  have hdy : ∀ (a b c : ℂ) (y : ℝ), deriv (fun y' : ℝ => a + c + (y' : ℂ) * b) y = b := by
    intro a b c y
    have h := HasDerivAt.const_add (a + c)
      (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id y)) b)
    simpa using HasDerivAt.deriv h
  rw [spectralChernNumber,
    intervalIntegral.integral_congr (g := fun _ => ∫ _ in (0 : ℝ)..2 * Real.pi, -I / 2) ?h]
  case h =>
    intro x _
    dsimp only
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    simp only [diracCone, of_apply, hdx, hdy]
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two]
    ring_nf
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- In the gapped case, `i Ã(q)` Hermitian and invertible, the Fourier component `P̃(q)` is a
projector: `P̃(q)² = P̃(q)`. -/
theorem fourierSpectralProjector_mul_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ)
    (hsa : IsSelfAdjoint (I • blochTransform A χ)) (hgap : IsUnit (I • blochTransform A χ)) :
    fourierSpectralProjector A χ * fourierSpectralProjector A χ = fourierSpectralProjector A χ := by
  set u := I • blochTransform A χ with hu
  have h0 : (0 : ℝ) ∉ spectrum ℝ u := by
    rw [spectrum.zero_notMem_iff]
    exact hgap
  have hspec : (spectrum ℝ u).EqOn (fun x => Real.sign x * Real.sign x) 1 := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    rcases lt_or_gt_of_ne hx0 with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have hcont : ContinuousOn Real.sign (spectrum ℝ u) := u.finite_real_spectrum.continuousOn _
  have hsq : cfc Real.sign u * cfc Real.sign u = 1 := by
    rw [← cfc_mul Real.sign Real.sign u hcont hcont, cfc_congr hspec, cfc_one ℝ u hsa]
  rw [fourierSpectralProjector, ← hu]
  rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hsq]
  rw [← sub_add, smul_add, smul_sub, smul_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- A Hermitian `2 × 2` matrix of trace `1` is `(1 + m · σ)/2` for its Bloch vector `m`. -/
theorem eq_pauli_blochVector (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian)
    (htr : P.trace = 1) :
    P = !![(((1 + blochVector P 2) / 2 : ℝ) : ℂ),
        ((blochVector P 0 / 2 : ℝ) : ℂ) - ((blochVector P 1 / 2 : ℝ) : ℂ) * I;
      ((blochVector P 0 / 2 : ℝ) : ℂ) + ((blochVector P 1 / 2 : ℝ) : ℂ) * I,
        (((1 - blochVector P 2) / 2 : ℝ) : ℂ)] := by
  have h00 := hP.apply 0 0
  have h01 := hP.apply 0 1
  have h11 := hP.apply 1 1
  rw [trace_fin_two] at htr
  simp only [Complex.ext_iff, star_def, conj_re, conj_im, add_re, add_im, one_re, one_im]
    at h00 h01 h11 htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochVector, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    constructor <;> linarith

/-- The Bloch vector of a Hermitian projector of trace `1` is a unit vector. -/
theorem blochVector_sq_sum_of_projector (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian)
    (hPP : P * P = P) (htr : P.trace = 1) : ∑ k, blochVector P k ^ 2 = 1 := by
  have h00 := hP.apply 0 0
  have h01 := hP.apply 0 1
  have h11 := hP.apply 1 1
  have hsq := congrFun₂ hPP 0 0
  rw [trace_fin_two] at htr
  simp only [mul_apply, Fin.sum_univ_two] at hsq
  simp only [Complex.ext_iff, star_def, conj_re, conj_im, add_re, add_im, one_re, one_im, mul_re,
    mul_im] at h00 h01 h11 htr hsq
  simp only [Fin.sum_univ_three, blochVector, trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨-, h00i⟩ := h00
  obtain ⟨h01r, h01i⟩ := h01
  obtain ⟨htr1, -⟩ := htr
  have him : (P 0 0).im = 0 := by linarith
  have h10i : (P 1 0).im = -(P 0 1).im := by linarith
  have h11r : (P 1 1).re = 1 - (P 0 0).re := by linarith
  have h := hsq.1
  rw [him, h01r, h10i] at h
  rw [h01r, h10i, h11r]
  linear_combination 4 * h

/-- Shifted and scaled flat band: for `X² = 1` the matrix `b + c X` has the two levels `b ± c`,
and its occupied projector keeps the spectral projector `(1 ± X)/2` of each level that is
negative. For `b = 0`, `c = 1` this is `(1 - X)/2`; for `c = 0` it is `1` or `0` according to the
sign of `b`. -/
theorem occupiedProjector_smul_one_add_smul {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) (hsa : IsSelfAdjoint X) (hsq : X ^ 2 = 1) (b c : ℝ) :
    occupiedProjector (b • (1 : Matrix m m ℂ) + c • X) =
      (((if b + c < 0 then 1 else 0) + (if b - c < 0 then 1 else 0)) / 2 : ℝ) •
          (1 : Matrix m m ℂ) +
        (((if b + c < 0 then 1 else 0) - (if b - c < 0 then 1 else 0)) / 2 : ℝ) • X := by
  set u : Matrix m m ℂ := b • (1 : Matrix m m ℂ) + c • X with hu
  set ι : ℝ → ℝ := fun x => if x < 0 then 1 else 0 with hι
  have hind : Set.indicator (Set.Iio (0 : ℝ)) (1 : ℝ → ℝ) = ι := by
    funext x
    simp [hι, Set.indicator_apply]
  have husa : IsSelfAdjoint u :=
    ((IsSelfAdjoint.all b).smul (IsSelfAdjoint.one _)).add ((IsSelfAdjoint.all c).smul hsa)
  have hub : u - algebraMap ℝ (Matrix m m ℂ) b = c • X := by
    rw [hu, Algebra.algebraMap_eq_smul_one, add_sub_cancel_left]
  have h0 : cfc (fun x : ℝ => (x - b) ^ 2) u = cfc (fun _ : ℝ => c ^ 2) u := by
    rw [cfc_pow (fun x : ℝ => x - b) 2 u, cfc_sub (fun x : ℝ => x) (fun _ : ℝ => b) u,
      cfc_id' ℝ u husa, cfc_const b u husa, cfc_const (c ^ 2) u husa, hub, smul_pow, hsq,
      Algebra.algebraMap_eq_smul_one]
  have hspec : (spectrum ℝ u).EqOn ι
      fun x : ℝ => (ι (b + c) + ι (b - c)) / 2 + (ι (b + c) - ι (b - c)) / 2 / c * (x - b) := by
    intro x hx
    have hx2 : (x - b) ^ 2 = c ^ 2 := (cfc_eq_cfc_iff_eqOn (ha := husa)).mp h0 hx
    rcases eq_or_ne c 0 with rfl | hc
    · have hxb : x = b := by
        have : x - b = 0 := by simpa using hx2
        linarith
      subst hxb
      simp
    · have : (x - b - c) * (x - b + c) = 0 := by linear_combination hx2
      rcases mul_eq_zero.mp this with h | h
      · obtain rfl : x = b + c := by linarith
        simp only [add_sub_cancel_left]
        field_simp
        ring
      · obtain rfl : x = b - c := by linarith
        simp only [sub_sub_cancel_left]
        field_simp
        ring
  rw [occupiedProjector, hind, cfc_congr hspec,
    cfc_const_add _ (fun x : ℝ => (ι (b + c) - ι (b - c)) / 2 / c * (x - b)) u,
    cfc_const_mul _ (fun x : ℝ => x - b) u,
    cfc_sub (fun x : ℝ => x) (fun _ : ℝ => b) u, cfc_id' ℝ u husa, cfc_const b u husa, hub,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 2
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp only [hι]
    field_simp

/-- One-orbital kinetic term `h(θ) = sin(θ₁/12)`, odd under `θ ↦ -θ` (a test object). -/
def oddKinetic (θ : ℝ × ℝ) : Matrix Unit Unit ℂ := of fun _ _ => (Real.sin (θ.1 / 12) : ℂ)

/-- One-orbital pairing `Δ(θ) = cos(θ₁/12) e^{-iθ₂}` (a test object). -/
def equatorPairing (θ : ℝ × ℝ) : Matrix Unit Unit ℂ :=
  of fun _ _ => ((Real.cos (θ.1 / 12) * Real.cos θ.2 : ℝ) : ℂ) -
    ((Real.cos (θ.1 / 12) * Real.sin θ.2 : ℝ) : ℂ) * I

/-- The equatorial flat band `cos y σˣ + sin y σʸ`. -/
def equatorMatrix (y : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  (Real.cos y : ℂ) • sumPauliX + (Real.sin y : ℂ) • sumPauliY

/-- The equatorial matrix is self-adjoint. -/
lemma equatorMatrix_isSelfAdjoint (y : ℝ) : IsSelfAdjoint (equatorMatrix y) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose]
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [equatorMatrix, sumPauliX, sumPauliY, -ofReal_cos, -ofReal_sin]

/-- The equatorial matrix is a flat band: it squares to `1`. -/
lemma equatorMatrix_sq (y : ℝ) : equatorMatrix y ^ 2 = 1 := by
  have hy := Real.sin_sq_add_cos_sq y
  rw [sq]
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [equatorMatrix, sumPauliX, sumPauliY, mul_apply, Fintype.sum_sum_type,
      -ofReal_cos, -ofReal_sin]
  all_goals
    have hyc : (Real.sin y : ℂ) ^ 2 + (Real.cos y : ℂ) ^ 2 = 1 := by exact_mod_cast hy
    linear_combination hyc - (Real.sin y : ℂ) ^ 2 * I_sq

/-- For the odd kinetic term the two diagonal blocks of the Bogolyubov–Nambu matrix are equal,
`-h(-θ) = h(θ)`: the matrix is `sin(θ₁/12) + cos(θ₁/12) (cos θ₂ σˣ + sin θ₂ σʸ)`. -/
theorem bogoliubovNambuMatrix_oddKinetic (θ : ℝ × ℝ) :
    bogoliubovNambuMatrix oddKinetic equatorPairing θ =
      Real.sin (θ.1 / 12) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) +
        Real.cos (θ.1 / 12) • equatorMatrix θ.2 := by
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [bogoliubovNambuMatrix, oddKinetic, equatorPairing, equatorMatrix,
      sumPauliX, sumPauliY, neg_div, -ofReal_cos, -ofReal_sin]
  all_goals ring1

/-- Over the Brillouin square the odd family is gapped, with levels
`sin(θ₁/12) - cos(θ₁/12) < 0 < sin(θ₁/12) + cos(θ₁/12)`, and its negative-energy line is the
equatorial one, `(1 - cos θ₂ σˣ - sin θ₂ σʸ)/2`, whatever `θ₁`. -/
theorem occupiedProjector_oddKinetic (θ : ℝ × ℝ) (h0 : 0 ≤ θ.1) (h1 : θ.1 ≤ 2 * Real.pi) :
    occupiedProjector (bogoliubovNambuMatrix oddKinetic equatorPairing θ) =
      (1 / 2 : ℝ) • (1 - equatorMatrix θ.2) := by
  have hπ := Real.pi_le_four
  have hφ0 : 0 ≤ θ.1 / 12 := by positivity
  have hφ1 : θ.1 / 12 ≤ 2 / 3 := by linarith
  have hs0 : 0 ≤ Real.sin (θ.1 / 12) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin (θ.1 / 12) ≤ θ.1 / 12 := Real.sin_le hφ0
  have hc : 1 - (θ.1 / 12) ^ 2 / 2 ≤ Real.cos (θ.1 / 12) := Real.one_sub_sq_div_two_le_cos
  have hc' : 7 / 9 ≤ Real.cos (θ.1 / 12) := by nlinarith
  have hneg : Real.sin (θ.1 / 12) - Real.cos (θ.1 / 12) < 0 := by linarith
  have hpos : ¬ Real.sin (θ.1 / 12) + Real.cos (θ.1 / 12) < 0 := by linarith
  rw [bogoliubovNambuMatrix_oddKinetic,
    occupiedProjector_smul_one_add_smul _ (equatorMatrix_isSelfAdjoint _) (equatorMatrix_sq _),
    if_neg hpos, if_pos hneg, smul_sub,
    show ((0 + 1) / 2 : ℝ) = 1 / 2 by norm_num, show ((0 - 1) / 2 : ℝ) = -(1 / 2) by norm_num,
    neg_smul, ← sub_eq_add_neg]

/-- A family `α(θ₁) + β(θ₁) (cos θ₂ σˣ + sin θ₂ σʸ)` has no curvature: its Chern integrand
`Tr(P [∂₁P, ∂₂P])` vanishes identically. -/
lemma trace_equator_integrand (A B : ℝ → ℝ) (x y : ℝ) :
    Matrix.trace ((A x • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x • equatorMatrix y) *
      ((of fun i j => deriv (fun x' =>
          (A x' • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x' • equatorMatrix y) i j) x) *
        (of fun i j => deriv (fun y' =>
          (A x • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x • equatorMatrix y') i j) y) -
       (of fun i j => deriv (fun y' =>
          (A x • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x • equatorMatrix y') i j) y) *
        (of fun i j => deriv (fun x' =>
          (A x' • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x' • equatorMatrix y) i j) x))) =
      0 := by
  have hX : (of fun i j => deriv (fun x' =>
      (A x' • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x' • equatorMatrix y) i j) x) =
      of fun i j => deriv (fun x' => (A x' : ℂ)) x *
          (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) i j +
        deriv (fun x' => (B x' : ℂ)) x * equatorMatrix y i j := by
    ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
      simp [equatorMatrix, sumPauliX, sumPauliY, -ofReal_cos, -ofReal_sin]
    all_goals
      rw [← deriv_mul_const_field]
      congr 1
      funext x'
      ring
  have hY : (of fun i j => deriv (fun y' =>
      (A x • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) + B x • equatorMatrix y') i j) y) =
      of fun i j => (B x : ℂ) * deriv (fun y' => equatorMatrix y' i j) y := by
    ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
      simp [equatorMatrix, sumPauliX, sumPauliY, -ofReal_cos, -ofReal_sin]
    all_goals
      rw [← deriv_const_mul_field]
      congr 1
      funext y'
      ring
  rw [hX, hY]
  simp [Matrix.trace, mul_apply, Fintype.sum_sum_type, equatorMatrix, sumPauliX, sumPauliY,
    -ofReal_cos, -ofReal_sin]
  ring

/-- A kinetic term that is odd under `θ ↦ -θ`: `h(θ) = sin(θ₁/12)` with the pairing
`Δ(θ) = cos(θ₁/12) e^{-iθ₂}` has Chern number `0`. The lower right block is `-h(-θ)ᵀ = h(θ)`, so
the Bogolyubov–Nambu matrix is `sin(θ₁/12) + cos(θ₁/12) (cos θ₂ σˣ + sin θ₂ σʸ)`, gapped over the
Brillouin square (`occupiedProjector_oddKinetic`), and its negative-energy line runs along the
equator, which carries no curvature. The momentum reversal matters here: with `-h(θ)ᵀ` in that
block the matrix would be the flat band `sin(θ₁/12) σᶻ + cos(θ₁/12) (cos θ₂ σˣ + sin θ₂ σʸ)`,
whose negative-energy line sweeps the band of the sphere between the equator and latitude `π/6`,
of Chern integral `1/4`.
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_oddKinetic :
    bogoliubovNambuChernNumber oddKinetic equatorPairing = 0 := by
  rw [bogoliubovNambuChernNumber]
  simp only [bogoliubovNambuMatrix_oddKinetic,
    occupiedProjector_smul_one_add_smul _ (equatorMatrix_isSelfAdjoint _) (equatorMatrix_sq _)]
  rw [spectralChernNumber, intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?hint]
  case hint =>
    intro x _
    dsimp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun y _ =>
      trace_equator_integrand
        (fun x => ((if Real.sin (x / 12) + Real.cos (x / 12) < 0 then 1 else 0) +
          (if Real.sin (x / 12) - Real.cos (x / 12) < 0 then 1 else 0)) / 2)
        (fun x => ((if Real.sin (x / 12) + Real.cos (x / 12) < 0 then 1 else 0) -
          (if Real.sin (x / 12) - Real.cos (x / 12) < 0 then 1 else 0)) / 2) x y)]
    simp
  simp

/-- The matrix `(1 + n · σ)/2` on `ℂ ⊕ ℂ`, entrywise, for a real vector `n = (n₁, n₂, n₃)`. -/
def pauliHalf (n₁ n₂ n₃ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  of fun i j => (1 / 2 : ℂ) * ((1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) i j +
    (n₃ : ℂ) * sumPauliZ i j + (n₁ : ℂ) * sumPauliX i j + (n₂ : ℂ) * sumPauliY i j)

/-- The matrix `(p · σ)/2` on `ℂ ⊕ ℂ`, entrywise: a derivative of `pauliHalf`. -/
def pauliTangent (p₁ p₂ p₃ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  of fun i j => (1 / 2 : ℂ) * ((p₃ : ℂ) * sumPauliZ i j + (p₁ : ℂ) * sumPauliX i j +
    (p₂ : ℂ) * sumPauliY i j)

/-- The derivative of an entry of `(1 + n(t) · σ)/2` along a differentiable curve `n`. -/
lemma deriv_pauliHalf {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ t : ℝ} (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) (i j : Unit ⊕ Unit) :
    deriv (fun t' => pauliHalf (f₁ t') (f₂ t') (f₃ t') i j) t = pauliTangent d₁ d₂ d₃ i j := by
  have h := ((((h₃.ofReal_comp.mul_const (sumPauliZ i j)).const_add
    ((1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) i j)).add
    (h₁.ofReal_comp.mul_const (sumPauliX i j))).add
    (h₂.ofReal_comp.mul_const (sumPauliY i j))).const_mul (1 / 2 : ℂ)
  simp only [pauliHalf, pauliTangent, of_apply]
  exact h.deriv

/-- `Tr(P [P₁, P₂]) = (i/2) n · (p × q)` for `P = (1 + n · σ)/2`, `P₁ = (p · σ)/2`,
`P₂ = (q · σ)/2`. -/
lemma trace_pauliHalf_commutator (n₁ n₂ n₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℝ) :
    Matrix.trace (pauliHalf n₁ n₂ n₃ * (pauliTangent p₁ p₂ p₃ * pauliTangent q₁ q₂ q₃ -
      pauliTangent q₁ q₂ q₃ * pauliTangent p₁ p₂ p₃)) =
      I / 2 * ((n₁ * (p₂ * q₃ - p₃ * q₂) + n₂ * (p₃ * q₁ - p₁ * q₃) +
        n₃ * (p₁ * q₂ - p₂ * q₁) : ℝ) : ℂ) := by
  simp [Matrix.trace, mul_apply, Fintype.sum_sum_type, pauliHalf, pauliTangent, sumPauliX,
    sumPauliY, sumPauliZ]
  apply Complex.ext <;> simp <;> ring

/-- The Chern number of a family whose Berry-curvature integrand is `(i/2) κ sin(α(x)) α'(x)` on
the strip `0 < x < π` and its negative on `π < x < 2π`, for a polar angle `α` running from `0`
to `π` and back: `(2πi)⁻¹ · 2π · (i/2) κ · (2 + 2) = 2κ`. -/
lemma spectralChernNumber_eq_two_mul {m : Type*} [Fintype m] (P : ℝ × ℝ → Matrix m m ℂ) (κ : ℝ)
    (α α' : ℝ → ℝ) (hα : ∀ x, HasDerivAt α (α' x) x) (hα' : Continuous α')
    (h0 : Real.cos (α 0) = 1) (hπ : Real.cos (α Real.pi) = -1)
    (h2π : Real.cos (α (2 * Real.pi)) = 1)
    (hpos : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ y, Matrix.trace (P (x, y) *
      ((of fun i j => deriv (fun x' => P (x', y) i j) x) *
        (of fun i j => deriv (fun y' => P (x, y') i j) y) -
       (of fun i j => deriv (fun y' => P (x, y') i j) y) *
        (of fun i j => deriv (fun x' => P (x', y) i j) x))) =
      I / 2 * ((κ * (Real.sin (α x) * α' x) : ℝ) : ℂ))
    (hneg : ∀ x ∈ Set.Ioo Real.pi (2 * Real.pi), ∀ y, Matrix.trace (P (x, y) *
      ((of fun i j => deriv (fun x' => P (x', y) i j) x) *
        (of fun i j => deriv (fun y' => P (x, y') i j) y) -
       (of fun i j => deriv (fun y' => P (x, y') i j) y) *
        (of fun i j => deriv (fun x' => P (x', y) i j) x))) =
      I / 2 * ((-κ * (Real.sin (α x) * α' x) : ℝ) : ℂ)) :
    spectralChernNumber P = 2 * κ := by
  have hπ0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hπ2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  -- the inner integrals
  set G : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..2 * Real.pi, Matrix.trace (P (x, y) *
      ((of fun i j => deriv (fun x' => P (x', y) i j) x) *
        (of fun i j => deriv (fun y' => P (x, y') i j) y) -
       (of fun i j => deriv (fun y' => P (x, y') i j) y) *
        (of fun i j => deriv (fun x' => P (x', y) i j) x))) with hG
  have hdef : spectralChernNumber P = (2 * Real.pi * I)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, G x :=
    rfl
  set g : ℝ → ℝ := fun x => Real.sin (α x) * α' x with hg
  have hgc : Continuous g :=
    (Real.continuous_sin.comp (continuous_iff_continuousAt.2 fun x => (hα x).continuousAt)).mul hα'
  have hG₁ : Set.EqOn (fun x => ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((κ * g x : ℝ) : ℂ))) G
      (Set.Ioo 0 Real.pi) := by
    intro x hx
    simp only [hG]
    rw [intervalIntegral.integral_congr (g := fun _ => I / 2 * ((κ * g x : ℝ) : ℂ))
      (fun y _ => hpos x hx y), intervalIntegral.integral_const]
    simp
  have hG₂ : Set.EqOn (fun x => ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((-κ * g x : ℝ) : ℂ))) G
      (Set.Ioo Real.pi (2 * Real.pi)) := by
    intro x hx
    simp only [hG]
    rw [intervalIntegral.integral_congr (g := fun _ => I / 2 * ((-κ * g x : ℝ) : ℂ))
      (fun y _ => hneg x hx y), intervalIntegral.integral_const]
    simp
  have hc₁ : Continuous fun x => ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((κ * g x : ℝ) : ℂ)) := by
    fun_prop
  have hc₂ : Continuous fun x => ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((-κ * g x : ℝ) : ℂ)) := by
    fun_prop
  have hi₁ : IntervalIntegrable G MeasureTheory.volume 0 Real.pi :=
    (hc₁.intervalIntegrable _ _).congr_uIoo (by rwa [Set.uIoo_of_le hπ0])
  have hi₂ : IntervalIntegrable G MeasureTheory.volume Real.pi (2 * Real.pi) :=
    (hc₂.intervalIntegrable _ _).congr_uIoo (by rwa [Set.uIoo_of_le hπ2])
  -- the fundamental theorem of calculus on each half
  have hF : ∀ a b : ℝ, ∫ x in a..b, g x = -Real.cos (α b) - -Real.cos (α a) := by
    intro a b
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.cos (α x))
      (fun x _ => ?_) (hgc.intervalIntegrable _ _)
    have h : HasDerivAt (fun x => -Real.cos (α x)) (-(-Real.sin (α x) * α' x)) x :=
      ((Real.hasDerivAt_cos (α x)).comp x (hα x)).neg
    have e : -(-Real.sin (α x) * α' x) = g x := by simp [hg]
    exact e ▸ h
  have h₁ : ∫ x in (0 : ℝ)..Real.pi, G x =
      ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((κ * 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_congr_Ioo_of_le hπ0 hG₁, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, hF, h0, hπ]
    norm_num
  have h₂ : ∫ x in Real.pi..2 * Real.pi, G x =
      ((2 * Real.pi : ℝ) : ℂ) * (I / 2 * ((κ * 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_congr_Ioo_of_le hπ2 hG₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, hF, h2π, hπ]
    norm_num
  rw [hdef, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h₁, h₂]
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The polar angle of the torus model, as a function of the first momentum: smooth, even and
`2π`-periodic, equal to `0` where `cos x ≥ 1/2` and to `π` where `cos x ≤ 0`. -/
def torusAngle (x : ℝ) : ℝ := Real.pi * Real.smoothTransition (1 - 2 * Real.cos x)

lemma contDiff_torusAngle : ContDiff ℝ 1 torusAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)))

lemma hasDerivAt_torusAngle (x : ℝ) : HasDerivAt torusAngle (deriv torusAngle x) x :=
  (contDiff_torusAngle.differentiable one_ne_zero).differentiableAt.hasDerivAt

lemma continuous_deriv_torusAngle : Continuous (deriv torusAngle) :=
  contDiff_torusAngle.continuous_deriv le_rfl

lemma torusAngle_of_cos_eq_one {x : ℝ} (h : Real.cos x = 1) : torusAngle x = 0 := by
  rw [torusAngle, h, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]

lemma torusAngle_of_cos_eq_neg_one {x : ℝ} (h : Real.cos x = -1) : torusAngle x = Real.pi := by
  rw [torusAngle, h, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

lemma torusAngle_neg (x : ℝ) : torusAngle (-x) = torusAngle x := by
  rw [torusAngle, torusAngle, Real.cos_neg]

lemma torusAngle_add_two_pi (x : ℝ) : torusAngle (x + 2 * Real.pi) = torusAngle x := by
  rw [torusAngle, torusAngle, Real.cos_add_two_pi]

/-- Where `sin x = 0` the polar angle is `0` or `π`. -/
lemma sin_torusAngle_of_sin_eq_zero {x : ℝ} (h : Real.sin x = 0) :
    Real.sin (torusAngle x) = 0 := by
  have h1 : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by
    linear_combination Real.sin_sq_add_cos_sq x - Real.sin x * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rw [torusAngle_of_cos_eq_one (by linarith), Real.sin_zero]
  · rw [torusAngle_of_cos_eq_neg_one (by linarith), Real.sin_pi]

/-- The sign of `sin` is locally constant away from its zeros. -/
lemma eventually_sign_sin {x : ℝ} (hx : Real.sin x ≠ 0) :
    ∀ᶠ x' in nhds x, Real.sign (Real.sin x') = Real.sign (Real.sin x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [Real.continuous_sin.continuousAt.eventually (gt_mem_nhds h)] with x' hx'
    rw [Real.sign_of_neg hx', Real.sign_of_neg h]
  · filter_upwards [Real.continuous_sin.continuousAt.eventually (lt_mem_nhds h)] with x' hx'
    rw [Real.sign_of_pos hx', Real.sign_of_pos h]

/-- The family of matrices `(1 + n · σ)/2` with
`n(x, y) = (a sgn(sin x) sin α(x) cos y, b sin α(x) sin y, c cos α(x))`, `α` the polar angle
`torusAngle`. -/
def torusFamily (a b c : ℝ) (θ : ℝ × ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  pauliHalf (a * (Real.sign (Real.sin θ.1) * Real.sin (torusAngle θ.1) * Real.cos θ.2))
    (b * (Real.sin (torusAngle θ.1) * Real.sin θ.2)) (c * Real.cos (torusAngle θ.1))

/-- The Berry-curvature integrand of `torusFamily a b c` away from the lines `sin x = 0`:
`(i/2) a b c sgn(sin x) sin α(x) α'(x)`. -/
lemma torusFamily_integrand (a b c : ℝ) {x : ℝ} (hx : Real.sin x ≠ 0) (y : ℝ) :
    Matrix.trace (torusFamily a b c (x, y) *
      ((of fun i j => deriv (fun x' => torusFamily a b c (x', y) i j) x) *
        (of fun i j => deriv (fun y' => torusFamily a b c (x, y') i j) y) -
       (of fun i j => deriv (fun y' => torusFamily a b c (x, y') i j) y) *
        (of fun i j => deriv (fun x' => torusFamily a b c (x', y) i j) x))) =
      I / 2 * ((a * b * c * Real.sign (Real.sin x) *
        (Real.sin (torusAngle x) * deriv torusAngle x) : ℝ) : ℂ) := by
  set ε := Real.sign (Real.sin x) with hε
  set A := torusAngle x with hA
  set A' := deriv torusAngle x with hA'
  have hsin : HasDerivAt (fun x' => Real.sin (torusAngle x')) (Real.cos A * A') x :=
    (Real.hasDerivAt_sin _).comp x (hasDerivAt_torusAngle x)
  have hcos : HasDerivAt (fun x' => Real.cos (torusAngle x')) (-Real.sin A * A') x :=
    (Real.hasDerivAt_cos _).comp x (hasDerivAt_torusAngle x)
  have h₁ : HasDerivAt (fun x' => a * (Real.sign (Real.sin x') * Real.sin (torusAngle x') *
      Real.cos y)) (a * (ε * (Real.cos A * A') * Real.cos y)) x := by
    refine (((hsin.const_mul ε).mul_const (Real.cos y)).const_mul a).congr_of_eventuallyEq ?_
    filter_upwards [eventually_sign_sin hx] with x' hx'
    rw [hx']
  have h₂ : HasDerivAt (fun x' => b * (Real.sin (torusAngle x') * Real.sin y))
      (b * (Real.cos A * A' * Real.sin y)) x := (hsin.mul_const _).const_mul b
  have h₃ : HasDerivAt (fun x' => c * Real.cos (torusAngle x')) (c * (-Real.sin A * A')) x :=
    hcos.const_mul c
  have k₁ : HasDerivAt (fun y' => a * (ε * Real.sin A * Real.cos y'))
      (a * (ε * Real.sin A * -Real.sin y)) y := ((Real.hasDerivAt_cos y).const_mul _).const_mul a
  have k₂ : HasDerivAt (fun y' => b * (Real.sin A * Real.sin y'))
      (b * (Real.sin A * Real.cos y)) y := ((Real.hasDerivAt_sin y).const_mul _).const_mul b
  have k₃ : HasDerivAt (fun _ : ℝ => c * Real.cos A) 0 y := hasDerivAt_const _ _
  have hX : (of fun i j => deriv (fun x' => torusFamily a b c (x', y) i j) x) =
      pauliTangent (a * (ε * (Real.cos A * A') * Real.cos y)) (b * (Real.cos A * A' * Real.sin y))
        (c * (-Real.sin A * A')) := by
    ext i j
    simp only [of_apply, torusFamily]
    exact deriv_pauliHalf h₁ h₂ h₃ i j
  have hY : (of fun i j => deriv (fun y' => torusFamily a b c (x, y') i j) y) =
      pauliTangent (a * (ε * Real.sin A * -Real.sin y)) (b * (Real.sin A * Real.cos y)) 0 := by
    ext i j
    simp only [of_apply, torusFamily]
    exact deriv_pauliHalf k₁ k₂ k₃ i j
  rw [hX, hY]
  simp only [torusFamily]
  rw [trace_pauliHalf_commutator]
  congr 2
  linear_combination (a * b * c * ε * Real.sin A * A' * (Real.sin A ^ 2 + Real.cos A ^ 2)) *
    Real.sin_sq_add_cos_sq y + (a * b * c * ε * Real.sin A * A') * Real.sin_sq_add_cos_sq A

/-- The Chern number of `torusFamily a b c` is `2abc`: the unit vector `n` wraps the torus
`abc` times around the sphere on each of the strips `0 < x < π` and `π < x < 2π`. -/
lemma spectralChernNumber_torusFamily (a b c : ℝ) :
    spectralChernNumber (torusFamily a b c) = 2 * (a * b * c) := by
  have h := spectralChernNumber_eq_two_mul (torusFamily a b c) (a * b * c) torusAngle
    (deriv torusAngle) hasDerivAt_torusAngle continuous_deriv_torusAngle
    (by rw [torusAngle_of_cos_eq_one Real.cos_zero, Real.cos_zero])
    (by rw [torusAngle_of_cos_eq_neg_one Real.cos_pi, Real.cos_pi])
    (by rw [torusAngle_of_cos_eq_one Real.cos_two_pi, Real.cos_zero])
    (fun x hx y => by
      have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [torusFamily_integrand a b c hs.ne' y, Real.sign_of_pos hs, mul_one])
    (fun x hx y => by
      have hs : Real.sin x < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2]) (by linarith [hx.1])
      rw [torusFamily_integrand a b c hs.ne y, Real.sign_of_neg hs]
      congr 2
      ring)
  exact_mod_cast h

/-- The Berry-curvature integrand of a block-diagonal family is the sum of those of its
blocks. -/
lemma trace_fromBlocks_integrand {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : ℝ × ℝ → Matrix n n ℂ) (x y : ℝ) :
    Matrix.trace ((fromBlocks (P (x, y)) 0 0 (Q (x, y)) : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
      ((of fun i j => deriv (fun x' =>
          (fromBlocks (P (x', y)) 0 0 (Q (x', y)) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) x) *
        (of fun i j => deriv (fun y' =>
          (fromBlocks (P (x, y')) 0 0 (Q (x, y')) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) y) -
       (of fun i j => deriv (fun y' =>
          (fromBlocks (P (x, y')) 0 0 (Q (x, y')) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) y) *
        (of fun i j => deriv (fun x' =>
          (fromBlocks (P (x', y)) 0 0 (Q (x', y)) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) x))) =
      Matrix.trace (P (x, y) * ((of fun i j => deriv (fun x' => P (x', y) i j) x) *
          (of fun i j => deriv (fun y' => P (x, y') i j) y) -
        (of fun i j => deriv (fun y' => P (x, y') i j) y) *
          (of fun i j => deriv (fun x' => P (x', y) i j) x))) +
      Matrix.trace (Q (x, y) * ((of fun i j => deriv (fun x' => Q (x', y) i j) x) *
          (of fun i j => deriv (fun y' => Q (x, y') i j) y) -
        (of fun i j => deriv (fun y' => Q (x, y') i j) y) *
          (of fun i j => deriv (fun x' => Q (x', y) i j) x))) := by
  have hX : (of fun i j => deriv (fun x' =>
      (fromBlocks (P (x', y)) 0 0 (Q (x', y)) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) x) =
      fromBlocks (of fun i j => deriv (fun x' => P (x', y) i j) x) 0 0
        (of fun i j => deriv (fun x' => Q (x', y) i j) x) := by
    ext (i | i) (j | j) <;> simp
  have hY : (of fun i j => deriv (fun y' =>
      (fromBlocks (P (x, y')) 0 0 (Q (x, y')) : Matrix (n ⊕ n) (n ⊕ n) ℂ) i j) y) =
      fromBlocks (of fun i j => deriv (fun y' => P (x, y') i j) y) 0 0
        (of fun i j => deriv (fun y' => Q (x, y') i j) y) := by
    ext (i | i) (j | j) <;> simp
  have hsub : ∀ A B C D : Matrix n n ℂ, (fromBlocks A 0 0 B : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
      fromBlocks C 0 0 D = fromBlocks (A - C) 0 0 (B - D) := by
    intro A B C D
    ext (i | i) (j | j) <;> simp
  have htr : ∀ A B : Matrix n n ℂ, Matrix.trace (fromBlocks A 0 0 B : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      Matrix.trace A + Matrix.trace B := by
    intro A B
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hX, hY]
  simp [fromBlocks_multiply, hsub, htr]

/-- Two blocks `torusFamily` have Chern number `2(abc + a'b'c')`. -/
lemma spectralChernNumber_fromBlocks_torusFamily (a b c a' b' c' : ℝ) :
    spectralChernNumber (fun θ => (fromBlocks (torusFamily a b c θ) 0 0 (torusFamily a' b' c' θ) :
      Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ℂ)) =
      2 * (a * b * c + a' * b' * c') := by
  have h := spectralChernNumber_eq_two_mul (fun θ => (fromBlocks (torusFamily a b c θ) 0 0
      (torusFamily a' b' c' θ) :
      Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ℂ))
    (a * b * c + a' * b' * c') torusAngle
    (deriv torusAngle) hasDerivAt_torusAngle continuous_deriv_torusAngle
    (by rw [torusAngle_of_cos_eq_one Real.cos_zero, Real.cos_zero])
    (by rw [torusAngle_of_cos_eq_neg_one Real.cos_pi, Real.cos_pi])
    (by rw [torusAngle_of_cos_eq_one Real.cos_two_pi, Real.cos_zero])
    (fun x hx y => by
      have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [trace_fromBlocks_integrand (torusFamily a b c) (torusFamily a' b' c') x y,
        torusFamily_integrand a b c hs.ne' y, torusFamily_integrand a' b' c' hs.ne' y,
        Real.sign_of_pos hs]
      push_cast
      ring)
    (fun x hx y => by
      have hs : Real.sin x < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2]) (by linarith [hx.1])
      rw [trace_fromBlocks_integrand (torusFamily a b c) (torusFamily a' b' c') x y,
        torusFamily_integrand a b c hs.ne y, torusFamily_integrand a' b' c' hs.ne y,
        Real.sign_of_neg hs]
      push_cast
      ring)
  exact_mod_cast h

/-- One-orbital kinetic term `h(θ) = cos α(θ₁)` of the torus model, `α = torusAngle`: even and
`2π`-periodic in the momentum. -/
def torusKinetic (θ : ℝ × ℝ) : Matrix Unit Unit ℂ :=
  of fun _ _ => (Real.cos (torusAngle θ.1) : ℂ)

/-- One-orbital pairing `Δ(θ) = sin α(θ₁) (sgn(sin θ₁) cos θ₂ - i sin θ₂)` of the torus model:
`2π`-periodic and odd in the momentum. -/
def torusPairing (θ : ℝ × ℝ) : Matrix Unit Unit ℂ :=
  of fun _ _ => ((Real.sign (Real.sin θ.1) * Real.sin (torusAngle θ.1) * Real.cos θ.2 : ℝ) : ℂ) -
    ((Real.sin (torusAngle θ.1) * Real.sin θ.2 : ℝ) : ℂ) * I

lemma sign_sin_sq_mul (x : ℝ) :
    Real.sign (Real.sin x) ^ 2 * Real.sin (torusAngle x) ^ 2 = Real.sin (torusAngle x) ^ 2 := by
  rcases lt_trichotomy (Real.sin x) 0 with h | h | h
  · rw [Real.sign_of_neg h]; ring
  · rw [sin_torusAngle_of_sin_eq_zero h]; ring
  · rw [Real.sign_of_pos h]; ring

theorem torusKinetic_isHermitian (θ : ℝ × ℝ) : (torusKinetic θ).IsHermitian := by
  ext i j
  simp [torusKinetic, -ofReal_cos]

/-- The occupied projector `(1 - H(θ))/2` of the torus model. -/
theorem torus_projector_eq (θ : ℝ × ℝ) :
    (1 / 2 : ℝ) • (1 - bogoliubovNambuMatrix torusKinetic torusPairing θ) =
      torusFamily (-1) (-1) (-1) θ := by
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [bogoliubovNambuMatrix, torusKinetic, torusPairing, torusFamily, pauliHalf, sumPauliX,
      sumPauliY, sumPauliZ, torusAngle_neg, -ofReal_cos, -ofReal_sin] <;> ring

/-- The torus model is a flat band: `H(θ)² = 1`, so its energies are `±1` at every momentum. -/
theorem bogoliubovNambuMatrix_torus_sq (θ : ℝ × ℝ) :
    bogoliubovNambuMatrix torusKinetic torusPairing θ ^ 2 = 1 := by
  have hA := Real.sin_sq_add_cos_sq (torusAngle θ.1)
  have hy := Real.sin_sq_add_cos_sq θ.2
  have hK := sign_sin_sq_mul θ.1
  rw [sq]
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [bogoliubovNambuMatrix, torusKinetic, torusPairing, mul_apply, Fintype.sum_sum_type,
      torusAngle_neg, -ofReal_cos, -ofReal_sin] <;> apply Complex.ext <;>
    simp [-ofReal_cos, -ofReal_sin] <;>
    first
    | ring1
    | linear_combination hA + Real.cos θ.2 ^ 2 * hK + Real.sin (torusAngle θ.1) ^ 2 * hy

/-- The coefficient `sgn(sin x) sin α(x)` is smooth: `sin α` vanishes near the zeros of `sin`. -/
lemma contDiff_sign_sin_mul_sin_torusAngle (n : ℕ) :
    ContDiff ℝ n fun x => Real.sign (Real.sin x) * Real.sin (torusAngle x) := by
  have hα : ContDiff ℝ n torusAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Real.sin x = 0
  · have h0 : (fun x' => Real.sign (Real.sin x') * Real.sin (torusAngle x')) =ᶠ[nhds x]
        fun _ => 0 := by
      have h1 : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by
        linear_combination Real.sin_sq_add_cos_sq x - Real.sin x * hx
      rcases mul_eq_zero.mp h1 with h2 | h2
      · have h3 : (1 / 2 : ℝ) < Real.cos x := by linarith
        filter_upwards [Real.continuous_cos.continuousAt.eventually (lt_mem_nhds h3)] with x' hx'
        rw [torusAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
          Real.sin_zero, mul_zero]
      · have h3 : Real.cos x < 0 := by linarith
        filter_upwards [Real.continuous_cos.continuousAt.eventually (gt_mem_nhds h3)] with x' hx'
        rw [torusAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.sin_pi,
          mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · have h1 : ContDiffAt ℝ n (fun x' => Real.sign (Real.sin x) * Real.sin (torusAngle x')) x :=
      contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp x hα.contDiffAt)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_sign_sin hx] with x' hx'
    rw [hx']

/-- The kinetic term and the pairing of the torus model are smooth functions of the momentum. -/
theorem contDiff_torus (n : ℕ) :
    ContDiff ℝ n (fun θ : ℝ × ℝ => torusKinetic θ () ()) ∧
      ContDiff ℝ n (fun θ : ℝ × ℝ => torusPairing θ () ()) := by
  have hα : ContDiff ℝ n torusAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)))
  have hs : ContDiff ℝ n fun θ : ℝ × ℝ => Real.sin (torusAngle θ.1) :=
    Real.contDiff_sin.comp (hα.comp contDiff_fst)
  refine ⟨?_, ?_⟩
  · simp only [torusKinetic, of_apply]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hα.comp contDiff_fst))
  · simp only [torusPairing, of_apply]
    refine (Complex.ofRealCLM.contDiff.comp
      (((contDiff_sign_sin_mul_sin_torusAngle n).comp contDiff_fst).mul
        (Real.contDiff_cos.comp contDiff_snd))).sub
      ((Complex.ofRealCLM.contDiff.comp (hs.mul (Real.contDiff_sin.comp contDiff_snd))).mul
        contDiff_const)

/-- **A Bogolyubov–Nambu Hamiltonian on the Brillouin torus with Chern number `-2`.** The
one-orbital data `h(θ) = cos α(θ₁)`, `Δ(θ) = sin α(θ₁) (sgn(sin θ₁) cos θ₂ - i sin θ₂)` are
`2π`-periodic in both momenta and smooth, `h` is Hermitian, the pairing is odd
(`Δ(-θ)ᵀ = -Δ(θ)`), and the spectrum is gapped (`H(θ)² = 1`: energies `±1`); the negative-energy
line wraps the sphere twice.
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_torus :
    (∀ θ : ℝ × ℝ, torusKinetic (θ.1 + 2 * Real.pi, θ.2) = torusKinetic θ ∧
      torusKinetic (θ.1, θ.2 + 2 * Real.pi) = torusKinetic θ ∧
      torusPairing (θ.1 + 2 * Real.pi, θ.2) = torusPairing θ ∧
      torusPairing (θ.1, θ.2 + 2 * Real.pi) = torusPairing θ) ∧
    (∀ n : ℕ, ContDiff ℝ n (fun θ : ℝ × ℝ => torusKinetic θ () ()) ∧
      ContDiff ℝ n (fun θ : ℝ × ℝ => torusPairing θ () ())) ∧
    (∀ θ : ℝ × ℝ, (torusKinetic θ).IsHermitian ∧ (torusPairing (-θ))ᵀ = -torusPairing θ) ∧
    (∀ θ : ℝ × ℝ, bogoliubovNambuMatrix torusKinetic torusPairing θ ^ 2 = 1) ∧
    bogoliubovNambuChernNumber torusKinetic torusPairing = -2 := by
  refine ⟨fun θ => ⟨?_, ?_, ?_, ?_⟩, contDiff_torus, fun θ => ⟨torusKinetic_isHermitian θ, ?_⟩,
    bogoliubovNambuMatrix_torus_sq, ?_⟩
  · ext i j; simp [torusKinetic, torusAngle_add_two_pi]
  · ext i j; simp [torusKinetic]
  · ext i j; simp [torusPairing, torusAngle_add_two_pi]
  · ext i j; simp [torusPairing]
  · ext i j
    simp [torusPairing, torusAngle_neg, Real.sign_neg, -ofReal_cos, -ofReal_sin]
    ring
  · rw [bogoliubovNambuChernNumber_of_sq _ _
      (fun θ => bogoliubovNambuMatrix_isHermitian _ _ torusKinetic_isHermitian θ)
      bogoliubovNambuMatrix_torus_sq]
    simp only [torus_projector_eq]
    rw [spectralChernNumber_torusFamily]
    norm_num

/-- **A Bloch Hamiltonian on the momentum torus with TKNN invariant `-2`.** The two-band family
`H(θ) = [[cos α, s], [s̄, -cos α]]` of the torus model is smooth, `2π`-periodic in both momenta,
Hermitian and gapped (`H(θ)² = 1`), and the bundle of its negative-energy lines has Chern number
`-2`.
Catalogue: qt-con-berry-bloch-bundle-chern-number-tknn-invariant. -/
theorem occupiedChern_torus :
    let H := bogoliubovNambuMatrix torusKinetic torusPairing
    (∀ θ : ℝ × ℝ, H (θ.1 + 2 * Real.pi, θ.2) = H θ ∧ H (θ.1, θ.2 + 2 * Real.pi) = H θ) ∧
      (∀ θ, (H θ).IsHermitian ∧ H θ ^ 2 = 1) ∧ spectralChernNumber (fun θ => occupiedProjector (H θ)) = -2 := by
  intro H
  refine ⟨fun θ => ⟨?_, ?_⟩,
    fun θ => ⟨bogoliubovNambuMatrix_isHermitian _ _ torusKinetic_isHermitian θ,
      bogoliubovNambuMatrix_torus_sq θ⟩, bogoliubovNambuChernNumber_torus.2.2.2.2⟩
  all_goals ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [H, bogoliubovNambuMatrix, torusKinetic, torusPairing, torusAngle_neg,
      torusAngle_add_two_pi, ← sub_eq_neg_add,
      show ∀ x, torusAngle (-x - 2 * Real.pi) = torusAngle x from fun x => by
        rw [← neg_add', torusAngle_neg, torusAngle_add_two_pi]]

/-- The lower block `(1 + H(-θ)ᵀ)/2` of the occupied projector of the doubled torus model. -/
theorem torus_transpose_projector_eq (θ : ℝ × ℝ) :
    (1 / 2 : ℝ) • (1 + (bogoliubovNambuMatrix torusKinetic torusPairing (-θ))ᵀ) =
      torusFamily (-1) 1 1 θ := by
  ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
    simp [bogoliubovNambuMatrix, torusKinetic, torusPairing, torusFamily, pauliHalf, sumPauliX,
      sumPauliY, sumPauliZ, torusAngle_neg, Real.sign_neg, -ofReal_cos, -ofReal_sin] <;> ring

/-- **A value with `2 × 2` blocks, where the transpose in the lower block matters.** The torus
model `H(θ)`, read as a two-orbital particle-conserving Hamiltonian (normal part `h = H`, no
pairing), has Bogolyubov–Nambu Chern number `-4`: its lower block `-H(-θ)ᵀ` carries the Chern
number `-2` of the upper block once more. (With `-H(-θ)` in place of `-H(-θ)ᵀ` the two blocks
would cancel.)
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_torus_doubled :
    bogoliubovNambuChernNumber (bogoliubovNambuMatrix torusKinetic torusPairing) 0 = -4 := by
  have hH : ∀ θ, (bogoliubovNambuMatrix torusKinetic torusPairing θ).IsHermitian := fun θ =>
    bogoliubovNambuMatrix_isHermitian _ _ torusKinetic_isHermitian θ
  have hsq : ∀ θ, bogoliubovNambuMatrix (bogoliubovNambuMatrix torusKinetic torusPairing) 0 θ ^ 2
      = 1 := by
    intro θ
    have h1 := bogoliubovNambuMatrix_torus_sq θ
    have h2 := bogoliubovNambuMatrix_torus_sq (-θ)
    rw [sq] at h1 h2 ⊢
    rw [bogoliubovNambuMatrix, fromBlocks_multiply]
    simp only [Pi.zero_apply, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, neg_mul_neg, ← transpose_mul, h1, h2, transpose_one, fromBlocks_one]
  rw [bogoliubovNambuChernNumber_of_sq _ _
    (fun θ => bogoliubovNambuMatrix_isHermitian _ _ hH θ) hsq]
  have hP : ∀ θ, (1 / 2 : ℝ) • (1 - bogoliubovNambuMatrix
      (bogoliubovNambuMatrix torusKinetic torusPairing) 0 θ) =
      fromBlocks (torusFamily (-1) (-1) (-1) θ) 0 0 (torusFamily (-1) 1 1 θ) := by
    intro θ
    rw [← torus_projector_eq, ← torus_transpose_projector_eq, bogoliubovNambuMatrix]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  simp only [hP]
  rw [spectralChernNumber_fromBlocks_torusFamily]
  norm_num

/-- A matrix that acts on every eigenvector of a Hermitian matrix `X` through the value of `g` at
the eigenvalue is `g(X)`. -/
theorem eq_cfc_of_forall_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) (M : Matrix n n ℂ)
    (hM : ∀ (μ : ℝ) (v : n → ℂ), X *ᵥ v = (μ : ℂ) • v → M *ᵥ v = (g μ : ℂ) • v) :
    M = cfc g X := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hX.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hUU' : U * star U = 1 := by
    rw [hU]; exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hb : ∀ j, X *ᵥ ⇑(hX.eigenvectorBasis j) =
      (hX.eigenvalues j : ℂ) • ⇑(hX.eigenvectorBasis j) := by
    intro j
    rw [hX.mulVec_eigenvectorBasis]
    ext i
    simp
  have hcol : M * U = cfc g X * U := by
    ext i j
    have h := congrFun ((hM _ _ (hb j)).trans (cfc_mulVec_of_mulVec_eq hX g (hb j)).symm) i
    simpa [hU, mulVec, dotProduct, mul_apply] using h
  calc M = M * U * star U := by rw [mul_assoc, hUU', mul_one]
    _ = cfc g X * U * star U := by rw [hcol]
    _ = cfc g X := by rw [mul_assoc, hUU', mul_one]

/-- The occupied projector of a block-diagonal Hermitian matrix is block-diagonal, with the
occupied projectors of the two blocks on the diagonal. -/
theorem occupiedProjector_fromBlocks_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    occupiedProjector (fromBlocks A 0 0 B) =
      fromBlocks (occupiedProjector A) 0 0 (occupiedProjector B) := by
  have hX : (fromBlocks A 0 0 B).IsHermitian := IsHermitian.fromBlocks hA (by simp) hB
  simp only [occupiedProjector]
  symm
  apply eq_cfc_of_forall_mulVec _ hX
  intro μ v hv
  have hv1 : A *ᵥ (v ∘ Sum.inl) = (μ : ℂ) • (v ∘ Sum.inl) := by
    have h := congrArg (fun w => w ∘ Sum.inl) hv
    ext i
    simpa [fromBlocks_mulVec] using congrFun h i
  have hv2 : B *ᵥ (v ∘ Sum.inr) = (μ : ℂ) • (v ∘ Sum.inr) := by
    have h := congrArg (fun w => w ∘ Sum.inr) hv
    ext i
    simpa [fromBlocks_mulVec] using congrFun h i
  rw [fromBlocks_mulVec]
  ext (i | i)
  · simpa using congrFun (cfc_mulVec_of_mulVec_eq hA _ hv1) i
  · simpa using congrFun (cfc_mulVec_of_mulVec_eq hB _ hv2) i

/-- For a Hermitian matrix `M` without zero energy, the states of negative energy of `-Mᵀ` are the
complex conjugates of the states of positive energy of `M`: the occupied projector of `-Mᵀ` is the
transpose of `1 - P`, `P` the occupied projector of `M`. -/
theorem occupiedProjector_neg_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    occupiedProjector (-Mᵀ) = (1 - occupiedProjector M)ᵀ := by
  have hX : (-Mᵀ).IsHermitian := hM.transpose.neg
  have hP : (occupiedProjector M)ᴴ = occupiedProjector M := by
    have h : IsSelfAdjoint (occupiedProjector M) := cfc_predicate _ _
    exact h
  have hH : (1 - occupiedProjector M)ᴴ = 1 - occupiedProjector M := by
    rw [conjTranspose_sub, conjTranspose_one, hP]
  symm
  apply eq_cfc_of_forall_mulVec _ hX
  intro μ v hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  have h1 : Mᵀ *ᵥ v = ((-μ : ℝ) : ℂ) • v := by
    rw [neg_mulVec] at hv
    rw [ofReal_neg, neg_smul, ← hv, neg_neg]
  have hMv : M *ᵥ star v = ((-μ : ℝ) : ℂ) • star v := by
    have h2 := congrArg star h1
    rw [star_mulVec, hM.transpose.eq, vecMul_transpose, star_smul] at h2
    rw [h2]
    simp
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply hv0
    have h3 : M *ᵥ star v = 0 := by simpa using hMv
    have h4 := eq_zero_of_mulVec_eq_zero hdet h3
    simpa using congrArg star h4
  have hPv := cfc_mulVec_of_mulVec_eq hM (Set.indicator (Set.Iio 0) 1) hMv
  have key : (1 : ℂ) - ((Set.indicator (Set.Iio 0) 1 (-μ) : ℝ) : ℂ) =
      ((Set.indicator (Set.Iio 0) 1 μ : ℝ) : ℂ) := by
    rcases lt_or_gt_of_ne hμ with h | h
    · have h' : ¬ (-μ < 0) := by linarith
      simp [Set.indicator, h, h']
    · have h' : -μ < 0 := by linarith
      have h'' : ¬ (μ < 0) := by linarith
      simp [Set.indicator, h', h'']
  have hvm : v ᵥ* (1 - occupiedProjector M) = star ((1 - occupiedProjector M) *ᵥ star v) := by
    rw [star_mulVec, star_star, hH]
  rw [mulVec_transpose, hvm, sub_mulVec, one_mulVec]
  simp only [occupiedProjector] at hPv ⊢
  rw [hPv, ← key]
  ext i
  simp [sub_mul]

/-- The derivative in the first momentum of a continuously differentiable function on the plane
is its Fréchet derivative along `(1, 0)`. -/
theorem deriv_fst_eq_fderiv (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun x' => f (x', y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun x' : ℝ => (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv

/-- The derivative in the second momentum of a continuously differentiable function on the plane
is its Fréchet derivative along `(0, 1)`. -/
theorem deriv_snd_eq_fderiv (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun y' => f (x, y')) y = fderiv ℝ f (x, y) (0, 1) := by
  have h1 : HasDerivAt (fun y' : ℝ => (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv

/-- The Berry-curvature integrand `Tr(P [∂₁P, ∂₂P])` of a continuously differentiable family of
matrices is continuous. -/
theorem continuous_chernIntegrand {m : Type*} [Fintype m] (P : ℝ × ℝ → Matrix m m ℂ)
    (hP : ∀ i j, ContDiff ℝ 1 fun θ => P θ i j) :
    Continuous (Function.uncurry fun x y =>
      Matrix.trace (P (x, y) * ((of fun i j => deriv (fun x' => P (x', y) i j) x) *
        (of fun i j => deriv (fun y' => P (x, y') i j) y) -
        (of fun i j => deriv (fun y' => P (x, y') i j) y) *
        (of fun i j => deriv (fun x' => P (x', y) i j) x)))) := by
  have c0 : Continuous fun p : ℝ × ℝ => P (p.1, p.2) :=
    continuous_matrix fun i j => by simpa using (hP i j).continuous
  have c1 : Continuous fun p : ℝ × ℝ =>
      (of fun i j => deriv (fun x' => P (x', p.2) i j) p.1 : Matrix m m ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [of_apply]
    simp_rw [deriv_fst_eq_fderiv (fun θ => P θ i j) (hP i j)]
    exact ((hP i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 : Continuous fun p : ℝ × ℝ =>
      (of fun i j => deriv (fun y' => P (p.1, y') i j) p.2 : Matrix m m ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [of_apply]
    simp_rw [deriv_snd_eq_fderiv (fun θ => P θ i j) (hP i j)]
    exact ((hP i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [Function.uncurry_def]
  exact (c0.matrix_mul ((c1.matrix_mul c2).sub (c2.matrix_mul c1))).matrix_trace

/-- The iterated integral over the Brillouin square is additive on continuous integrands. -/
theorem iteratedIntegral_add (F G : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, (F x y + G x y) =
      (∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, F x y) +
        ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, G x y := by
  have hFy : ∀ x, Continuous fun y => F x y := fun x =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hGy : ∀ x, Continuous fun y => G x y := fun x =>
    hG.comp (continuous_const.prodMk continuous_id)
  have hin : ∀ x, ∫ y in (0 : ℝ)..2 * Real.pi, (F x y + G x y) =
      (∫ y in (0 : ℝ)..2 * Real.pi, F x y) + ∫ y in (0 : ℝ)..2 * Real.pi, G x y := fun x =>
    intervalIntegral.integral_add ((hFy x).intervalIntegrable _ _) ((hGy x).intervalIntegrable _ _)
  simp_rw [hin]
  have cF : Continuous fun x => ∫ y in (0 : ℝ)..2 * Real.pi, F x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have cG : Continuous fun x => ∫ y in (0 : ℝ)..2 * Real.pi, G x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _
  exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)

/-- The entrywise derivative of a block-diagonal family of matrices is block-diagonal. -/
theorem of_deriv_fromBlocks {m : Type*} (P Q : ℝ → Matrix m m ℂ) (x : ℝ) :
    (of fun i j => deriv (fun t => fromBlocks (P t) 0 0 (Q t) i j) x :
        Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      fromBlocks (of fun i j => deriv (fun t => P t i j) x) 0 0
        (of fun i j => deriv (fun t => Q t i j) x) := by
  ext (i | i) (j | j) <;> simp

/-- The Chern number is additive on block-diagonal families with continuously differentiable
blocks. -/
theorem spectralChernNumber_fromBlocks {m : Type*} [Fintype m] (P Q : ℝ × ℝ → Matrix m m ℂ)
    (hP : ∀ i j, ContDiff ℝ 1 fun θ => P θ i j) (hQ : ∀ i j, ContDiff ℝ 1 fun θ => Q θ i j) :
    spectralChernNumber (fun θ => fromBlocks (P θ) 0 0 (Q θ)) =
      spectralChernNumber P + spectralChernNumber Q := by
  simp only [spectralChernNumber]
  rw [← mul_add, ← iteratedIntegral_add _ _ (continuous_chernIntegrand P hP)
    (continuous_chernIntegrand Q hQ)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [of_deriv_fromBlocks (fun t => P (t, y)) (fun t => Q (t, y)) x,
    of_deriv_fromBlocks (fun t => P (x, t)) (fun t => Q (x, t)) y]
  have hs : ∀ A B C D A' B' C' D' : Matrix m m ℂ,
      fromBlocks A B C D - fromBlocks A' B' C' D' =
        fromBlocks (A - A') (B - B') (C - C') (D - D') := by
    intro A B C D A' B' C' D'
    ext (i | i) (j | j) <;> simp
  have htr : ∀ A B C D : Matrix m m ℂ,
      Matrix.trace (fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
    intro A B C D
    simp [Matrix.trace, Fintype.sum_sum_type]
  simp [fromBlocks_multiply, hs, htr]

/-- `Tr((1 - A)ᵀ [Bᵀ, Cᵀ]) = Tr(A [B, C])`: the complement and the transpose each reverse the
sign of the Berry-curvature integrand. -/
theorem trace_one_sub_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (A B C : Matrix m m ℂ) :
    Matrix.trace ((1 - A)ᵀ * (Bᵀ * Cᵀ - Cᵀ * Bᵀ)) = Matrix.trace (A * (B * C - C * B)) := by
  rw [← transpose_mul, ← transpose_mul, ← transpose_sub, ← transpose_mul, trace_transpose]
  have h1 : Matrix.trace (C * B) = Matrix.trace (B * C) := trace_mul_comm C B
  have h2 : Matrix.trace (C * B * A) = Matrix.trace (A * (C * B)) := trace_mul_comm (C * B) A
  have h3 : Matrix.trace (B * C * A) = Matrix.trace (A * (B * C)) := trace_mul_comm (B * C) A
  simp only [mul_sub, sub_mul, mul_one, trace_sub]
  linear_combination h1 - h2 + h3

/-- The iterated integral over the Brillouin square of a function that is `2π`-periodic in both
momenta does not change when both momenta are reversed. -/
theorem iteratedIntegral_comp_neg (G : ℝ → ℝ → ℂ) (h₁ : ∀ x y, G (x + 2 * Real.pi) y = G x y)
    (h₂ : ∀ x y, G x (y + 2 * Real.pi) = G x y) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, G (-x) (-y) =
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, G x y := by
  have hper : ∀ (f : ℝ → ℂ), Function.Periodic f (2 * Real.pi) →
      ∫ t in (0 : ℝ)..2 * Real.pi, f (-t) = ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
    intro f hf
    rw [intervalIntegral.integral_comp_neg]
    have h := hf.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    simpa using h
  have hin : ∀ x, ∫ y in (0 : ℝ)..2 * Real.pi, G x (-y) = ∫ y in (0 : ℝ)..2 * Real.pi, G x y :=
    fun x => hper (fun y => G x y) (fun y => h₂ x y)
  simp_rw [hin]
  exact hper (fun x => ∫ y in (0 : ℝ)..2 * Real.pi, G x y) (fun x => by simp only [h₁])

/-- For a `2π`-periodic family `P`, the family `θ ↦ (1 - P(-θ))ᵀ` of the complementary projectors
at the opposite momentum, transposed, has the Chern number of `P`. -/
theorem spectralChernNumber_one_sub_transpose_neg {m : Type*} [Fintype m] [DecidableEq m]
    (P : ℝ × ℝ → Matrix m m ℂ) (h₁ : ∀ θ : ℝ × ℝ, P (θ.1 + 2 * Real.pi, θ.2) = P θ)
    (h₂ : ∀ θ : ℝ × ℝ, P (θ.1, θ.2 + 2 * Real.pi) = P θ) :
    spectralChernNumber (fun θ => (1 - P (-θ))ᵀ) = spectralChernNumber P := by
  have e₁ : ∀ a b, P (a + 2 * Real.pi, b) = P (a, b) := fun a b => h₁ (a, b)
  have e₂ : ∀ a b, P (a, b + 2 * Real.pi) = P (a, b) := fun a b => h₂ (a, b)
  have d₁ : ∀ a b (i j : m), deriv (fun x' => P (x', b) i j) (a + 2 * Real.pi) =
      deriv (fun x' => P (x', b) i j) a := by
    intro a b i j
    rw [← deriv_comp_add_const]
    simp only [e₁]
  have d₂ : ∀ a b (i j : m), deriv (fun y' => P (a, y') i j) (b + 2 * Real.pi) =
      deriv (fun y' => P (a, y') i j) b := by
    intro a b i j
    rw [← deriv_comp_add_const]
    simp only [e₂]
  have n₁ : ∀ x y, (of fun i j => deriv (fun x' => (1 - P (-(x', y)))ᵀ i j) x : Matrix m m ℂ) =
      (of fun i j => deriv (fun x' => P (x', -y) i j) (-x))ᵀ := by
    intro x y
    ext i j
    show deriv (fun x' => (1 : Matrix m m ℂ) j i - P (-x', -y) j i) x =
      deriv (fun x' => P (x', -y) j i) (-x)
    rw [deriv_const_sub]
    have h := deriv_comp_neg (f := fun x' => P (x', -y) j i) (x := x)
    rw [h, neg_neg]
  have n₂ : ∀ x y, (of fun i j => deriv (fun y' => (1 - P (-(x, y')))ᵀ i j) y : Matrix m m ℂ) =
      (of fun i j => deriv (fun y' => P (-x, y') i j) (-y))ᵀ := by
    intro x y
    ext i j
    show deriv (fun y' => (1 : Matrix m m ℂ) j i - P (-x, -y') j i) y =
      deriv (fun y' => P (-x, y') j i) (-y)
    rw [deriv_const_sub]
    have h := deriv_comp_neg (f := fun y' => P (-x, y') j i) (x := y)
    rw [h, neg_neg]
  simp only [spectralChernNumber]
  congr 1
  refine Eq.trans ?_ (iteratedIntegral_comp_neg _ ?_ ?_)
  · refine intervalIntegral.integral_congr fun x _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [n₁ x y, n₂ x y, Prod.neg_mk, trace_one_sub_transpose]
  · intro x y
    simp only [e₁, d₁]
  · intro x y
    simp only [e₂, d₂]

/-- **Particle-conserving Hamiltonians.** For a Hermitian Bloch Hamiltonian `h` that is gapped
(no zero energy at any momentum) and `2π`-periodic in both momenta, with continuously
differentiable occupied projector, the Bogolyubov–Nambu Chern number without pairing is twice the
TKNN invariant of `h`: the lower block `-h(-θ)ᵀ` carries the Chern number of `h` a second time.
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_zero_eq_two_mul_occupiedChern {n : Type*} [Fintype n]
    [DecidableEq n] (h : ℝ × ℝ → Matrix n n ℂ) (hH : ∀ θ, (h θ).IsHermitian)
    (hgap : ∀ θ, (h θ).det ≠ 0)
    (hC1 : ∀ i j, ContDiff ℝ 1 fun θ => occupiedProjector (h θ) i j)
    (hper₁ : ∀ θ : ℝ × ℝ, h (θ.1 + 2 * Real.pi, θ.2) = h θ)
    (hper₂ : ∀ θ : ℝ × ℝ, h (θ.1, θ.2 + 2 * Real.pi) = h θ) :
    bogoliubovNambuChernNumber h 0 = 2 * spectralChernNumber (fun θ => occupiedProjector (h θ)) := by
  have hblock : (fun θ => occupiedProjector (bogoliubovNambuMatrix h 0 θ)) =
      fun θ => fromBlocks (occupiedProjector (h θ)) 0 0 ((1 - occupiedProjector (h (-θ)))ᵀ) := by
    funext θ
    simp only [bogoliubovNambuMatrix, Pi.zero_apply, conjTranspose_zero]
    rw [occupiedProjector_fromBlocks_zero _ _ (hH θ) (hH (-θ)).transpose.neg,
      occupiedProjector_neg_transpose _ (hH (-θ)) (hgap (-θ))]
  have hQ : ∀ i j, ContDiff ℝ 1 fun θ => (1 - occupiedProjector (h (-θ)))ᵀ i j := by
    intro i j
    simp only [transpose_apply, Matrix.sub_apply]
    exact contDiff_const.sub ((hC1 j i).comp contDiff_neg)
  simp only [bogoliubovNambuChernNumber]
  rw [hblock, spectralChernNumber_fromBlocks (fun θ => occupiedProjector (h θ)) _ hC1 hQ,
    spectralChernNumber_one_sub_transpose_neg (fun θ => occupiedProjector (h θ))
      (fun θ => by simp only [hper₁ θ]) (fun θ => by simp only [hper₂ θ]), two_mul]

/-- Where `h(θ)` is not Hermitian the Bogolyubov–Nambu matrix is not Hermitian either, and its
occupied projector is `0`: the default of the functional calculus off the Hermitian matrices. -/
theorem occupiedProjector_bogoliubovNambuMatrix_of_not_isHermitian {n : Type*} [Fintype n]
    [DecidableEq n] (h Δ : ℝ × ℝ → Matrix n n ℂ) {θ : ℝ × ℝ} (hθ : ¬ (h θ).IsHermitian) :
    occupiedProjector (bogoliubovNambuMatrix h Δ θ) = 0 := by
  have hnh : ¬ (bogoliubovNambuMatrix h Δ θ).IsHermitian := by
    intro hH
    rw [bogoliubovNambuMatrix, isHermitian_fromBlocks_iff] at hH
    exact hθ hH.1
  rw [occupiedProjector]
  exact cfc_apply_of_not_predicate (R := ℝ) (f := Set.indicator (Set.Iio 0) 1) _ hnh

/-- **The default off the Hermitian regime.** If no `h(θ)` is Hermitian, the Chern number is `0`
whatever the pairing is: the occupied projector vanishes at every momentum.
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_of_forall_not_isHermitian {n : Type*} [Fintype n]
    [DecidableEq n] (h Δ : ℝ × ℝ → Matrix n n ℂ) (hh : ∀ θ, ¬ (h θ).IsHermitian) :
    bogoliubovNambuChernNumber h Δ = 0 := by
  have hP : (fun θ => occupiedProjector (bogoliubovNambuMatrix h Δ θ)) = fun _ => 0 :=
    funext fun θ => occupiedProjector_bogoliubovNambuMatrix_of_not_isHermitian h Δ (hh θ)
  rw [bogoliubovNambuChernNumber, hP]
  simp [spectralChernNumber]

/-- The hemisphere data with the kinetic term shifted by `i`, which is nowhere Hermitian, has
Chern number `0`; with the Hermitian kinetic term the value is `1`
(`bogoliubovNambuChernNumber_hemisphere`).
Catalogue: qt-con-chern-number-of-a-bogolyubov-nambu-hamiltonian. -/
theorem bogoliubovNambuChernNumber_shiftedHemisphere :
    bogoliubovNambuChernNumber (fun θ => hemisphereKinetic θ + of fun _ _ => I)
      hemispherePairing = 0 := by
  refine bogoliubovNambuChernNumber_of_forall_not_isHermitian _ _ fun θ hH => ?_
  have h1 := congrArg Complex.im (congrFun (congrFun hH ()) ())
  simp [hemisphereKinetic, -ofReal_cos] at h1
  norm_num at h1

/-- The Pauli matrices `σˣ, σʸ, σᶻ` on the three cells of the ring `ℤ/3`, one position type: three
Majorana operators on `ℂ²`. -/
def pauliChain (p : ZMod 3 × Unit) : Matrix (Fin 2) (Fin 2) ℂ :=
  (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) p.1

/-- The three Pauli matrices are Hermitian, square to `1` and anticommute. -/
theorem isMajoranaFamily_pauliChain : IsMajoranaFamily pauliChain := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, ⟨⟩⟩
    fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliChain]
  · rintro ⟨s, ⟨⟩⟩
    fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliChain, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨s, ⟨⟩⟩ ⟨t, ⟨⟩⟩ h
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl h | skip
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliChain, Matrix.mul_apply, Fin.sum_univ_two]

/-- The modes of the Pauli chain, computed: with `ω = χ 1 = e^{iq}`,
`a_q = (σˣ + ω⁻¹ σʸ + ω⁻² σᶻ) / √6 = (σˣ + ω² σʸ + ω σᶻ) / √6`. -/
theorem momentumMode_pauliChain (χ : AddChar (ZMod 3) ℂ) :
    momentumMode pauliChain χ () =
      ((√6 : ℝ) : ℂ)⁻¹ •
        !![χ 1, 1 - I * χ 1 ^ 2; 1 + I * χ 1 ^ 2, -χ 1] := by
  have h6 : (2 : ℝ) * (Fintype.card (ZMod 3) : ℝ) = 6 := by
    rw [ZMod.card]; norm_num
  have h0 : χ (-0) = 1 := by simp
  have h1 : χ (-1) = χ 1 ^ 2 := by
    rw [show (-1 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul, sq]
  have h2 : χ (-2) = χ 1 := by
    rw [show (-2 : ZMod 3) = 1 by decide]
  simp only [momentumMode, h6]
  congr 1
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliChain] <;> ring

/-- The mode of the Pauli chain at zero momentum is `(σˣ + σʸ + σᶻ) / √6`. -/
theorem momentumMode_pauliChain_one :
    momentumMode pauliChain 1 () = ((√6 : ℝ) : ℂ)⁻¹ • !![1, 1 - I; 1 + I, -1] := by
  rw [momentumMode_pauliChain]
  simp

/-- The Pauli chain obeys `a_q a_q† + a_q† a_q = 1` at each of its three momenta. -/
theorem momentumMode_pauliChain_anticomm (χ : AddChar (ZMod 3) ℂ) :
    momentumMode pauliChain χ () * star (momentumMode pauliChain χ ()) +
      star (momentumMode pauliChain χ ()) * momentumMode pauliChain χ () = 1 := by
  simpa using momentumMode_anticomm pauliChain isMajoranaFamily_pauliChain χ χ () ()

/-- The square of `σˣ + b σʸ + c σᶻ` is the scalar `1 + b² + c²`. -/
lemma pauliCombination_mul_self (b c : ℂ) :
    (!![c, 1 - I * b; 1 + I * b, -c] : Matrix (Fin 2) (Fin 2) ℂ) * !![c, 1 - I * b; 1 + I * b, -c] =
      (1 + b ^ 2 + c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI : I * I = -1 := I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination (-(b ^ 2)) * hI | linear_combination (b ^ 2) * hI | ring

/-- At a non-zero momentum the mode of the Pauli chain squares to `0`, as an annihilation operator
does: `1 + ω + ω² = 0` for `ω = e^{iq} ≠ 1`. -/
theorem momentumMode_pauliChain_mul_self (χ : AddChar (ZMod 3) ℂ) (hχ : χ 1 ≠ 1) :
    momentumMode pauliChain χ () * momentumMode pauliChain χ () = 0 := by
  have h3 : χ 1 ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (3 • (1 : ZMod 3)) = 0 by decide, AddChar.map_zero_eq_one]
  have hsum : 1 + (χ 1 ^ 2) ^ 2 + χ 1 ^ 2 = 0 := by
    have hf : (χ 1 - 1) * (1 + (χ 1 ^ 2) ^ 2 + χ 1 ^ 2) = 0 := by
      linear_combination (χ 1 ^ 2 - χ 1 + 1) * h3
    exact (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 hχ)
  rw [momentumMode_pauliChain, smul_mul_smul_comm, pauliCombination_mul_self, hsum, zero_smul,
    smul_zero]

/-- The momentum `q = 2π/3` of the three-cell ring, `χ s = e^{2πis/3}`, is not zero, so its mode
squares to `0`. -/
theorem momentumMode_pauliChain_stdAddChar_mul_self :
    momentumMode pauliChain ZMod.stdAddChar () * momentumMode pauliChain ZMod.stdAddChar () = 0 :=
  momentumMode_pauliChain_mul_self _ fun h =>
    absurd (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)) (by decide)

/-- At zero momentum the square of the mode of the Pauli chain is `1/2`, not `0`: there
`a_0 = a_0†` is a Majorana operator divided by `√2`. -/
theorem momentumMode_pauliChain_one_mul_self :
    momentumMode pauliChain 1 () * momentumMode pauliChain 1 () =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h6 : ((√6 : ℝ) : ℂ)⁻¹ * ((√6 : ℝ) : ℂ)⁻¹ = 1 / 6 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [momentumMode_pauliChain, smul_mul_smul_comm, pauliCombination_mul_self, h6, smul_smul]
  simp only [AddChar.one_apply]
  norm_num

/-! ### The honeycomb matrix in a magnetic field

Eqs. (48)–(53): the Majorana matrix `A = 2J(nearest neighbours) + 2κ(next-nearest neighbours)` on
the cells `ℤ²` with two position types, its Bloch matrix `i Ã(q)`, the projector `P̃(q)` and the
unit vector `m(q)`. A momentum `q` enters through `θ = ((q, n₁), (q, n₂))`. -/

section HoneycombField

open HoneycombLattice

/-- The `2 × 2` block `(A_{0λ,dµ})_{λµ}` of the honeycomb Majorana matrix at the cell displacement
`d = d₁ n₁ + d₂ n₂`: an even site is joined by `2J` to the odd sites of the cells `0`, `n₁`, `n₂`,
and each site is joined by `∓2κ` (even sites) or `±2κ` (odd sites) to the sites of its own type in
the cells `±n₁`, `∓n₂`, `±(n₂ - n₁)`; all other blocks vanish. -/
def honeycombBlock (J κ : ℝ) (d : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if d = (0, 0) then !![0, 2 * J; -(2 * J), 0]
  else if d = (1, 0) then !![-(2 * κ), 2 * J; 0, 2 * κ]
  else if d = (-1, 0) then !![2 * κ, 0; -(2 * J), -(2 * κ)]
  else if d = (0, 1) then !![2 * κ, 2 * J; 0, -(2 * κ)]
  else if d = (0, -1) then !![-(2 * κ), 0; -(2 * J), 2 * κ]
  else if d = (-1, 1) then !![-(2 * κ), 0; 0, 2 * κ]
  else if d = (1, -1) then !![2 * κ, 0; 0, -(2 * κ)]
  else 0

/-- The honeycomb Majorana matrix of Eq. (48) with equal couplings `J` and field term `κ`, on the
cells `ℤ²` and the two position types: `A_{sλ,tµ}` is the block at the displacement `t - s`. -/
def honeycombMatrix (J κ : ℝ) : Matrix ((ℤ × ℤ) × Fin 2) ((ℤ × ℤ) × Fin 2) ℝ :=
  of fun p q => honeycombBlock J κ (q.1 - p.1) p.2 q.2

/-- The momentum with `(q, n₁) = θ₁` and `(q, n₂) = θ₂` as a character of the cells `ℤ²`:
`t ↦ e^{i(θ₁ t₁ + θ₂ t₂)}`. -/
def torusChar (θ : ℝ × ℝ) : AddChar (ℤ × ℤ) ℂ where
  toFun t := exp (I * (θ.1 * t.1 + θ.2 * t.2))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [Prod.fst_add, Prod.snd_add]
    ring

/-- `f(q) = 2J (e^{i(q, n₁)} + e^{i(q, n₂)} + 1)` of Eq. (49), at `θ = ((q, n₁), (q, n₂))`. -/
def honeycombF (J : ℝ) (θ : ℝ × ℝ) : ℂ := 2 * J * (exp (I * θ.1) + exp (I * θ.2) + 1)

/-- The positive branch `ε(q) = √(|f(q)|² + Δ(q)²)` of the spectrum of Eq. (49). -/
def honeycombEnergy (J κ : ℝ) (θ : ℝ × ℝ) : ℝ :=
  √(gapFunction κ θ ^ 2 + normSq (honeycombF J θ))

/-- The coordinates `((q, n₁), (q, n₂))` of a momentum `q = (q_x, q_y)` for the source's basis
`n₁ = (1/2, √3/2)`, `n₂ = (-1/2, √3/2)`. -/
def latticeAngles (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / 2 + √3 / 2 * q.2, -(q.1 / 2) + √3 / 2 * q.2)

lemma torusChar_apply (θ : ℝ × ℝ) (t : ℤ × ℤ) :
    torusChar θ t = exp (I * (θ.1 * t.1 + θ.2 * t.2)) := rfl

/-- The honeycomb matrix is translationally invariant. -/
theorem honeycombMatrix_isTranslationInvariant (J κ : ℝ) :
    (honeycombMatrix J κ).IsTranslationInvariant := by
  intro s t a b
  simp [honeycombMatrix]

lemma honeycombBlock_neg (J κ : ℝ) (d : ℤ × ℤ) :
    (honeycombBlock J κ (-d))ᵀ = -honeycombBlock J κ d := by
  obtain ⟨a, b⟩ := d
  by_cases h : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [honeycombBlock]
  · simp only [not_or, not_and] at h
    have h1 : honeycombBlock J κ (a, b) = 0 := by
      simp only [honeycombBlock, Prod.mk.injEq]
      repeat rw [if_neg (by omega)]
    have h2 : honeycombBlock J κ (-(a, b)) = 0 := by
      simp only [honeycombBlock, Prod.neg_mk, Prod.mk.injEq]
      repeat rw [if_neg (by omega)]
    rw [h1, h2]
    simp

/-- The honeycomb matrix is real skew-symmetric, as the matrix of a quadratic Majorana Hamiltonian
must be. -/
theorem honeycombMatrix_transpose (J κ : ℝ) : (honeycombMatrix J κ)ᵀ = -honeycombMatrix J κ := by
  ext p q
  have h := congrFun₂ (honeycombBlock_neg J κ (q.1 - p.1)) p.2 q.2
  simpa [honeycombMatrix, neg_sub] using h

/-- Eq. (49): the Bloch matrix of the honeycomb matrix in a field is
`i Ã(q) = [[Δ(q), i f(q)], [-i f(q)*, -Δ(q)]]`, with `Δ(q)` the gap function of the module. -/
theorem I_smul_blochTransform_honeycombMatrix (J κ : ℝ) (θ : ℝ × ℝ) :
    I • blochTransform (honeycombMatrix J κ) (torusChar θ) =
      !![(gapFunction κ θ : ℂ), I * honeycombF J θ;
        -I * (starRingEnd ℂ) (honeycombF J θ), -(gapFunction κ θ : ℂ)] := by
  have hsum : ∀ a b : Fin 2, blochTransform (honeycombMatrix J κ) (torusChar θ) a b =
      ∑ t ∈ ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)} : Finset (ℤ × ℤ)),
        torusChar θ t * (honeycombBlock J κ t a b : ℂ) := by
    intro a b
    simp only [blochTransform, honeycombMatrix, of_apply, sub_zero]
    refine tsum_eq_sum fun t ht => ?_
    obtain ⟨x, y⟩ := t
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at ht
    have h0 : honeycombBlock J κ (x, y) = 0 := by
      simp only [honeycombBlock, Prod.mk.injEq]
      repeat rw [if_neg (by omega)]
    simp [h0]
  ext a b
  rw [Matrix.smul_apply, hsum]
  fin_cases a <;> fin_cases b
  · simp [honeycombBlock, torusChar_apply, Finset.sum_insert]
    simp only [gapFunction]
    push_cast
    simp only [Complex.sin]
    ring_nf
  · simp [honeycombBlock, torusChar_apply, Finset.sum_insert]
    simp only [honeycombF]
    ring
  · have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [honeycombBlock, torusChar_apply, Finset.sum_insert, honeycombF, ← Complex.exp_conj, h2]
    ring
  · simp [honeycombBlock, torusChar_apply, Finset.sum_insert]
    simp only [gapFunction]
    push_cast
    simp only [Complex.sin]
    ring_nf

lemma honeycombBloch_eq (Δ : ℝ) (f : ℂ) :
    !![(Δ : ℂ), I * f; -I * (starRingEnd ℂ) f, -(Δ : ℂ)] =
      !![(Δ : ℂ), I * f; (starRingEnd ℂ) (I * f), -(Δ : ℂ)] := by
  simp

/-- With couplings `J ≠ 0` and a field term `κ ≠ 0` the honeycomb spectrum is gapped at every
momentum: `f(q)` and `Δ(q)` never vanish together, since `f(q) = 0` forces `Δ(q) = ±6√3 κ`. -/
theorem honeycomb_gapped {J κ : ℝ} (hJ : J ≠ 0) (hκ : κ ≠ 0) (θ : ℝ × ℝ) :
    gapFunction κ θ ≠ 0 ∨ honeycombF J θ ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨hΔ, hf⟩ := h
  have hJ' : (2 * (J : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hJ)
  have h0 : exp (I * θ.1) + exp (I * θ.2) + 1 = 0 := (mul_eq_zero.mp hf).resolve_left hJ'
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  rw [mul_comm I, mul_comm I] at hre him
  simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    add_zero] at hre him
  have e1 := Real.sin_sq_add_cos_sq θ.1
  have e2 := Real.sin_sq_add_cos_sq θ.2
  have hc1 : Real.cos θ.1 = -(1 / 2) := by
    linear_combination (1 / 2) * hre - (1 / 2) * ((Real.sin θ.2 - Real.sin θ.1) * him +
      (Real.cos θ.2 - Real.cos θ.1) * hre - (e2 - e1))
  have hs2 : Real.sin θ.2 = -Real.sin θ.1 := by linarith
  have hc2 : Real.cos θ.2 = -(1 / 2) := by linarith
  have hΔ' : gapFunction κ θ = 12 * κ * Real.sin θ.1 := by
    simp only [gapFunction, Real.sin_neg, Real.sin_sub, hs2, hc1, hc2]
    ring
  rw [hΔ'] at hΔ
  have hs1 : Real.sin θ.1 = 0 := by
    rcases mul_eq_zero.mp hΔ with h | h
    · exact absurd ((mul_eq_zero.mp h).resolve_left (by norm_num)) hκ
    · exact h
  rw [hs1, hc1] at e1
  norm_num at e1

/-- The sign of a Hermitian matrix with `u² = ε²`, `ε > 0`, is `u / ε`. -/
lemma cfc_sign_of_sq_eq {m : Type*} [Fintype m] [DecidableEq m] (u : Matrix m m ℂ)
    (hsa : IsSelfAdjoint u) {ε : ℝ} (hε : 0 < ε) (hsq : u ^ 2 = (ε ^ 2) • (1 : Matrix m m ℂ)) :
    cfc Real.sign u = ε⁻¹ • u := by
  have h0 : cfc (fun x : ℝ => x ^ 2) u = cfc (fun _ : ℝ => ε ^ 2) u := by
    rw [cfc_pow_id u 2 hsa, cfc_const (ε ^ 2) u hsa, hsq, Algebra.algebraMap_eq_smul_one]
  have hspec : (spectrum ℝ u).EqOn Real.sign (fun x => ε⁻¹ * x) := by
    intro x hx
    have hx2 : x ^ 2 = ε ^ 2 := by simpa using (cfc_eq_cfc_iff_eqOn (ha := hsa)).mp h0 hx
    have : (x - ε) * (x + ε) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp this with h | h
    · obtain rfl : x = ε := by linarith
      simp [Real.sign_of_pos hε, hε.ne']
    · obtain rfl : x = -ε := by linarith
      simp [Real.sign_of_neg (neg_neg_of_pos hε), hε.ne']
  rw [cfc_congr hspec, cfc_const_mul ε⁻¹ (fun x : ℝ => x) u, cfc_id' ℝ u hsa]

/-- In the gapped case, `i Ã(q)` Hermitian and invertible, the Fourier component `P̃(q)` is the
spectral projector of `i Ã(q)` onto its negative eigenvalues, the occupied projector of the
module: `(1 - sgn x)/2` is `1` for `x < 0` and `0` for `x > 0`. -/
theorem fourierSpectralProjector_eq_occupiedProjector {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ)
    (hsa : IsSelfAdjoint (I • blochTransform A χ)) (hgap : IsUnit (I • blochTransform A χ)) :
    fourierSpectralProjector A χ = occupiedProjector (I • blochTransform A χ) := by
  set u := I • blochTransform A χ with hu
  have h0 : (0 : ℝ) ∉ spectrum ℝ u := by
    rw [spectrum.zero_notMem_iff]
    exact hgap
  have hspec : (spectrum ℝ u).EqOn (Set.indicator (Set.Iio (0 : ℝ)) (1 : ℝ → ℝ))
      fun x : ℝ => (1 / 2 : ℝ) * (1 - Real.sign x) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    rcases lt_or_gt_of_ne hx0 with h | h
    · simp [Real.sign_of_neg h, h]
      norm_num
    · simp [Real.sign_of_pos h, not_lt.mpr h.le]
  have hcont : ContinuousOn Real.sign (spectrum ℝ u) := u.finite_real_spectrum.continuousOn _
  have hone : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (spectrum ℝ u) := continuousOn_const
  rw [occupiedProjector, cfc_congr hspec,
    cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ => 1 - Real.sign x) u (hone.sub hcont),
    cfc_sub (fun _ : ℝ => (1 : ℝ)) Real.sign u hone hcont, cfc_const_one ℝ u hsa,
    fourierSpectralProjector, ← hu]
  ext i j
  simp

lemma isSelfAdjoint_traceless (z : ℝ) (w : ℂ) :
    IsSelfAdjoint !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)] := by
  rw [IsSelfAdjoint, star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma isUnit_traceless (z : ℝ) (w : ℂ) (hgap : z ≠ 0 ∨ w ≠ 0) :
    IsUnit !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)] := by
  have hpos : 0 < z ^ 2 + normSq w := by
    rcases hgap with h | h
    · have := normSq_nonneg w
      positivity
    · have := normSq_pos.mpr h
      positivity
  have hdet : (z : ℂ) * -(z : ℂ) - w * (starRingEnd ℂ) w = -((z ^ 2 + normSq w : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    push_cast
    ring
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero, hdet, neg_ne_zero]
  exact_mod_cast hpos.ne'

/-- Two bands with a gap, not flat: if `i Ã(q) = [[z, w], [w*, -z]]` with `z` real and
`(z, w) ≠ 0`, then `P̃(q) = (1 - i Ã(q)/ε)/2` for `ε = √(z² + |w|²)`: the sign function divides
`i Ã(q)` by the positive energy `ε`, which varies with the momentum. -/
theorem fourierSpectralProjector_of_traceless (A : Matrix (G × Fin 2) (G × Fin 2) ℝ)
    (χ : AddChar G ℂ) (z : ℝ) (w : ℂ)
    (hA : I • blochTransform A χ = !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)])
    (hgap : z ≠ 0 ∨ w ≠ 0) :
    fourierSpectralProjector A χ =
      (1 / 2 : ℂ) • (1 - (√(z ^ 2 + normSq w))⁻¹ •
        !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)]) := by
  have hpos : 0 < z ^ 2 + normSq w := by
    rcases hgap with h | h
    · have := normSq_nonneg w
      positivity
    · have := normSq_pos.mpr h
      positivity
  have hsa := isSelfAdjoint_traceless z w
  have hsq : !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)] ^ 2 =
      (√(z ^ 2 + normSq w) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Real.sq_sqrt hpos.le, sq]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [mul_apply, Fin.sum_univ_two]
      linear_combination Complex.mul_conj w
    · simp [mul_apply, Fin.sum_univ_two]
      ring
    · simp [mul_apply, Fin.sum_univ_two]
      ring
    · simp [mul_apply, Fin.sum_univ_two]
      linear_combination Complex.mul_conj w
  rw [fourierSpectralProjector, hA, cfc_sign_of_sq_eq _ hsa (Real.sqrt_pos.mpr hpos) hsq]

/-- In the same gapped two-band case `P̃(q)` has trace `1`: it projects onto one of the two
modes. -/
theorem trace_fourierSpectralProjector_of_traceless (A : Matrix (G × Fin 2) (G × Fin 2) ℝ)
    (χ : AddChar G ℂ) (z : ℝ) (w : ℂ)
    (hA : I • blochTransform A χ = !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)])
    (hgap : z ≠ 0 ∨ w ≠ 0) : (fourierSpectralProjector A χ).trace = 1 := by
  rw [fourierSpectralProjector_of_traceless A χ z w hA hgap]
  simp [trace_fin_two]

/-- In the same gapped two-band case the Bloch vector of `P̃(q)` is
`m(q) = (-Re w, Im w, -z)/ε`. -/
theorem blochVector_fourierSpectralProjector_of_traceless
    (A : Matrix (G × Fin 2) (G × Fin 2) ℝ) (χ : AddChar G ℂ) (z : ℝ) (w : ℂ)
    (hA : I • blochTransform A χ = !![(z : ℂ), w; (starRingEnd ℂ) w, -(z : ℂ)])
    (hgap : z ≠ 0 ∨ w ≠ 0) :
    blochVector (fourierSpectralProjector A χ) =
      (√(z ^ 2 + normSq w))⁻¹ • ![-w.re, w.im, -z] := by
  rw [fourierSpectralProjector_of_traceless A χ z w hA hgap]
  funext k
  fin_cases k <;> simp [blochVector, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma honeycombEnergy_eq (J κ : ℝ) (θ : ℝ × ℝ) :
    honeycombEnergy J κ θ = √(gapFunction κ θ ^ 2 + normSq (I * honeycombF J θ)) := by
  simp [honeycombEnergy]

/-- Eq. (52) for the honeycomb matrix in a field: wherever the spectrum is gapped,
`P̃(q) = (1 - i Ã(q)/ε(q))/2` with `i Ã(q)` the matrix of Eq. (49). -/
theorem fourierSpectralProjector_honeycombMatrix (J κ : ℝ) (θ : ℝ × ℝ)
    (hgap : gapFunction κ θ ≠ 0 ∨ honeycombF J θ ≠ 0) :
    fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ) =
      (1 / 2 : ℂ) • (1 - (honeycombEnergy J κ θ)⁻¹ •
        !![(gapFunction κ θ : ℂ), I * honeycombF J θ;
          -I * (starRingEnd ℂ) (honeycombF J θ), -(gapFunction κ θ : ℂ)]) := by
  have hgap' : gapFunction κ θ ≠ 0 ∨ I * honeycombF J θ ≠ 0 :=
    hgap.imp_right (mul_ne_zero I_ne_zero)
  rw [fourierSpectralProjector_of_traceless _ _ _ _
    ((I_smul_blochTransform_honeycombMatrix J κ θ).trans (honeycombBloch_eq _ _)) hgap', ← honeycombEnergy_eq]
  simp

/-- For the honeycomb matrix with `J ≠ 0` in a field `κ ≠ 0`, `P̃(q)` has trace `1` at every
momentum `q`. -/
theorem trace_fourierSpectralProjector_honeycombMatrix {J κ : ℝ} (hJ : J ≠ 0) (hκ : κ ≠ 0)
    (θ : ℝ × ℝ) : (fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ)).trace = 1 :=
  trace_fourierSpectralProjector_of_traceless _ _ _ _
    ((I_smul_blochTransform_honeycombMatrix J κ θ).trans (honeycombBloch_eq _ _))
    ((honeycomb_gapped hJ hκ θ).imp_right (mul_ne_zero I_ne_zero))

/-- The vector `m(q)` of Eq. (52) for the honeycomb matrix:
`m(q) = (Im f(q), Re f(q), -Δ(q))/ε(q)`. Where `f(q) = Δ(q) = 0` both sides are `0`. -/
theorem blochVector_honeycombMatrix (J κ : ℝ) (θ : ℝ × ℝ) :
    blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ)) =
      (honeycombEnergy J κ θ)⁻¹ •
        ![(honeycombF J θ).im, (honeycombF J θ).re, -gapFunction κ θ] := by
  by_cases hgap : gapFunction κ θ ≠ 0 ∨ honeycombF J θ ≠ 0
  · rw [blochVector_fourierSpectralProjector_of_traceless _ _ _ _
      ((I_smul_blochTransform_honeycombMatrix J κ θ).trans (honeycombBloch_eq _ _)) (hgap.imp_right (mul_ne_zero I_ne_zero)),
      ← honeycombEnergy_eq]
    simp
  · simp only [not_or, not_not] at hgap
    obtain ⟨hΔ, hf⟩ := hgap
    have h0 : I • blochTransform (honeycombMatrix J κ) (torusChar θ) = 0 := by
      rw [I_smul_blochTransform_honeycombMatrix, hΔ, hf]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hspec : (spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)).EqOn Real.sign 0 := by
      intro x hx
      rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
      subst hx; simp
    rw [fourierSpectralProjector, h0, cfc_congr hspec, cfc_zero, sub_zero, hΔ, hf]
    funext k
    fin_cases k <;> simp [blochVector, trace_fin_two]

/-- For the honeycomb matrix with `J ≠ 0` in a field `κ ≠ 0`, `m(q)` is a unit vector at every
momentum: `m` maps the torus to the unit sphere. -/
theorem sum_sq_blochVector_honeycombMatrix {J κ : ℝ} (hJ : J ≠ 0) (hκ : κ ≠ 0) (θ : ℝ × ℝ) :
    ∑ k, blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ)) k ^ 2 = 1 := by
  have hpos : 0 < gapFunction κ θ ^ 2 + normSq (honeycombF J θ) := by
    rcases honeycomb_gapped hJ hκ θ with h | h
    · have := normSq_nonneg (honeycombF J θ)
      positivity
    · have := normSq_pos.mpr h
      positivity
  have hε0 : honeycombEnergy J κ θ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hε : honeycombEnergy J κ θ ^ 2 =
      gapFunction κ θ ^ 2 + ((honeycombF J θ).re ^ 2 + (honeycombF J θ).im ^ 2) := by
    rw [honeycombEnergy, Real.sq_sqrt hpos.le, Complex.normSq_apply]
    ring
  rw [blochVector_honeycombMatrix]
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp
  rw [hε]
  ring

/-- Eq. (52), second equality, for the honeycomb matrix with `J ≠ 0` in a field `κ ≠ 0`: at every
momentum `P̃(q) = (1 + m_x σˣ + m_y σʸ + m_z σᶻ)/2` with `m = blochVector P̃(q)`. -/
theorem fourierSpectralProjector_honeycombMatrix_eq_pauli {J κ : ℝ} (hJ : J ≠ 0) (hκ : κ ≠ 0)
    (θ : ℝ × ℝ) (m : Fin 3 → ℝ)
    (hm : m = blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ))) :
    fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ) =
      (1 / 2 : ℂ) • (1 + (m 0 : ℂ) • !![0, 1; 1, 0] + (m 1 : ℂ) • !![0, -I; I, 0] +
        (m 2 : ℂ) • !![1, 0; 0, -1]) := by
  subst hm
  rw [blochVector_honeycombMatrix, fourierSpectralProjector_honeycombMatrix J κ θ
    (honeycomb_gapped hJ hκ θ)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- For the honeycomb matrix with `J ≠ 0` in a field `κ ≠ 0`, `P̃(q)` is at every momentum the
occupied projector of `i Ã(q)`: it projects onto the mode of negative energy `-ε(q)`. -/
theorem fourierSpectralProjector_honeycombMatrix_eq_occupiedProjector {J κ : ℝ} (hJ : J ≠ 0)
    (hκ : κ ≠ 0) (θ : ℝ × ℝ) :
    fourierSpectralProjector (honeycombMatrix J κ) (torusChar θ) =
      occupiedProjector (I • blochTransform (honeycombMatrix J κ) (torusChar θ)) := by
  have hA := (I_smul_blochTransform_honeycombMatrix J κ θ).trans (honeycombBloch_eq _ _)
  have hgap : gapFunction κ θ ≠ 0 ∨ I * honeycombF J θ ≠ 0 :=
    (honeycomb_gapped hJ hκ θ).imp_right (mul_ne_zero I_ne_zero)
  exact fourierSpectralProjector_eq_occupiedProjector _ _ (hA ▸ isSelfAdjoint_traceless _ _)
    (hA ▸ isUnit_traceless _ _ hgap)

lemma exp_I_mul_diracPoint_fst :
    exp (I * (diracPoint.1 : ℂ)) = -(1 / 2) + (√3 / 2 : ℝ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [diracPoint, cos_two_pi_div_three, sin_two_pi_div_three]
  push_cast
  ring

lemma exp_I_mul_diracPoint_snd :
    exp (I * (diracPoint.2 : ℂ)) = -(1 / 2) - (√3 / 2 : ℝ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [diracPoint, cos_four_pi_div_three, sin_four_pi_div_three]
  push_cast
  ring

lemma exp_I_mul_neg_diracPoint_fst :
    exp (I * ((-diracPoint).1 : ℂ)) = -(1 / 2) - (√3 / 2 : ℝ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Prod.fst_neg, Real.cos_neg, Real.sin_neg, diracPoint, cos_two_pi_div_three,
    sin_two_pi_div_three]
  push_cast
  ring

lemma exp_I_mul_neg_diracPoint_snd :
    exp (I * ((-diracPoint).2 : ℂ)) = -(1 / 2) + (√3 / 2 : ℝ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Prod.snd_neg, Real.cos_neg, Real.sin_neg, diracPoint, cos_four_pi_div_three,
    sin_four_pi_div_three]
  push_cast
  ring

/-- `f` vanishes at the two former Dirac points `±q*`. -/
theorem honeycombF_diracPoint (J : ℝ) :
    honeycombF J diracPoint = 0 ∧ honeycombF J (-diracPoint) = 0 := by
  constructor
  · rw [honeycombF, exp_I_mul_diracPoint_fst, exp_I_mul_diracPoint_snd]
    ring
  · rw [honeycombF, exp_I_mul_neg_diracPoint_fst, exp_I_mul_neg_diracPoint_snd]
    ring

/-- Eq. (53) at `δq = 0`: in a field `κ ≠ 0` the vector `m` points to a pole at the former Dirac
points, `m(q*) = (0, 0, -sgn κ)` and `m(-q*) = (0, 0, sgn κ)`; here `sgn κ = sgn Δ`, as
`Δ = 6√3 κ`. -/
theorem blochVector_honeycombMatrix_diracPoint (J : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar diracPoint)) =
        ![0, 0, -Real.sign κ] ∧
      blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar (-diracPoint))) =
        ![0, 0, Real.sign κ] := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 6 * √3 * κ := ⟨_, rfl⟩
  have hΔ : gapFunction κ diracPoint = c := hc ▸ gapParameter_eq κ
  have hΔ' : gapFunction κ (-diracPoint) = -c := by rw [gapFunction_neg, hΔ]
  have key : |c|⁻¹ * c = Real.sign κ := by
    have h3 : (0 : ℝ) < 6 * √3 := by positivity
    rcases lt_or_gt_of_ne hκ with h | h
    · have hneg : c < 0 := hc ▸ mul_neg_of_pos_of_neg h3 h
      rw [abs_of_neg hneg, Real.sign_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
    · have hpos : 0 < c := hc ▸ mul_pos h3 h
      rw [abs_of_pos hpos, Real.sign_of_pos h, inv_mul_cancel₀ hpos.ne']
  constructor
  · rw [blochVector_honeycombMatrix, honeycombEnergy, (honeycombF_diracPoint J).1, hΔ, map_zero,
      add_zero, Real.sqrt_sq_eq_abs]
    funext i
    fin_cases i <;> simp [key]
  · rw [blochVector_honeycombMatrix, honeycombEnergy, (honeycombF_diracPoint J).2, hΔ', map_zero,
      add_zero, Real.sqrt_sq_eq_abs, abs_neg]
    funext i
    fin_cases i <;> simp [key]

/-- Without a field (`κ = 0`) the spectrum is gapless at the Dirac point, `i Ã(q*) = 0`, and
`m(q*) = 0` is not a unit vector: the gap is needed for `m` to take values in the sphere. -/
theorem blochVector_honeycombMatrix_gapless (J : ℝ) :
    blochVector (fourierSpectralProjector (honeycombMatrix J 0) (torusChar diracPoint)) = 0 := by
  rw [blochVector_honeycombMatrix, (honeycombF_diracPoint J).1]
  funext i
  fin_cases i <;> simp [gapFunction]

/-- Away from the Dirac points `m` need not point to a pole: at `q = 0` and `J > 0`, where
`f = 6J` and `Δ(0) = 0`, it is the equatorial vector `(0, 1, 0)`. -/
theorem blochVector_honeycombMatrix_zero {J : ℝ} (hJ : 0 < J) (κ : ℝ) :
    blochVector (fourierSpectralProjector (honeycombMatrix J κ) (torusChar 0)) = ![0, 1, 0] := by
  have hf : honeycombF J 0 = ((6 * J : ℝ) : ℂ) := by
    simp [honeycombF]
    ring
  have hΔ : gapFunction κ 0 = 0 := by simp [gapFunction]
  have hε : honeycombEnergy J κ 0 = 6 * J := by
    rw [honeycombEnergy, hf, hΔ, Complex.normSq_ofReal, ← sq, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by positivity)]
  rw [blochVector_honeycombMatrix, hε, hf, hΔ]
  funext i
  fin_cases i <;> simp
  field_simp

section DiracCone

open Filter Topology

lemma gapFunction_mul (s k : ℝ) (θ : ℝ × ℝ) : gapFunction (s * k) θ = s * gapFunction k θ := by
  simp only [gapFunction]
  ring

lemma hasDerivAt_honeycombF (J : ℝ) (θ δ : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => honeycombF J (θ + s • δ))
      (2 * J * (I * δ.1 * exp (I * θ.1) + I * δ.2 * exp (I * θ.2))) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((θ.1 + s * δ.1 : ℝ) : ℂ)) ((1 * δ.1 : ℝ) : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const δ.1).const_add θ.1).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((θ.2 + s * δ.2 : ℝ) : ℂ)) ((1 * δ.2 : ℝ) : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const δ.2).const_add θ.2).ofReal_comp
  have h : HasDerivAt (fun s : ℝ => 2 * (J : ℂ) * (exp (I * ((θ.1 + s * δ.1 : ℝ) : ℂ)) +
      exp (I * ((θ.2 + s * δ.2 : ℝ) : ℂ)) + 1))
      (2 * (J : ℂ) * (exp (I * ((θ.1 + 0 * δ.1 : ℝ) : ℂ)) * (I * ((1 * δ.1 : ℝ) : ℂ)) +
        exp (I * ((θ.2 + 0 * δ.2 : ℝ) : ℂ)) * (I * ((1 * δ.2 : ℝ) : ℂ)))) 0 :=
    ((((h1.const_mul I).cexp).add ((h2.const_mul I).cexp)).add_const 1).const_mul (2 * (J : ℂ))
  refine HasDerivAt.congr_deriv (f := fun s : ℝ => honeycombF J (θ + s • δ)) h ?_
  simp only [zero_mul, add_zero, one_mul]
  ring

/-- The scaling limit at a zero `θ` of `f`: move the momentum to `θ + s δ` and shrink the field to
`s k`. As `s → 0⁺` the vector `(Im f, Re f, -Δ)/ε` converges to
`(Im F, Re F, -Δ_k(θ))/√(Δ_k(θ)² + |F|²)`, where `F` is the derivative of `f` along `δ`, provided
this limit is not `0/0`. -/
lemma tendsto_honeycombVector_of_hasDerivAt (J k : ℝ) (θ δ : ℝ × ℝ) (F : ℂ)
    (hf : honeycombF J θ = 0) (hF : HasDerivAt (fun s : ℝ => honeycombF J (θ + s • δ)) F 0)
    (h0 : gapFunction k θ ≠ 0 ∨ F ≠ 0) :
    Tendsto (fun s : ℝ => (honeycombEnergy J (s * k) (θ + s • δ))⁻¹ •
        ![(honeycombF J (θ + s • δ)).im, (honeycombF J (θ + s • δ)).re,
          -gapFunction (s * k) (θ + s • δ)])
      (𝓝[>] 0) (𝓝 ((√(gapFunction k θ ^ 2 + normSq F))⁻¹ • ![F.im, F.re, -gapFunction k θ])) := by
  have hpos : 0 < gapFunction k θ ^ 2 + normSq F := by
    rcases h0 with h | h
    · have := normSq_nonneg F
      positivity
    · have := normSq_pos.mpr h
      positivity
  have hslope : Tendsto (fun s : ℝ => s⁻¹ • honeycombF J (θ + s • δ)) (𝓝[>] 0) (𝓝 F) := by
    have h := hF.tendsto_slope_zero_right
    simpa [hf] using h
  have hD : Tendsto (fun s : ℝ => gapFunction k (θ + s • δ)) (𝓝[>] 0) (𝓝 (gapFunction k θ)) := by
    have hc : Continuous fun s : ℝ => gapFunction k (θ + s • δ) := by
      unfold gapFunction
      fun_prop
    have h := hc.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hinv : Tendsto (fun s : ℝ => (√(gapFunction k (θ + s • δ) ^ 2 +
      normSq (s⁻¹ • honeycombF J (θ + s • δ))))⁻¹) (𝓝[>] 0)
      (𝓝 (√(gapFunction k θ ^ 2 + normSq F))⁻¹) :=
    (((hD.pow 2).add ((Complex.continuous_normSq.tendsto _).comp hslope)).sqrt).inv₀
      (Real.sqrt_pos.mpr hpos).ne'
  have hvec : Tendsto (fun s : ℝ => ![(s⁻¹ • honeycombF J (θ + s • δ)).im,
      (s⁻¹ • honeycombF J (θ + s • δ)).re, -gapFunction k (θ + s • δ)]) (𝓝[>] 0)
      (𝓝 ![F.im, F.re, -gapFunction k θ]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact (Complex.continuous_im.tendsto _).comp hslope
    · exact (Complex.continuous_re.tendsto _).comp hslope
    · exact hD.neg
  refine (hinv.smul hvec).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  have hns : normSq (s⁻¹ • honeycombF J (θ + s • δ)) =
      (s⁻¹) ^ 2 * normSq (honeycombF J (θ + s • δ)) := by
    rw [Complex.real_smul, map_mul, Complex.normSq_ofReal]
    ring
  have hE : honeycombEnergy J (s * k) (θ + s • δ) =
      s * √(gapFunction k (θ + s • δ) ^ 2 + normSq (s⁻¹ • honeycombF J (θ + s • δ))) := by
    rw [honeycombEnergy, gapFunction_mul, hns]
    have h : (s * gapFunction k (θ + s • δ)) ^ 2 + normSq (honeycombF J (θ + s • δ)) =
        s ^ 2 * (gapFunction k (θ + s • δ) ^ 2 +
          (s⁻¹) ^ 2 * normSq (honeycombF J (θ + s • δ))) := by
      field_simp
    rw [h, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
  rw [hE, gapFunction_mul]
  funext i
  fin_cases i <;> simp <;> field_simp

/-- The same limit when `f` has the conic form `F = √3 J (a + i b)` to first order and the gap
function is `Δ` at `θ`: for `J > 0` it is `(b, a, -Δ/(√3 J))/√(a² + b² + Δ²/(3J²))`. -/
lemma tendsto_honeycombVector_cone {J : ℝ} (hJ : 0 < J) (k : ℝ) (θ δ : ℝ × ℝ)
    (Δ a b : ℝ) (hf : honeycombF J θ = 0) (hΔ : gapFunction k θ = Δ)
    (hF : HasDerivAt (fun s : ℝ => honeycombF J (θ + s • δ))
      (((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I) 0)
    (h0 : Δ ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun s : ℝ => (honeycombEnergy J (s * k) (θ + s • δ))⁻¹ •
        ![(honeycombF J (θ + s • δ)).im, (honeycombF J (θ + s • δ)).re,
          -gapFunction (s * k) (θ + s • δ)])
      (𝓝[>] 0)
      (𝓝 ((√(a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)))⁻¹ • ![b, a, -(Δ / (√3 * J))])) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 < √3 * J := mul_pos h3 hJ
  have hX : 0 < a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2) := by
    rcases h0 with h | h | h
    · have : 0 < Δ ^ 2 / (3 * J ^ 2) := by positivity
      positivity
    · have : 0 < a ^ 2 := by positivity
      positivity
    · have : 0 < b ^ 2 := by positivity
      positivity
  have hsq : Δ ^ 2 + normSq (((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I) =
      (√3 * J) ^ 2 * (a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)) := by
    rw [Complex.normSq_add_mul_I]
    calc Δ ^ 2 + ((√3 * J * a) ^ 2 + (√3 * J * b) ^ 2)
        = √3 ^ 2 * J ^ 2 * (a ^ 2 + b ^ 2) + Δ ^ 2 := by ring
      _ = 3 * J ^ 2 * (a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)) := by
        rw [h33]
        field_simp
      _ = (√3 * J) ^ 2 * (a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)) := by rw [mul_pow, h33]
  have hF0 : gapFunction k θ ≠ 0 ∨
      ((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I ≠ 0 := by
    rcases h0 with h | h | h
    · exact Or.inl (hΔ ▸ h)
    · refine Or.inr fun h' => h ?_
      have := congrArg Complex.re h'
      simpa [hc.ne'] using this
    · refine Or.inr fun h' => h ?_
      have := congrArg Complex.im h'
      simpa [hc.ne'] using this
  have hgen := tendsto_honeycombVector_of_hasDerivAt J k θ δ _ hf hF hF0
  have hR : √(a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have hlim : (√(gapFunction k θ ^ 2 +
      normSq (((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I)))⁻¹ •
        ![(((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I).im,
          (((√3 * J * a : ℝ) : ℂ) + ((√3 * J * b : ℝ) : ℂ) * I).re, -gapFunction k θ] =
      (√(a ^ 2 + b ^ 2 + Δ ^ 2 / (3 * J ^ 2)))⁻¹ • ![b, a, -(Δ / (√3 * J))] := by
    rw [hΔ, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    funext i
    fin_cases i <;> simp <;> field_simp
  rw [hlim] at hgen
  exact hgen

/-- Eq. (53) near `q*`, as a scaling limit. Take the momentum `q* + s (x, y)` and the field term
`s k`, so that the gap parameter is `s Δ` with `Δ = 6√3 k`. The right-hand side of Eq. (53),
`(-δq_y, -δq_x, -Δ/(√3 J))/√(δq_x² + δq_y² + Δ²/(3J²))`, does not change when `δq` and `Δ` are
scaled together, and `m` converges to it as `s → 0⁺`. -/
theorem tendsto_blochVector_honeycombMatrix_diracPoint {J : ℝ} (hJ : 0 < J) (k x y : ℝ)
    (h0 : k ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) :
    Tendsto (fun s : ℝ => blochVector (fourierSpectralProjector (honeycombMatrix J (s * k))
        (torusChar (diracPoint + s • latticeAngles (x, y)))))
      (𝓝[>] 0)
      (𝓝 ((√(x ^ 2 + y ^ 2 + gapParameter k ^ 2 / (3 * J ^ 2)))⁻¹ •
        ![-y, -x, -(gapParameter k / (√3 * J))])) := by
  have hF := hasDerivAt_honeycombF J diracPoint (latticeAngles (x, y))
  rw [exp_I_mul_diracPoint_fst, exp_I_mul_diracPoint_snd] at hF
  have hval : 2 * (J : ℂ) * (I * ((latticeAngles (x, y)).1 : ℂ) *
        (-(1 / 2) + ((√3 / 2 : ℝ) : ℂ) * I) +
      I * ((latticeAngles (x, y)).2 : ℂ) * (-(1 / 2) - ((√3 / 2 : ℝ) : ℂ) * I)) =
      ((√3 * J * -x : ℝ) : ℂ) + ((√3 * J * -y : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [latticeAngles]
      ring
    · simp [latticeAngles]
      ring
  rw [hval] at hF
  have hk : gapParameter k ≠ 0 ∨ -x ≠ 0 ∨ -y ≠ 0 :=
    h0.imp (fun h => (gapParameter_eq_zero_iff k).not.mpr h)
      (Or.imp neg_ne_zero.mpr neg_ne_zero.mpr)
  have h := tendsto_honeycombVector_cone hJ k diracPoint (latticeAngles (x, y))
    (gapParameter k) (-x) (-y) (honeycombF_diracPoint J).1 rfl hF hk
  rw [neg_sq, neg_sq] at h
  simpa only [blochVector_honeycombMatrix] using h

/-- Eq. (53) near `-q*`, as a scaling limit: for the momentum `-q* + s (x, y)` and the field term
`s k`, `m` converges as `s → 0⁺` to `(-δq_y, δq_x, Δ/(√3 J))/√(δq_x² + δq_y² + Δ²/(3J²))` at
`δq = (x, y)`, `Δ = 6√3 k`. -/
theorem tendsto_blochVector_honeycombMatrix_neg_diracPoint {J : ℝ} (hJ : 0 < J) (k x y : ℝ)
    (h0 : k ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) :
    Tendsto (fun s : ℝ => blochVector (fourierSpectralProjector (honeycombMatrix J (s * k))
        (torusChar (-diracPoint + s • latticeAngles (x, y)))))
      (𝓝[>] 0)
      (𝓝 ((√(x ^ 2 + y ^ 2 + gapParameter k ^ 2 / (3 * J ^ 2)))⁻¹ •
        ![-y, x, gapParameter k / (√3 * J)])) := by
  have hF := hasDerivAt_honeycombF J (-diracPoint) (latticeAngles (x, y))
  rw [exp_I_mul_neg_diracPoint_fst, exp_I_mul_neg_diracPoint_snd] at hF
  have hval : 2 * (J : ℂ) * (I * ((latticeAngles (x, y)).1 : ℂ) *
        (-(1 / 2) - ((√3 / 2 : ℝ) : ℂ) * I) +
      I * ((latticeAngles (x, y)).2 : ℂ) * (-(1 / 2) + ((√3 / 2 : ℝ) : ℂ) * I)) =
      ((√3 * J * x : ℝ) : ℂ) + ((√3 * J * -y : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [latticeAngles]
      ring
    · simp [latticeAngles]
      ring
  rw [hval] at hF
  have hk : -gapParameter k ≠ 0 ∨ x ≠ 0 ∨ -y ≠ 0 :=
    h0.imp (fun h => neg_ne_zero.mpr ((gapParameter_eq_zero_iff k).not.mpr h))
      (Or.imp_right neg_ne_zero.mpr)
  have h := tendsto_honeycombVector_cone hJ k (-diracPoint) (latticeAngles (x, y))
    (-gapParameter k) x (-y) (honeycombF_diracPoint J).2 (gapFunction_neg_diracPoint k) hF hk
  rw [neg_sq, neg_sq, neg_div, neg_neg] at h
  simpa only [blochVector_honeycombMatrix] using h

end DiracCone

end HoneycombField

/-- The Chern number of a Bogolyubov–Nambu Hamiltonian is the TKNN invariant of its matrix. -/
theorem bogoliubovNambuChernNumber_eq_tknnInvariant {m : Type*} [Fintype m] [DecidableEq m]
    (h Δ : ℝ × ℝ → Matrix m m ℂ) :
    bogoliubovNambuChernNumber h Δ = tknnInvariant (bogoliubovNambuMatrix h Δ) :=
  rfl

/-- A momentum-independent Hamiltonian has TKNN invariant `0`. -/
theorem tknnInvariant_const {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℂ) :
    tknnInvariant (fun _ : ℝ × ℝ => H) = 0 :=
  occupiedChern_const H

/-- The hemisphere family has TKNN invariant `1`. -/
theorem tknnInvariant_hemisphere : tknnInvariant hemisphereHamiltonian = 1 :=
  occupiedChern_hemisphere

/-- A periodic smooth family on the torus has TKNN invariant `-2`. -/
theorem tknnInvariant_torus :
    tknnInvariant (bogoliubovNambuMatrix torusKinetic torusPairing) = -2 :=
  bogoliubovNambuChernNumber_torus.2.2.2.2

end HoneycombSpectrumSanity

end
