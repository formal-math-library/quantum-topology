/-
Colours of U(N) act on a chain through determinants of the one-variable kernel.
-/
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.ChainKernel
import Canon.Lemmas.ChernSimons.SinhVandermonde

/-!
# Chains coloured by `U(N)`

The colours of `U(N)` at a level are antisymmetric tuples of colours of `U(1)`, and the pairings
are determinants.  Summed over all tuples a product of two determinants is `N!` times the
determinant of the contraction (Cauchy–Binet), and the determinant of a kernel at the half sum of
the positive roots is, residue by residue, a product of sines.

## Main results

* `ChernSimons.sum_det_mul_det`: the formula of Cauchy and Binet over tuples.
* `ChernSimons.det_chainKernel`: the determinant of a kernel as a sum over residues.
* `ChernSimons.det_chainWave_centred`: the waves at the half sum of the roots.
* `ChernSimons.sum_tuples_twist_mul_det_chainKernel`: one step of a chain for `U(N)`.
-/

noncomputable section

open Finset Canon Matrix

namespace ChernSimons

variable {N : ℕ}

/-- **Cauchy–Binet over tuples.** -/
theorem sum_det_mul_det {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix (Fin N) ι R) (B : Matrix ι (Fin N) R) :
    ∑ c : Fin N → ι, (A.submatrix id c).det * (B.submatrix c id).det =
      (N.factorial : R) * (A * B).det := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin N),
      ∑ c : Fin N → ι, ((Equiv.Perm.sign σ : ℤ) : R) * (∏ j, A (σ j) (c j)) *
        (B.submatrix c id).det = (A * B).det := by
    intro σ
    simp only [det_apply' (B.submatrix _ _), mul_sum, submatrix_apply, id]
    rw [sum_comm, det_apply']
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    rw [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul]
    have hB : ∀ c : Fin N → ι, ∏ j, B (c (τ j)) j = ∏ j, B (c j) (τ⁻¹ j) := fun c => by
      rw [← Equiv.prod_comp τ fun j => B (c j) (τ⁻¹ j)]
      simp
    have hC : ∑ c : Fin N → ι, ∏ j, A (σ j) (c j) * B (c j) (τ⁻¹ j) =
        ∏ j, (A * B) ((σ * τ) j) j := by
      refine (Fintype.prod_sum fun j u => A (σ j) u * B u (τ⁻¹ j)).symm.trans ?_
      rw [← Equiv.prod_comp τ fun j => ∑ u, A (σ j) u * B u (τ⁻¹ j)]
      simp [Matrix.mul_apply]
    rw [← hC, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hB, prod_mul_distrib]
    ring
  simp only [det_apply' (A.submatrix _ _), sum_mul, submatrix_apply, id]
  rw [sum_comm, sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- A rational coordinate of the half sum of the positive roots of `U(N)`. -/
def rootHalf (k : Fin N) : ℚ := ((2 * (k : ℤ) - ((N : ℤ) - 1) : ℤ) : ℚ) / 2

/-- Twice a coordinate of the half sum is an integer of the parity of `N - 1`. -/
theorem rootHalf_mul_two (k : Fin N) :
    rootHalf k * 2 = ((2 * (k : ℤ) - ((N : ℤ) - 1) : ℤ) : ℚ) := by
  rw [rootHalf]; ring

/-- **One step of a chain coloured by `U(N)`.** Summed over the tuples of colours in `d/2 + ℤ`
modulo `l`, the twists to the framing, the pairing determinant with the colours `x` and the
determinant of the kernel of `(p, q)` give the determinant of the kernel of `(a p - q, p)`. -/
theorem sum_tuples_twist_mul_det_chainKernel {l : ℕ} (hl : 0 < l) {p q ε dy : ℤ} (hp : p ≠ 0)
    (a d : ℤ) (hA : a * p - q ≠ 0) (dx : Fin N → ℤ)
    (hε : ∀ i, Even (ε + a * d + a * l + dx i)) (hI : Even (p * ε + q * d + l * p * q + dy))
    {x : Fin N → ℚ} (hx : ∀ i, x i * 2 = dx i) {y : Fin N → ℚ}
    (hy : ∀ j, ∃ e : ℤ, y j * 2 = e ∧ Even (e + dy)) :
    ∑ c : Fin N → Fin l,
        (∏ i, expPiI ((a : ℚ) * (((c i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
          (Matrix.of fun i j => expPiI (-(2 * x i * (((c j : ℕ) : ℚ) + d / 2)) / l)).det *
          (Matrix.of fun i j => chainKernel l p q ε (y j) (((c i : ℕ) : ℚ) + d / 2)).det =
      (N.factorial : ℂ) *
        ((Real.sqrt (((l : ℝ) * p.natAbs) / (a * p - q).natAbs) : ℂ) *
          Complex.exp (Real.pi * Complex.I / 4 * ((a * p - q) * p).sign)) ^ N *
        expPiI (-(∑ j, y j ^ 2) / (l * p * ((a * p - q : ℤ) : ℚ))) *
        (Matrix.of fun i j => chainKernel l (a * p - q) p d (y j) (x i)).det := by
  set A : Matrix (Fin N) (Fin l) ℂ := Matrix.of fun i u => expPiI (((a : ℚ) *
    (((u : ℕ) : ℚ) + d / 2) ^ 2 - 2 * x i * (((u : ℕ) : ℚ) + d / 2)) / l) with hAdef
  set B : Matrix (Fin l) (Fin N) ℂ :=
    Matrix.of fun u j => chainKernel l p q ε (y j) (((u : ℕ) : ℚ) + d / 2) with hBdef
  have hAc : ∀ c : Fin N → Fin l, (A.submatrix id c).det =
      (∏ i, expPiI ((a : ℚ) * (((c i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
        (Matrix.of fun i j => expPiI (-(2 * x i * (((c j : ℕ) : ℚ) + d / 2)) / l)).det := fun c => by
    rw [← det_mul_row]
    congr 1
    ext i j
    simp only [hAdef, submatrix_apply, id, of_apply, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hM : A * B = Matrix.of fun i j =>
      ((Real.sqrt (((l : ℝ) * p.natAbs) / (a * p - q).natAbs) : ℂ) *
          Complex.exp (Real.pi * Complex.I / 4 * ((a * p - q) * p).sign) *
        expPiI (-(y j ^ 2) / (l * p * ((a * p - q : ℤ) : ℚ)))) *
        chainKernel l (a * p - q) p d (y j) (x i) := by
    ext i j
    obtain ⟨e, he, hee⟩ := hy j
    have hI' : Even (p * ε + q * d + l * p * q + e) := by
      obtain ⟨u, hu⟩ := hI
      obtain ⟨v, hv⟩ := hee
      exact ⟨u + v - dy, by linarith⟩
    rw [Matrix.mul_apply, of_apply,
      ← sum_twist_mul_chainKernel hl hp a d hA (hε i) hI' (hx i) he, Finset.sum_range]
    rfl
  calc _ = ∑ c : Fin N → Fin l, (A.submatrix id c).det * (B.submatrix c id).det :=
        sum_congr rfl fun c _ => by rw [hAc]; rfl
    _ = _ := by
      rw [sum_det_mul_det, hM]
      set K := (Real.sqrt (((l : ℝ) * p.natAbs) / (a * p - q).natAbs) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * ((a * p - q) * p).sign)
      have hd := det_mul_row (fun j => K * expPiI (-(y j ^ 2) / (l * p * ((a * p - q : ℤ) : ℚ))))
        (Matrix.of fun i j => chainKernel l (a * p - q) p d (y j) (x i))
      simp only [of_apply] at hd
      rw [hd, prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin, ← sum_neg_distrib, sum_div, prod_expPiI]
      ring

/-- A determinant whose rows are sums is the sum of the determinants of the choices. -/
theorem det_sum_rows {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : Fin N → ι → Fin N → R) :
    (Matrix.of fun i j => ∑ n, f i n j).det =
      ∑ m : Fin N → ι, (Matrix.of fun i j => f i (m i) j).det := by
  simp only [← det_transpose (Matrix.of _), det_apply', transpose_apply, of_apply,
    Fintype.prod_sum, mul_sum]
  rw [sum_comm]

/-- **The determinant of the waves at the half sum of the roots.** -/
theorem det_chainWave_centred (l : ℕ) (p q : ℤ) (c : Fin N → ℚ) :
    (Matrix.of fun i j => chainWave l p q (rootHalf j) (c i)).det =
      (∏ i, expPiI (-((q : ℚ) * c i ^ 2) / (l * p))) *
        ∏ i, ∏ j ∈ Ioi i, (-2 * Complex.I) *
          Complex.sin (Real.pi * ((c j - c i : ℚ) : ℂ) / (l * p)) := by
  set v : Fin N → ℂ := fun i => -(2 * Real.pi * Complex.I * (c i : ℂ)) / (l * p) with hv
  have h : (Matrix.of fun i (j : Fin N) => chainWave l p q (rootHalf j) (c i)) =
      Matrix.of fun i j => expPiI (-((q : ℚ) * c i ^ 2) / (l * p)) *
          (Matrix.of fun i k => Complex.exp (SinhGaussian.centred k * v i)) i j := by
    ext i j
    simp only [of_apply, chainWave]
    rw [show -((q : ℚ) * c i ^ 2 + 2 * c i * rootHalf j) /
        (l * p) = -((q : ℚ) * c i ^ 2) / (l * p) +
          -(2 * c i * rootHalf j) / (l * p) by ring, AddChar.map_add_eq_mul]
    congr 1
    rw [expPiI_apply, hv, rootHalf, SinhGaussian.centred]
    congr 1
    push_cast
    ring
  rw [h, det_mul_column, SinhGaussian.det_exp_centred_eq_prod]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [show (v j - v i) / 2 = -(Real.pi * ((c j - c i : ℚ) : ℂ) / (l * p)) * Complex.I by
    simp only [hv]; push_cast; ring, Complex.sinh_mul_I, Complex.sin_neg]
  ring

/-- The determinant of a kernel is a sum over residues of determinants of waves. -/
theorem det_chainKernel (l : ℕ) (p q ε : ℤ) (x : Fin N → ℚ) (y : Fin N → ℚ) :
    (Matrix.of fun i j => chainKernel l p q ε (y j) (x i)).det =
      ∑ n : Fin N → Fin p.natAbs, (∏ i, expPiI ((ε * (n i : ℕ) : ℤ) : ℚ)) *
        (Matrix.of fun i j => chainWave l p q (y j) (x i - l * (n i : ℕ))).det := by
  simp only [chainKernel, Finset.sum_range]
  rw [det_sum_rows]
  exact sum_congr rfl fun n _ => det_mul_column _ (Matrix.of fun i j =>
    chainWave l p q (y j) (x i - l * (n i : ℕ)))

end ChernSimons

end
