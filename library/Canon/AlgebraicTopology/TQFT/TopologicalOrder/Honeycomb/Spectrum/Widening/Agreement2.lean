import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace HoneycombSpectrumAgreement

open Complex Matrix

variable {G Λ : Type*} [AddCommGroup G]

/-- On finitely many cells the Bloch transform of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` is the finite sum
`Ã_{λµ}(q) = ∑_t χ(t) A_{0λ,tµ}` over the row of cell `0`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_apply_eq_sum_row [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (χ : AddChar G ℂ) (a b : Λ) :
    blochTransform A χ a b = ∑ t, χ t * A (0, a) (t, b) := by
  simp only [blochTransform, of_apply, tsum_fintype]

/-- Over any cell group, an entry of the Bloch transform of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` whose row series
`∑_t χ(t) A_{0λ,tµ}` has sum `z` is `z`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_apply_eq_of_hasSum (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ)
    (a b : Λ) {z : ℂ} (h : HasSum (fun t => χ t * A (0, a) (t, b)) z) :
    blochTransform A χ a b = z := by
  simp only [blochTransform, of_apply]
  exact h.tsum_eq

/-- Over any cell group, an entry of the Bloch transform of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` whose row vanishes off a
finite set `S` of cells is the finite sum `∑_{t ∈ S} χ(t) A_{0λ,tµ}`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_apply_eq_sum_of_support (A : Matrix (G × Λ) (G × Λ) ℝ)
    (χ : AddChar G ℂ) (a b : Λ) (S : Finset G) (hS : ∀ t ∉ S, A (0, a) (t, b) = 0) :
    blochTransform A χ a b = ∑ t ∈ S, χ t * A (0, a) (t, b) := by
  simp only [blochTransform, of_apply]
  exact tsum_eq_sum (fun t ht => by simp [hS t ht])

/-- The printed transform: for a translationally invariant `A` on finitely many cells, the Bloch
transform of the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` is
`Ã_{λµ}(q) = ∑_t e^{i(q, r_t - r_s)} A_{sλ,tµ}`, read from the row of any cell `s`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_eq_printedBlochTransform [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hT : A.IsTranslationInvariant) (χ : AddChar G ℂ) (s : G) (a b : Λ) :
    blochTransform A χ a b = ∑ t, χ (t - s) * A (s, a) (t, b) := by
  rw [blochTransform_apply_eq_sum_row]
  simp only [hT s]
  exact (Equiv.sum_comp (Equiv.subRight s) (fun u => χ u * (A (0, a) (u, b) : ℂ))).symm

/-- For a translationally invariant `A` on `N` cells, the Bloch transform of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` is the cell average
`N⁻¹ ∑_{s,t} e^{i(q, r_t - r_s)} A_{sλ,tµ}`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_eq_cellAverage [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hT : A.IsTranslationInvariant) (χ : AddChar G ℂ) (a b : Λ) :
    blochTransform A χ a b =
      (Fintype.card G : ℂ)⁻¹ * ∑ s, ∑ t, χ (t - s) * A (s, a) (t, b) := by
  simp only [← blochTransform_eq_printedBlochTransform A hT χ _ a b, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- The opposite momentum: for a real skew-symmetric translationally invariant `A` on finitely
many cells, the Bloch transform of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` at `χ⁻¹` (the momentum `-q`)
is `Ã(-q) = -Ã(q)ᵀ`; with `χ` unitary it is also the entrywise conjugate of `Ã(q)`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_inv_eq_neg_transpose [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hA : Aᵀ = -A) (hT : A.IsTranslationInvariant) (χ : AddChar G ℂ) :
    blochTransform A χ⁻¹ = -(blochTransform A χ)ᵀ := by
  ext a b
  have key : ∀ t, A (0, b) (t, a) = -A (0, a) (-t, b) := by
    intro t
    have h1 := congrFun (congrFun hA (t, a)) (0, b)
    simp only [transpose_apply, Matrix.neg_apply] at h1
    rw [h1, hT t 0 a b, zero_sub]
  rw [Matrix.neg_apply, transpose_apply, blochTransform_apply_eq_sum_row,
    blochTransform_apply_eq_sum_row, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (Equiv.neg G) (fun t => -(χ t * (A (0, b) (t, a) : ℂ)))]
  simp [key, AddChar.inv_apply]

/-- The conjugate momentum: for real `A` on finitely many cells and a unitary `χ`, the Bloch
transform of the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` at
`χ⁻¹` is the entrywise conjugate of that at `χ`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_inv_apply_eq_star [Fintype G] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (χ : AddChar G ℂ) (hχ : ∀ t, star (χ t) = χ (-t)) (a b : Λ) :
    blochTransform A χ⁻¹ a b = star (blochTransform A χ a b) := by
  rw [blochTransform_apply_eq_sum_row, blochTransform_apply_eq_sum_row, star_sum]
  simp [AddChar.inv_apply, ← hχ]

/-- Kitaev's Eq. (29) entry by entry: on `N` cells, for a translationally invariant `A` and any
operators `c`, the sum over all characters `χ` of `i Ã_{λµ}(χ) a_{χ⁻¹,λ} a_{χ,µ}` (the modes
`momentumMode` of the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`)
is `(i/2) ∑_{s,t} A_{sλ,tµ} c_{sλ} c_{tµ}`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem sum_blochTransform_smul_momentumMode [Fintype G] [DecidableEq G] {R : Type*} [Ring R]
    [Algebra ℂ R] (A : Matrix (G × Λ) (G × Λ) ℝ) (hT : A.IsTranslationInvariant)
    (c : G × Λ → R) (a b : Λ) :
    ∑ χ : AddChar G ℂ, (I * blochTransform A χ a b) •
        (momentumMode c χ⁻¹ a * momentumMode c χ b) =
      (I / 2) • ∑ s, ∑ u, (A (s, a) (u, b) : ℂ) • (c (s, a) * c (u, b)) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hkk : (((√(2 * Fintype.card G) : ℝ) : ℂ))⁻¹ * (((√(2 * Fintype.card G) : ℝ) : ℂ))⁻¹ *
      (Fintype.card G : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    field_simp
  have hsc : ∀ s u, ∑ χ : AddChar G ℂ, (I * blochTransform A χ a b) * (χ s * χ (-u)) =
      I * (Fintype.card G : ℂ) * A (s, a) (u, b) := by
    intro s u
    have hmul : ∀ (χ : AddChar G ℂ) t, I * (χ t * (A (0, a) (t, b) : ℂ)) * (χ s * χ (-u)) =
        I * (A (0, a) (t, b) : ℂ) * χ (t + s - u) := by
      intro χ t
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    have heq : ∀ t, (t + s - u = 0) ↔ (t = u - s) := by
      intro t
      rw [sub_eq_zero, eq_sub_iff_add_eq]
    simp only [blochTransform_apply_eq_sum_row, Finset.mul_sum, Finset.sum_mul, hmul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, heq, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hT s u a b]
    ring
  have hχ : ∀ χ : AddChar G ℂ, (I * blochTransform A χ a b) •
      (momentumMode c χ⁻¹ a * momentumMode c χ b) =
      ∑ s, ∑ u, ((((√(2 * Fintype.card G) : ℝ) : ℂ))⁻¹ * (((√(2 * Fintype.card G) : ℝ) : ℂ))⁻¹ *
        ((I * blochTransform A χ a b) * (χ s * χ (-u)))) • (c (s, a) * c (u, b)) := by
    intro χ
    rw [momentumMode, momentumMode, smul_mul_smul_comm, Finset.sum_mul_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_smul_comm, smul_smul, smul_smul, AddChar.inv_apply, neg_neg]
    congr 1
    ring
  simp only [hχ]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, hsc, smul_smul]
  congr 1
  linear_combination (I * (A (s, a) (u, b) : ℂ)) * hkk

/-- Kitaev's Eq. (29): on `N` cells, for a translationally invariant `A` and any operators `c`,
`H = (i/4) ∑_{j,k} A_{jk} c_j c_k = ½ ∑_χ ∑_{λ,µ} i Ã_{λµ}(χ) a_{χ⁻¹,λ} a_{χ,µ}`, the momentum
`q` running over all characters `χ = e^{i(q, r_·)}` of the cell group (so `χ⁻¹` is `-q`), with
the Bloch transform and the modes `momentumMode` of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`. Skew-symmetry of `A` and
Majorana relations for `c` are not needed.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem quadraticHamiltonian_eq_sum_blochTransform [Fintype G] [DecidableEq G] [Fintype Λ]
    {R : Type*} [Ring R] [Algebra ℂ R] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hT : A.IsTranslationInvariant) (c : G × Λ → R) :
    (I / 4) • ∑ p, ∑ q, (A p q : ℂ) • (c p * c q) =
      (1 / 2 : ℂ) • ∑ χ : AddChar G ℂ, ∑ a, ∑ b,
        (I * blochTransform A χ a b) • (momentumMode c χ⁻¹ a * momentumMode c χ b) := by
  have hL : ∑ p, ∑ q, (A p q : ℂ) • (c p * c q) =
      ∑ a, ∑ b, ∑ s, ∑ u, (A (s, a) (u, b) : ℂ) • (c (s, a) * c (u, b)) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm
  have hR : ∑ χ : AddChar G ℂ, ∑ a, ∑ b,
      (I * blochTransform A χ a b) • (momentumMode c χ⁻¹ a * momentumMode c χ b) =
      ∑ a, ∑ b, ∑ χ : AddChar G ℂ,
        (I * blochTransform A χ a b) • (momentumMode c χ⁻¹ a * momentumMode c χ b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hL, hR]
  simp only [sum_blochTransform_smul_momentumMode A hT c, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ring

/-- The momenta of the honeycomb cell group `ℤ/L × ℤ/M`: for reduced coordinates
`θ = (2π k₁/L, 2π k₂/M)` there is a character `χ` of the cells with
`χ (a, b) = e^{-i(a θ₁ + b θ₂)}`, the phase `e^{i(q, r)}` at the cell `(a, b)` placed at
`r = -(a n₁ + b n₂)` as in the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`; its inverse `χ⁻¹` is the
momentum `-q`. Only such `θ` are momenta of the finite lattice.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem exists_addChar_eq_exp_reducedMomentum (L M : ℕ) [NeZero L] [NeZero M] (k₁ k₂ : ℤ) :
    ∃ χ : AddChar (ZMod L × ZMod M) ℂ, ∀ a b : ℤ,
      χ ((a : ZMod L), (b : ZMod M)) =
        Complex.exp (-(I * (a * (2 * Real.pi * k₁ / L) + b * (2 * Real.pi * k₂ / M)))) := by
  refine ⟨(Circle.coeHom.compAddChar (AddChar.zmod L (-k₁ : ℤ))).compAddMonoidHom
      (AddMonoidHom.fst _ _) *
    (Circle.coeHom.compAddChar (AddChar.zmod M (-k₂ : ℤ))).compAddMonoidHom
      (AddMonoidHom.snd _ _), fun a b => ?_⟩
  simp only [AddChar.mul_apply, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, MonoidHom.compAddChar_apply, Function.comp_apply,
    AddChar.zmod_intCast]
  change ((Circle.exp _ : Circle) : ℂ) * ((Circle.exp _ : Circle) : ℂ) = _
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end HoneycombSpectrumAgreement
