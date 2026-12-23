/-
Tests for the linearised anti-self-duality operator with gauge fixing.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Canon.InstantonFloer.DeformationOperator
import Canon.InstantonFloer.DeformationOperator.Witnesses.Completion
import Canon.InstantonFloer.DeformationOperator.Witnesses.Coordinates
import Canon.InstantonFloer.DeformationOperator.Witnesses.FirstOrder
import Canon.InstantonFloer.DeformationOperator.Witnesses.Spheres

/-!
# Tests for the deformation operator

* `⋆(dx₀ ∧ dx₁) = dx₂ ∧ dx₃`, `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` has no self-dual part, and the star feels the
  metric.  It is natural for oriented changes of coordinates and squares to one on 2-forms.
* On `u = x₀ dx₁` the operator is `(dx₀ ∧ dx₁ + dx₂ ∧ dx₃) / 2`; on `u = x₀ dx₀` its function
  part is `+1`; a constant connection enters by the bracket.
* `-d_A^*` is minus the adjoint of `d_A`: their pointwise pairings differ by a divergence.
* The values of `d_A⁺` and `-d_A^*` are smooth orbifold forms.  Each smooth singular connection has
  exactly one deformation operator, on all Sobolev completions.
* On the two spheres the Sobolev completions exist for every index.  There the zero map is not the
  deformation operator of the connection of the bundle: `-d^*` has the value `25 / 4` at one point.
-/

namespace DeformationOperatorSanity

open Matrix InstantonFloer Filter
open scoped Topology

noncomputable section

/-- The 2-tensor `dx_a ∧ dx_b` times `v`. -/
def wedge (a b : Fin 4) (v : Fin 3 → ℝ) (idx : Fin 2 → Fin 4) : Fin 3 → ℝ :=
  ((if idx 0 = a ∧ idx 1 = b then (1 : ℝ) else 0) -
    (if idx 0 = b ∧ idx 1 = a then (1 : ℝ) else 0)) • v

theorem wedge_apply (a b c e : Fin 4) (v : Fin 3 → ℝ) :
    wedge a b v ![c, e] = (if c = a ∧ e = b then (1 : ℝ) else 0) • v -
      (if c = b ∧ e = a then (1 : ℝ) else 0) • v :=
  sub_smul _ _ v

theorem hodgeStar_wedge (G : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ)
    (hG : G⁻¹ = Matrix.diagonal d) (a b : Fin 4) (v : Fin 3 → ℝ) (idx : Fin 2 → Fin 4) :
    hodgeStarTwo G (wedge a b v) idx =
      (Real.sqrt G.det / 2 * (d a * d b)) •
        ((tupleSign ![a, b, idx 0, idx 1] - tupleSign ![b, a, idx 0, idx 1]) • v) := by
  simp only [hodgeStarTwo, hG, wedge_apply, smul_sub, Finset.sum_sub_distrib, smul_smul]
  have key : ∀ p q : Fin 4, (∑ γ, ∑ δ, ∑ κ, ∑ l,
      (tupleSign ![γ, δ, idx 0, idx 1] * Matrix.diagonal d γ κ * Matrix.diagonal d δ l *
        if κ = p ∧ l = q then (1 : ℝ) else 0) • v) =
      (tupleSign ![p, q, idx 0, idx 1] * d p * d q) • v := by
    intro p q
    simp only [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q, Finset.sum_eq_single p,
      Finset.sum_eq_single q] <;>
      simp +contextual [Matrix.diagonal_apply]
  rw [key, key]
  module

/-- The signs of the two orders of the standard frame and of a repeated index. -/
theorem tupleSign_values :
    tupleSign ![0, 1, 2, 3] = 1 ∧ tupleSign ![1, 0, 2, 3] = -1 ∧ tupleSign ![2, 3, 0, 1] = 1 ∧
      tupleSign ![3, 2, 0, 1] = -1 ∧ tupleSign ![0, 1, 0, 1] = 0 ∧
      tupleSign ![1, 0, 0, 1] = 0 ∧ tupleSign ![2, 3, 2, 3] = 0 ∧
      tupleSign ![3, 2, 2, 3] = 0 := by
  simp [tupleSign, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

theorem inv_one_eq : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = Matrix.diagonal 1 := by simp

/-- The star sends `dx₀ ∧ dx₁` to `dx₂ ∧ dx₃` and back. -/
theorem star_frame (v : Fin 3 → ℝ) :
    hodgeStarTwo 1 (wedge 0 1 v) ![2, 3] = v ∧ hodgeStarTwo 1 (wedge 0 1 v) ![0, 1] = 0 ∧
      hodgeStarTwo 1 (wedge 2 3 v) ![0, 1] = v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tupleSign_values
  simp only [hodgeStar_wedge _ _ inv_one_eq]
  simp [h1, h2, h3, h4, h5, h6]
  module

/-- `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` has no self-dual part. -/
theorem selfDualPart_antiSelfDual (v : Fin 3 → ℝ) :
    selfDualPartTwo 1 (wedge 0 1 v - wedge 2 3 v) ![0, 1] = 0 ∧
      selfDualPartTwo 1 (wedge 0 1 v) ![0, 1] = (1 / 2 : ℝ) • v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tupleSign_values
  have hsub : hodgeStarTwo 1 (wedge 0 1 v - wedge 2 3 v) =
      hodgeStarTwo 1 (wedge 0 1 v) - hodgeStarTwo 1 (wedge 2 3 v) := by
    funext idx
    simp [hodgeStarTwo, smul_sub, Finset.sum_sub_distrib]
  obtain ⟨s1, s2, s3⟩ := star_frame v
  simp [selfDualPartTwo, hsub, s2, s3, wedge]

/-- For the metric `4 dx₀² + dx₁² + dx₂² + dx₃²` the star of `dx₀ ∧ dx₁` is half `dx₂ ∧ dx₃`. -/
theorem star_feels_metric (v : Fin 3 → ℝ) :
    hodgeStarTwo (Matrix.diagonal ![4, 1, 1, 1]) (wedge 0 1 v) ![2, 3] = (1 / 2 : ℝ) • v := by
  obtain ⟨h1, h2, -⟩ := tupleSign_values
  have hinv : (Matrix.diagonal ![(4 : ℝ), 1, 1, 1])⁻¹ = Matrix.diagonal ![1 / 4, 1, 1, 1] :=
    inv_eq_right_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext s; fin_cases s <;> simp)
  rw [hodgeStar_wedge _ _ hinv]
  have hd : Real.sqrt (Matrix.diagonal ![(4 : ℝ), 1, 1, 1]).det = 2 := by
    rw [det_diagonal, Fin.prod_univ_four]
    simp [show (4 : ℝ) = 2 ^ 2 by norm_num]
  rw [hd]
  simp [h1, h2]
  module

/-- The 1-form `x_a dx_b` times `v`. -/
def linearForm (a b : Fin 4) (v : Fin 3 → ℝ) : TensorField 1 := fun x idx =>
  if idx 0 = b then x a • v else 0

theorem partialDeriv_linearForm (a b μ : Fin 4) (v : Fin 3 → ℝ) (idx : Fin 1 → Fin 4)
    (x : Coord) :
    partialDeriv μ (fun y => linearForm a b v y idx) x =
      if idx 0 = b ∧ μ = a then v else 0 := by
  by_cases hb : idx 0 = b
  · have e : (fun y => linearForm a b v y idx) =
        fun y : Coord =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).smulRight v) y := by
      funext y; simp [linearForm, hb]
    rw [partialDeriv, e, ContinuousLinearMap.fderiv]
    by_cases hμ : μ = a <;> simp [hb, hμ, Ne.symm]
  · have e : (fun y => linearForm a b v y idx) = fun _ => (0 : Fin 3 → ℝ) := by
      funext y; simp [linearForm, hb]
    simp [partialDeriv, e, hb]

theorem christoffel_one (x : Coord) (μ ν ρ : Fin 4) : christoffel (fun _ => 1) x μ ν ρ = 0 := by
  simp [christoffel, partialDeriv]

/-- `d⁺ (x₀ dx₁)` is half of `dx₀ ∧ dx₁ + dx₂ ∧ dx₃`, and `-d^* (x₀ dx₀)` is `+1`. -/
theorem operator_values (v : Fin 3 → ℝ) (x : Coord) :
    asdPlus (fun _ => 1) (fun _ _ => 0) (linearForm 0 1 v) x ![0, 1] = (1 / 2 : ℝ) • v ∧
      asdPlus (fun _ => 1) (fun _ _ => 0) (linearForm 0 1 v) x ![2, 3] = (1 / 2 : ℝ) • v ∧
      negCodifferential (fun _ => 1) (fun _ _ => 0) (linearForm 0 0 v) x Fin.elim0 = v := by
  have hdu : (fun idx : Fin 2 → Fin 4 =>
      covDeriv (fun _ => 1) (fun _ _ => 0) (linearForm 0 1 v) x ![idx 0, idx 1] -
        covDeriv (fun _ => 1) (fun _ _ => 0) (linearForm 0 1 v) x ![idx 1, idx 0]) =
      wedge 0 1 v := by
    funext idx
    simp only [covDeriv, christoffel_one, partialDeriv_linearForm, wedge]
    simp [Fin.tail, sub_smul, ite_smul, and_comm]
  obtain ⟨s1, s2, -⟩ := star_frame v
  refine ⟨?_, ?_, ?_⟩
  · change selfDualPartTwo 1 _ ![0, 1] = _
    rw [hdu, selfDualPartTwo, s2]
    simp [wedge]
  · change selfDualPartTwo 1 _ ![2, 3] = _
    rw [hdu, selfDualPartTwo, s1]
    simp [wedge]
  · simp [negCodifferential, covDeriv, christoffel_one, partialDeriv_linearForm,
      Matrix.one_apply, Fin.sum_univ_four]

/-- A constant connection enters by the bracket: `-d_A^* (v dx₀) = A₀ × v`. -/
theorem operator_bracket (α v : Fin 3 → ℝ) (x : Coord) :
    negCodifferential (fun _ => 1) (fun _ μ => if μ = 0 then α else 0)
      (fun _ idx => if idx 0 = 0 then v else 0) x Fin.elim0 = crossProduct α v := by
  simp [negCodifferential, covDeriv, christoffel_one, Fin.tail, Matrix.one_apply,
    Fin.sum_univ_four, partialDeriv]

/-- `-d_A^*` is minus the formal adjoint of `d_A` on functions: the sum of the two pointwise
pairings is the divergence of `⟨f, u⟩`, for every connection. -/
theorem formal_adjoint (A : Coord → Fin 4 → Fin 3 → ℝ) (f : Coord → Fin 3 → ℝ)
    (u : TensorField 1) (x : Coord) (hf : ∀ b, DifferentiableAt ℝ (fun y => f y b) x)
    (hu : ∀ idx b, DifferentiableAt ℝ (fun y => u y idx b) x) :
    (∑ μ, covDeriv (fun _ => 1) A (fun y (_ : Fin 0 → Fin 4) => f y) x ![μ] ⬝ᵥ u x ![μ]) +
        f x ⬝ᵥ negCodifferential (fun _ => 1) A u x Fin.elim0 =
      ∑ μ, partialDeriv μ (fun y => f y ⬝ᵥ u y ![μ]) x := by
  have hf' : DifferentiableAt ℝ f x := differentiableAt_pi.2 hf
  have hu' : ∀ idx, DifferentiableAt ℝ (fun y => u y idx) x :=
    fun idx => differentiableAt_pi.2 (hu idx)
  have hprod : ∀ μ, partialDeriv μ (fun y => f y ⬝ᵥ u y ![μ]) x =
      partialDeriv μ f x ⬝ᵥ u x ![μ] + f x ⬝ᵥ partialDeriv μ (fun y => u y ![μ]) x := by
    intro μ
    simp only [partialDeriv, dotProduct, ← Finset.sum_add_distrib]
    rw [fderiv_fun_sum (A := fun b y => f y b * u y ![μ] b)
      fun b _ => (hf b).mul (hu _ b), _root_.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_fun_mul (hf b) (hu _ b), fderiv_apply hf', fderiv_apply (hu' _)]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hneg : negCodifferential (fun _ => 1) A u x Fin.elim0 =
      ∑ μ, (partialDeriv μ (fun y => u y ![μ]) x + crossProduct (A x μ) (u x ![μ])) := by
    simp [negCodifferential, covDeriv, christoffel_one, Matrix.one_apply, ite_smul,
      Finset.sum_add_distrib]
  rw [hneg, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hprod]
  have hc : crossProduct (A x μ) (f x) ⬝ᵥ u x ![μ] +
      f x ⬝ᵥ crossProduct (A x μ) (u x ![μ]) = 0 := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  simp only [covDeriv, christoffel_one, dotProduct_add]
  simp
  linarith

/-! ### The star is natural and an involution -/

/-- The signs of the tuples that end in `α`, `β`. -/
def pairSign (α β : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun γ δ => tupleSign ![γ, δ, α, β]

/-- The determinant multiplies the sign of a tuple. -/
theorem sum_tupleSign (J : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4) :
    ∑ idx : Fin 4 → Fin 4, (∏ s, J (idx s) (c s)) * tupleSign idx = J.det * tupleSign c := by
  have h1 : J.det * tupleSign c = Matrix.detRowAlternating (R := ℝ) fun s => ∑ t, J t (c s) •
      (Pi.single t 1 : Fin 4 → ℝ) := by
    rw [tupleSign, ← det_transpose J, mul_comm, ← det_mul]
    change Matrix.det _ = Matrix.det _
    congr 1
    ext s t
    simp [Matrix.mul_apply, Pi.single_apply]
  have h2 := Matrix.detRowAlternating (n := Fin 4) (R := ℝ) |>.toMultilinearMap.map_sum
    (fun s t => J t (c s) • (Pi.single t 1 : Fin 4 → ℝ))
  rw [h1]
  refine Eq.trans ?_ h2.symm
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rw [smul_eq_mul]
  congr 1
  rw [tupleSign]
  change Matrix.det _ = Matrix.det _
  congr 1
  ext s t
  simp [Pi.single_apply, eq_comm]

/-- The signs of the tuples that end in `α`, `β` under a change of coordinates. -/
theorem pairSign_pull (J : Matrix (Fin 4) (Fin 4) ℝ) (α β : Fin 4) :
    Jᵀ * (∑ μ, ∑ ν, (J μ α * J ν β) • pairSign μ ν) * J = J.det • pairSign α β := by
  ext γ δ
  have h := sum_tupleSign J ![γ, δ, α, β]
  rw [sum_quadruple] at h
  simp only [Fin.prod_univ_four, cons_val] at h
  rw [Matrix.smul_apply, pairSign, of_apply, smul_eq_mul, ← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    pairSign, of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_rotate fun a b c d => J a γ * (J c α * J d β * tupleSign ![a, b, c, d]) * J b δ]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- The Hodge star in terms of the signs of tuples. -/
theorem hodgeStarTwo_eq (G : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ)
    (idx : Fin 2 → Fin 4) : hodgeStarTwo G ω idx = (Real.sqrt G.det / 2) •
      ∑ κ, ∑ l, (G⁻¹ᵀ * pairSign (idx 0) (idx 1) * G⁻¹) κ l • ω ![κ, l] := by
  rw [hodgeStarTwo]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pairSign, of_apply, Finset.sum_mul,
    Finset.sum_smul]
  rw [sum_rotate, sum_rotate]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by congr 1; ring

/-- The Hodge star is natural for orientation preserving changes of coordinates. -/
theorem hodgeStarTwo_pull {J G G' : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det)
    (hG : Jᵀ * G' * J = G) {ω ω' : (Fin 2 → Fin 4) → Fin 3 → ℝ}
    (h : ∀ idx, ω idx = ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • ω' idx')
    (idx : Fin 2 → Fin 4) : hodgeStarTwo G ω idx =
      ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • hodgeStarTwo G' ω' idx' := by
  have hinv := mul_inv_mul_transpose hJ hG
  have hsqrt : Real.sqrt G.det = J.det * Real.sqrt G'.det := by
    rw [← hG, det_mul, det_mul, det_transpose,
      show J.det * G'.det * J.det = J.det ^ 2 * G'.det by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hJ.le]
  have hmat : J.det • (J * (G⁻¹ᵀ * pairSign (idx 0) (idx 1) * G⁻¹) * Jᵀ) =
      G'⁻¹ᵀ * (∑ μ, ∑ ν, (J μ (idx 0) * J ν (idx 1)) • pairSign μ ν) * G'⁻¹ := by
    rw [← hinv, transpose_mul, transpose_mul, transpose_transpose]
    have e := pairSign_pull J (idx 0) (idx 1)
    calc _ = J * G⁻¹ᵀ * (J.det • pairSign (idx 0) (idx 1)) * G⁻¹ * Jᵀ := by
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [← e]; simp only [Matrix.mul_assoc]
  rw [hodgeStarTwo_eq, sum_smul_pull J _ h, hsqrt, sum_pair]
  simp only [hodgeStarTwo_eq, cons_val_zero, cons_val_one, Fin.prod_univ_two]
  calc (J.det * Real.sqrt G'.det / 2) • ∑ ρ, ∑ σ,
        (J * (G⁻¹ᵀ * pairSign (idx 0) (idx 1) * G⁻¹) * Jᵀ) ρ σ • ω' ![ρ, σ]
      = (Real.sqrt G'.det / 2) • ∑ ρ, ∑ σ,
          (J.det • (J * (G⁻¹ᵀ * pairSign (idx 0) (idx 1) * G⁻¹) * Jᵀ)) ρ σ • ω' ![ρ, σ] := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
    _ = _ := by
        rw [hmat]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
          smul_smul]
        rw [sum_rotate, sum_rotate]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

/-- The sign of a tuple, as an integer: the Vandermonde product of its entries, divided by that of
the standard tuple. -/
def signValue (a b c d : Fin 4) : ℤ :=
  ((b : ℤ) - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) / 12

/-- The sign of a tuple is an integer. -/
theorem tupleSign_eq (a b c d : Fin 4) : tupleSign ![a, b, c, d] = signValue a b c d := by
  have h : ∀ a b c d : Fin 4,
      (Matrix.of fun s t => if ![a, b, c, d] s = t then (1 : ℤ) else 0).det =
        signValue a b c d := by
    intro a b c d
    simp only [det_succ_row_zero, Fin.sum_univ_succ, det_unique]
    revert a b c d
    decide +kernel
  rw [← h, tupleSign]
  change _ = Int.castRingHom ℝ _
  rw [RingHom.map_det]
  congr 1
  ext s t
  simp [apply_ite]

/-- The contraction of two signs. -/
theorem sum_signValue_mul (a b k l : Fin 4) :
    ∑ c, ∑ d, signValue c d a b * signValue k l c d =
      2 * ((if k = a ∧ l = b then 1 else 0) - if k = b ∧ l = a then 1 else 0) := by
  revert a b k l
  decide +kernel

/-- For the standard metric the star of an alternating 2-tensor squares to one. -/
theorem hodgeStarTwo_one_hodgeStarTwo_one {ω : (Fin 2 → Fin 4) → Fin 3 → ℝ}
    (hω : ∀ a b, ω ![b, a] = -ω ![a, b]) (idx : Fin 2 → Fin 4) :
    hodgeStarTwo 1 (hodgeStarTwo 1 ω) idx = ω idx := by
  have h1 : ∀ (v : (Fin 2 → Fin 4) → Fin 3 → ℝ) (idx : Fin 2 → Fin 4), hodgeStarTwo 1 v idx =
      (1 / 2 : ℝ) • ∑ κ, ∑ l, (signValue κ l (idx 0) (idx 1) : ℝ) • v ![κ, l] := fun v idx => by
    simp [hodgeStarTwo_eq, pairSign, tupleSign_eq]
  rw [h1]
  simp only [h1, cons_val_zero, cons_val_one, Finset.smul_sum, smul_smul]
  rw [sum_rotate, sum_rotate]
  calc _ = ∑ k, ∑ l, ((1 / 4 : ℝ) * ((∑ c, ∑ d, signValue c d (idx 0) (idx 1) * signValue k l c d :
        ℤ) : ℝ)) • ω ![k, l] := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
    _ = (1 / 2 : ℝ) • (ω ![idx 0, idx 1] - ω ![idx 1, idx 0]) := by
        have e : ∀ a b : Fin 4, ∑ k, ∑ l, (if k = a ∧ l = b then (1 : ℝ) else 0) • ω ![k, l] =
            ω ![a, b] := fun a b => by simp [ite_and]
        simp only [sum_signValue_mul, ← e (idx 0) (idx 1), ← e (idx 1) (idx 0),
          ← Finset.sum_sub_distrib, Finset.smul_sum, ← sub_smul, smul_smul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        push_cast
        ring
    _ = ω idx := by
        rw [hω (idx 0) (idx 1), sub_neg_eq_add, ← two_smul ℝ, smul_smul]
        norm_num
        congr 1
        ext i
        fin_cases i <;> rfl

/-- The star of an alternating 2-tensor squares to one. -/
theorem hodgeStarTwo_hodgeStarTwo {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    {ω : (Fin 2 → Fin 4) → Fin 3 → ℝ} (hω : ∀ a b, ω ![b, a] = -ω ![a, b]) :
    hodgeStarTwo G (hodgeStarTwo G ω) = ω := by
  obtain ⟨J, hJ, hJG⟩ := exists_det_pos hG
  have e : pullTwo J (pullTwo J⁻¹ ω) = ω := by
    rw [pullTwo_pullTwo, nonsing_inv_mul _ hJ.ne'.isUnit, pullTwo_one]
  have h1 : hodgeStarTwo G ω = pullTwo J (hodgeStarTwo 1 (pullTwo J⁻¹ ω)) := by
    funext idx
    exact hodgeStarTwo_pull hJ hJG (fun idx => (congrFun e idx).symm) idx
  have h2 : hodgeStarTwo G (hodgeStarTwo G ω) =
      pullTwo J (hodgeStarTwo 1 (hodgeStarTwo 1 (pullTwo J⁻¹ ω))) := by
    funext idx
    exact hodgeStarTwo_pull hJ hJG (fun idx => congrFun h1 idx) idx
  rw [h2, ← e]
  congr 1
  rw [e]
  funext idx
  exact hodgeStarTwo_one_hodgeStarTwo_one (pullTwo_swap _ hω) idx

/-- The star commutes with linear maps of the fibre. -/
theorem hodgeStarTwo_mulVec (G : Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ) (idx : Fin 2 → Fin 4) :
    hodgeStarTwo G (fun idx => T *ᵥ ω idx) idx = T *ᵥ hodgeStarTwo G ω idx := by
  simp only [hodgeStarTwo, mulVec_smul, mulVec_sum]

/-- The star of a 2-tensor is alternating. -/
theorem hodgeStarTwo_swap (G : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ)
    (a b : Fin 4) : hodgeStarTwo G ω ![b, a] = -hodgeStarTwo G ω ![a, b] := by
  have h : ∀ c d a b, signValue c d b a = -signValue c d a b := by decide +kernel
  simp only [hodgeStarTwo, cons_val_zero, cons_val_one, tupleSign_eq, ← smul_neg,
    ← Finset.sum_neg_distrib, h _ _ a b]
  simp

/-- The self-dual part of an alternating 2-tensor is self-dual. -/
theorem selfDualPartTwo_selfDualPartTwo {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    {ω : (Fin 2 → Fin 4) → Fin 3 → ℝ} (hω : ∀ a b, ω ![b, a] = -ω ![a, b]) :
    selfDualPartTwo G (selfDualPartTwo G ω) = selfDualPartTwo G ω := by
  have hadd : ∀ v w, hodgeStarTwo G (v + w) = hodgeStarTwo G v + hodgeStarTwo G w := fun v w => by
    funext idx
    simp only [hodgeStarTwo, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have hsmul : ∀ (c : ℝ) v, hodgeStarTwo G (c • v) = c • hodgeStarTwo G v := fun c v => by
    funext idx
    simp only [hodgeStarTwo, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]
  have e : ∀ v, selfDualPartTwo G v = (1 / 2 : ℝ) • (v + hodgeStarTwo G v) := fun _ => rfl
  rw [e ω, e, hsmul, hadd, hodgeStarTwo_hodgeStarTwo hG hω]
  module

/-! ### The operators on smooth forms -/

section Operators

open scoped ContDiff

variable {D : Set Coord} {G : Coord → Matrix (Fin 4) (Fin 4) ℝ}

/-- The self-dual part of the alternating part of a 2-tensor. -/
def asdSymbol (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (w : TensorField 2) : TensorField 2 :=
  fun x => selfDualPartTwo (G x) fun idx => w x ![idx 0, idx 1] - w x ![idx 1, idx 0]

/-- The trace of a 2-tensor. -/
def traceSymbol (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (w : TensorField 2) : TensorField 0 :=
  fun x _ => ∑ μ, ∑ ν, (G x)⁻¹ μ ν • w x ![μ, ν]

/-- The trace is a smooth operator. -/
theorem isSmoothOperator_traceSymbol (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) : IsSmoothOperator D (traceSymbol G) :=
  IsSmoothOperator.sum _ fun μ _ => IsSmoothOperator.sum _ fun ν _ =>
    (isSmoothOperator_index D fun _ => ![μ, ν]).smul fun _ =>
      contDiffOn_inv_entry hG (fun x hx => (hpos x hx).det_pos.ne') μ ν

/-- The self-dual part is a smooth operator. -/
theorem isSmoothOperator_asdSymbol (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) : IsSmoothOperator D (asdSymbol G) := by
  have hi := contDiffOn_inv_entry hG fun x hx => (hpos x hx).det_pos.ne'
  have halt : ∀ f : (Fin 2 → Fin 4) → Fin 2 → Fin 4,
      IsSmoothOperator D fun (w : TensorField 2) x idx =>
        w x ![f idx 0, f idx 1] + (-1 : ℝ) • w x ![f idx 1, f idx 0] := fun f =>
    (isSmoothOperator_index D fun idx => ![f idx 0, f idx 1]).add
      ((isSmoothOperator_index D fun idx => ![f idx 1, f idx 0]).smul
        (c := fun _ _ => -1) fun _ => contDiffOn_const)
  have hs : ContDiffOn ℝ ∞ (fun x => Real.sqrt (G x).det / 2) D :=
    ((contDiffOn_det hG).sqrt fun x hx => (hpos x hx).det_pos.ne').div_const 2
  have h := ((halt id).add ((IsSmoothOperator.sum Finset.univ fun γ _ =>
    IsSmoothOperator.sum Finset.univ fun δ _ => IsSmoothOperator.sum Finset.univ fun κ _ =>
      IsSmoothOperator.sum Finset.univ fun l _ => (halt fun _ => ![κ, l]).smul
        (c := fun idx x => tupleSign ![γ, δ, idx 0, idx 1] * (G x)⁻¹ γ κ * (G x)⁻¹ δ l)
        fun idx => (contDiffOn_const.mul (hi γ κ)).mul (hi δ l)).smul fun _ => hs)).smul
    (c := fun _ _ => 1 / 2) fun _ => contDiffOn_const
  refine (congrArg (IsSmoothOperator D) ?_).mp h
  funext w x idx
  simp [asdSymbol, selfDualPartTwo, hodgeStarTwo, sub_eq_add_neg]

/-- The self-dual part is alternating. -/
theorem asdSymbol_perm (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (w : TensorField 2) (x : Coord)
    (idx : Fin 2 → Fin 4) (σ : Equiv.Perm (Fin 2)) :
    asdSymbol G w x (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • asdSymbol G w x idx := by
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  have hidx : ∀ f : Fin 2 → Fin 4, f = ![f 0, f 1] := fun f => by
    funext s; fin_cases s <;> rfl
  rcases hσ with rfl | rfl
  · simp
  · rw [hidx (idx ∘ _), hidx idx]
    simp only [asdSymbol, selfDualPartTwo, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, cons_val_zero, cons_val_one]
    rw [hodgeStarTwo_swap, Equiv.Perm.sign_swap (by decide)]
    push_cast
    module

/-- The self-dual part is natural. -/
theorem asdSymbol_pull {G' : Coord → Matrix (Fin 4) (Fin 4) ℝ} {x y : Coord}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det) (hG : Jᵀ * G' y * J = G x)
    {R : Matrix (Fin 3) (Fin 3) ℝ} {w w' : TensorField 2}
    (h : ∀ idx, ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • w' y idx' = R *ᵥ w x idx)
    (idx : Fin 2 → Fin 4) :
    ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • asdSymbol G' w' y idx' =
      R *ᵥ asdSymbol G w x idx := by
  set v : (Fin 2 → Fin 4) → Fin 3 → ℝ := fun idx => w x ![idx 0, idx 1] - w x ![idx 1, idx 0]
  set v' : (Fin 2 → Fin 4) → Fin 3 → ℝ := fun idx => w' y ![idx 0, idx 1] - w' y ![idx 1, idx 0]
  have h1 : ∀ idx, R *ᵥ v idx =
      ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • v' idx' := fun idx => by
    simp only [v, v', mulVec_sub, ← h, sum_pair, Fin.prod_univ_two, cons_val_zero, cons_val_one,
      smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have h2 := hodgeStarTwo_pull hJ hG h1 idx
  rw [hodgeStarTwo_mulVec] at h2
  change ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) •
    ((1 / 2 : ℝ) • (v' idx' + hodgeStarTwo (G' y) v' idx')) =
      R *ᵥ ((1 / 2 : ℝ) • (v idx + hodgeStarTwo (G x) v idx))
  rw [mulVec_smul, mulVec_add, h1, h2, ← Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by module

/-- The trace is natural. -/
theorem traceSymbol_pull {G' : Coord → Matrix (Fin 4) (Fin 4) ℝ} {x y : Coord}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det) (hG : Jᵀ * G' y * J = G x)
    {R : Matrix (Fin 3) (Fin 3) ℝ} {w w' : TensorField 2}
    (h : ∀ idx, ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • w' y idx' = R *ᵥ w x idx)
    (idx idx' : Fin 0 → Fin 4) : traceSymbol G' w' y idx' = R *ᵥ traceSymbol G w x idx := by
  have e := sum_smul_pull J (G x)⁻¹ fun idx => (h idx).symm
  simp only [traceSymbol, mulVec_sum, mulVec_smul]
  rw [e, mul_inv_mul_transpose hJ hG]

end Operators

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- The operator `d_A⁺` for the connection of the bundle, from 1-forms to self-dual 2-forms. -/
def asdMap : B.forms 1 →ₗ[ℝ] B.selfDualForms :=
  have hs := fun i => isSmoothOperator_asdSymbol (B.contDiffOn_metric i) (B.posDef_metric i)
  (ConeBundle.firstOrderMap hs).codRestrict _ fun u =>
    ⟨ConeBundle.firstOrderMap_mem hs (fun _ _ _ _ _ _ => asdSymbol_perm _ _ _ _ _)
      (fun _ _ _ _ _ _ _ _ hJ hG h => asdSymbol_pull hJ hG h) u, fun i x hx => by
        rw [ConeBundle.firstOrderMap_apply hs u hx]
        exact selfDualPartTwo_selfDualPartTwo (B.posDef_metric i x hx) fun a b => by simp⟩

/-- The operator `-d_A^*` for the connection of the bundle, from 1-forms to 0-forms. -/
def codifferentialMap : B.forms 1 →ₗ[ℝ] B.forms 0 :=
  have ht := fun i => isSmoothOperator_traceSymbol (B.contDiffOn_metric i) (B.posDef_metric i)
  (ConeBundle.firstOrderMap ht).codRestrict _ <|
    ConeBundle.firstOrderMap_mem ht (fun _ _ _ _ σ _ => by rw [Subsingleton.elim σ 1]; simp)
      fun _ _ _ _ _ _ _ _ hJ hG h idx => by simpa using traceSymbol_pull hJ hG h idx _

/-- In the charts the operators are given by the formulas. -/
theorem smoothMaps_apply (a u : B.forms 1) (i : B.Index) (x : Coord) (hx : x ∈ B.coverDomain i) :
    (asdMap (B.shift a) u).1 i x =
        asdPlus (B.metric i) (B.addForm (a : B.Index → TensorField 1) i)
          ((u : B.Index → TensorField 1) i) x ∧
      (codifferentialMap (B.shift a) u).1 i x =
        negCodifferential (B.metric i) (B.addForm (a : B.Index → TensorField 1) i)
          ((u : B.Index → TensorField 1) i) x :=
  ⟨ConeBundle.firstOrderMap_apply (B := B.shift a) _ u hx,
    ConeBundle.firstOrderMap_apply (B := B.shift a) _ u hx⟩

/-! ### Existence and uniqueness -/

variable
  {H₁ Hp H₀ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {e₁ : B.forms 1 →ₗ[ℝ] H₁} {ep : B.selfDualForms →ₗ[ℝ] Hp} {e₀ : B.forms 0 →ₗ[ℝ] H₀}

theorem forms_ext {p : ℕ} {a b : B.Index → TensorField p} (ha : a ∈ B.forms p)
    (hb : b ∈ B.forms p) (h : ∀ i, ∀ x ∈ B.coverDomain i, a i x = b i x) : a = b := by
  funext i x
  by_cases hx : x ∈ B.coverDomain i
  · exact h i x hx
  · rw [ha.2.1 i x hx, hb.2.1 i x hx]

/-- There is at most one deformation operator of a point of `C_k`. -/
theorem unique {k : ℕ} {a : H₁} {T T' : H₁ →L[ℝ] Hp × H₀}
    (hc : B.IsSobolevCompletion 1 (k + 1) H₁ e₁)
    (hp : B.IsNormCompletion k B.selfDualForms Hp ep)
    (h₀ : B.IsSobolevCompletion 0 k H₀ e₀)
    (hT : B.IsAsdDeformationOperator k hc hp h₀ a T)
    (hT' : B.IsAsdDeformationOperator k hc hp h₀ a T') : T = T' := by
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff_seq_limit.1 (hc.1 a)
  choose an han using hs
  obtain rfl : s = fun n => e₁ (an n) := funext fun n => (han n).symm
  refine ContinuousLinearMap.ext fun y =>
    congrFun (hc.1.equalizer T.continuous T'.continuous (funext fun u => ?_)) y
  obtain ⟨v, f, hv, hf, hlim⟩ := hT an hs' u
  obtain ⟨v', f', hv', hf', hlim'⟩ := hT' an hs' u
  have ev : v = v' := funext fun n => Subtype.ext (forms_ext B (v n).2.1 (v' n).2.1
    fun i x hx => (hv n i x hx).trans (hv' n i x hx).symm)
  have ef : f = f' := funext fun n => Subtype.ext (forms_ext B (f n).2 (f' n).2
    fun i x hx => (hf n i x hx).trans (hf' n i x hx).symm)
  subst ev ef
  exact tendsto_nhds_unique hlim hlim'

/-- At a smooth connection the value on a smooth form is given by the formulas. -/
theorem smooth_value {k : ℕ} {T : H₁ →L[ℝ] Hp × H₀} (a u : B.forms 1)
    (h₁ : B.IsSobolevCompletion 1 (k + 1) H₁ e₁)
    (hp : B.IsNormCompletion k B.selfDualForms Hp ep)
    (h₀ : B.IsSobolevCompletion 0 k H₀ e₀)
    (h : B.IsAsdDeformationOperator k h₁ hp h₀ (e₁ a) T) :
    ∃ (v : B.selfDualForms) (f : B.forms 0), T (e₁ u) = (ep v, e₀ f) ∧
      ∀ i, ∀ x ∈ B.coverDomain i, (v : B.Index → TensorField 2) i x =
        asdPlus (B.metric i) (B.addForm (a : B.Index → TensorField 1) i)
          ((u : B.Index → TensorField 1) i) x ∧
        (f : B.Index → TensorField 0) i x =
          negCodifferential (B.metric i) (B.addForm (a : B.Index → TensorField 1) i)
            ((u : B.Index → TensorField 1) i) x := by
  obtain ⟨v, f, hv, hf, hlim⟩ := h (fun _ => a) tendsto_const_nhds u
  have ev : ∀ n, v n = v 0 := fun n => Subtype.ext (forms_ext B (v n).2.1 (v 0).2.1
    fun i x hx => (hv n i x hx).trans (hv 0 i x hx).symm)
  have ef : ∀ n, f n = f 0 := fun n => Subtype.ext (forms_ext B (f n).2 (f 0).2
    fun i x hx => (hf n i x hx).trans (hf 0 i x hx).symm)
  refine ⟨v 0, f 0, tendsto_nhds_unique hlim ?_, fun i x hx => ⟨hv 0 i x hx, hf 0 i x hx⟩⟩
  simp only [ev, ef]
  exact tendsto_const_nhds

/-- Each smooth singular connection has exactly one deformation operator. -/
theorem existsUnique {k : ℕ} (h₁ : B.IsSobolevCompletion 1 (k + 1) H₁ e₁)
    (hp : B.IsNormCompletion k B.selfDualForms Hp ep) (h₀ : B.IsSobolevCompletion 0 k H₀ e₀)
    (a : B.forms 1) : ∃! T, B.IsAsdDeformationOperator k h₁ hp h₀ (e₁ a) T := by
  have hN : B.selfDualForms ≤ B.forms 2 := fun _ h => h.1
  obtain ⟨L, hL⟩ := ConeBundle.exists_tendsto h₁ hN hp
    (fun i => isSmoothOperator_asdSymbol (B.contDiffOn_metric i) (B.posDef_metric i))
    (fun a => asdMap (B.shift a)) (fun a u i x hx => (smoothMaps_apply B a u i x hx).1) a
  obtain ⟨M, hM⟩ := ConeBundle.exists_tendsto h₁ le_rfl h₀
    (fun i => isSmoothOperator_traceSymbol (B.contDiffOn_metric i) (B.posDef_metric i))
    (fun a => codifferentialMap (B.shift a)) (fun a u i x hx => (smoothMaps_apply B a u i x hx).2) a
  have h : B.IsAsdDeformationOperator k h₁ hp h₀ (e₁ a) (L.prod M) := fun an han u =>
    ⟨fun n => asdMap (B.shift (an n)) u, fun n => codifferentialMap (B.shift (an n)) u,
      fun n i x hx => (smoothMaps_apply B (an n) u i x hx).1,
      fun n i x hx => (smoothMaps_apply B (an n) u i x hx).2,
      (hL an han u).prodMk_nhds (hM an han u)⟩
  exact ⟨_, h, fun _ hT' => unique B h₁ hp h₀ hT' h⟩

open ConeBundleSanity

/-- On the two spheres the Sobolev spaces exist for every index, and in them each smooth singular
connection has exactly one deformation operator. -/
theorem exists_spheres (k : ℕ) :
    ∃ (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℝ H₁) (_ : CompleteSpace H₁)
      (Hp : Type) (_ : NormedAddCommGroup Hp) (_ : InnerProductSpace ℝ Hp) (_ : CompleteSpace Hp)
      (H₀ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℝ H₀) (_ : CompleteSpace H₀)
      (e₁ : spheres.forms 1 →ₗ[ℝ] H₁) (ep : spheres.selfDualForms →ₗ[ℝ] Hp)
      (e₀ : spheres.forms 0 →ₗ[ℝ] H₀) (h₁ : spheres.IsSobolevCompletion 1 (k + 1) H₁ e₁)
      (hp : spheres.IsNormCompletion k spheres.selfDualForms Hp ep)
      (h₀ : spheres.IsSobolevCompletion 0 k H₀ e₀),
      ∀ a : spheres.forms 1, ∃! T, spheres.IsAsdDeformationOperator k h₁ hp h₀ (e₁ a) T := by
  obtain ⟨H₁, i₁, j₁, c₁, e₁, h₁⟩ := ConeBundle.exists_isNormCompletion
    SobolevRough.volume_ne_top (le_refl (spheres.forms 1)) (k + 1)
  obtain ⟨Hp, ip, jp, cp, ep, hp⟩ := ConeBundle.exists_isNormCompletion
    SobolevRough.volume_ne_top (show spheres.selfDualForms ≤ spheres.forms 2 from fun _ h => h.1) k
  obtain ⟨H₀, i₀, j₀, c₀, e₀, h₀⟩ := ConeBundle.exists_isNormCompletion
    SobolevRough.volume_ne_top (le_refl (spheres.forms 0)) k
  exact ⟨H₁, i₁, j₁, c₁, Hp, ip, jp, cp, H₀, i₀, j₀, c₀, e₁, ep, e₀, h₁, hp, h₀,
    existsUnique spheres h₁ hp h₀⟩

/-- At one point of the two spheres `-d^*` of an exact 1-form has the value `25 / 4`. -/
theorem negCodifferential_squareForm :
    negCodifferential gram (fun _ _ => 0) (squareForm.1 ((false, false) : Bool × Bool))
      ![2, 0, 1, 0] Fin.elim0 = (25 / 4 : ℝ) • SobolevRough.axisVec := by
  simp [negCodifferential, covDeriv_squareForm, SobolevRough.inv_gram, diagonal_apply, ite_and,
    gram_zero_zero]

/-- On the two spheres the zero map is not the deformation operator of the connection of the
bundle. -/
theorem not_isAsdDeformationOperator_zero {k : ℕ} {e₁ : spheres.forms 1 →ₗ[ℝ] H₁}
    {ep : spheres.selfDualForms →ₗ[ℝ] Hp} {e₀ : spheres.forms 0 →ₗ[ℝ] H₀}
    (h₁ : spheres.IsSobolevCompletion 1 (k + 1) H₁ e₁)
    (hp : spheres.IsNormCompletion k spheres.selfDualForms Hp ep)
    (h₀ : spheres.IsSobolevCompletion 0 k H₀ e₀) :
    ¬ spheres.IsAsdDeformationOperator k h₁ hp h₀ (e₁ 0) 0 := by
  intro h
  obtain ⟨v, f, hT, hvf⟩ := smooth_value spheres 0 squareForm h₁ hp h₀ h
  have hn : spheres.sobolevNormSq k f.1 = 0 := by
    have hf : e₀ f = 0 := congrArg Prod.snd hT.symm
    simpa [hf] using (h₀.2 f).symm
  let i : spheres.Index := ((false, false) : Bool × Bool)
  let r : Coord := ![2, 0, 1, 0]
  have hr : r ∈ spheres.coverDomain i := trivial
  have hz := ConeBundle.eq_zero_of_sobolevNormSq_eq_zero f.2 hn hr
    fun hS => one_ne_zero ((spheres.coverChart_mem_iff hr).1 hS).1
  have hA : spheres.addForm (0 : spheres.forms 1).1 i = fun _ _ => 0 := by
    funext x μ
    exact add_zero _
  have hv := (hvf i r hr).2
  rw [hz, hA] at hv
  have h2 : (0 : ℝ) = 25 / 4 * 1 :=
    congrFun ((congrFun hv Fin.elim0).trans negCodifferential_squareForm) 2
  norm_num at h2

end

end DeformationOperatorSanity
