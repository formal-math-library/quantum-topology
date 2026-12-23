/-
The cubic density of a product.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.VolumePrimitive

/-!
# The cubic density of a product

The cubic density of `S V⁻¹` is that of `S` minus that of `V` up to the exterior derivative of the
2-form `-1/2 tr (A ∧ B)`, where `A = S⁻¹ dS` and `B = V⁻¹ dV`. The density of a map that depends
on two functions only is zero.

## Main definitions and results

* `FiniteTypeFoundations.mcMatrix`: the values of `g⁻¹ dg` on the axes.
* `FiniteTypeFoundations.mixedLeft`, `mixedRight`: the factors of the 2-form.
* `FiniteTypeFoundations.divergence_mixed`: the exterior derivative.
* `FiniteTypeFoundations.cubicDensity_eq_zero_of_span`: two parameters.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {n : ℕ}

/-- The matrix of the values of `g⁻¹ dg` on an axis. -/
def mcMatrix (f : UpperHalfSpace → SL(n, ℂ)) (x : ℂ × ℝ) (a : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => mcForm f i j x a

/-- The left factors of the 2-form of a product. -/
def mixedLeft (S : UpperHalfSpace → SL(n, ℂ)) (p : Fin n × Fin n) (x : ℂ × ℝ) : Fin 3 → ℂ :=
  (-(1 / 2) : ℂ) • mcForm S p.1 p.2 x

/-- The right factors of the 2-form of a product. -/
def mixedRight (V : UpperHalfSpace → SL(n, ℂ)) (p : Fin n × Fin n) : ℂ × ℝ → Fin 3 → ℂ :=
  mcForm V p.2 p.1

variable {S V f : UpperHalfSpace → SL(n, ℂ)} {x : ℂ × ℝ}

/-- The density is a trace. -/
theorem cubicDensity_eq_trace (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x) :
    cubicDensity f x = -(1 / 2) * (mcMatrix f x 0 *
      (mcMatrix f x 1 * mcMatrix f x 2 - mcMatrix f x 2 * mcMatrix f x 1)).trace := by
  have h : ∀ a, (Matrix.of (matrixEntries f x))⁻¹ *
      Matrix.of (fderiv ℝ (matrixEntries f) x (coordAxis a)) = mcMatrix f x a := fun a =>
    Matrix.ext fun i j => inv_mul_fderiv_apply hx hf a i j
  rw [← h, ← h, ← h]
  rfl

/-- A map whose differential depends on two forms has density zero. -/
theorem cubicDensity_eq_zero_of_span (hx : 0 < x.2)
    (hf : DifferentiableAt ℝ (matrixEntries f) x) {U W : Fin 3 → ℂ} (u w : Fin n → Fin n → ℂ)
    (h : ∀ i j, gradient (fun y => matrixEntries f y i j) x = u i j • U + w i j • W) :
    cubicDensity f x = 0 := by
  rw [cubicDensity_eq_sum_triple hx hf, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have hm : ∀ i j, mcForm f i j x = (∑ k, matrixEntries (fun p => (f p)⁻¹) x i k * u k j) • U +
      (∑ k, matrixEntries (fun p => (f p)⁻¹) x i k * w k j) • W := fun i j => by
    simp only [mcForm, h, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  rw [hm i j, hm j k, hm k i]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The form of `S V⁻¹`. -/
theorem mcMatrix_mul_inv (hx : 0 < x.2) (hS : DifferentiableAt ℝ (matrixEntries S) x)
    (hV : DifferentiableAt ℝ (matrixEntries V) x) (a : Fin 3) :
    mcMatrix (fun p => S p * (V p)⁻¹) x a = Matrix.of (matrixEntries V x) *
      (mcMatrix S x a - mcMatrix V x a) * Matrix.of (matrixEntries (fun p => (V p)⁻¹) x) := by
  set MS : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries S x)
  set MS' : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries (fun p => (S p)⁻¹) x)
  set MV : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries V x)
  set MV' : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries (fun p => (V p)⁻¹) x)
  have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
  have h1 : MS' * MS = 1 := Matrix.ext fun i j => sum_matrixEntries_inv_mul hx i j
  have dS : ∀ i k, gradient (fun y => matrixEntries S y i k) x a = (MS * mcMatrix S x a) i k := by
    intro i k
    have h2 : MS * MS' = 1 := Matrix.ext fun i j => sum_matrixEntries_mul_inv hx i j
    have hmc : mcMatrix S x a =
        MS' * Matrix.of fun k j => gradient (fun y => matrixEntries S y k j) x a := by
      ext i j
      simp [mcMatrix, mcForm, MS', Matrix.mul_apply, Finset.sum_apply]
    rw [hmc, ← mul_assoc, h2, one_mul]
    rfl
  have dV : ∀ k j, gradient (fun y => matrixEntries (fun p => (V p)⁻¹) y k j) x a =
      -(mcMatrix V x a * MV') k j := fun k j => by
    rw [gradient_matrixEntries_inv hx hV]
    simp [mcMatrix, MV', Matrix.mul_apply, Finset.sum_apply]
  have hdS : ∀ i k, DifferentiableAt ℝ (fun y => matrixEntries S y i k) x := fun i k =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hS i) k
  have hprod : ∀ i j, gradient (fun y => matrixEntries (fun p => S p * (V p)⁻¹) y i j) x a =
      (MS * (mcMatrix S x a - mcMatrix V x a) * MV') i j := fun i j => by
    have hev : (fun y => matrixEntries (fun p => S p * (V p)⁻¹) y i j) =ᶠ[𝓝 x]
        fun y => ∑ k : Fin n, matrixEntries S y i k * matrixEntries (fun p => (V p)⁻¹) y k j :=
      eventually_of_mem hU fun y hy => by
        obtain ⟨q, rfl⟩ := exists_coords_eq hy
        simp only [matrixEntries_coords]
        exact (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul (S q) (V q)⁻¹) i) j).trans Matrix.mul_apply
    rw [gradient_congr hev,
      gradient_sum _ fun k _ => (hdS i k).fun_mul (differentiableAt_matrixEntries_inv hx hV k j),
      Finset.sum_apply]
    simp only [gradient_mul (hdS i _) (differentiableAt_matrixEntries_inv hx hV _ j),
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, dS, dV]
    rw [show MS * (mcMatrix S x a - mcMatrix V x a) * MV' = MS * -(mcMatrix V x a * MV') +
      MS * mcMatrix S x a * MV' by noncomm_ring]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_add_distrib,
      MS, MV', Matrix.of_apply]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hinv : Matrix.of (matrixEntries (fun p => (S p * (V p)⁻¹)⁻¹) x) = MV * MS' := by
    obtain ⟨q, rfl⟩ := exists_coords_eq hx
    ext i j
    simp only [MV, MS', matrixEntries_coords, Matrix.of_apply, _root_.mul_inv_rev, inv_inv]
    exact congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul (V q) (S q)⁻¹) i) j
  have : mcMatrix (fun p => S p * (V p)⁻¹) x a =
      Matrix.of (matrixEntries (fun p => (S p * (V p)⁻¹)⁻¹) x) *
        (MS * (mcMatrix S x a - mcMatrix V x a) * MV') := by
    ext i j
    rw [Matrix.mul_apply]
    show mcForm (fun p => S p * (V p)⁻¹) i j x a = _
    rw [mcForm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hprod]
    rfl
  rw [this, hinv, show MV * MS' * (MS * (mcMatrix S x a - mcMatrix V x a) * MV') =
    MV * (MS' * MS) * (mcMatrix S x a - mcMatrix V x a) * MV' by noncomm_ring, h1, mul_one]

/-- A sum of triple products is an antisymmetrised trace. -/
theorem sum_triple_eq_trace (P Q R : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ∑ k, (fun a => P a i k) ⬝ᵥ ((fun a => Q a k j) ⨯₃ fun a => R a j i) =
      (P 0 * (Q 1 * R 2 - Q 2 * R 1)).trace + (P 1 * (Q 2 * R 0 - Q 0 * R 2)).trace +
        (P 2 * (Q 0 * R 1 - Q 1 * R 0)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- **The exterior derivative of the mixed 2-form.** -/
theorem divergence_mixed (hx : 0 < x.2) (hS : ContDiffOn ℝ ∞ (matrixEntries S) {x | 0 < x.2})
    (hV : ContDiffOn ℝ ∞ (matrixEntries V) {x | 0 < x.2})
    (hF : DifferentiableAt ℝ (matrixEntries fun p => S p * (V p)⁻¹) x) :
    divergence (fun y => ∑ p, mixedLeft S p y ⨯₃ mixedRight V p y) x =
      cubicDensity (fun p => S p * (V p)⁻¹) x - cubicDensity S x + cubicDensity V x := by
  have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
  have dS : DifferentiableAt ℝ (matrixEntries S) x :=
    (hS.differentiableOn (by simp)).differentiableAt hU
  have dV : DifferentiableAt ℝ (matrixEntries V) x :=
    (hV.differentiableOn (by simp)).differentiableAt hU
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  have dA : ∀ i j, DifferentiableAt ℝ (mcForm S i j) x := fun i j =>
    (contDiffAt_mcForm hm hx hS i j).differentiableAt one_ne_zero
  have dB : ∀ i j, DifferentiableAt ℝ (mcForm V i j) x := fun i j =>
    (contDiffAt_mcForm hm hx hV i j).differentiableAt one_ne_zero
  set A := mcMatrix S x
  set B := mcMatrix V x
  have hconj : ∀ a, mcMatrix (fun p => S p * (V p)⁻¹) x a = Matrix.of (matrixEntries V x) *
      (A a - B a) * Matrix.of (matrixEntries (fun p => (V p)⁻¹) x) :=
    mcMatrix_mul_inv hx dS dV
  set MV : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries V x)
  set MV' : Matrix (Fin n) (Fin n) ℂ := Matrix.of (matrixEntries (fun p => (V p)⁻¹) x)
  have hVV : MV' * MV = 1 := Matrix.ext fun i j => sum_matrixEntries_inv_mul hx i j
  have hF' : cubicDensity (fun p => S p * (V p)⁻¹) x = -(1 / 2) * ((A 0 - B 0) *
      ((A 1 - B 1) * (A 2 - B 2) - (A 2 - B 2) * (A 1 - B 1))).trace := by
    rw [cubicDensity_eq_trace hx hF, hconj, hconj, hconj]
    congr 1
    generalize A 0 - B 0 = P, A 1 - B 1 = Q, A 2 - B 2 = R
    rw [show MV * P * MV' * (MV * Q * MV' * (MV * R * MV') - MV * R * MV' * (MV * Q * MV')) =
      MV * (P * ((MV' * MV) * (Q * (MV' * MV) * R - R * (MV' * MV) * Q))) * MV' by noncomm_ring,
      Matrix.trace_mul_cycle, hVV, one_mul, one_mul, mul_one, mul_one]
  have hdiv : divergence (fun y => ∑ p, mixedLeft S p y ⨯₃ mixedRight V p y) x =
      1 / 2 * ((∑ i, ∑ j, ∑ k, (fun a => A a i k) ⬝ᵥ ((fun a => A a k j) ⨯₃ fun a => B a j i)) -
        ∑ i, ∑ j, ∑ k, (fun a => A a i j) ⬝ᵥ ((fun a => B a j k) ⨯₃ fun a => B a k i)) := by
    rw [divergence_sum _ fun p _ =>
      differentiableAt_cross (α := mixedLeft S p) (β := mixedRight V p)
        ((dA p.1 p.2).const_smul (-(1 / 2) : ℂ) : DifferentiableAt ℝ (mixedLeft S p) x)
        (dB p.2 p.1), Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun y => mixedLeft S (i, j) y ⨯₃ mixedRight V (i, j) y) =
      fun y => ((-(1 / 2) : ℂ) • mcForm S i j y) ⨯₃ mcForm V j i y from rfl,
      divergence_cross (α := fun y => (-(1 / 2) : ℂ) • mcForm S i j y) ((dA i j).const_smul (-(1 / 2) : ℂ))
        (dB j i), curl_const_smul _ (dA i j),
      curl_mcForm hx (hS.of_le two_le_infty), curl_mcForm hx (hV.of_le two_le_infty)]
    simp only [smul_dotProduct, neg_dotProduct, dotProduct_neg, sum_dotProduct, dotProduct_sum,
      smul_eq_mul]
    have e1 : ∀ k, mcForm S i k x ⬝ᵥ (mcForm S k j x ⨯₃ mcForm V j i x) =
        (mcForm S i k x ⨯₃ mcForm S k j x) ⬝ᵥ mcForm V j i x := fun k => by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
      ring
    change _ = 1 / 2 * ((∑ k, mcForm S i k x ⬝ᵥ (mcForm S k j x ⨯₃ mcForm V j i x)) -
      ∑ k, mcForm S i j x ⬝ᵥ (mcForm V j k x ⨯₃ mcForm V k i x))
    simp only [e1, Finset.sum_neg_distrib, neg_mul, ← Finset.mul_sum]
    ring_nf
  have hswap : ∑ i, ∑ j, ∑ k, (fun a => A a i j) ⬝ᵥ ((fun a => B a j k) ⨯₃ fun a => B a k i) =
      ∑ i, ∑ j, ∑ k, (fun a => A a i k) ⬝ᵥ ((fun a => B a k j) ⨯₃ fun a => B a j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hdiv, hswap, hF', cubicDensity_eq_trace hx dS, cubicDensity_eq_trace hx dV,
    sum_triple_eq_trace A A B, sum_triple_eq_trace A B B]
  show _ = -(1 / 2) * _ - -(1 / 2) * (A 0 * (A 1 * A 2 - A 2 * A 1)).trace +
    -(1 / 2) * (B 0 * (B 1 * B 2 - B 2 * B 1)).trace
  generalize A 0 = P₀, A 1 = P₁, A 2 = P₂, B 0 = Q₀, B 1 = Q₁, B 2 = Q₂
  simp only [mul_sub, sub_mul, Matrix.trace_sub]
  have c : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ, (X * (Y * Z)).trace = (Y * (Z * X)).trace :=
    fun X Y Z => by rw [trace_mul_comm, mul_assoc]
  linear_combination (1 / 2 : ℂ) * (c P₂ P₀ Q₁ + c Q₀ P₂ P₁ + c Q₀ P₁ Q₂ + c P₁ Q₀ Q₂ -
    c Q₀ P₁ P₂ - c P₁ P₀ Q₂ - c P₂ Q₀ Q₁ - c Q₀ P₂ Q₁)

end FiniteTypeFoundations

end
