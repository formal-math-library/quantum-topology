/-
Every Hermitian plane with a Clifford multiplication by vectors of three-space is the space of
quaternions with the structures of the frame model.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The spinor space of dimension three

The spin representation is a complex plane `V` with a Hermitian metric on which three orthonormal
vectors act by skew-Hermitian maps `c 0, c 1, c 2` with
`c i c j + c j c i = -2 δ i j` and `c 0 c 1 c 2 = -1`.  For a unit vector `ψ` of `V` the map
`q ↦ c(q) ψ` identifies the quaternions with `V`.  Under it left multiplication by imaginary
quaternions is Clifford multiplication, and the complex structure and the Hermitian metric are
`SeibergWitten.spinorSMul` and `SeibergWitten.spinorInner` for a unit vector `n`.

## Main definitions and results

* `Checks.SeibergWitten.IsCliffordTriple c`: the relations of the three maps.
* `Checks.SeibergWitten.spinorMap c ψ`: the map `q ↦ c(q) ψ`.
* `Checks.SeibergWitten.structureVector c ψ`: the vector `n`.
* `Checks.SeibergWitten.IsCliffordTriple.spinorMap_clifford`,
  `Checks.SeibergWitten.IsCliffordTriple.spinorMap_spinorSMul`,
  `Checks.SeibergWitten.IsCliffordTriple.inner_spinorMap`: the three structures agree.
-/

open Quaternion Module SeibergWitten
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Checks.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The maps `c 0, c 1, c 2` are the Clifford multiplications by a positively oriented orthonormal
basis of three-space in a spin representation: skew-Hermitian maps with
`c i c j + c j c i = -2 δ i j` and `c 0 c 1 c 2 = -1`. -/
structure IsCliffordTriple (c : Fin 3 → V →ₗ[ℂ] V) : Prop where
  /-- The vectors have square `-1`. -/
  apply_self : ∀ i s, c i (c i s) = -s
  /-- Different vectors anticommute. -/
  apply_comm : ∀ i j s, i ≠ j → c i (c j s) = -c j (c i s)
  /-- The volume element is `-1`. -/
  apply_volume : ∀ s, c 0 (c 1 (c 2 s)) = -s
  /-- The maps are skew-Hermitian. -/
  inner_apply : ∀ i s t, ⟪c i s, t⟫_ℂ = -⟪s, c i t⟫_ℂ

/-- The map `q ↦ c(q) ψ`, where the quaternion `q` acts by its real part and by the Clifford
multiplication with its imaginary part. -/
def spinorMap (c : Fin 3 → V →ₗ[ℂ] V) (ψ : V) : ℍ[ℝ] →ₗ[ℝ] V where
  toFun q := q.re • ψ + q.imI • c 0 ψ + q.imJ • c 1 ψ + q.imK • c 2 ψ
  map_add' p q := by simp only [re_add, imI_add, imJ_add, imK_add]; module
  map_smul' r q := by
    simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul, RingHom.id_apply]; module

/-- The value of the map `q ↦ c(q) ψ`, in terms of the four components of the quaternion. -/
theorem spinorMap_apply (c : Fin 3 → V →ₗ[ℂ] V) (ψ : V) (q : ℍ[ℝ]) :
    spinorMap c ψ q = q.re • ψ + q.imI • c 0 ψ + q.imJ • c 1 ψ + q.imK • c 2 ψ := rfl

/-- The imaginary units go to the Clifford multiples of the vector. -/
theorem spinorMap_imQ_single (c : Fin 3 → V →ₗ[ℂ] V) (ψ : V) (i : Fin 3) :
    spinorMap c ψ (imQ (Pi.single i 1)) = c i ψ := by
  fin_cases i <;> simp [spinorMap_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The vector `n` for which the multiplication by `i` on the spinors `c(q) ψ` is the right
multiplication of `q` by `-n`: its components are `-Re ⟨c i ψ, i ψ⟩`. -/
def structureVector (c : Fin 3 → V →ₗ[ℂ] V) (ψ : V) (i : Fin 3) : ℝ :=
  -(⟪c i ψ, Complex.I • ψ⟫_ℂ).re

namespace IsCliffordTriple

variable {c : Fin 3 → V →ₗ[ℂ] V} (hc : IsCliffordTriple c) {ψ : V}
include hc

/-- The products of two of the maps. -/
theorem apply_apply (s : V) :
    c 0 (c 1 s) = c 2 s ∧ c 1 (c 2 s) = c 0 s ∧ c 2 (c 0 s) = c 1 s ∧
      c 1 (c 0 s) = -c 2 s ∧ c 2 (c 1 s) = -c 0 s ∧ c 0 (c 2 s) = -c 1 s := by
  have h0 : c 0 (c 1 s) = c 2 s := by
    have h := hc.apply_volume (c 2 s)
    rwa [hc.apply_self, map_neg, map_neg, neg_inj] at h
  have h1 : c 1 (c 2 s) = c 0 s := by
    have h := congrArg (c 0) (hc.apply_volume s)
    rwa [hc.apply_self, map_neg, neg_inj] at h
  have h2 : c 0 (c 2 s) = -c 1 s := by rw [← h0, hc.apply_self]
  refine ⟨h0, h1, ?_, ?_, ?_, h2⟩
  · rw [hc.apply_comm 2 0 s (by decide), h2, neg_neg]
  · rw [hc.apply_comm 1 0 s (by decide), h0]
  · rw [hc.apply_comm 2 1 s (by decide), h1]

/-- Clifford multiplication is left multiplication with imaginary quaternions. -/
theorem spinorMap_clifford (v : Fin 3 → ℝ) (q : ℍ[ℝ]) :
    spinorMap c ψ (clifford v q) = ∑ i, v i • c i (spinorMap c ψ q) := by
  obtain ⟨h01, h12, h20, h10, h21, h02⟩ := hc.apply_apply ψ
  have h : ∀ i (r : ℝ) (s : V), c i (r • s) = r • c i s := fun i r s => by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [Fin.sum_univ_three, spinorMap_apply, clifford, re_mul, imI_mul, imJ_mul, imK_mul,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK, map_add, h, hc.apply_self, h01, h12, h20, h10, h21, h02]
  module

/-- The map is a morphism of modules over the quaternions. -/
theorem spinorMap_mul (p q : ℍ[ℝ]) :
    spinorMap c ψ (q * p) = spinorMap c (spinorMap c ψ p) q := by
  have h : q * p = q.re • p + clifford ![q.imI, q.imJ, q.imK] p := by
    ext <;> simp [clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [h, map_add, map_smul, hc.spinorMap_clifford, Fin.sum_univ_three, spinorMap_apply c _ q]
  simp [add_assoc]

/-- The Hermitian products of the spinors `ψ` and `c i ψ`. -/
theorem inner_apply_self (hψ : ‖ψ‖ = 1) (i : Fin 3) :
    ⟪c i ψ, ψ⟫_ℂ = Complex.I * structureVector c ψ i ∧
      ⟪ψ, c i ψ⟫_ℂ = -(Complex.I * structureVector c ψ i) ∧ ⟪c i ψ, c i ψ⟫_ℂ = 1 := by
  have h1 : ⟪c i ψ, ψ⟫_ℂ = Complex.I * structureVector c ψ i := by
    have h := hc.inner_apply i ψ ψ
    rw [← inner_conj_symm ψ (c i ψ)] at h
    have h' := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.conj_re] at h'
    refine Complex.ext ?_ ?_
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
    · simp [structureVector, inner_smul_right]
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1, hc.inner_apply, neg_neg]
  · rw [hc.inner_apply, hc.apply_self, inner_neg_right, neg_neg, inner_self_eq_norm_sq_to_K, hψ]
    simp

/-- **The Hermitian metrics agree.** -/
theorem inner_spinorMap (hψ : ‖ψ‖ = 1) (p q : ℍ[ℝ]) :
    ⟪spinorMap c ψ q, spinorMap c ψ p⟫_ℂ = spinorInner (structureVector c ψ) p q := by
  obtain ⟨h01, h12, h20, h10, h21, h02⟩ := hc.apply_apply ψ
  have h := hc.inner_apply_self hψ
  have h' : ∀ i j, ⟪c i ψ, c j ψ⟫_ℂ = -⟪ψ, c i (c j ψ)⟫_ℂ := fun i j => hc.inner_apply i _ _
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hs : ∀ (r : ℝ) (s : V), r • s = (r : ℂ) • s := fun r s => (Complex.coe_smul r s).symm
  simp only [spinorMap_apply, hs, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, h', h01, h12, h20, h10, h21, h02, hc.apply_self,
    inner_neg_right, (h _).1, (h _).2.1, hψψ]
  refine Complex.ext ?_ ?_
  · simp [spinorInner]
  · simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- The map preserves the norm. -/
theorem norm_spinorMap (hψ : ‖ψ‖ = 1) (q : ℍ[ℝ]) : ‖spinorMap c ψ q‖ = ‖q‖ := by
  have h := congrArg Complex.re (hc.inner_spinorMap hψ q q)
  have h1 : ‖spinorMap c ψ q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine h.trans ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [spinorInner, Quaternion.normSq_def]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The map is an isometry of the quaternions onto the spinor plane. -/
theorem bijective_spinorMap (hψ : ‖ψ‖ = 1) (hV : finrank ℂ V = 2) :
    Function.Bijective (spinorMap c ψ) := by
  have := FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by omega)
  have := FiniteDimensional.complexToReal V
  have hinj : Function.Injective (spinorMap c ψ) :=
    (injective_iff_map_eq_zero _).2 fun q hq => by
      rw [← norm_eq_zero, ← hc.norm_spinorMap hψ, hq, norm_zero]
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Quaternion.finrank_eq_four, finrank_real_of_complex, hV]

/-- The multiplication by `i` of the spinor `ψ`, and the length of the vector `n`. -/
theorem spinorMap_structureVector (hψ : ‖ψ‖ = 1) (hV : finrank ℂ V = 2) :
    spinorMap c ψ (-imQ (structureVector c ψ)) = Complex.I • ψ ∧
      structureVector c ψ ⬝ᵥ structureVector c ψ = 1 := by
  obtain ⟨w, hw⟩ := (hc.bijective_spinorMap hψ hV).2 (Complex.I • ψ)
  have key : ∀ p : ℍ[ℝ], (⟪spinorMap c ψ p, Complex.I • ψ⟫_ℂ).re = (w * star p).re := fun p => by
    rw [← hw, hc.inner_spinorMap hψ]
    rfl
  have h0 := key 1
  have h1 := key (imQ (Pi.single 0 1))
  have h2 := key (imQ (Pi.single 1 1))
  have h3 := key (imQ (Pi.single 2 1))
  simp [spinorMap_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK, inner_smul_right] at h0 h1 h2 h3
  have hw' : w = -imQ (structureVector c ψ) := by
    ext
    · simp [← h0, hψ, imQ_re]
    · simp [← h1, structureVector, inner_smul_right, imQ_imI]
    · simp [← h2, structureVector, inner_smul_right, imQ_imJ]
    · simp [← h3, structureVector, inner_smul_right, imQ_imK]
  refine ⟨hw' ▸ hw, ?_⟩
  have h := hc.norm_spinorMap hψ w
  rw [hw, norm_smul, hψ, Complex.norm_I, hw', norm_neg] at h
  have h4 := Quaternion.normSq_eq_norm_mul_self (imQ (structureVector c ψ))
  rw [← h, Quaternion.normSq_def'] at h4
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three] at h4 ⊢
  linarith

/-- **The complex structures agree.** -/
theorem spinorMap_spinorSMul (hψ : ‖ψ‖ = 1) (hV : finrank ℂ V = 2) (z : ℂ) (q : ℍ[ℝ]) :
    spinorMap c ψ (spinorSMul (structureVector c ψ) z q) = z • spinorMap c ψ q := by
  have h : spinorSMul (structureVector c ψ) z q =
      z.re • q + z.im • (q * -imQ (structureVector c ψ)) := by
    rw [spinorSMul, mul_sub, mul_smul_comm, Quaternion.mul_coe_eq_smul, mul_neg, smul_neg,
      sub_eq_add_neg]
  have hI : spinorMap c (Complex.I • ψ) q = Complex.I • spinorMap c ψ q := by
    have hs : ∀ (r : ℝ) (s : V), r • s = (r : ℂ) • s := fun r s => (Complex.coe_smul r s).symm
    simp only [spinorMap_apply, map_smul, smul_add, hs, smul_comm Complex.I]
  rw [h, map_add, map_smul, map_smul, hc.spinorMap_mul, (hc.spinorMap_structureVector hψ hV).1, hI]
  conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

end IsCliffordTriple

end Checks.SeibergWitten
