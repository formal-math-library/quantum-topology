import Canon.Lemmas.Cuntz.IzumiEndo
import Canon.Lemmas.Cuntz.IzumiTables

/-!
# Izumi's system on the Cuntz algebra

The Cuntz algebra `Cuntz.Alg Haagerup.Letter` of the alphabet `s, t g` (`g ∈ ZMod 3`), with its
generators, the KMS functional of the weights `2, 1` at `q = 1 / d`, Izumi's endomorphism
`Haagerup.rho` and the automorphisms `Haagerup.alpha g`, is a term of the structure
`Haagerup.IzumiSystem`: the data and identities from which the model of the Haagerup subfactor is
built.

## Main definitions

* `Haagerup.izumiSystem`: the term of `Haagerup.IzumiSystem (Cuntz.Alg Haagerup.Letter)`.
-/

open Cuntz

namespace Haagerup

/-- The real number `1 / d`, as a complex number, is the inverse of the complex number `d`. -/
private theorem ofReal_d_inv : ((d⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ :=
  Complex.ofReal_inv d

/-- The inverse of `d` is positive. -/
private theorem d_inv_pos : 0 < (d⁻¹ : ℝ) :=
  inv_pos.2 d_pos

/-- Izumi's system on the Cuntz algebra of the alphabet `Letter`: the generators, the KMS
functional of the weights of the letters at `1 / d`, the endomorphism `rho` and the action
`alpha` of `ZMod 3`. -/
noncomputable def izumiSystem : IzumiSystem (Alg Letter) where
  v := Alg.s
  cuntz := Alg.isCuntzFamily_s
  span_wordUnit := Alg.span_nf
  ω := Alg.kms letterWeight d⁻¹
  ω_wordUnit p := by
    rw [← ofReal_d_inv]
    exact Alg.kms_nf d_inv_sum p
  ω_nonneg x := Alg.kms_star_mul_self_nonneg d_inv_pos d_inv_sum x
  ω_mul_comm k a ha b := by
    rw [← ofReal_d_inv]
    exact Alg.kms_mul_comm d_inv_pos d_inv_sum ha b
  ρ := rho
  α := alpha
  α_s := alpha_S
  α_t := alpha_T
  α_zero := alpha_zero
  α_add := alpha_add
  α_mem_graded g _ _ hx := alpha_mem_graded g hx
  ω_α := kms_alpha
  α_ρ := alpha_rho
  ρ_mem_graded _ _ hx := rho_mem_graded hx
  ω_ρ := kms_rho
  star_s_mul_ρ_s := by
    rw [rho_s, star_s_mul_rhoFam_s Alg.isCuntzFamily_s, ofReal_d_inv]
  star_t_mul_ρ_s := by
    rw [rho_s, star_t_mul_rhoFam_s Alg.isCuntzFamily_s, Complex.ofReal_inv]
  ρ_ρ_mul_s := rho_rho_mul_S
  ρ_ρ_mul_t := rho_rho_mul_T
  ρ_t_mul_s g := by
    rw [rho_s, rhoFam_t_mul_s Alg.isCuntzFamily_s]
  qsystem := by
    have h := rhoFam_qSystem (v := (Alg.s : Letter → Alg Letter)) Alg.isCuntzFamily_s
    rw [Complex.ofReal_sub, Complex.ofReal_one] at h
    rw [rho_s, rho_s]
    exact h

end Haagerup
