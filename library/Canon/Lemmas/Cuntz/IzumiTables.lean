import Canon.Lemmas.Cuntz.Izumi

/-!
# Izumi's endomorphism for `ℤ/3`: the tables of the substitution

For a Cuntz family `v` indexed by the letters (`v none = s`, `v (some g) = t g`) in a complex
star-algebra, this file computes the products of the adjoints of the generators with the images
`Haagerup.rhoFam v` of the generators under Izumi's substitution `ρ`:

* `s⋆ ρ(s) = 1 / d` and `s⋆ ρ(t_g) = d^(-1/2) t_{-g}⋆`,
* `t_a⋆ ρ(s) = d^(-1/2) t_a` and
  `t_a⋆ ρ(t_g) = δ_{a,-g} s s⋆ + ∑ k, A(a + g, k) t_{a+k} t_{k-g}⋆`,
* `ρ(t_g) s = t_{-g} s`.

Only the shape of the substitution and the Cuntz relations `(v i)⋆ v j = δ_{ij}` enter; the
values of the structure constants `Haagerup.izumiA` play no role.
-/

namespace Haagerup

open Cuntz

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- The table entry `s⋆ ρ(s) = 1 / d`. -/
theorem star_s_mul_rhoFam_s {v : Letter → B} (hv : IsCuntzFamily v) :
    star (v none) * rhoFam v none = ((d⁻¹ : ℝ) : ℂ) • 1 := by
  rw [rhoFam, mul_add, mul_smul_comm, mul_smul_comm, Finset.mul_sum, hv.star_mul]
  simp [← mul_assoc, hv.star_mul]

/-- The table entry `s⋆ ρ(t_g) = d^(-1/2) t_{-g}⋆`. -/
theorem star_s_mul_rhoFam_t {v : Letter → B} (hv : IsCuntzFamily v) (g : ZMod 3) :
    star (v none) * rhoFam v (some g) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • star (v (some (-g))) := by
  rw [rhoFam, mul_add, mul_add, mul_smul_comm, Finset.mul_sum]
  simp [← mul_assoc, hv.star_mul, Finset.mul_sum]

/-- The table entry `t_a⋆ ρ(s) = d^(-1/2) t_a`. -/
theorem star_t_mul_rhoFam_s {v : Letter → B} (hv : IsCuntzFamily v) (a : ZMod 3) :
    star (v (some a)) * rhoFam v none = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • v (some a) := by
  rw [rhoFam, mul_add, mul_smul_comm, mul_smul_comm, Finset.mul_sum, hv.star_mul]
  simp [← mul_assoc, hv.star_mul]

/-- The table entry `t_a⋆ ρ(t_g) = δ_{a,-g} s s⋆ + ∑ k, A(a + g, k) t_{a+k} t_{k-g}⋆`. -/
theorem star_t_mul_rhoFam_t {v : Letter → B} (hv : IsCuntzFamily v) (a g : ZMod 3) :
    star (v (some a)) * rhoFam v (some g) =
      (if a = -g then v none * star (v none) else 0) +
        ∑ k : ZMod 3, izumiA (a + g) k • (v (some (a + k)) * star (v (some (k - g)))) := by
  have h1 : ∀ x : ZMod 3, a = x - g ↔ x = a + g := fun x =>
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  have h2 : ∀ k : ZMod 3, a + g + k - g = a + k := fun k => by abel
  rw [rhoFam, mul_add, mul_add, mul_smul_comm, Finset.mul_sum]
  simp [← mul_assoc, hv.star_mul, Finset.mul_sum, h1, h2]

/-- The image of `t_g` under the substitution agrees with `t_{-g}` in front of `s`:
`ρ(t_g) s = t_{-g} s`. -/
theorem rhoFam_t_mul_s {v : Letter → B} (hv : IsCuntzFamily v) (g : ZMod 3) :
    rhoFam v (some g) * v none = v (some (-g)) * v none := by
  rw [rhoFam, add_mul, add_mul, smul_mul_assoc, Finset.sum_mul]
  simp [mul_assoc, hv.star_mul, Finset.sum_mul]

end Haagerup
