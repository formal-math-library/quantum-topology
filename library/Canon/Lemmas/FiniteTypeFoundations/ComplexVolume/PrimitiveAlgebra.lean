/-
The algebra of the primitive of the difference of the Chern–Simons form and the volume form.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.VectorCalculus
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The algebra of the volume primitive

Let `a`, `b`, `c` be the entries of `g⁻¹ dg` and `(z, t)` the point carried by `g⁻¹`. These are
identities between the 1-forms that they define at one point, with `ζ = Dz/t`, `ω = Dt/t`,
`s = a - z c`, `e = t c`, where `D` is the differential covariant under `g`; primes denote
complex conjugates, which are independent variables here.

## Main results

* `FiniteTypeFoundations.curl_zeta_eq`, `curl_height_eq`, `curl_diag_eq`: the structure equations.
* `FiniteTypeFoundations.primitive_identity`: the exterior derivative of the primitive.
* `FiniteTypeFoundations.trace_hermitian_variation`: the covariant volume form by traces.
-/

noncomputable section

open Matrix

namespace FiniteTypeFoundations

/-- The structure equation of `ζ`. -/
theorem curl_zeta_eq (a b c dz a' c' dt ζ ω s s' e' : Fin 3 → ℂ) (z z' t : ℂ) (ht : t ≠ 0)
    (hζ : ζ = t⁻¹ • (dz + b + (2 * z) • a - z ^ 2 • c + t ^ 2 • c'))
    (hω : ω = t⁻¹ • dt + (a - z • c) + (a' - z' • c'))
    (hs : s = a - z • c) (hs' : s' = a' - z' • c') (he' : e' = t • c') :
    (-(t ^ 2)⁻¹ • dt) ⨯₃ (dz + b + (2 * z) • a - z ^ 2 • c + t ^ 2 • c') +
        t⁻¹ • (-(2 : ℂ) • (a ⨯₃ b) + ((2 : ℂ) • dz ⨯₃ a + (2 * z) • -(b ⨯₃ c)) -
          ((2 * z) • dz ⨯₃ c + z ^ 2 • (-(2 : ℂ) • (c ⨯₃ a))) +
            ((2 * t) • dt ⨯₃ c' + t ^ 2 • (-(2 : ℂ) • (c' ⨯₃ a')))) =
      -(ω ⨯₃ ζ) + (s' - s) ⨯₃ ζ - (2 : ℂ) • (e' ⨯₃ ω) := by
  subst hζ hω hs hs' he'
  funext i
  fin_cases i <;>
    simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp <;> ring

/-- The structure equation of `s = a - z c`. -/
theorem curl_diag_eq (a b c dz c' ζ e e' : Fin 3 → ℂ) (z t : ℂ) (ht : t ≠ 0)
    (hζ : ζ = t⁻¹ • (dz + b + (2 * z) • a - z ^ 2 • c + t ^ 2 • c'))
    (he : e = t • c) (he' : e' = t • c') :
    -(b ⨯₃ c) - (dz ⨯₃ c + z • (-(2 : ℂ) • (c ⨯₃ a))) = e ⨯₃ ζ - e ⨯₃ e' := by
  subst hζ he he'
  funext i
  fin_cases i <;>
    simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp <;> ring

/-- The structure equation of `e = t c`. -/
theorem curl_height_eq (a c a' c' dt ω s s' e : Fin 3 → ℂ) (z z' t : ℂ) (ht : t ≠ 0)
    (hω : ω = t⁻¹ • dt + (a - z • c) + (a' - z' • c'))
    (hs : s = a - z • c) (hs' : s' = a' - z' • c') (he : e = t • c) :
    dt ⨯₃ c + t • (-(2 : ℂ) • (c ⨯₃ a)) = ω ⨯₃ e + (s - s') ⨯₃ e := by
  subst hω hs hs' he
  funext i
  fin_cases i <;>
    simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp <;> ring

/-- **The exterior derivative of the primitive** is the difference of the density and the volume. -/
theorem primitive_identity
    (a b c dz a' b' c' dz' dt ζ ζ' ω s s' e e' dζ dζ' dω ds ds' de de' : Fin 3 → ℂ)
    (z z' t L : ℂ) (ht : t ≠ 0)
    (hζ : ζ = t⁻¹ • (dz + b + (2 * z) • a - z ^ 2 • c + t ^ 2 • c'))
    (hζ' : ζ' = t⁻¹ • (dz' + b' + (2 * z') • a' - z' ^ 2 • c' + t ^ 2 • c))
    (hω : ω = t⁻¹ • dt + (a - z • c) + (a' - z' • c'))
    (hs : s = a - z • c) (hs' : s' = a' - z' • c')
    (he : e = t • c) (he' : e' = t • c')
    (hdζ : dζ = -(ω ⨯₃ ζ) + (s' - s) ⨯₃ ζ - (2 : ℂ) • (e' ⨯₃ ω))
    (hdζ' : dζ' = -(ω ⨯₃ ζ') + (s - s') ⨯₃ ζ' - (2 : ℂ) • (e ⨯₃ ω))
    (hds : ds = e ⨯₃ ζ - e ⨯₃ e') (hds' : ds' = e' ⨯₃ ζ' - e' ⨯₃ e)
    (hdω : dω = e ⨯₃ ζ + e' ⨯₃ ζ')
    (hde : de = ω ⨯₃ e + (s - s') ⨯₃ e) (hde' : de' = ω ⨯₃ e' + (s' - s) ⨯₃ e') :
    Complex.I / 4 * ((dζ ⬝ᵥ ζ' - ζ ⬝ᵥ dζ') - (dω ⬝ᵥ (s - s') - ω ⬝ᵥ (ds - ds')) +
      (-2 * t⁻¹ * (dt ⬝ᵥ (e ⨯₃ e')) + 2 * (1 - L) * (de ⬝ᵥ e' - e ⬝ᵥ de')) +
      (-(2 : ℂ) * (c ⨯₃ a) ⬝ᵥ dz - (-(2 : ℂ) * (c' ⨯₃ a') ⬝ᵥ dz')) +
      (t⁻¹ * (dt ⬝ᵥ (e ⨯₃ ζ - e' ⨯₃ ζ')) +
        L * ((de ⬝ᵥ ζ - e ⬝ᵥ dζ) - (de' ⬝ᵥ ζ' - e' ⬝ᵥ dζ')))) =
      Complex.I / 2 * (a ⬝ᵥ (b ⨯₃ c) - a' ⬝ᵥ (b' ⨯₃ c')) - Complex.I / 2 * (ζ ⬝ᵥ (ζ' ⨯₃ ω)) := by
  subst hdζ hdζ' hds hds' hdω hde hde'
  subst hζ hζ' hω hs hs' he he'
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring
/-- The cubic trace of the covariant variation of the Hermitian matrix of a point. -/
theorem trace_hermitian_variation (a b c dz a' b' c' dz' dt ζ ζ' ω : Fin 3 → ℂ) (z z' t : ℂ)
    (ht : t ≠ 0)
    (hζ : ζ = t⁻¹ • (dz + b + (2 * z) • a - z ^ 2 • c + t ^ 2 • c'))
    (hζ' : ζ' = t⁻¹ • (dz' + b' + (2 * z') • a' - z' ^ 2 • c' + t ^ 2 • c))
    (hω : ω = t⁻¹ • dt + (a - z • c) + (a' - z' • c'))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i, M i = !![1 / t, -(z / t); -(z' / t), (z * z' + t ^ 2) / t] *
      (!![a i, b i; c i, -a i] * !![(z * z' + t ^ 2) / t, z / t; z' / t, 1 / t] +
        !![(dz i * z' + z * dz' i) / t + (1 - z * z' / t ^ 2) * dt i, dz i / t - z * dt i / t ^ 2;
          dz' i / t - z' * dt i / t ^ 2, -(dt i / t ^ 2)] +
        !![(z * z' + t ^ 2) / t, z / t; z' / t, 1 / t] * !![a' i, c' i; b' i, -a' i])) :
    (M 0 * (M 1 * M 2 - M 2 * M 1)).trace = 2 * (ζ ⬝ᵥ (ζ' ⨯₃ ω)) := by
  subst hζ hζ' hω
  simp only [hM, Matrix.mul_fin_two, Matrix.add_apply, Matrix.sub_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

end FiniteTypeFoundations

end
