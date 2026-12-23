import Canon.Lemmas.Subfactor.Haagerup.Model

/-!
# Izumi's endomorphism for `ℤ/3`: the substitutions

For a family `v` indexed by the letters (`v none = s`, `v (some g) = t g`) in a complex
star-algebra, Izumi's endomorphism `ρ` and the automorphisms `α_g` are given on the generators by

* `ρ(s) = s / d + d^(-1/2) ∑ t_g t_g`,
* `ρ(t_g) = d^(-1/2) s t_{-g}⋆ + t_{-g} s s⋆ + ∑ A(h, k) t_{h-g} t_{h+k-g} t_{k-g}⋆`,
* `α_g(s) = s`, `α_g(t_h) = t_{h-g}`,

with `d = (3 + √13) / 2` and the structure constants `A(0,0) = 1 - 1/(d-1)`, `A(h,k) = -1/(d-1)`
for the other pairs with `h = 0`, `k = 0` or `h = k`, and `A(1,2) = (1/(d-1) + i √(d-1)) / 2`,
`A(2,1)` its conjugate. This file holds the two substitutions as maps of families; that they
send Cuntz families to Cuntz families, and the intertwining identities, are proved elsewhere.

## Main definitions

* `Haagerup.izumiA h k`: the structure constants.
* `Haagerup.rhoFam v`, `Haagerup.alphaFam g v`: the families of the images of the generators.
-/

namespace Haagerup

/-- Izumi's structure constants for `ℤ/3`: `A(0,0) = 1 - 1/(d-1)`, `A(h,k) = -1/(d-1)` for the
other pairs with `h = 0`, `k = 0` or `h = k`, `A(1,2) = (1/(d-1) + i √(d-1))/2` and `A(2,1)` its
conjugate. -/
noncomputable def izumiA (h k : ZMod 3) : ℂ :=
  if h = 0 ∧ k = 0 then 1 - ((d - 1)⁻¹ : ℝ)
  else if h = 0 ∨ k = 0 ∨ h = k then -((d - 1)⁻¹ : ℝ)
  else if h = 1 then (((d - 1)⁻¹ : ℝ) + Complex.I * (Real.sqrt (d - 1) : ℝ)) / 2
  else (((d - 1)⁻¹ : ℝ) - Complex.I * (Real.sqrt (d - 1) : ℝ)) / 2

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- The images of a family under Izumi's endomorphism `ρ`:
`ρ(s) = s/d + d^(-1/2) ∑ t_g t_g` and
`ρ(t_g) = d^(-1/2) s t_{-g}⋆ + t_{-g} s s⋆ + ∑ A(h,k) t_{h-g} t_{h+k-g} t_{k-g}⋆`. -/
noncomputable def rhoFam (v : Letter → B) : Letter → B
  | none => ((d⁻¹ : ℝ) : ℂ) • v none +
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • ∑ g : ZMod 3, v (some g) * v (some g)
  | some g => (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • (v none * star (v (some (-g)))) +
      v (some (-g)) * v none * star (v none) +
      ∑ h : ZMod 3, ∑ k : ZMod 3,
        izumiA h k • (v (some (h - g)) * v (some (h + k - g)) * star (v (some (k - g))))

/-- The images of a family under the automorphism `α_g`: `s ↦ s`, `t_h ↦ t_{h-g}`. -/
def alphaFam {B : Type*} (g : ZMod 3) (v : Letter → B) : Letter → B
  | none => v none
  | some h => v (some (h - g))

/-- At the letter `none` the family `alphaFam g v` takes the value of `v` at `none`. -/
@[simp]
theorem alphaFam_none {B : Type*} (g : ZMod 3) (v : Letter → B) : alphaFam g v none = v none :=
  rfl

/-- At the letter `some h` the family `alphaFam g v` takes the value of `v` at `some (h - g)`. -/
@[simp]
theorem alphaFam_some {B : Type*} (g h : ZMod 3) (v : Letter → B) :
    alphaFam g v (some h) = v (some (h - g)) := rfl

end Haagerup
