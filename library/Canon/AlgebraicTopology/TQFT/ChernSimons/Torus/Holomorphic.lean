import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Holomorphic theta functions of a torus group

Let `T` be the torus with Lie algebra `V` and integral lattice `L`, with a level `τ`, and `Σ` a
closed surface of genus `g`.  The flat `T`-bundles over `Σ` form the torus `H¹(Σ; V) / H¹(Σ; L)`.
In a symplectic basis `a₁, b₁, …, a_g, b_g` of the cycles of `Σ` a class of `H¹(Σ; V)` is the family
of its periods, indexed by `Fin g × Fin 2`.  The square-integrable sections of the theta line bundle
over this torus are the space of `L²` Chern–Simons theory.  The usual,
holomorphic theory takes the holomorphic sections alone, for a complex structure that makes the
theta line bundle positive.

## Main definitions

* `ComplementaryLemmas.ChernSimons.periodForm τ`: the symplectic form on `H¹(Σ; V)` given by `τ`.
* `ComplementaryLemmas.ChernSimons.PositiveComplexStructure τ g`: the complex structures on `H¹(Σ; V)`
  that make the theta line bundle positive.
* `ComplementaryLemmas.ChernSimons.covariantDeriv τ f v w`: the derivative of the section `f` for the
  connection of the theta line bundle.
* `ComplementaryLemmas.ChernSimons.holomorphicSections τ J`: the holomorphic theta functions.
-/

universe w

noncomputable section

open ChernSimons TwistedSkyscraper

namespace ComplementaryLemmas.ChernSimons

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}
  (τ : Twisting L) {g : ℕ}

/-- The symplectic form `ω(v, w) = ∑ᵢ (⟨v(aᵢ), w(bᵢ)⟩ - ⟨v(bᵢ), w(aᵢ)⟩)` on `H¹(Σ; V)`: the
intersection form of the surface, with values paired by the form of the level `τ`. -/
def periodForm (v w : Fin g × Fin 2 → V) : ℝ :=
  ∑ i, (τ.form (v (i, 0)) (w (i, 1)) - τ.form (v (i, 1)) (w (i, 0)))

variable (g) in
/-- A complex structure `J` on `H¹(Σ; V)` for which the theta line bundle is positive: it keeps the
symplectic form `ω`, and `ω(v, J v) > 0` for `v ≠ 0`.  A complex structure on the surface gives one
when the form of the level is positive definite. -/
structure PositiveComplexStructure where
  /-- Multiplication by `i`. -/
  toEnd : Module.End ℝ (Fin g × Fin 2 → V)
  mul_self : toEnd * toEnd = -1
  form_map (v w : Fin g × Fin 2 → V) : periodForm τ (toEnd v) (toEnd w) = periodForm τ v w
  form_pos (v : Fin g × Fin 2 → V) : v ≠ 0 → 0 < periodForm τ v (toEnd v)

/-- The derivative at `v` in direction `w` of the section `f` of the theta line bundle, for the
connection with potential `-π i ω`. -/
def covariantDeriv (f : (Fin g × Fin 2 → V) → ℂ) (v w : Fin g × Fin 2 → V) : ℂ :=
  fderiv ℝ f v w - Real.pi * Complex.I * periodForm τ v w * f v

variable {τ}

theorem covariantDeriv_add {f f' : (Fin g × Fin 2 → V) → ℂ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ f') (v w : Fin g × Fin 2 → V) :
    covariantDeriv τ (f + f') v w = covariantDeriv τ f v w + covariantDeriv τ f' v w := by
  rw [covariantDeriv, fderiv_add (hf v) (hf' v), add_apply, Pi.add_apply, covariantDeriv,
    covariantDeriv]
  ring

theorem covariantDeriv_smul {f : (Fin g × Fin 2 → V) → ℂ} (hf : Differentiable ℝ f) (c : ℂ)
    (v w : Fin g × Fin 2 → V) :
    covariantDeriv τ (c • f) v w = c * covariantDeriv τ f v w := by
  rw [covariantDeriv, fderiv_const_smul (hf v), smul_apply, Pi.smul_apply, covariantDeriv,
    smul_eq_mul, smul_eq_mul]
  ring

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- The space of **holomorphic theta functions**, which Chern–Simons theory for the torus group `T`
at the level `τ` assigns to a closed surface of genus `g`: the sections `f` of the theta line bundle
over the torus of flat `T`-bundles that are holomorphic for the complex structure `J`.

See more: fhlt-tqft-compact-lie-groups p.37
Convention: the complex structure is any for which the theta line bundle is positive; a section is a function on `H¹(Σ; V)` with the multipliers `ChernSimons.thetaMultiplier`, which fix the theta line bundle with its connection. -/
def holomorphicSections (J : PositiveComplexStructure τ g) :
    Submodule ℂ ((Fin g × Fin 2 → V) → ℂ) where
  carrier := {f | (∀ l, (∀ i, l i ∈ L) → ∀ v, f (v + l) = thetaMultiplier τ l v * f v) ∧
    Differentiable ℝ f ∧
      ∀ v w, covariantDeriv τ f v (J.toEnd w) = Complex.I * covariantDeriv τ f v w}
  add_mem' {a b} ha hb := ⟨fun l hl v => by
      rw [Pi.add_apply, Pi.add_apply, ha.1 l hl v, hb.1 l hl v, mul_add], ha.2.1.add hb.2.1,
    fun v w => by
      rw [covariantDeriv_add ha.2.1 hb.2.1, covariantDeriv_add ha.2.1 hb.2.1, ha.2.2, hb.2.2,
        mul_add]⟩
  zero_mem' := ⟨fun _ _ _ => (mul_zero _).symm, differentiable_const 0, fun v w => by
    simp only [covariantDeriv, fderiv_zero, Pi.zero_apply, zero_apply, mul_zero, sub_self]⟩
  smul_mem' c a ha := ⟨fun l hl v => by
      rw [Pi.smul_apply, Pi.smul_apply, ha.1 l hl v, smul_eq_mul, smul_eq_mul, mul_left_comm],
    ha.2.1.const_smul c, fun v w => by
      rw [covariantDeriv_smul ha.2.1, covariantDeriv_smul ha.2.1, ha.2.2, mul_left_comm]⟩

end ComplementaryLemmas.ChernSimons
