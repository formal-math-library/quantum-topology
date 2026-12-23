import Canon.AlgebraicTopology.Spectrum.Equivariant.ZTwoAction
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the sign representation of `ℤ/2`
-/

noncomputable section

namespace ZTwoActionSanity

/-- The generator `t` of `ℤ/2`. -/
abbrev t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The generator of `ℤ/2` acts on any real vector space by `-1` under `sign`. -/
theorem sign_generator_apply' (V : Type*) [AddCommGroup V] [Module ℝ V] (v : V) :
    Representation.sign V t v = -v := by
  have h : (Multiplicative.toAdd t).val = 1 := rfl
  show (-1 : ℝ) ^ (Multiplicative.toAdd t).val • v = -v
  rw [h, pow_one, neg_one_smul]

/-- `t⁻¹ = t` also acts by `-1`. -/
theorem sign_generator_inv_apply (V : Type*) [AddCommGroup V] [Module ℝ V] (v : V) :
    Representation.sign V t⁻¹ v = -v := by
  have h : (Multiplicative.toAdd t⁻¹).val = 1 := rfl
  show (-1 : ℝ) ^ (Multiplicative.toAdd t⁻¹).val • v = -v
  rw [h, pow_one, neg_one_smul]

/-- `σ(t)(1) = -1` on `ℝ`. -/
theorem sign_generator_apply : Representation.sign ℝ t 1 = -1 := sign_generator_apply' ℝ 1

/-- `σ` is not the trivial representation. -/
theorem sign_ne_trivial :
    Representation.sign ℝ ≠ Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ := by
  intro h
  have := sign_generator_apply
  rw [h, Representation.trivial_apply] at this
  norm_num at this

/-- `σ` is `sign ℝ` on the generator: it acts on `ℝ` by `-1`. -/
theorem sigma_generator_apply : Representation.sigma t 1 = -1 := sign_generator_apply' ℝ 1

/-- For `V` of dimension one, `sign V` is `σ` as a representation. -/
theorem sign_equiv_sigma_of_finrank_eq_one (V : Type*) [AddCommGroup V] [Module ℝ V]
    (h : Module.finrank ℝ V = 1) :
    Nonempty ((Representation.sign V).Equiv Representation.sigma) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ h
  let e : V ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq V ℝ (h.trans (Module.finrank_self ℝ).symm)
  exact ⟨.mk e fun g => LinearMap.ext fun v =>
    (show e ((-1 : ℝ) ^ (Multiplicative.toAdd g).val • v) =
      (-1 : ℝ) ^ (Multiplicative.toAdd g).val • e v from e.map_smul _ _)⟩

/-- The carrier the users pass, `Fin 1 → ℝ`, gives `σ`. -/
theorem sign_fin_one_equiv_sigma :
    Nonempty ((Representation.sign (Fin 1 → ℝ)).Equiv Representation.sigma) :=
  sign_equiv_sigma_of_finrank_eq_one _ (Module.finrank_fin_fun ℝ)

/-- Off dimension one, `sign V` is not `σ`: `sign (Fin 2 → ℝ)` has dimension `2`. -/
theorem not_sign_fin_two_equiv_sigma :
    ¬ Nonempty ((Representation.sign (Fin 2 → ℝ)).Equiv Representation.sigma) := fun ⟨e⟩ => by
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h
  exact absurd h (by decide)

/-- The values of `σ`: the identity element fixes `x` and the other element negates it. -/
theorem sigma_apply (g : Multiplicative (ZMod 2)) (x : ℝ) :
    Representation.sigma g x = if g = 1 then x else -x := by
  have hg : g = 1 ∨ g = t := by
    revert g; decide
  rcases hg with rfl | rfl
  · simp
  · rw [if_neg (by decide)]
    exact sign_generator_apply' ℝ x

/-- `σ` is not isomorphic to the trivial one-dimensional representation: an intertwining
isomorphism `e` would give `-e 1 = e 1`. -/
theorem not_sigma_equiv_trivial :
    ¬ Nonempty (Representation.sigma.Equiv
      (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)) := by
  rintro ⟨e⟩
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap t 1
  rw [sigma_generator_apply, map_neg, Representation.trivial_apply] at h
  have h0 : e.toIntertwiningMap (1 : ℝ) = 0 := by linarith
  have h1 : e.toLinearEquiv (1 : ℝ) = e.toLinearEquiv 0 := by
    rw [map_zero]; exact h0
  exact one_ne_zero (e.toLinearEquiv.injective h1)

end ZTwoActionSanity

end
