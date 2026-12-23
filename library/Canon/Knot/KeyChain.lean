/-
The key chain link: an unknot with meridian circles hanging from it.
-/
import Canon.Lemmas.Knot.HopfChainWitness

/-!
# The key chain

Surgery on a key chain, an unknot with a number of small meridian circles, presents the Seifert
fibred spaces over the sphere.

## Main definition

* `Knot.keyChain n`: the link of `n + 1` components, the unit circle of the plane `z = 0` and `n`
  meridian circles of it, each with linking number `1` with the unit circle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The curves of the key chain: the unit circle, and for each `i < n` the meridian circle of
radius `1/2` at the angle `2π i / n`, run so that its linking number with the unit circle is `1`. -/
def keyChainCurve (n : ℕ) : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases unknotCurve fun i t =>
    HopfChainWitness.meridian (2 * Real.pi * (i : ℕ) / n) (1 / 2) (-t)

/-- The curves of the key chain are smooth. -/
theorem contDiff_keyChainCurve (n : ℕ) (a : Fin (n + 1)) : ContDiff ℝ ∞ (keyChainCurve n a) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact contDiff_unknotCurve
  · exact (HopfChainWitness.contDiff_meridian _ _).comp contDiff_neg

/-- The curves of the key chain have period `2π`. -/
theorem periodic_keyChainCurve (n : ℕ) (a : Fin (n + 1)) :
    Function.Periodic (keyChainCurve n a) (2 * Real.pi) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact periodic_unknotCurve
  · intro t
    simp only [keyChainCurve, Fin.cases_succ, neg_add]
    exact (HopfChainWitness.periodic_meridian _ _).sub_eq (-t)

/-- The velocities of the curves of the key chain vanish nowhere. -/
theorem deriv_keyChainCurve_ne_zero (n : ℕ) (a : Fin (n + 1)) (t : ℝ) :
    deriv (keyChainCurve n a) t ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact deriv_unknotCurve_ne_zero t
  · simp only [keyChainCurve, Fin.cases_succ]
    rw [deriv_comp_neg, ne_eq, neg_eq_zero]
    exact HopfChainWitness.deriv_meridian_ne_zero _ (by norm_num) _

/-- Meridian circles of radius `1/2` at two angles that meet have angles that differ by a multiple
of `2π`. -/
theorem exists_int_of_meridian_eq {θ θ' s t : ℝ}
    (h : HopfChainWitness.meridian θ (1 / 2) s = HopfChainWitness.meridian θ' (1 / 2) t) :
    ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have h0 : (1 + 1 / 2 * Real.cos s) * Real.cos θ = (1 + 1 / 2 * Real.cos t) * Real.cos θ' :=
    congrArg (fun p => p 0) h
  have h1 : (1 + 1 / 2 * Real.cos s) * Real.sin θ = (1 + 1 / 2 * Real.cos t) * Real.sin θ' :=
    congrArg (fun p => p 1) h
  have ha : 0 < 1 + 1 / 2 * Real.cos s := by nlinarith [Real.neg_one_le_cos s]
  have hb : 0 < 1 + 1 / 2 * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
  have hsq : (1 + 1 / 2 * Real.cos s) ^ 2 = (1 + 1 / 2 * Real.cos t) ^ 2 := by
    linear_combination
      ((1 + 1 / 2 * Real.cos s) * Real.cos θ + (1 + 1 / 2 * Real.cos t) * Real.cos θ') * h0 +
      ((1 + 1 / 2 * Real.cos s) * Real.sin θ + (1 + 1 / 2 * Real.cos t) * Real.sin θ') * h1 -
      (1 + 1 / 2 * Real.cos s) ^ 2 * Real.sin_sq_add_cos_sq θ +
      (1 + 1 / 2 * Real.cos t) ^ 2 * Real.sin_sq_add_cos_sq θ'
  have heq := (sq_eq_sq₀ ha.le hb.le).1 hsq
  rw [heq] at h0 h1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hb.ne' h0)
    (mul_left_cancel₀ hb.ne' h1)

/-- The curves of the key chain are disjoint and have no double point. -/
theorem keyChainCurve_injective (n : ℕ) (a b : Fin (n + 1)) (s t : ℝ)
    (h : keyChainCurve n a s = keyChainCurve n b t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  revert h
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp only [keyChainCurve, Fin.cases_zero, Fin.cases_succ] <;> intro h
  · exact ⟨trivial, unknotCurve_injective h⟩
  · exact absurd h (HopfChainWitness.unknotCurve_ne_meridian _ (by norm_num) (by norm_num) _ _)
  · exact absurd h.symm (HopfChainWitness.unknotCurve_ne_meridian _ (by norm_num) (by norm_num) _ _)
  · obtain ⟨k, hk⟩ := exists_int_of_meridian_eq h
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hij : ((i : ℕ) : ℝ) - (j : ℕ) = (k : ℝ) * n := by
      field_simp at hk
      nlinarith [Real.pi_pos]
    have hz : ((i : ℕ) : ℤ) - (j : ℕ) = k * n := by exact_mod_cast hij
    have hab : ((i : ℕ) : ℤ) = (j : ℕ) := by
      have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
      have hj : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.isLt
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · nlinarith
      · linarith
      · nlinarith
    obtain rfl : i = j := Fin.ext (by exact_mod_cast hab)
    obtain ⟨m, hm⟩ := HopfChainWitness.meridian_injective _ (by norm_num) h
    exact ⟨rfl, -m, by push_cast; linarith⟩

/-- The **key chain** with `n` keys: the link in `ℝ³` of `n + 1` components made of an unknot,
component `0`, the unit circle of the plane `z = 0`, and `n` meridian circles of it, components
`1, …, n`, which are unlinked from each other and have linking number `1` with the unknot.

See more: marino-chern-simons-theory p.9
See more: bar-natan-lawrence-rational-surgery-formula p.11
Convention: a fixed model of the link of the sources: the meridians have radius `1/2` and stand at the angles `2π i / n`; they are oriented so that the linking numbers with the unknot are `+1`; for `n = 0` it is the unknot alone. -/
def keyChain (n : ℕ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) :=
  Link.ofContDiff (keyChainCurve n) (contDiff_keyChainCurve n) (periodic_keyChainCurve n)
    (deriv_keyChainCurve_ne_zero n) (keyChainCurve_injective n)

end Knot

end
