import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-!
# `O` and `O(-1)` detect sheaves on a projective line

A quasi-coherent sheaf on a projective line over a ring is a pair of modules `P`, `Q` over the
polynomials in `t` resp. `t⁻¹` with the same localisation `L`.  Its sections and those of its
first twist are the kernels of `(p, q) ↦ f p + g q` and `(p, q) ↦ f p + t (g q)`, and the first
cohomology groups are the cokernels.  If all four vanish the sheaf is zero.  Applied to homology,
this says that `O` and `O(-1)` generate complexes of sheaves on the line.

## Main results

* `DerivedGeometry.eq_zero_of_bijective_twists`
-/

namespace DerivedGeometry

variable {P Q L : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup L]
  (f : P →+ L) (g : Q →+ L) (t : L ≃+ L)

/-- A pair of modules with a common localisation is zero if its Čech differentials for `O` and
`O(1)` are bijective.  Of the module structures only this is used: `t⁻¹` preserves the image of
`g`, and powers of `t⁻¹` resp. `t` carry every element into the image of `g` resp. `f`. -/
theorem eq_zero_of_bijective_twists (hg : ∀ q, ∃ q', t.symm (g q) = g q')
    (hQ : ∀ x, ∃ n : ℕ, ∃ q, t.symm^[n] x = g q) (hP : ∀ x, ∃ n : ℕ, ∃ p, t^[n] x = f p)
    (h₀ : Function.Bijective fun x : P × Q => f x.1 + g x.2)
    (h₁ : Function.Bijective fun x : P × Q => f x.1 + t (g x.2)) :
    (∀ p : P, p = 0) ∧ (∀ q : Q, q = 0) ∧ ∀ x : L, x = 0 := by
  -- `t` preserves the image of `g` as well
  have hpow : ∀ q, ∃ q', t (g q) = g q' := fun q => by
    obtain ⟨⟨p, q'⟩, h⟩ := h₀.2 (t (g q))
    obtain ⟨q'', hq''⟩ := hg q'
    have h' : f p + t (g q'') = f 0 + t (g q) := by
      rw [← hq'', t.apply_symm_apply, map_zero, zero_add]
      exact h
    have hp : p = 0 := congrArg Prod.fst (h₁.1 (a₁ := (p, q'')) (a₂ := (0, q)) h')
    refine ⟨q', ?_⟩
    rw [← h]
    simp [hp]
  -- so the image of `g` is everything
  have hsurj : ∀ (n : ℕ) x, (∃ q, t.symm^[n] x = g q) → ∃ q, x = g q := fun n => by
    induction n with
    | zero => exact fun x h => h
    | succ n ih =>
      intro x h
      rw [Function.iterate_succ_apply] at h
      obtain ⟨q, hq⟩ := ih _ h
      obtain ⟨q', hq'⟩ := hpow q
      exact ⟨q', by rw [← hq', ← hq, t.apply_symm_apply]⟩
  have hP0 : ∀ p : P, p = 0 := fun p => by
    obtain ⟨n, hn⟩ := hQ (f p)
    obtain ⟨q, hq⟩ := hsurj n _ hn
    exact congrArg Prod.fst (h₀.1 (a₁ := (p, -q)) (a₂ := 0) (by simp [hq]))
  have hL0 : ∀ x : L, x = 0 := fun x => by
    obtain ⟨n, p, hp⟩ := hP x
    rw [hP0 p, map_zero] at hp
    exact (t.injective.iterate n) (hp.trans (iterate_map_zero t n).symm)
  exact ⟨hP0, fun q => congrArg Prod.snd (h₀.1 (a₁ := (0, q)) (a₂ := 0) (by simp [hL0 (g q)])),
    hL0⟩

end DerivedGeometry
