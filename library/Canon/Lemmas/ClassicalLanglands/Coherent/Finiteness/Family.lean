import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent families modulo a prime

A finitely generated module killed by a prime `p` of a Noetherian ring is, up to scalars outside
`p`, free over the quotient by `p`.

## Main results

* `AlgebraicGeometry.exists_family_indep_mod_prime`.
-/

namespace AlgebraicGeometry

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- A Noetherian module killed by a prime has a finite family that is independent modulo the prime
and generates it up to scalars outside the prime. -/
theorem exists_family_indep_mod_prime [IsNoetherian R N] (p : Ideal R)
    (hone : p ≠ ⊤) (hp : ∀ g ∈ p, ∀ n : N, g • n = 0) :
    ∃ (r : ℕ) (n : Fin r → N), (∀ c : Fin r → R, ∑ i, c i • n i = 0 → ∀ i, c i ∈ p) ∧
      ∀ x : N, ∃ s ∉ p, ∃ c : Fin r → R, ∑ i, c i • n i = s • x := by
  let T : Set (Submodule R N) := {S | ∃ (r : ℕ) (n : Fin r → N),
    (∀ c : Fin r → R, ∑ i, c i • n i = 0 → ∀ i, c i ∈ p) ∧ S = Submodule.span R (Set.range n)}
  obtain ⟨S, hS, hmax⟩ := set_has_maximal_iff_noetherian.mpr ‹IsNoetherian R N› T
    ⟨_, 0, Fin.elim0, fun _ _ i => i.elim0, rfl⟩
  obtain ⟨r, n, hn, rfl⟩ := hS
  refine ⟨r, n, hn, fun x => ?_⟩
  by_contra hx
  simp only [not_exists, not_and] at hx
  have hcons : ∀ c : Fin (r + 1) → R, ∑ i, c i • (Fin.cons x n : Fin (r + 1) → N) i = 0 →
      ∀ i, c i ∈ p := by
    intro c hc
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
    have h0 : c 0 ∈ p := by
      by_contra h0
      refine hx (c 0) h0 (fun i => -c i.succ) ?_
      rw [eq_comm, ← sub_eq_zero]
      simpa [neg_smul, sub_neg_eq_add] using hc
    rw [hp _ h0, zero_add] at hc
    exact Fin.cases h0 (hn _ hc)
  refine hmax (Submodule.span R (Set.range (Fin.cons x n : Fin (r + 1) → N))) ⟨r + 1, _, hcons, rfl⟩
    (lt_of_le_of_ne (Submodule.span_mono ?_) fun e => ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, by simp⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (e ▸ Submodule.subset_span ⟨0, by simp⟩ : x ∈ Submodule.span R (Set.range n))
    exact hx 1 (fun h => hone (p.eq_top_iff_one.mpr h)) c (by rw [hc, one_smul])

end AlgebraicGeometry
