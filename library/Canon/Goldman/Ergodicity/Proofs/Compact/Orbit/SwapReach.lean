/-
A handle is good somewhere in the closure of an orbit, after exchanges with a good neighbour.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairSwap

/-!
# Good handles reached by exchanges

Exchanging two neighbouring handles gives each of them a conjugate of the other, one of them
after the rotation `(a, b) ↦ (a b a⁻¹, a⁻¹)`.  So if all handles but one of a tuple lie in a set
which these operations map into a set `O`, then for each handle the closure of the orbit of the
tuple contains a tuple in which that handle lies in `O`.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_mem_closure_orbit_handle_mem`
-/

open Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  (hι : Continuous ι) (hinj : Injective ι) (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}

include hι hinj hunit in
/-- **Every handle is good along the orbit.** If all handles but `k₀` of a tuple are in `O` and
in `O₁`, the exchange maps `O₁` into `O`, and the five curves of each pair with `k₀` have values
with a non-zero field somewhere on the orbit of the pair, then for each handle `k` the closure
of the orbit contains a tuple whose handle `k` is in `O`. -/
theorem exists_mem_closure_orbit_handle_mem {g : ℕ} (hg : 2 ≤ g)
    (hΛa : AnalyticOnNhd ℝ Λ univ)
    (hlog : ∀ k, Λ (ι k) ≠ 0 → ∃ w, ι k = NormedSpace.exp (repDeriv ι (Λ (ι k) w)))
    {O O₁ : Set (G × G)} (hsub : O₁ ⊆ O)
    (hO : ∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O)
    (hrot : ∀ a b, (a, b) ∈ O₁ → (a * b * a⁻¹, a⁻¹) ∈ O)
    (x : Fin g ⊕ Fin g → G) (k₀ : Fin g) (hx : ∀ k ≠ k₀, (x (.inl k), x (.inr k)) ∈ O₁)
    (hreg : ∀ p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}, p.1.1 = k₀ ∨ p.1.2 = k₀ →
      ∀ i, ∃ u : List ((Fin 5 × E) × ℝ), Λ (curve i (u.foldr
        (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
        (pairValues p.1 (ι ∘ x)))) ≠ 0) (k : Fin g) :
    ∃ y : Fin g ⊕ Fin g → G, (y (.inl k), y (.inr k)) ∈ O ∧ ι ∘ y ∈
      closure (range fun w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} ×
          (Fin 5 × E)) × ℝ) =>
        w.foldr (fun q z => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z) (ι ∘ x)) := by
  rcases eq_or_ne k k₀ with rfl | hk
  · by_cases hsucc : (k : ℕ) + 1 < g
    · let p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} := ⟨(k, ⟨k + 1, hsucc⟩), rfl⟩
      refine ⟨_, ?_, mem_closure_pairSwap hι hinj hunit hΛa hlog p x (hreg p (.inl rfl))⟩
      have hne : p.1.2 ≠ k := fun h => absurd (congrArg Fin.val h) (by simp [p])
      have h := hO _ _ ⁅x (.inl k), x (.inr k)⁆ (hrot _ _ (hx _ hne))
      simpa [p, withPair, update_apply, hne.symm] using h
    · let p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} :=
        ⟨(⟨k - 1, by omega⟩, k), by simp; omega⟩
      refine ⟨_, ?_, mem_closure_pairSwap hι hinj hunit hΛa hlog p x (hreg p (.inr rfl))⟩
      have hne : p.1.1 ≠ k := fun h => absurd (congrArg Fin.val h) (by simp [p]; omega)
      simpa [p, withPair, update_apply] using hrot _ _ (hx _ hne)
  · exact ⟨x, hsub (hx k hk), subset_closure ⟨[], rfl⟩⟩

end Goldman.CompactErgodicity.Orbit
