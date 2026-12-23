/-
Lemmas only: solutions and weights stay when branches are repeated.
-/
import Canon.Lemmas.BareCurves.PathLevel.Stage

/-!
# Repeated branches

A perturbation keeps its solutions and their weights when each branch is repeated.

## Main results

* `BareCurves.Family.solutions_eq`: the solutions.
* `BareCurves.HasWeight.copies`: the weights.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Repeated

variable {N N' : ℕ} {c : Fin N' → Fin N}

theorem IsRepeated.surjective (h : IsRepeated c) (hN : 0 < N') : Surjective c := by
  obtain ⟨m, e, he⟩ := h
  exact fun k => ⟨e.symm (k, (e ⟨0, hN⟩).2), by rw [← he, e.apply_symm_apply]⟩

/-- Means stay when all terms are repeated. -/
theorem IsRepeated.finsum_div (h : IsRepeated c) (hN : 0 < N') (P : Fin N → Prop) (f : Fin N → ℤ) :
    ((∑ᶠ (k) (_ : P (c k)), f (c k) : ℤ) : ℚ) / N' = (∑ᶠ (k) (_ : P k), f k : ℤ) / N := by
  classical
  obtain ⟨m, e, he⟩ := h
  have hm : N' = N * m := by simpa using Fintype.card_congr e
  have h1 : ∑ᶠ (k) (_ : P (c k)), f (c k) = m * ∑ᶠ (k) (_ : P k), f k := by
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [← he]
  have h2 : (m : ℚ) ≠ 0 := by
    rintro h
    simp_all
  rw [h1, hm]
  push_cast
  rw [mul_comm (N : ℚ), mul_div_mul_left _ _ h2]

end Repeated

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X}

/-- Repeated branches have the same solutions. -/
theorem Family.solutions_eq {T' : Type} [TopologicalSpace T'] {σ' : T' → SymplecticForm 𝓘(ℝ, E) X}
    {J' J₀' : T' → EndoField E X} {L : Set X} {Λ : Family σ J J₀ L} {Λ' : Family σ' J' J₀' L}
    {t : T} {t' : T'} {c : Fin Λ'.number → Fin Λ.number} (hc : IsRepeated c)
    (h : ∀ u k, Λ'.branch t' u k = Λ.branch t u (c k))
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) :
    Λ'.solutions 𝒜 n t' = Λ.solutions 𝒜 n t := by
  refine ext fun u => and_congr_left fun _ => ⟨fun ⟨k, hk⟩ => ⟨c k, h u k ▸ hk⟩, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨l, rfl⟩ := hc.surjective Λ'.number_pos k
  exact ⟨l, (h u l).symm ▸ hk⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- Repeated branches give the same weights. -/
theorem HasWeight.copies {Λ Λ' : Family σ J J₀ (range i)} {t : T} {u : BareMap (range i)} {w : ℚ}
    (h : HasWeight closes Λ t u w) {c : Fin Λ'.number → Fin Λ.number} (hc : IsRepeated c)
    (hb : ∀ᶠ s in 𝓝 t, ∀ u k, Λ'.branch s u k = Λ.branch s u (c k)) :
    HasWeight closes Λ' t u w := by
  obtain ⟨J', ε, ⟨hJ', G, huG, hG, hGq⟩, ⟨k, hk⟩, hε, rfl⟩ := h
  have h1 (k) := hb.self_of_nhds u k
  obtain ⟨k, rfl⟩ := hc.surjective Λ'.number_pos k
  obtain ⟨U, hbU, hU, htU⟩ := eventually_nhds_iff.1 hb
  refine ⟨fun k => J' (c k), fun k => ε (c k), ⟨fun k hk => hJ' _ (h1 k ▸ hk), G ∩ {q | q.1 ∈ U},
    ⟨huG, htU⟩, fun q hq P => (hG q hq.1 P).and (tendsto_fst.eventually (hU.mem_nhds hq.2)),
    fun q hq => ?_⟩, ⟨k, (h1 k).symm ▸ hk⟩, fun k hk => hε _ (h1 k ▸ hk), ?_⟩
  · obtain ⟨π, hπ⟩ := hGq q hq.1
    obtain ⟨π', hπ'⟩ := hc.exists_perm π
    refine ⟨π', fun k hk p x hx => ?_⟩
    rw [hbU _ hq.2, hπ']
    exact hπ _ (h1 k ▸ hk) p x hx
  · simp only [h1]
    exact (hc.finsum_div Λ'.number_pos _ fun k => (ε k : ℤ)).symm

end BareCurves
