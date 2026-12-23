import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarkedForm

/-!
# The alternating sum of a marked presentation

The marks, made one fixed position each and put before a base of the other strands and a
commutator, meet the bound of marked strands: the alternating sum over the sets of marks lies in
the step `k` of the Y-graph filtration when `3 k < 2 d + 3`.

## Main results

* `Canon.BraidGroup.IsMarkedPresentation.sum_mem_yGraphFiltration`.
-/

noncomputable section

open MonoidAlgebra

namespace Canon.BraidGroup.IsMarkedPresentation

variable {d n : ℕ} {x : Finset (Fin d) → HomologySphereClass →₀ ℚ} {β : BraidGroup n}
  {φ : Fin n → ℤ} {T : Fin n → Option (Fin d)}

/-- **The alternating sum over the marks lies deep in the Y-graph filtration.** -/
theorem sum_mem_yGraphFiltration (h : IsMarkedPresentation x β φ T) {j : ℕ}
    (hj : 3 * j < 2 * d) :
    (∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • x S) ∈ yGraphFiltration ℚ (j + 1) := by
  obtain ⟨m, β', φ', T', h', hfix⟩ := h.exists_fixed
  obtain ⟨hd, ψ, K, g, hψ, hK, hg, hclass⟩ := h'.exists_tail_commutator hfix
  have hg' : g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup m)) 1 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    rw [← Subgroup.map_subtype_commutator] at hg
    obtain ⟨g', hg', e⟩ := hg
    rwa [← Subtype.ext e]
  have hmem := markedBound j 0 m ψ d ∅ K ⟨hd, hψ, by simp, hK⟩ (by simpa using hj.le)
    (of ℚ _ g) (.inr ⟨of_mem_pureWeight hg', by simpa using hj⟩)
  have hmarks : markedStrands m d ∅ =
      (Finset.univ : Finset (Fin d)).map (Fin.castLEEmb hd) := by
    ext p
    simp only [mem_markedStrands, Finset.notMem_empty, or_false, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun hp => ⟨⟨p, hp⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
  rw [hmarks, markedClass_map_of, Finset.powerset_univ] at hmem
  simp only [hclass] at hmem
  have e : (∑ U : Finset (Fin d), (-1 : ℚ) ^ U.card • x Uᶜ) =
      (-1 : ℚ) ^ d • ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • x S := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (compl_involutive.toPerm _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Function.Involutive.coe_toPerm, compl_compl, smul_smul, Finset.card_compl,
      Fintype.card_fin]
    congr 1
    have hS : S.card ≤ d := by simpa using Finset.card_le_univ S
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hS
    rw [show d - S.card = r by omega, show (-1 : ℚ) ^ d = (-1) ^ (S.card + r) from congrArg _ hr,
      ← pow_add, show S.card + r + S.card = 2 * S.card + r by ring, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [e] at hmem
  have := Submodule.smul_mem _ ((-1 : ℚ) ^ d) hmem
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this

end Canon.BraidGroup.IsMarkedPresentation

end
