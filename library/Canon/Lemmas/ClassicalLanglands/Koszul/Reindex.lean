import Canon.Lemmas.ClassicalLanglands.Koszul.ExactAt

/-!
# Koszul complexes of operators with other indices

The Koszul complex of a family of operators is that of the subfamilies along increasing maps of the
indices.

## Main results

* `Koszul.isExactAt_map_iff`
-/

namespace Koszul

open CochainComplex

variable {m n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (σ : Fin m ↪o Fin n)

/-- Increasing maps of indices keep the signs. -/
theorem koszulSign_map (t : Finset (Fin m)) (i : Fin m) :
    koszulSign (t.map σ.toEmbedding) (σ i) = koszulSign t i := by
  simp [koszulSign, Finset.filter_map, σ.lt_iff_lt]

/-- Increasing maps of indices respect the differentials. -/
theorem deriv_map (f : Fin n → Module.End R M) (a : Finset (Fin n) → M) (t : Finset (Fin m)) :
    deriv f a (t.map σ.toEmbedding) =
      deriv (f ∘ σ) (fun t => a (t.map σ.toEmbedding)) t := by
  rw [deriv_apply, deriv_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.map_erase]
  exact congrArg (· • _) (koszulSign_map σ t i)

/-- **Koszul complexes of subfamilies.** -/
theorem isExactAt_map_iff (f : Fin n → Module.End R M) (s : Finset (Fin m)) (p : ℕ) :
    IsExactAt f (s.map σ.toEmbedding) p ↔ IsExactAt (f ∘ σ) s p := by
  let π (a : Finset (Fin m) → M) (t : Finset (Fin n)) : M := a (Finset.univ.filter (σ · ∈ t))
  have hπ (a : Finset (Fin m) → M) : (fun t => π a (t.map σ.toEmbedding)) = a :=
    funext fun t => congrArg a (by ext; simp)
  refine ⟨fun h a ha ha' => ?_, fun h a ha ha' => ?_⟩
  · obtain ⟨c, hc⟩ := h (π a) (fun t ht htp => by
        obtain ⟨t, ht', rfl⟩ := Finset.subset_map_iff.1 ht
        exact (congrFun (hπ a) t).trans (ha t ht' (by rwa [Finset.card_map] at htp)))
      fun t ht => by
        obtain ⟨t, ht', rfl⟩ := Finset.subset_map_iff.1 ht
        rw [deriv_map, hπ, ha' t ht']
    refine ⟨fun t => c (t.map σ.toEmbedding), fun t ht => ?_⟩
    rw [← deriv_map, hc _ (Finset.map_subset_map.2 ht)]
    exact congrFun (hπ a) t
  · obtain ⟨c, hc⟩ := h (fun t => a (t.map σ.toEmbedding))
      (fun t ht htp => ha _ (Finset.map_subset_map.2 ht) (by rwa [Finset.card_map]))
      fun t ht => by rw [← deriv_map, ha' _ (Finset.map_subset_map.2 ht)]
    refine ⟨π c, fun t ht => ?_⟩
    obtain ⟨t, ht', rfl⟩ := Finset.subset_map_iff.1 ht
    rw [deriv_map, hπ, hc t ht']

end Koszul
