import Canon.CobordismLow.DimensionOne.Proofs.Circles.SlabOpen
import Canon.CobordismLow.Structured.Proofs.Local.Faces

/-!
# Restrictions of a slab open family

A restriction to fewer labels and a smaller span of a family without compact pieces has none, and
a map of indices forgets exactly the labels outside its set of labels.  So the faces without
compact pieces of a slab open family depend only on the labels and the span.

## Main results

* `CobordismLow.DimensionOne.hasNoCompactPiece_reindex_of_span`, `toFun_map_eq_none_iff`.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne

open Local

/-- A restriction to fewer labels and a smaller span of a family without compact pieces has none. -/
theorem hasNoCompactPiece_reindex_of_span {m m₁ m₂ : ℕ} {k k₁ k₂ : Fin 1 → ℕ}
    {a : SimplexCategory} (σ : BordismFamily 1 m k a.len) (φ : Fin m → Option (Fin m₁))
    (ψ : Fin m → Option (Fin m₂)) (g₁ : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1))
    (g₂ : ∀ i, Fin (k₂ i + 1) →o Fin (k i + 1)) (hlabel : ∀ β, φ β ≠ none → ψ β ≠ none)
    (hfirst : g₂ 0 0 ≤ g₁ 0 0) (hlast : g₁ 0 (Fin.last _) ≤ g₂ 0 (Fin.last _))
    (h : HasNoCompactPiece (σ.reindex ψ g₂ (𝟙 a))) :
    HasNoCompactPiece (σ.reindex φ g₁ (𝟙 a)) := by
  intro s U hU hc
  obtain ⟨V, hV, hVU⟩ := exists_isOpen_inter_memberAt_reindex σ φ g₁ (𝟙 a) s hU
  have hsub : memberAt (σ.reindex φ g₁ (𝟙 a)) s ⊆ memberAt (σ.reindex ψ g₂ (𝟙 a)) s := by
    intro e he
    obtain ⟨β', hbox, β, hβ, hp⟩ := Set.mem_iUnion.1 he
    obtain ⟨β'', hβ''⟩ := Option.ne_none_iff_exists'.1 (hlabel β (by simp [hβ]))
    refine Set.mem_iUnion.2 ⟨β'', fun i ↦ ?_, β, hβ'', hp⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨((σ.intervals 0).monotone_lo _ hfirst).trans_lt (hbox 0).1,
      (hbox 0).2.trans_le ((σ.intervals 0).monotone_hi _ hlast)⟩
  have heq : V ∩ memberAt (σ.reindex ψ g₂ (𝟙 a)) s =
      U ∩ memberAt (σ.reindex φ g₁ (𝟙 a)) s := by
    refine Set.Subset.antisymm (fun e he ↦ hVU ▸ ⟨he.1, memberAt_reindex_subset σ ψ g₂ _ s he.2⟩)
      fun e he ↦ ⟨?_, hsub he.2⟩
    rw [← hVU] at he
    exact he.1
  rw [← heq] at hc ⊢
  exact h s V hV hc

/-- A label is sent to no label exactly when it is not among the labels of the map. -/
theorem toFun_map_eq_none_iff {r : ℕ} {k : Fin 1 → SimplexCategory} {d : Index}
    (f : Local.Index.mk r k ⟶ d) (β : Fin r) :
    (Bridge.toCanonGamma.map f.1).toFun β = none ↔ β ∉ Local.labels f := by
  obtain ⟨m, a⟩ := d
  rw [Local.mem_labels, not_not]
  change finSuccEquiv m (Local.labelMap (m := m) (a := a) f β.succ) = none ↔ _
  rw [← finSuccEquiv_zero (n := m), EmbeddingLike.apply_eq_iff_eq]

end CobordismLow.DimensionOne
