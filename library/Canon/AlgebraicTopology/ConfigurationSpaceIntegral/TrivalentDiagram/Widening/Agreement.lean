import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram


namespace TrivalentGraph

theorem connected_iff {V E : Type*} [DecidableEq V] [Fintype E] (Γ : TrivalentGraph V E) :
    Γ.Connected ↔
      Nonempty V ∧ ∀ v w, Relation.ReflTransGen (fun a b => ∃ e, Γ.ends e = s(a, b)) v w := by
  have hrel : ∀ v w, Relation.ReflTransGen Γ.toSimpleGraph.Adj v w ↔
      Relation.ReflTransGen (fun a b => ∃ e, Γ.ends e = s(a, b)) v w := by
    intro v w
    constructor
    · refine fun h => Relation.ReflTransGen.mono (fun a b hab => ?_) v w h
      rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨e, he⟩
      · exact ⟨e, he.trans Sym2.eq_swap⟩
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hb : b = c
        · subst hb
          exact ih
        · refine ih.tail ?_
          rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
          exact ⟨hb, Or.inl hbc⟩
  rw [TrivalentGraph.Connected, SimpleGraph.connected_iff]
  simp only [SimpleGraph.Preconnected, SimpleGraph.reachable_iff_reflTransGen, hrel]
  exact and_comm

end TrivalentGraph

namespace LabelledTrivalentGraph

theorem exists_ends_eq_transport {V E : Type*} [DecidableEq V] [Fintype E] {k : ℕ}
    (Γ : TrivalentGraph V E) (hΓ : Γ.Connected) (ℓ : Γ.Labelling k) :
    ∃ G : LabelledTrivalentGraph k,
      ∀ e, G.1.ends e = Sym2.map ℓ.vertexLabel (Γ.ends (ℓ.edgeLabel.symm e)) := by
  have hmap : ∀ z : Sym2 V, (Sym2.map ℓ.vertexLabel z).toMultiset =
      z.toMultiset.map ℓ.vertexLabel := by
    intro z
    induction z
    rfl
  have hval : ∀ i : Fin (2 * k),
      ∑ e, (Sym2.map ℓ.vertexLabel (Γ.ends (ℓ.edgeLabel.symm e))).toMultiset.count i = 3 := by
    intro i
    refine Eq.trans ?_ (Γ.valence_eq_three (ℓ.vertexLabel.symm i))
    rw [← Equiv.sum_comp ℓ.edgeLabel.symm.symm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Equiv.symm_symm, Equiv.symm_apply_apply, hmap,
      ← ℓ.vertexLabel.apply_symm_apply i,
      Multiset.count_map_eq_count' _ _ ℓ.vertexLabel.injective, Equiv.apply_symm_apply]
  let G' : TrivalentGraph (Fin (2 * k)) (Fin (3 * k)) :=
    ⟨fun e => Sym2.map ℓ.vertexLabel (Γ.ends (ℓ.edgeLabel.symm e)), hval⟩
  have hG' : G'.Connected := by
    obtain ⟨⟨v₀⟩, hreach⟩ := (TrivalentGraph.connected_iff Γ).1 hΓ
    refine (TrivalentGraph.connected_iff G').2 ⟨⟨ℓ.vertexLabel v₀⟩, fun i j => ?_⟩
    rw [← ℓ.vertexLabel.apply_symm_apply i, ← ℓ.vertexLabel.apply_symm_apply j]
    refine Relation.ReflTransGen.lift ℓ.vertexLabel (fun a b hab => ?_) _ _ (hreach _ _)
    obtain ⟨e, he⟩ := hab
    refine ⟨ℓ.edgeLabel e, ?_⟩
    change Sym2.map ℓ.vertexLabel (Γ.ends (ℓ.edgeLabel.symm (ℓ.edgeLabel e))) = _
    rw [Equiv.symm_apply_apply, he, Sym2.map_mk]
  exact ⟨⟨G', hG'⟩, fun _ => rfl⟩

theorem transport_eq_iff {V₁ E₁ V₂ E₂ : Type*} [DecidableEq V₁] [Fintype E₁] [DecidableEq V₂]
    [Fintype E₂] {k : ℕ} (Γ₁ : TrivalentGraph V₁ E₁) (Γ₂ : TrivalentGraph V₂ E₂)
    (ℓ₁ : Γ₁.Labelling k) (ℓ₂ : Γ₂.Labelling k) :
    (∀ e, Sym2.map ℓ₁.vertexLabel (Γ₁.ends (ℓ₁.edgeLabel.symm e)) =
        Sym2.map ℓ₂.vertexLabel (Γ₂.ends (ℓ₂.edgeLabel.symm e))) ↔
      ∃ (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂), (∀ e, Γ₂.ends (ψ e) = Sym2.map φ (Γ₁.ends e)) ∧
        (∀ v, ℓ₂.vertexLabel (φ v) = ℓ₁.vertexLabel v) ∧
        (∀ e, ℓ₂.edgeLabel (ψ e) = ℓ₁.edgeLabel e) := by
  constructor
  · intro h
    refine ⟨ℓ₁.vertexLabel.trans ℓ₂.vertexLabel.symm, ℓ₁.edgeLabel.trans ℓ₂.edgeLabel.symm,
      fun e => ?_, fun v => by simp, fun e => by simp⟩
    have he := congrArg (Sym2.map ℓ₂.vertexLabel.symm) (h (ℓ₁.edgeLabel e))
    rw [Equiv.symm_apply_apply, Sym2.map_map, Sym2.map_map] at he
    simp only [Function.comp_def, Equiv.symm_apply_apply, Sym2.map_id'] at he
    simpa [Equiv.trans_apply, Sym2.map_map, Function.comp_def] using he.symm
  · rintro ⟨φ, ψ, hends, hv, he⟩ e
    have hψ : ℓ₂.edgeLabel.symm e = ψ (ℓ₁.edgeLabel.symm e) := by
      rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
    rw [hψ, hends, Sym2.map_map]
    congr 1
    funext v
    exact (hv v).symm

theorem eq_iff {V₁ E₁ V₂ E₂ : Type*} [DecidableEq V₁] [Fintype E₁] [DecidableEq V₂]
    [Fintype E₂] {k : ℕ} (Γ₁ : TrivalentGraph V₁ E₁) (Γ₂ : TrivalentGraph V₂ E₂)
    (ℓ₁ : Γ₁.Labelling k) (ℓ₂ : Γ₂.Labelling k) (G₁ G₂ : LabelledTrivalentGraph k)
    (h₁ : ∀ e, G₁.1.ends e = Sym2.map ℓ₁.vertexLabel (Γ₁.ends (ℓ₁.edgeLabel.symm e)))
    (h₂ : ∀ e, G₂.1.ends e = Sym2.map ℓ₂.vertexLabel (Γ₂.ends (ℓ₂.edgeLabel.symm e))) :
    G₁ = G₂ ↔
      ∃ (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂), (∀ e, Γ₂.ends (ψ e) = Sym2.map φ (Γ₁.ends e)) ∧
        (∀ v, ℓ₂.vertexLabel (φ v) = ℓ₁.vertexLabel v) ∧
        (∀ e, ℓ₂.edgeLabel (ψ e) = ℓ₁.edgeLabel e) := by
  rw [← transport_eq_iff]
  constructor
  · rintro rfl e
    rw [← h₁, ← h₂]
  · intro h
    refine Subtype.ext (TrivalentGraph.ext (funext fun e => ?_))
    rw [h₁, h₂, h]

theorem exists_labelling {k : ℕ} (G : LabelledTrivalentGraph k) :
    ∃ ℓ : G.1.Labelling k,
      ∀ e, G.1.ends e = Sym2.map ℓ.vertexLabel (G.1.ends (ℓ.edgeLabel.symm e)) :=
  ⟨⟨Equiv.refl _, Equiv.refl _⟩, fun e => by simp⟩

end LabelledTrivalentGraph
