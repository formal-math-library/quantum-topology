import Canon.Geometry.Manifold.Bordism.Higher


namespace Bordism

theorem IsCylindricalOver.fibre_subset_isClosed {A₁ A₂ : Type} {M₁ : Set (A₁ → ℝ)}
    {M₂ : Set (A₂ → ℝ)} {W : Set (A₁ ⊕ A₂ → ℝ)}
    (hW_sub : W ⊆ {x | (fun a => x (.inl a)) ∈ M₁ ∧ (fun b => x (.inr b)) ∈ M₂})
    (hW_closed : ∃ C : Set (A₁ ⊕ A₂ → ℝ), IsClosed C ∧
      W = C ∩ {x | (fun a => x (.inl a)) ∈ M₁ ∧ (fun b => x (.inr b)) ∈ M₂})
    {U : Set (A₁ → ℝ)} (hU_open : ∃ V : Set (A₁ → ℝ), IsOpen V ∧ U = V ∩ M₁)
    (hU_ne : U.Nonempty) {W₀ : Set (A₂ → ℝ)}
    (hcyl : ∀ x : A₁ ⊕ A₂ → ℝ, (fun a => x (.inl a)) ∈ U → (x ∈ W ↔ (fun b => x (.inr b)) ∈ W₀)) :
    W₀ ⊆ M₂ ∧ ∃ C : Set (A₂ → ℝ), IsClosed C ∧ W₀ = C ∩ M₂ := by
  obtain ⟨u, hu⟩ := hU_ne
  obtain ⟨V, -, rfl⟩ := hU_open
  obtain ⟨C, hC, rfl⟩ := hW_closed
  have hι : Continuous (fun y : A₂ → ℝ => (Sum.elim u y : A₁ ⊕ A₂ → ℝ)) :=
    continuous_pi fun i => by
      cases i with
      | inl a => exact continuous_const
      | inr b => exact continuous_apply b
  have key : ∀ y : A₂ → ℝ, y ∈ W₀ ↔ Sum.elim u y ∈ C ∩
      {x | (fun a => x (.inl a)) ∈ M₁ ∧ (fun b => x (.inr b)) ∈ M₂} :=
    fun y => (hcyl (Sum.elim u y) hu).symm
  refine ⟨fun y hy => ((key y).1 hy).2.2, _, hC.preimage hι, ?_⟩
  ext y
  rw [key y]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.2, h.2⟩⟩

end Bordism
