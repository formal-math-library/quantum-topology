/-
The grid of the parallels of a plane diagram depends on the windows around its crossings.
-/
import Canon.Lemmas.Diagram.ParallelFamily

/-!
# Windows of the grid of parallels

A plane diagram of a link whose crossings, and whose curves over the windows around them, are those
of another one has a grid of parallels with the same windows.

## Main results

* `Diagram.IsFamilyGrid.exists_of_eq`.
* `Diagram.IsFamilyGrid.mirror`: the mirror diagram has the same grid.
-/

open scoped ContDiff Topology
open Filter

namespace Diagram

variable {n : ℕ} {D D' : PlaneDiagram n} {z z' : Fin n → ℝ → ℝ} {ε δ : ℝ}

/-- **The windows of a grid**: a plane diagram with the same crossings, and with the same curves and
heights over the windows around them, has a grid with these windows. -/
theorem IsFamilyGrid.exists_of_eq (h : IsFamilyGrid D z ε δ)
    (hcross : ∀ i j a b, D'.IsCrossingParam i j a b ↔ D.IsCrossingParam i j a b)
    (hD : ∀ i j a b, D.IsCrossingParam i j a b → ∀ t, |t - a| < δ →
      D' i t = D i t ∧ z' i t = z i t) :
    ∃ ε' ≤ ε, IsFamilyGrid D' z' ε' δ := by
  -- the parallels over the windows
  have hpar : ∀ {i j a b t}, D.IsCrossingParam i j a b → |t - a| < δ → ∀ s,
      parallel (D' i) s =ᶠ[𝓝 t] parallel (D i) s := by
    intro i j a b t hab ht s
    have hopen : IsOpen {t : ℝ | |t - a| < δ} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [hopen.mem_nhds ht] with t ht
    have e : D' i =ᶠ[𝓝 t] D i := by
      filter_upwards [hopen.mem_nhds ht] with t ht using (hD i j a b hab t ht).1
    rw [parallel, parallel, e.deriv_eq, e.self_of_nhds]
  have hself : ∀ {i j a b}, D.IsCrossingParam i j a b → D' i =ᶠ[𝓝 a] D i := by
    intro i j a b hab
    have hopen : IsOpen {t : ℝ | |t - a| < δ} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [hopen.mem_nhds (show |a - a| < δ by simpa using h.δ_pos)] with t ht
    exact (hD i j a b hab t ht).1
  -- the bound of the levels
  choose e he he' using fun i => exists_pos_deriv_parallel_ne_zero (D'.contDiff i) (D'.periodic i)
    (D'.deriv_ne_zero i)
  obtain ⟨ε₂, hε₂, hlee⟩ := NormalBand.exists_pos_forall_le e he
  choose e₁ he₁ he₁' using fun i =>
    exists_pos_parallel_separated (D'.contDiff i) (D'.periodic i) (D'.deriv_ne_zero i) h.δ_pos
  obtain ⟨ε₃, hε₃, hlee₁⟩ := NormalBand.exists_pos_forall_le e₁ he₁
  choose e₂ he₂ he₂' using fun q : Fin n × Fin n => exists_pos_parallel_separated_pair
    (D'.contDiff q.1) (D'.contDiff q.2) (D'.periodic q.1) (D'.periodic q.2) h.δ_pos
  obtain ⟨ε₄, hε₄, hlee₂⟩ := NormalBand.exists_pos_forall_le e₂ he₂
  obtain ⟨ε', hε', l1, l2, l3, l4⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ε' ≤ ε₂ ∧ ε' ≤ ε₃ ∧ ε' ≤ ε₄ :=
    ⟨min (min ε ε₂) (min ε₃ ε₄), lt_min (lt_min h.ε_pos hε₂) (lt_min hε₃ hε₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε', l1,
    { ε_pos := hε'
      δ_pos := h.δ_pos
      separated := fun i j j' a b a' b' h1 h2 =>
        h.separated i j j' a b a' b' ((hcross _ _ _ _).1 h1) ((hcross _ _ _ _).1 h2)
      deriv_ne_zero := fun i s t hs => he' i s t (hs.trans (l2.trans (hlee i)))
      existsUnique := fun i j a b hab s s' hs hs' => ?_
      complete := fun i j s s' t t' hs hs' h => ?_
      planeDet_pos := fun i j a b hab s s' t t' hs hs' ht ht' => ?_
      monotone := fun i j a b hab s s₁ s₂ t₁ t₁' t₂ t₂' hs hs₁ hs₂ h1 h1' h2 h2' e e' hlt => ?_
      height := fun i j a b hab t t' ht ht' => ?_ }⟩
  · replace hab := (hcross _ _ _ _).1 hab
    refine (existsUnique_congr fun q => ?_).2
      (h.existsUnique i j a b hab s s' (hs.trans l1) (hs'.trans l1))
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [(hpar hab h1 s).self_of_nhds, (hpar hab.symm h2 s').self_of_nhds]
  · by_cases hij : i = j
    · subst hij
      rcases he₁' i s s' t t' (hs.trans (l3.trans (hlee₁ i))) (hs'.trans (l3.trans (hlee₁ i))) h
        with ⟨h1, hm⟩ | ⟨a, b, hab, h1, h2⟩
      · exact Or.inl ⟨h1, rfl, hm⟩
      · exact Or.inr ⟨a, b, ⟨hab.1, fun h' => hab.2 h'.2⟩, h1, h2⟩
    · obtain ⟨a, b, hab, h1, h2⟩ := he₂' (i, j) s s' t t' (hs.trans (l4.trans (hlee₂ (i, j))))
        (hs'.trans (l4.trans (hlee₂ (i, j)))) h
      exact Or.inr ⟨a, b, ⟨hab, fun h' => hij h'.1⟩, h1, h2⟩
  · replace hab := (hcross _ _ _ _).1 hab
    rw [(hpar hab ht s).deriv_eq, (hpar hab.symm ht' s').deriv_eq, (hself hab).deriv_eq,
      (hself hab.symm).deriv_eq]
    exact h.planeDet_pos i j a b hab s s' t t' (hs.trans l1) (hs'.trans l1) ht ht'
  · replace hab := (hcross _ _ _ _).1 hab
    rw [(hself hab).deriv_eq, (hself hab.symm).deriv_eq]
    rw [(hpar hab h1 s).self_of_nhds, (hpar hab.symm h1' s₁).self_of_nhds] at e
    rw [(hpar hab h2 s).self_of_nhds, (hpar hab.symm h2' s₂).self_of_nhds] at e'
    exact h.monotone i j a b hab s s₁ s₂ t₁ t₁' t₂ t₂' (hs.trans l1) (hs₁.trans l1) (hs₂.trans l1)
      h1 h1' h2 h2' e e' hlt
  · replace hab := (hcross _ _ _ _).1 hab
    have h0 : ∀ c : ℝ, |c - c| < δ := fun c => by simpa using h.δ_pos
    rw [(hD i j a b hab t ht).2, (hD j i b a hab.symm t' ht').2, (hD i j a b hab a (h0 a)).2,
      (hD j i b a hab.symm b (h0 b)).2]
    exact h.height i j a b hab t t' ht ht'

/-- The mirror diagram has the same grid, with the opposite heights. -/
theorem IsFamilyGrid.mirror (h : IsFamilyGrid D z ε δ) :
    IsFamilyGrid D.mirror (fun i t => -z i t) ε δ where
  ε_pos := h.ε_pos
  δ_pos := h.δ_pos
  separated := h.separated
  deriv_ne_zero := h.deriv_ne_zero
  existsUnique := h.existsUnique
  complete := h.complete
  planeDet_pos := h.planeDet_pos
  monotone := h.monotone
  height i j a b hab t t' ht ht' := by
    rw [neg_lt_neg_iff, neg_lt_neg_iff]
    exact h.height j i b a hab.symm t' t ht' ht

end Diagram
