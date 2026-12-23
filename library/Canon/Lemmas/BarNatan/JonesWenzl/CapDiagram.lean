/-
The caps and the cups among the crossingless tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Caps and cups among the crossingless tangles

The cap at two neighbouring bottom points is the only crossingless tangle that joins these two
points and has no arc between two top points, and likewise for the cup.

## Main results

* `BarNatan.eq_capDiagram_iff`: the caps, described by their arcs.
* `BarNatan.eq_cupDiagram_iff`: the cups, described by their arcs.
-/

open TemperleyLiebB

namespace BarNatan

variable {n i : ℕ}

/-- **The cap at two neighbouring bottom points** is the only planar pairing of `n` bottom points
and `n - 2` top points that joins these two points and joins no two top points. -/
theorem eq_capDiagram_iff (h : i + 1 < n) {D : Diagram n (n - 2)} :
    D = capDiagram n i h ↔
      D.1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, h⟩ ∧ ∀ j k, D.1 (Sum.inr j) ≠ Sum.inr k := by
  obtain ⟨n, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  constructor
  · rintro rfl
    exact ⟨capAtPartner_inl_left (by omega), fun j k => Sum.inl_ne_inr⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨j, hj, E, rfl, -⟩ := exists_comp_capDiagram ⟨_, _, h₁⟩
    have hE : E = Diagram.id (n + 2 - 2) := by
      by_contra hE
      obtain ⟨k, hk, e⟩ := Diagram.exists_inr_succ_of_ne_id hE
      exact h₂ _ _ (stack_inr_of_inr _ _ e)
    subst hE
    rw [Diagram.comp_id] at h₁ ⊢
    by_cases hij : i = j
    · subst hij
      rfl
    · exfalso
      by_cases hij' : i = j + 1
      · subst hij'
        have := (capAtPartner_inl_right (n := n) (j := j) (by omega)).symm.trans h₁
        have := congrArg Fin.val (Sum.inl_injective this)
        simp only at this
        omega
      · obtain ⟨k, hk⟩ := exists_skipTwo_eq (n := n) (j := j) (k := ⟨i, by omega⟩) (by omega)
          (fun e => hij e) (fun e => hij' e)
        rw [← hk] at h₁
        exact Sum.inr_ne_inl ((capAtPartner_inl_skipTwo (by omega) k).symm.trans h₁)

/-- **The cup at two neighbouring top points** is the only planar pairing of `n - 2` bottom points
and `n` top points that joins these two points and joins no two bottom points. -/
theorem eq_cupDiagram_iff (h : i + 1 < n) {D : Diagram (n - 2) n} :
    D = cupDiagram n i h ↔
      D.1 (Sum.inr ⟨i, by omega⟩) = Sum.inr ⟨i + 1, h⟩ ∧ ∀ j k, D.1 (Sum.inl j) ≠ Sum.inl k := by
  have hf : D = cupDiagram n i h ↔ D.flip = capDiagram n i h :=
    ⟨fun e => e ▸ Diagram.flip_flip _, fun e => (Diagram.flip_flip D).symm.trans (congrArg _ e)⟩
  have key : ∀ a b, D.flip.1 (Sum.inl a) = Sum.inl b ↔ D.1 (Sum.inr a) = Sum.inr b := fun a b =>
    ⟨fun e => (Sum.swap_swap _).symm.trans (congrArg Sum.swap e), congrArg Sum.swap⟩
  have key' : ∀ a b, D.flip.1 (Sum.inr a) = Sum.inr b ↔ D.1 (Sum.inl a) = Sum.inl b := fun a b =>
    ⟨fun e => (Sum.swap_swap _).symm.trans (congrArg Sum.swap e), congrArg Sum.swap⟩
  rw [hf, eq_capDiagram_iff h, key]
  simp only [ne_eq, key']

end BarNatan
