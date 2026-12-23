/-
The number of generators of a diagram whose circles meet in pairs.
-/
import Canon.FloerAnalysis.Diagram

/-!
# Circles meeting in pairs

When every lower circle meets only the upper circle with the same number, a generator chooses one
of their common points for every number.

## Main results

* `FloerAnalysis.HS.natCard_generator_of_paired`: the number of generators.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.HS

variable {D : PointedDiagram}

/-- Two points in every pair of circles give `2 ^ d` generators. -/
theorem natCard_generator_of_paired
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    (htwo : ∀ i, (range (D.lower i) ∩ range (D.upper i)).ncard = 2) :
    Nat.card D.Generator = 2 ^ D.d := by
  let F : (∀ i, ↥(range (D.lower i) ∩ range (D.upper i))) → D.Generator := fun t =>
    ⟨SymmetricProductSpace.mk fun i => (t i : D.Surface),
      ⟨fun i => (t i : D.Surface), fun i => (t i).2.1, rfl⟩,
      ⟨fun i => (t i : D.Surface), fun i => (t i).2.2, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro t t' h
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
      funext i
      have hi := congrFun hσ i
      have he : σ i = i := by
        by_contra hne'
        refine Set.disjoint_left.1 (D.lower_disjoint hne') (t (σ i)).2.1 ?_
        simp only [Function.comp_apply] at hi
        exact hi ▸ (t' i).2.1
      simp only [Function.comp_apply] at hi
      rw [he] at hi
      exact Subtype.ext hi.symm
    · rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
      obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
      have hmem : ∀ i, P i ∈ range (D.lower i) ∩ range (D.upper i) := fun i => by
        have hi : Q (τ i) = P i := (congrFun hτ i).symm
        refine ⟨hP i, ?_⟩
        by_cases he : τ i = i
        · rw [← hi]
          simpa [he] using hQ (τ i)
        · exact absurd (hi ▸ hQ (τ i)) (Set.disjoint_left.1 (hne i (τ i) (Ne.symm he)) (hP i))
      exact ⟨fun i => ⟨P i, hmem i⟩, Subtype.ext rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_pi]
  simp [Nat.card_coe_set_eq, htwo]

end FloerAnalysis.HS

end
