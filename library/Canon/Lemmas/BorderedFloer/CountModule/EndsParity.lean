/-
The parity identity of the counts in terms of the ends of one dimensional moduli spaces.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Levels

/-!
# The parity identity from the ends

The ends that matter for the A∞ relations are two-story buildings, counts with one crossing of a
level resolved and counts with two neighbouring levels collided, the Maslov component changing as
at the ends of a moduli space of dimension one.  When these are even in number and counted
sequences are chains, the counts satisfy the parity identity.

## Main results

* `BorderedFloer.countParity_of_endsEven`: the parity identity.
* `BorderedFloer.exists_isTypeAModule_of_endsEven`: the type A module of a split structure.
-/

open scoped Manifold
open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram HeegaardFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

open Classical in
/-- The two-story buildings, resolved crossings and collisions of each pair of generators and
each chain of non-empty sets of chords are even in number. -/
def EndsEven (H : AnalyticBorderedDiagram Z) (J : H.StructureFamily) [Fintype H.Generator] :
    Prop :=
  ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
    (∑ y, ∑ j ∈ range (ρs.length + 1),
        H.curveCount J x y (ρs.take j) * H.curveCount J y z (ρs.drop j)) +
      (∑ l : Fin ρs.length, ∑ τ with IsResolution ρs[(l : ℕ)] τ ∧
          twiceIota τ = twiceIota ρs[(l : ℕ)] - 2,
        H.curveCount J x z (ρs.set (l : ℕ) τ)) +
      (∑ l : Fin (ρs.length - 1), ∑ τ with
          IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
          twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
            twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
            twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)),
        H.curveCount J x z (ρs.take (l : ℕ) ++ τ :: ρs.drop ((l : ℕ) + 2))) = 0

open Classical in
/-- The differentiated levels are the resolved crossings. -/
theorem chordDiffTerms_eq : ∀ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (s : Finset (Fin (2 * k))) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    IsChordChain Z s ρs → (∀ t, F t ≠ 0 → IsChordChain Z s t) →
    chordDiffTerms Z s ρs F = ∑ l : Fin ρs.length,
      ∑ τ with IsResolution ρs[(l : ℕ)] τ ∧ twiceIota τ = twiceIota ρs[(l : ℕ)] - 2,
        F (ρs.set (l : ℕ) τ)
  | [], _, _, _, _ => by simp [chordDiffTerms]
  | ρ :: ρs, s, F, h, hF => by
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := ρs.length) _).symm
    simp only [chordDiffTerms, Fin.val_zero, List.set_cons_zero, List.getElem_cons_zero,
      Fin.val_succ, List.set_cons_succ, List.getElem_cons_succ]
    rw [chordDiffTerms_eq ρs _ (fun t => F (ρ :: t)) h.2 fun t ht => (hF _ ht).2]
    congr 1
    refine (Finset.sum_filter _ _).trans (Eq.trans ?_ (Finset.sum_filter _ _).symm)
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : F (τ :: ρs) = 0
    · simp [hτ]
    · rw [diffConstant_eq]
      have hne : IsResolution ρ τ → τ.Nonempty := by
        rintro ⟨i, j, m, l, -, -, -, -, -, rfl⟩
        exact ⟨(i, m), by simp⟩
      by_cases hc : IsResolution ρ τ ∧ twiceIota τ = twiceIota ρ - 2
      · refine Eq.trans ?_ (if_pos hc).symm
        rw [if_pos (hne hc.1), if_pos ⟨h.1, (hF _ hτ).1, hc.1, hc.2⟩, one_mul]
      · refine Eq.trans ?_ (if_neg hc).symm
        rw [if_neg (c := _ ∧ _) fun e => hc e.2.2, zero_mul, ite_self]

open Classical in
/-- The multiplied levels are the collisions. -/
theorem chordMergeTerms_eq : ∀ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (s : Finset (Fin (2 * k))) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z s ρs → (∀ t, F t ≠ 0 → IsChordChain Z s t) →
    chordMergeTerms Z s ρs F = ∑ l : Fin (ρs.length - 1), ∑ τ with
      IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
        twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
          twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
          twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)),
      F (ρs.take (l : ℕ) ++ τ :: ρs.drop ((l : ℕ) + 2))
  | [], _, _, _, _, _ => by simp [chordMergeTerms]
  | [ρ], _, _, _, _, _ => by simp [chordMergeTerms]
  | ρ :: σ :: ρs, s, F, hn, h, hF => by
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := ρs.length) _).symm
    simp only [chordMergeTerms, Fin.val_zero, List.take_zero, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_add, List.drop_succ_cons,
      List.drop_zero, Fin.val_succ, List.take_succ_cons, List.cons_append]
    rw [chordMergeTerms_eq (σ :: ρs) _ (fun t => F (ρ :: t))
      (fun r hr => hn r (List.mem_cons_of_mem _ hr)) h.2 fun t ht => (hF _ ht).2]
    congr 1
    refine (Finset.sum_filter _ _).trans (Eq.trans ?_ (Finset.sum_filter _ _).symm)
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : F (τ :: ρs) = 0
    · simp [hτ]
    · rw [mulConstant_eq]
      have hne : IsCollision ρ σ τ → τ.Nonempty := by
        rintro ⟨-, rfl⟩
        obtain ⟨a, ha⟩ := hn ρ List.mem_cons_self
        by_cases e : ∃ b ∈ σ, a.2 = b.1
        · obtain ⟨b, hb, e⟩ := e
          exact ⟨(a.1, b.2), mem_collision.2 (.inr (.inr ⟨a, ha, b, hb, e, rfl⟩))⟩
        · push Not at e
          exact ⟨a, mem_collision.2 (.inl ⟨ha, e⟩)⟩
      by_cases hc : IsCollision ρ σ τ ∧
          twiceIota τ = twiceIota ρ + twiceIota σ + twiceLink ρ σ
      · refine Eq.trans ?_ (if_pos hc).symm
        rw [if_pos (hne hc.1), if_pos ⟨h.1, h.2.1, (hF _ hτ).1, hc.1, hc.2⟩, one_mul]
      · refine Eq.trans ?_ (if_neg hc).symm
        rw [if_neg (c := _ ∧ _) fun e => hc e.2.2.2, zero_mul, ite_self]

variable {H : AnalyticBorderedDiagram Z} [Fintype H.Generator]

/-- **The parity identity from the ends.** -/
theorem countParity_of_endsEven {J : H.StructureFamily}
    (hchain : ∀ x z ρs, H.curveCount J x z ρs ≠ 0 → IsChordChain Z (H.occupied x) ρs)
    (h : EndsEven H J) : CountParity H J := by
  intro x z ρs hn hc
  rw [chordDiffTerms_eq ρs _ _ hc (hchain x z), chordMergeTerms_eq ρs _ _ hn hc (hchain x z)]
  exact h x z ρs hn hc

/-- **The type A module from the ends.** -/
theorem exists_isTypeAModule_of_endsEven {V : Set H.Surface} (hV : IsOpen V)
    (hp : H.puncture ∈ V) {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : J ∈ H.structuresSplitOver V) (h : EndsEven H (J : H.StructureFamily)) :
    ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M :=
  exists_isTypeAModule_of_split hV hp hJ
    (countParity_of_endsEven (fun _ _ _ => isChordChain_of_curveCount hV hp hJ) h)

end BorderedFloer
