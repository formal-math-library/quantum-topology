import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Expansion
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Moves
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue

/-!
# The levels of an expansion set one above another

Set one above another on the short strands of the diagram it expands, the levels of an expansion
have the product of their values, each on the first places of its cut.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsExpansion.glue_column_prod`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.CompletedChordAlgebra

namespace QTangleDecomposition

variable {X Y : Type}

/-- The first `N` places of the cut `k` of a diagram. -/
def cutStrands (D : QTangleDecomposition X) (N k : ℕ) (s : D.Strand) : Option (Fin N) :=
  if h : s.1.1 = k ∧ s.1.2 < N then some ⟨s.1.2, h.2⟩ else none

theorem cutStrands_eq_some_iff {D : QTangleDecomposition X} {N k : ℕ} {s : D.Strand} {i : Fin N} :
    cutStrands D N k s = some i ↔ s.1 = (k, (i : ℕ)) := by
  unfold cutStrands
  split_ifs with h
  · simp [Fin.ext_iff, Prod.ext_iff, h.1]
  · simp only [false_iff, Prod.ext_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, h2 ▸ i.isLt⟩

variable {E : QTangleDecomposition X} {E₀ : QTangleDecomposition Y} {blk : ℕ → ℕ} {R : Type*} [CommRing R]
  [Algebra ℚ R]

/-- **The levels of an expansion set one above another.** -/
theorem IsExpansion.glue_column_prod [DecidableEq X] [DecidableEq Y] (h : E.IsExpansion E₀ blk)
    (Φ : CompletedChordAlgebra R (Fin 3)) {N : ℕ}
    (hN : ∀ l ∈ E.levels, l.shape.width ≤ N) :
    glue R h.column (fun _ => false) (List.ofFn (E.levelValue Φ)).prod =
      (E.levels.mapIdx fun j l =>
        pull R (cutStrands E₀ N (blk j)) (placedValue Φ N l.shape)).prod := by
  have hsup : ∀ j, SupportedOn R {s : E.Strand | s.1.1 = (j : Fin E.levels.length).1}
      (E.levelValue Φ j) := fun j => (supportedOn_pull _ _).mono fun s hs => by
    by_contra hne
    exact hs (dif_neg fun h => hne h.1)
  have hprod : ∀ l : List (Fin E.levels.length), l.Pairwise (· < ·) →
      glue R h.column (fun _ => false) (l.map (E.levelValue Φ)).prod =
          (l.map fun j => glue R h.column (fun _ => false) (E.levelValue Φ j)).prod ∧
        SupportedOn R {s : E.Strand | ∃ j ∈ l, s.1.1 = (j : Fin E.levels.length).1}
          (l.map (E.levelValue Φ)).prod := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨glue_one h.column_injective _, ?_⟩
      have h1 := supportedOn_pull (R := R) (fun _ : E.Strand => (none : Option (Fin 1))) 1
      rw [map_one] at h1
      exact h1.mono fun s hs => absurd rfl hs
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      obtain ⟨h1, h2⟩ := ih hl.2
      simp only [List.map_cons, List.prod_cons]
      refine ⟨?_, ((hsup a).mono ?_).mul (h2.mono ?_)⟩
      · rw [glue_mul_of_supportedOn h.column_injective ?_ (hsup a) h2, h1]
        rintro s hs t ⟨j, hj, ht⟩ -
        have := hl.1 j hj
        have := j.isLt
        simp only [Set.mem_ofPred_eq] at hs
        refine Or.inl ?_
        show E.levels.length - t.1.1 < E.levels.length - s.1.1
        omega
      · exact fun s hs => ⟨a, List.mem_cons_self, hs⟩
      · exact fun s ⟨j, hj, ht⟩ => ⟨j, List.mem_cons_of_mem _ hj, ht⟩
  rw [List.ofFn_eq_map, (hprod _ (List.pairwise_lt_finRange _)).1, List.mapIdx_eq_ofFn,
    List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  have hw := E.width_eq_length_dirs j
  have hwN : E.levels[j].shape.width ≤ N := hN _ (List.getElem_mem _)
  let e : Fin E.levels[j].shape.width → E.Strand := fun i =>
    ⟨((j : ℕ), i.1), mem_points_iff.mpr ⟨j.isLt.le, hw.symm ▸ i.isLt⟩⟩
  have he : ∀ (s : E.Strand) (i : Fin E.levels[j].shape.width),
      (if h : s.1.1 = (j : ℕ) ∧ s.1.2 < E.levels[j].shape.width then some (⟨s.1.2, h.2⟩ : Fin _)
        else none) = some i ↔ e i = s := by
    intro s i
    split_ifs with hs
    · simp only [Option.some.injEq, Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff, e]
      omega
    · simp only [false_iff, Subtype.ext_iff, Prod.ext_iff, e]
      rintro ⟨h1, h2⟩
      exact hs ⟨h1.symm, h2 ▸ i.isLt⟩
  rw [levelValue, glue_pull_of_injective he h.column_injective, placedValue, pull_pull]
  simp only [List.get_eq_getElem]
  conv_rhs => rw [← glue_self R (fun _ => E.levels.length - (j : ℕ))
    (Level.Shape.value Φ E.levels[(j : ℕ)].shape)]
  refine (pull_glue_of_injective (e := fun i => h.shadeStrand (e i)) (fun s i => ?_)
    (fun a b hab => (Prod.mk.inj hab).1) _ _).symm
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c, hc, hc'⟩
    rw [cutStrands_eq_some_iff] at hc
    split_ifs at hc' with hlt
    obtain rfl := Option.some.inj hc'
    exact Subtype.ext hc.symm
  · rintro rfl
    refine ⟨⟨i.1, lt_of_lt_of_le i.isLt hwN⟩, cutStrands_eq_some_iff.mpr rfl, ?_⟩
    exact dif_pos i.isLt

end QTangleDecomposition

end FiniteTypeFoundations

end
