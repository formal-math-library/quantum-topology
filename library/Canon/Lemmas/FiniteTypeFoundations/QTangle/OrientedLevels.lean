/-
The composite value of a q-tangle from its levels with their own orientation.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# The levels of a q-tangle with their own orientation

The values of the levels of a q-tangle diagram are those of strands directed downwards, and the
orientation of the tangle is applied when the levels are composed. One may as well apply it to
every level first: no strand belongs to two levels.

## Main results

* `StrandChord.CompletedChordAlgebra.glue_prod_of_pairwise_disjoint`: strands are turned factor by
  factor in a product whose factors live on different strands.
* `FiniteTypeFoundations.QTangleDecomposition.compositeValue_eq_glue_levels`: the composite value is
  joined from the values of the levels with their own orientation.
-/

noncomputable section

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue SupportedOn)

namespace StrandChord.CompletedChordAlgebra

variable {R J ι : Type*} [CommRing R] [DecidableEq ι] {S : J → Set ι}
  {y : J → CompletedChordAlgebra R ι}

/-- A product lives on the strands of its factors. -/
theorem supportedOn_prod_map [Fintype ι] (hy : ∀ j, SupportedOn R (S j) (y j)) (l : List J) :
    SupportedOn R {s | ∃ j ∈ l, s ∈ S j} (l.map y).prod := by
  induction l with
  | nil =>
    have h := supportedOn_pull (R := R) (fun _ : ι => (none : Option ι)) 1
    rw [map_one] at h
    exact h.mono fun _ hs => (hs rfl).elim
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    refine ((hy j).mono ?_).mul (ih.mono ?_)
    · exact fun s hs => ⟨j, List.mem_cons_self, hs⟩
    · exact fun s ⟨i, hi, hs⟩ => ⟨i, List.mem_cons_of_mem j hi, hs⟩

/-- **Strands are turned factor by factor** in a product whose factors live on different
strands. -/
theorem glue_prod_of_pairwise_disjoint [Fintype ι] (r : ι → Bool)
    (hy : ∀ j, SupportedOn R (S j) (y j)) {l : List J}
    (hl : l.Pairwise fun i j => Disjoint (S i) (S j)) :
    glue R (fun s => (s, 0)) r (l.map y).prod =
      (l.map fun j => glue R (fun s => (s, 0)) r (y j)).prod := by
  have hp : Function.Injective fun s : ι => (s, 0) := fun _ _ h => congrArg Prod.fst h
  induction hl with
  | nil => exact glue_one hp r
  | cons hj _ ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    refine glue_mul_of_supportedOn hp ?_ (hy _) (supportedOn_prod_map hy _)
    rintro s hs t ⟨i, hi, ht⟩ hst
    obtain rfl : s = t := hst
    exact (Set.disjoint_left.mp (hj i hi) hs ht).elim

end StrandChord.CompletedChordAlgebra

namespace FiniteTypeFoundations.QTangleDecomposition

variable {R : Type*} [CommRing R] [Algebra ℚ R] {X : Type} [DecidableEq X]
  (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))

omit [DecidableEq X] in
/-- The value of a level lives on the strands of that level. -/
theorem supportedOn_levelValue (j : Fin D.levels.length) :
    SupportedOn R {s : D.Strand | s.1.1 = (j : ℕ)} (D.levelValue Φ j) := by
  refine (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => ?_
  exact not_not.mp fun h => hs (dif_neg fun h' => h h'.1)

/-- **The composite value from the levels with their own orientation**: turn the strands of every
level that run upwards, with the sign `-1` for each end of a chord on them, and join the strands of
all levels along the components. -/
theorem compositeValue_eq_glue_levels :
    D.compositeValue Φ = glue R D.piece (fun _ => true)
      (List.ofFn fun j => glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
        (D.levelValue Φ j)).prod := by
  have hl : (List.finRange D.levels.length).Pairwise fun i j : Fin D.levels.length =>
      Disjoint {s : D.Strand | s.1.1 = (i : ℕ)} {s : D.Strand | s.1.1 = (j : ℕ)} :=
    (List.nodup_finRange _).imp fun hij =>
      Set.disjoint_left.mpr fun _ hi hj => hij (Fin.ext (hi.symm.trans hj))
  rw [List.ofFn_eq_map, ← CompletedChordAlgebra.glue_prod_of_pairwise_disjoint (fun s => D.isUp s.1)
    (D.supportedOn_levelValue Φ) hl, ← List.ofFn_eq_map]
  exact (CompletedChordAlgebra.glue_glue R (fun _ _ h => congrArg Prod.fst h) D.piece_injective _ _
    D.piece_injective (fun _ => rfl) (fun _ _ _ h => .inl h) (fun _ => (Bool.xor_true _).symm)
    _).symm

end FiniteTypeFoundations.QTangleDecomposition
