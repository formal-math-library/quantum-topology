import Canon.Khovanov.ColouredTangle.GridArcs
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.SignedWordArcs

/-!
# The grid of two crossing bands as a word

The grid of two bands of `m` strands, turned by an eighth of a turn, is the diagram of the word of
the crossing of two cables: the hole in the column `i` and the row `j` is the letter of the strand
`j` and the place `i`, with the same numbers at its points, and the points of the disk keep their
numbers.

## Main results

* `BarNatan.reindex_gridArcs`: the diagrams.
* `BarNatan.cableLetters_eq_gridLetters`: the words.
* `BarNatan.nonempty_signedWord_gridArcs`: the complex of the word is the moved operation of the
  grid on brackets.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- A wiring diagram with its boundary points renumbered along an equality. -/
def ArcDiagram.castOuter {ι : Type} {ks : ι → ℕ} {k k' : ℕ} (h : k = k')
    (D : ArcDiagram ι ks k) : ArcDiagram ι ks k' :=
  h ▸ D

/-- The arcs after renumbering. -/
theorem ArcDiagram.castOuter_pair {ι : Type} {ks : ι → ℕ} {k k' : ℕ} (h : k = k')
    (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    (D.castOuter h).pair (Sum.map (Fin.cast h) _root_.id x) =
      Sum.map (Fin.cast h) _root_.id (D.pair x) := by
  subst h
  rcases x with q | y <;> cases hD : D.pair _ <;> simp [ArcDiagram.castOuter, hD]

/-- The closed arcs after renumbering. -/
theorem ArcDiagram.castOuter_loops {ι : Type} {ks : ι → ℕ} {k k' : ℕ} (h : k = k')
    (D : ArcDiagram ι ks k) : (D.castOuter h).loops = D.loops := by
  subst h
  rfl

/-- Renumbering keeps drawability. -/
theorem ArcDiagram.IsDrawable.castOuter {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    {k k' : ℕ} {D : ArcDiagram ι ks k} (hD : D.IsDrawable) (h : k = k') :
    (D.castOuter h).IsDrawable := by
  subst h
  exact hD

variable {m : ℕ}

/-- The points of the disk of a grid, in the numbering of a word on twice as many strands. -/
theorem four_mul_eq_add (m : ℕ) : 4 * m = (m + m) + (m + m) := by omega

/-- The letter of a hole of the grid. -/
def gridHoleLetter (m : ℕ) : Fin m ×ₗ Fin m ≃ Fin (gridLetters m).length :=
  ofLex.trans ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans (gridCell m).symm))

/-- **The turned grid is the diagram of the word.** -/
theorem reindex_gridArcs (m : ℕ) :
    ((gridArcs m).castOuter (four_mul_eq_add m)).reindex (gridHoleLetter m) =
      wordArcs (gridLetters m) := by
  let T : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) →
      ArcEnd (Fin (gridLetters m).length) (fun _ => 4) ((m + m) + (m + m)) :=
    fun x => Sum.map (Fin.cast (four_mul_eq_add m)) (fun y => ⟨gridHoleLetter m y.1, y.2⟩) x
  have hT : ∀ i j d, T (gridHole i j d) = gridEnd j i d := fun i j d => rfl
  have hB : ∀ b : Fin m, T (gridSide 0 b) =
      Sum.inl (boundaryEquiv (m + m) (m + m) (Sum.inl (b.castAdd m))) := fun b => by
    refine congrArg Sum.inl (Fin.ext ?_)
    simp [boundaryEquiv, finProdFinEquiv]
  have hR : ∀ t : Fin m, T (gridSide 1 t) =
      Sum.inl (boundaryEquiv (m + m) (m + m) (Sum.inl (t.natAdd m))) := fun t => by
    refine congrArg Sum.inl (Fin.ext ?_)
    simp [boundaryEquiv, finProdFinEquiv]
  have hU : ∀ t : Fin m, T (gridSide 2 t.rev) =
      Sum.inl (boundaryEquiv (m + m) (m + m) (Sum.inr (t.natAdd m))) := fun t => by
    refine congrArg Sum.inl (Fin.ext ?_)
    simp [boundaryEquiv, finProdFinEquiv, Fin.val_rev]
    omega
  have hL : ∀ a : Fin m, T (gridSide 3 a.rev) =
      Sum.inl (boundaryEquiv (m + m) (m + m) (Sum.inr (a.castAdd m))) := fun a => by
    refine congrArg Sum.inl (Fin.ext ?_)
    simp [boundaryEquiv, finProdFinEquiv, Fin.val_rev]
    omega
  have hhole : ∀ i j d, (wordArcs (gridLetters m)).pair (gridEnd j i d) =
      T (gridPairHole i j d) := fun i j d => by
    have := i.isLt
    have := j.isLt
    fin_cases d <;> simp only [gridPairHole] <;> dsimp <;> split_ifs with h
    · rw [hT, ← gridArcs_pair_under i (a := ⟨j - 1, by omega⟩) (a' := j) (by dsimp; omega)]
      exact (wordArcs _).pair_pair _
    · rw [hB, ← gridArcs_pair_bottom_low i (a := j) (by omega)]
      exact (wordArcs _).pair_pair _
    · rw [hT, gridArcs_pair_over j (b' := ⟨i + 1, h⟩) rfl]
    · rw [hR, ← gridArcs_pair_bottom_high j (b := i) (by omega)]
      exact (wordArcs _).pair_pair _
    · rw [hT, gridArcs_pair_under i (a' := ⟨j + 1, h⟩) rfl]
    · rw [hU, ← gridArcs_pair_top_high i (a := j) (by omega)]
      exact (wordArcs _).pair_pair _
    · rw [hT, ← gridArcs_pair_over j (b := ⟨i - 1, by omega⟩) (b' := i) (by dsimp; omega)]
      exact (wordArcs _).pair_pair _
    · rw [hL, ← gridArcs_pair_top_low j (b := i) (by omega)]
      exact (wordArcs _).pair_pair _
  have key : ∀ x, (wordArcs (gridLetters m)).pair (T x) = T ((gridArcs m).pair x) := by
    intro x
    induction x using grid_cases with
    | side s p =>
      have h : ∀ i j d, gridPairHole i j d = gridSide s p →
          (wordArcs (gridLetters m)).pair (T (gridSide s p)) = T (gridHole i j d) :=
            fun i j d e => by
        rw [← e, ← hhole, (wordArcs _).pair_pair, hT]
      change _ = T (gridPair (gridSide s p))
      rw [gridPair_gridSide]
      have hinv := gridPair_gridPair (gridSide s p)
      rw [gridPair_gridSide] at hinv
      fin_cases s <;> exact h _ _ _ (by simpa [gridPairSide, gridPair_gridHole] using hinv)
    | hole i j d => exact (hhole i j d).trans (congrArg T (gridPair_gridHole i j d).symm)
  refine ArcDiagram.ext (fun z => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ x, T x = z := by
      rcases z with q | ⟨c, d⟩
      · exact ⟨Sum.inl (Fin.cast (four_mul_eq_add m).symm q), by simp [T]⟩
      · exact ⟨Sum.inr ⟨(gridHoleLetter m).symm c, d⟩, by simp [T]⟩
    refine Eq.trans ?_ (key x).symm
    have hx : ArcDiagram.reindexEndSymm (ks := fun _ => 4) (gridHoleLetter m) (T x) =
        Sum.map (Fin.cast (four_mul_eq_add m)) _root_.id x := by
      rcases x with q | ⟨c, d⟩
      · rfl
      · exact congrArg Sum.inr (Sigma.ext ((gridHoleLetter m).symm_apply_apply c) HEq.rfl)
    change ArcDiagram.reindexEnd (gridHoleLetter m)
      (((gridArcs m).castOuter _).pair (ArcDiagram.reindexEndSymm (gridHoleLetter m) (T x))) = _
    rw [hx, ArcDiagram.castOuter_pair]
    cases (gridArcs m).pair x <;> rfl
  · rw [loops_wordArcs]
    exact ((gridArcs m).castOuter_loops _).trans rfl

/-- The word of a crossing of two cables on their own is the word of the grid. -/
theorem cableLetters_eq_gridLetters (m : ℕ) (o : Bool) :
    cableLetters (m + m) m 0 o = (gridLetters m).map fun i => (i, o) := by
  have hw : Braid.cableWord m 0 = gridWord m m := by
    have : ∀ l, ((List.range l).reverse.flatMap fun s => (List.range m).map fun t => s + t) =
        gridWord m l := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, ih, gridWord, List.range'_eq_map_range]
    simpa [Braid.cableWord] using this m
  rw [cableLetters, hw, gridLetters, finWord, List.map_filterMap]
  exact List.filterMap_congr fun x _ => by split <;> rfl

variable (R : Type) [CommRing R]

/-- The operation of a grid on brackets, with the numbering of a word on twice as many strands. -/
abbrev gridBrackets (m : ℕ) (o : Bool) :
    CochainComplex (Mat_ (ShiftedDotted R ((m + m) + (m + m)))) ℤ :=
  boundedAboveOperation
    (((gridArcs m).castOuter (four_mul_eq_add m)).shiftedDotOp
      ((isDrawable_gridArcs m).castOuter _))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ ((isDrawable_gridArcs m).castOuter _))
    (Or.inl rfl) (fun _ => crossingBracket R o) fun _ => boundedAbove_crossingBracket R o

/-- The quantum and homological shift of a crossing of the kind `o`. -/
def signedShift (o : Bool) : ℤ := bif o then -1 else 0

/-- **The word of a crossing of two cables is the grid**, moved by `-m²` in both degrees for the
kind `true` and not moved for the other. -/
theorem nonempty_signedWord_gridArcs (m : ℕ) (o : Bool) :
    Nonempty ((signedWord R (cableLetters (m + m) m 0 o)).1 ≅
      shiftedComplex (ShiftedDotted.shiftBy R ((m + m) + (m + m)) ((m * m : ℤ) * signedShift o))
        ((m * m : ℤ) * signedShift o) (Or.inl rfl) (gridBrackets R m o)) := by
  rw [cableLetters_eq_gridLetters]
  obtain ⟨e₁⟩ := nonempty_signedWord_wordArcs R o (gridLetters m)
  obtain ⟨e₂⟩ := ArcDiagram.nonempty_boundedAboveOperation_reindexHoles (R := R)
    (gridHoleLetter m).symm ((gridArcs m).castOuter (four_mul_eq_add m))
    ((isDrawable_gridArcs m).castOuter _) (wordArcs (gridLetters m))
    (isDrawable_wordArcs (gridLetters m)) (reindex_gridArcs m).symm
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => crossingBracket R o)
    fun _ => boundedAbove_crossingBracket R o
  obtain ⟨e₃⟩ : Nonempty (signedHole R o ≅
      shiftedComplex (ShiftedDotted.shiftBy R 4 (signedShift o)) (signedShift o) (Or.inl rfl)
        (crossingBracket R o)) := by
    cases o
    · exact (nonempty_shiftedComplex_zero 4 (Or.inl rfl) (crossingBracket R false)).map Iso.symm
    · exact ⟨Iso.refl _⟩
  let s : Fin (gridLetters m).length → ℤ := fun _ => signedShift o
  have hs : ∑ c, s c = (m * m : ℤ) * signedShift o := by simp [s, length_gridLetters]
  obtain ⟨e₄⟩ := nonempty_boundedAboveOperation_shift
    (fun c => ShiftedDotted.shiftBy R 4 (s c)) (ShiftedDotted.shiftBy R _ (∑ c, s c))
    ((wordArcs (gridLetters m)).shiftedDotOpShiftIso (isDrawable_wordArcs _) s)
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs (gridLetters m)))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs (gridLetters m)))
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) s (fun _ => crossingBracket R o)
    fun _ => boundedAbove_crossingBracket R o
  rw [hs] at e₄
  exact ⟨e₁ ≪≫ boundedAboveMapIso _ _ _ _ (fun _ => e₃) ≪≫ e₄ ≪≫
    shiftedComplexMapIso _ _ _ e₂.symm⟩

end BarNatan

end
