/-
The cabled crossing is the Khovanov complex of the tangle diagram of the grid.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.DirectedTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CrossingCube
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole

/-!
# The tangle diagram of the grid

The grid in which two bands of `m` strands cross is a tangle diagram with `m * m` crossings.  The
complex of a cabled crossing, composed from those of the small crossings, is the Khovanov complex
of this diagram, in any orientation, before the shifts.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_dottedKhovanovComplex_iso_cabledCrossing`
* `BarNatan.exists_orientedTangleDiagram_grid`: there is such an oriented diagram.
-/

open CategoryTheory

namespace BarNatan

variable {m : ℕ}

/-- The marked points of the grid in a diagram whose crossings `e` names by the holes of the
grid. -/
def gridPoint {k n : ℕ} (h : 4 * m = k) (e : Fin m ×ₗ Fin m ≃ Fin n) :
    ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map (Fin.cast h) (Sigma.map e fun _ => id)

theorem gridPoint_eq_reindexEnd {n : ℕ} (e : Fin m ×ₗ Fin m ≃ Fin n)
    (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) :
    gridPoint rfl e x = ArcDiagram.reindexEnd (ks := fun _ => 4) e x := by
  rcases x with q | ⟨c, p⟩ <;> rfl

/-- The crossings of the grid, listed in any order, make up the complex of a cabled crossing. -/
theorem TangleDiagram.nonempty_crossingsComplex_iso_cabledCrossing (R : Type) [CommRing R] {k : ℕ}
    (h : 4 * m = k) (T : TangleDiagram k) (e : Fin m ×ₗ Fin m ≃ T.Crossing)
    (hp : ∀ x, T.arcs.pair (gridPoint h e x) = gridPoint h e ((gridArcs m).pair x))
    (hl : T.arcs.loops = 0) {oddOver : Bool} (ho : ∀ c, T.oddOver c = oddOver) :
    Nonempty (T.crossingsComplex R ≅ h ▸ cabledCrossing R m oddOver) := by
  subst h
  have hT : T.arcs = (gridArcs m).reindex e := by
    refine ArcDiagram.ext (fun x => ?_) hl
    rw [← ArcDiagram.reindexEnd_reindexEndSymm (ks := fun _ => 4) e x, ← gridPoint_eq_reindexEnd,
      hp, gridPoint_eq_reindexEnd]
    exact congrArg (fun y => ArcDiagram.reindexEnd e ((gridArcs m).pair y))
      (ArcDiagram.reindexEndSymm_reindexEnd (ks := fun _ => 4) e _).symm
  obtain ⟨i⟩ := ArcDiagram.nonempty_boundedAboveOperation_reindexHoles (R := R) e.symm (gridArcs m)
    (isDrawable_gridArcs m) T.arcs T.planar hT (Or.inl rfl) (fun _ => crossingBracket R oddOver)
    fun _ => boundedAbove_crossingBracket R oddOver
  have hc : T.crossingsComplex R = boundedAboveOperation (T.arcs.shiftedDotOp T.planar)
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ T.planar) (Or.inl rfl)
      (fun _ => crossingBracket R oddOver) fun _ => boundedAbove_crossingBracket R oddOver := by
    unfold crossingsComplex
    simp only [ho]
  exact ⟨eqToIso hc ≪≫ i.symm⟩

/-- **The cabled crossing is the Khovanov complex of the grid.**  Let the crossings of the oriented
tangle diagram `T` be joined as the holes of the grid in which two bands of `m` strands cross, all
with the same strand on top.  The Khovanov complex of `T` is `BarNatan.cabledCrossing` with the
shifts that the numbers of positive and negative crossings of `T` prescribe. -/
theorem OrientedTangleDiagram.nonempty_dottedKhovanovComplex_iso_cabledCrossing (R : Type)
    [CommRing R] [Nontrivial R] {s : List Bool} (h : 4 * m = s.length)
    (T : OrientedTangleDiagram s) (e : Fin m ×ₗ Fin m ≃ T.Crossing)
    (hp : ∀ x, T.arcs.pair (gridPoint h e x) = gridPoint h e ((gridArcs m).pair x))
    (hl : T.arcs.loops = 0) {oddOver : Bool} (ho : ∀ c, T.oddOver c = oddOver)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((dottedKhovanovComplex R T lo so).obj ≅
      shiftedComplex (ShiftedDotted.shiftBy R s.length (T.numPositive - 2 * T.numNegative))
        (-T.numNegative) (Or.inl rfl) (h ▸ cabledCrossing R m oddOver)) := by
  obtain ⟨i⟩ := T.nonempty_crossingsComplex_iso_cabledCrossing R h e hp hl ho
  obtain ⟨j⟩ := nonempty_dottedKhovanovComplex_iso_crossingsComplex R T lo so
  exact ⟨j ≪≫ shiftedComplexMapIso _ _ _ i⟩

/-- Whether a strand of the grid starts at a marked point, when the strands run upwards and to the
right. -/
def gridStart : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → Bool
  | Sum.inl q => ![true, false, false, true] (finProdFinEquiv.symm q).1
  | Sum.inr y => ![false, true, true, false] y.2

theorem gridStart_pair (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) :
    gridStart ((gridArcs m).pair x) = !gridStart x := by
  have hside : ∀ (s : Fin 4) (p : Fin m),
      gridStart (gridSide s p) = ![true, false, false, true] s := fun s p => by
    simp [gridStart, gridSide]
  have hhole : ∀ (a b : Fin m) (d : Fin 4),
      gridStart (gridHole a b d) = ![false, true, true, false] d := fun _ _ _ => rfl
  change gridStart (gridPair x) = _
  induction x using grid_cases with
  | side s p =>
    rw [gridPair_gridSide, hside]
    fin_cases s <;> rfl
  | hole a b d =>
    rw [gridPair_gridHole, hhole]
    fin_cases d <;> simp only [gridPairHole] <;> dsimp <;> split_ifs <;> simp [hside, hhole]

/-- The grid is a tangle diagram whose strands run upwards and to the right. -/
theorem exists_isDirected_grid {k : ℕ} (h : 4 * m = k) (oddOver : Bool) :
    ∃ (T : TangleDiagram k) (σ : T.MarkedPoint → Bool) (e : Fin m ×ₗ Fin m ≃ T.Crossing),
      T.IsDirected σ ∧ (∀ x, σ (gridPoint h e x) = gridStart x) ∧
        (∀ x, T.arcs.pair (gridPoint h e x) = gridPoint h e ((gridArcs m).pair x)) ∧
        T.arcs.loops = 0 ∧ ∀ c, T.oddOver c = oddOver := by
  subst h
  let e : Fin m ×ₗ Fin m ≃ Fin (m * m) := finProdFinEquiv
  have hD : ((gridArcs m).reindex e).IsDrawable :=
    (ArcDiagram.isDrawable_reindex e _).2 (isDrawable_gridArcs m)
  obtain ⟨r, region, base, sides, hr⟩ := hD.exists_isRegions
  have hopp : ∀ p : Fin 4,
      ![false, true, true, false] (p + 2) = !(![false, true, true, false] p) := by decide
  have hback : ∀ x, ArcDiagram.reindexEndSymm e (gridPoint rfl e x) = x := fun x => by
    rw [gridPoint_eq_reindexEnd]
    exact ArcDiagram.reindexEndSymm_reindexEnd (ks := fun _ => 4) e x
  refine ⟨⟨m * m, (gridArcs m).reindex e, fun _ => oddOver, r, region, base, sides, hr⟩,
    fun x => gridStart (ArcDiagram.reindexEndSymm e x), e, ⟨fun x => ?_, fun c p => hopp p⟩,
    fun x => congrArg gridStart (hback x), fun x => ?_, rfl, fun _ => rfl⟩
  · exact (congrArg gridStart (ArcDiagram.reindexEndSymm_reindexEnd e _)).trans (gridStart_pair _)
  · rw [gridPoint_eq_reindexEnd e ((gridArcs m).pair x)]
    exact congrArg (fun y => ArcDiagram.reindexEnd e ((gridArcs m).pair y)) (hback x)

/-- **The grid is an oriented tangle diagram**: its strands can run upwards and to the right, and
then all crossings have the same sign. -/
theorem exists_orientedTangleDiagram_grid (m : ℕ) (oddOver : Bool) :
    ∃ (s : List Bool) (h : 4 * m = s.length) (T : OrientedTangleDiagram s)
      (e : Fin m ×ₗ Fin m ≃ T.Crossing),
      (∀ x, T.arcs.pair (gridPoint h e x) = gridPoint h e ((gridArcs m).pair x)) ∧
        T.arcs.loops = 0 ∧ (∀ c, T.oddOver c = oddOver) ∧
        ∀ c, T.sign c = if oddOver then 1 else -1 := by
  let s : List Bool := List.ofFn fun q : Fin (4 * m) => gridStart (m := m) (Sum.inl q)
  have h : 4 * m = s.length := List.length_ofFn.symm
  obtain ⟨T, σ, e, hσ, hg, hp, hl, ho⟩ := exists_isDirected_grid h oddOver
  have hs : ∀ q : Fin s.length, σ (.inl q) = s.get (q.cast rfl) := fun q =>
    (hg (.inl (q.cast h.symm))).trans
      (List.get_ofFn (fun q : Fin (4 * m) => gridStart (.inl q)) (q.cast rfl)).symm
  refine ⟨s, h, T.orient hσ rfl hs, e, hp, hl, ho, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  have h0 : σ (.inr ⟨e c, 0⟩) = false := hg (.inr ⟨c, 0⟩)
  have h1 : σ (.inr ⟨e c, 1⟩) = true := hg (.inr ⟨c, 1⟩)
  change (if (σ (.inr ⟨e c, 0⟩) == σ (.inr ⟨e c, 1⟩)) != T.oddOver (e c) then (1 : ℤ) else -1) = _
  rw [h0, h1, ho]
  cases oddOver <;> rfl

end BarNatan
