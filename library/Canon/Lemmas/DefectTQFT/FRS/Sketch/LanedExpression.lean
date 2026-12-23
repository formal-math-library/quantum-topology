/-
Expressions drawn by lanes, and windows of a sketch read by them.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedMirror

/-!
# Expressions drawn by lanes

An expression in rising strands and their crossings is drawn by lanes: a strand by the lane at
the centre, a crossing by two lanes which cross in front or behind, a juxtaposition by lanes side
by side.  A window of a sketch without rectangles, in which the ribbons lie in front of each other
as the lanes do, reads as the value of the expression.

## Main definitions

* `DefectTQFT.FRS.IsLaned`: an expression drawn by lanes.

## Main results

* `DefectTQFT.FRS.IsLaned.id_of`, `IsLaned.crossing`, `IsLaned.crossingInv`, `IsLaned.tensor`:
  the expressions.
* `DefectTQFT.FRS.GraphSketch.readsAs_of_laned`: the value of such a window.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB.Lanes

variable {k : ℕ}

/-- A single lane is layered by any rank. -/
theorem layered_one (L : Lanes 1) (rank : Fin 1 → ℝ) : L.Layered rank := fun t i j _ hr =>
  absurd hr (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

end RibbonGraphB.Lanes

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The expression `T` is drawn by the lanes `M` of rising ribbons of the colours `col`. -/
structure IsLaned {n : ℕ} {P Q : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C P Q)
    (M : Lanes n) (col : Fin n → C) : Prop where
  low : (RibbonDiagramB.boundary P).pts = ((M.tracks col fun _ => true).boundary 0).pts
  high : (RibbonDiagramB.boundary Q).pts = ((M.tracks col fun _ => true).boundary 1).pts
  figure : T.figure = (M.tracks col fun _ => true).figure

namespace IsLaned

/-- A rising strand. -/
theorem id_of (a : C) :
    IsLaned (RibbonDiagramB.id (.of (a, true)) : RibbonDiagramB C _ _) centreLane fun _ => a where
  low := by
    ext z
    simp [RibbonDiagramB.boundary, RibbonDiagramB.point, MovingPoints.boundary, Lanes.tracks,
      centreLane_pos]
  high := by
    ext z
    simp [RibbonDiagramB.boundary, RibbonDiagramB.point, MovingPoints.boundary, Lanes.tracks,
      centreLane_pos]
  figure := (figure_centreLane a).symm

/-- A crossing, the first strand in front. -/
theorem crossing (x y : C) :
    IsLaned (RibbonDiagramB.crossing (.of (x, true)) (.of (y, true)) : RibbonDiagramB C _ _)
      Lanes.crossLanes ![x, y] where
  low := by
    obtain ⟨h0, h1, -⟩ := crossLanes_ends
    rw [boundary_pair]
    ext z
    simp [MovingPoints.boundary, Lanes.tracks, Fin.exists_fin_two, h0, h1, eq_comm]
  high := by
    obtain ⟨-, -, h0, h1⟩ := crossLanes_ends
    rw [boundary_pair]
    ext z
    simp [MovingPoints.boundary, Lanes.tracks, Fin.exists_fin_two, h0, h1, eq_comm, or_comm]
  figure := by
    rw [show (fun _ : Fin 2 => true) = ![true, true] from funext fun i => by fin_cases i <;> rfl]
    exact (Lanes.figure_crossLanes rfl rfl).symm

/-- An inverse crossing, the strand which moves to the left in front. -/
theorem crossingInv (x y : C) :
    IsLaned (RibbonDiagramB.crossingInv (.of (x, true)) (.of (y, true)) : RibbonDiagramB C _ _)
      Lanes.crossLanes.mirror ![y, x] where
  low := by
    obtain ⟨h0, h1, -⟩ := crossLanes_ends
    rw [boundary_pair]
    ext z
    simp [MovingPoints.boundary, Lanes.tracks, Lanes.mirror, Fin.exists_fin_two, h0, h1, eq_comm]
    norm_num
  high := by
    obtain ⟨-, -, h0, h1⟩ := crossLanes_ends
    rw [boundary_pair]
    ext z
    simp [MovingPoints.boundary, Lanes.tracks, Lanes.mirror, Fin.exists_fin_two, h0, h1, eq_comm,
      or_comm]
    norm_num
  figure := by
    rw [show (fun _ : Fin 2 => true) = ![true, true] from funext fun i => by fin_cases i <;> rfl]
    exact figure_mirror_crossLanes x y true true

variable {a b : ℕ} {P Q P' Q' : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C P Q}
  {T' : RibbonDiagramB C P' Q'} {L : Lanes a} {M : Lanes b} {c : Fin a → C} {d : Fin b → C}

/-- Expressions side by side. -/
theorem tensor (h : IsLaned T L c) (h' : IsLaned T' M d) :
    IsLaned (T.tensor T') (L.juxtapose M) (Fin.addCases c d) where
  low := by
    show ((RibbonDiagramB.boundary P).tensor (RibbonDiagramB.boundary P')).pts = _
    simp only [boundary_juxtapose, Fin.addCases_left, Fin.addCases_right]
    rw [← h.low, ← h'.low]
    rfl
  high := by
    show ((RibbonDiagramB.boundary Q).tensor (RibbonDiagramB.boundary Q')).pts = _
    simp only [boundary_juxtapose, Fin.addCases_left, Fin.addCases_right]
    rw [← h.high, ← h'.high]
    rfl
  figure := by
    rw [Lanes.figure_juxtapose]
    simp only [Fin.addCases_left, Fin.addCases_right, RibbonDiagramB.figure, h.figure, h'.figure]

end IsLaned

namespace GraphSketch

variable {S : GraphSketch C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

open RibbonDiagramB (endObjs rowIso) in
/-- **A window without rectangles, layered like an expression drawn by lanes, reads as its
value.** -/
theorem readsAs_of_laned {a b : ℝ} (h : S.IsWindow a b)
    (hc : ∀ c, ¬(a < S.bot c ∧ S.top c < b)) {n : ℕ} (ρ : Fin n → S.Ribbon)
    (hinj : Function.Injective ρ)
    (hall : ∀ r, S.start r < b → a < S.finish r → ∃ i, ρ i = r)
    (hspan : ∀ i, S.start (ρ i) < a ∧ b < S.finish (ρ i))
    {P Q : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C P Q} {M : Lanes n}
    {col : Fin n → C} (hT : IsLaned T M col) (hcol : ∀ i, S.colour (ρ i) = col i)
    {rank : Fin n → ℝ} (hrank : Function.Injective rank) (hM : M.Layered rank)
    (hfront : ∀ y ∈ Icc a b, ∀ i j, S.path (ρ i) y = S.path (ρ j) y → rank i < rank j →
      S.depth (ρ i) y < S.depth (ρ j) y)
    (h0 : ∀ i j, S.path (ρ i) a < S.path (ρ j) a → (M.pos i 0).2 < (M.pos j 0).2)
    (h1 : ∀ i j, S.path (ρ i) b < S.path (ρ j) b → (M.pos i 1).2 < (M.pos j 1).2)
    (l l' : List (Fin n)) (hl : l.Pairwise fun i j => S.path (ρ i) a < S.path (ρ j) a)
    (hl' : l'.Pairwise fun i j => S.path (ρ i) b < S.path (ρ j) b)
    (hmem : ∀ i, i ∈ l ∧ i ∈ l') {w w' : List (C × Bool)}
    (hw : l.map (fun i => (col i, true)) = w) (hw' : l'.map (fun i => (col i, true)) = w')
    (p : w.map signedObj = endObjs P) (q : endObjs Q = w'.map signedObj) :
    S.ReadsAs hθ a b ((tensorListIso signedObj w).inv ≫ eqToHom (congrArg tensorList p) ≫
      (rowIso P).hom ≫ RibbonDiagramB.eval θ T ≫ (rowIso Q).inv ≫
        eqToHom (congrArg tensorList q) ≫ (tensorListIso signedObj w').hom) := by
  obtain rfl : col = fun i => S.colour (ρ i) := (funext hcol).symm
  obtain ⟨L, hLp, hfig, hlow, hhigh⟩ := exists_lanes_of_through h hc ρ hinj hall hspan
  have ht : ∀ t, a + (b - a) * max 0 (min 1 t) ∈ Icc a b := fun t =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h.lt.le) (le_max_left _ _)), by
      nlinarith [h.lt, max_le (zero_le_one' ℝ) (min_le_left (1 : ℝ) t)]⟩
  have hL : L.Layered rank := fun t i j hy hr => by
    simp only [hLp] at hy ⊢
    exact hfront _ (ht t) i j hy hr
  have hs0 : Lanes.SameOrder L M 0 0 := ⟨L.fst_zero, M.fst_zero, fun i j hij => h0 i j (by
    simpa [hLp] using hij)⟩
  have hs1 : Lanes.SameOrder L M 1 1 := ⟨L.fst_one, M.fst_one, fun i j hij => h1 i j (by
    simpa [hLp] using hij)⟩
  have hwl : ∀ {e : ℝ} (he : S.IsCut e) (m : List (Fin n)),
      m.Pairwise (fun i j => S.path (ρ i) e < S.path (ρ j) e) → (∀ i, i ∈ m) → e ∈ Icc a b →
        (S.row e he).colWord = m.map fun i => (S.colour (ρ i), true) := by
    intro e he m hm hm' hab
    refine (colWord_row he (m.map ρ) (List.pairwise_map.2 hm) fun r => ?_).trans ?_
    · rw [List.mem_map]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact ⟨(hspan i).1.trans_le hab.1, hab.2.trans_lt (hspan i).2⟩
      · rintro ⟨r1, r2⟩
        obtain ⟨i, rfl⟩ := hall r (r1.trans_le hab.2) (hab.1.trans_lt r2)
        exact ⟨i, hm' i, rfl⟩
    · rw [word, List.map_map]
      rfl
  exact readsAs_of_eval hθ h ρ L M hrank hL hM hs0 hs1 hfig hlow hhigh T hT.low hT.high hT.figure
    ((hwl h.low l hl (fun i => (hmem i).1) (left_mem_Icc.2 h.lt.le)).trans hw)
    ((hwl h.high l' hl' (fun i => (hmem i).2) (right_mem_Icc.2 h.lt.le)).trans hw') p q

end GraphSketch

end DefectTQFT.FRS

end
