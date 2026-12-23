/-
Tests for the complexes of planar words and of towers.
-/
import Canon.FoamCategories.Kirby.TangleComplex
import Canon.Lemmas.FoamCategories.Kirby.WordSummands
import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse
import Canon.Lemmas.FoamCategories.Kirby.IsotopyWordMoves
import Canon.Lemmas.FoamCategories.Kirby.StraightStages
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks

/-!
# Tests for the complexes of planar words and of towers

* The empty word is the straight strands, a circle is one smoothing with one loop, and either
  zigzag is one straight strand.
* A crossing, also right of a strand, has the straight and the turned smoothing in degrees `0` and `1` with those shifts,
  straight first exactly when the bit holds; a piece with no room has no summand.
* An orientation only moves the bracket: a crossing moved down by one is the complex of a
  negative crossing.
* In a tower the shifts of the stages add and each stays on its own stage.
* Two opposite crossings are homotopy equivalent to straight strands moved by one, and the third
  move gives homotopy equivalent brackets.
* The differential of a crossing is the saddle, of degree `-1`; in a stack the entries are those of
  Equation (3), the lower differential changing sign over a summand of odd degree above.
* The bracket of a word on top of another is the stack of the brackets, stacking respects homotopy
  equivalence, and a tower without shifts is the bracket of its words one after another; so two
  opposite crossings in two stages cancel as well.
-/

noncomputable section

namespace FoamCat.TangleComplexTest

open CategoryTheory BarNatan
open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] [Nontrivial k]

/-- The smoothing of a diagram has that diagram and no circle. -/
theorem toDiagram_ofDiagram {m n : ℕ} (D : Diagram m n) :
    (Smoothing.ofDiagram D).toDiagram = D :=
  Subtype.ext (funext fun x => by simp [Smoothing.toDiagram, Smoothing.ofDiagram])

/-- Two sets of data agree when their four entries do. -/
theorem data_eq {a b : ℕ} {x y : ℤ × Diagram a b × ℕ × ℤ} (h₁ : x.1 = y.1)
    (h₂ : ∀ z, x.2.1.1 z = y.2.1.1 z) (h₃ : x.2.2.1 = y.2.2.1) (h₄ : x.2.2.2 = y.2.2.2) : x = y :=
  Prod.ext h₁ (Prod.ext (Subtype.ext (funext h₂)) (Prod.ext h₃ h₄))

/-- One smoothing without circles. -/
theorem summands_single {a b : ℕ} (D : Diagram a b) (h q : ℤ) :
    summandData (TangleKom.single (k := k) (Smoothing.ofDiagram D) h q).1 = {(h, D, 0, q)} := by
  refine (summandData_oneSummand h _).trans (Set.singleton_eq_singleton_iff.2 ?_)
  exact Prod.ext rfl (Prod.ext (toDiagram_ofDiagram D) (Prod.ext (Fintype.card_fin 0) rfl))

/-- The summands of a word are the stacks of those of its first piece and of the rest. -/
theorem summands_cons (n : ℕ) (p : PlanarPiece) (w : List PlanarPiece) :
    summandData (a := n) (b := wordAfter n (p :: w)) (wordComplex k n (p :: w)).1 =
      Set.image2 stackData
        (summandData (a := p.after n) (b := wordAfter (p.after n) w)
          (wordComplex k (p.after n) w).1)
        (summandData (a := n) (b := p.after n) (pieceComplex k n p).1) :=
  summandData_stackComplex (R := k) (a := n) (b := p.after n) (c := wordAfter (p.after n) w)
    (wordComplex k (p.after n) w).2 (pieceComplex k n p).2

/-- The empty word is straight strands. -/
theorem summands_nil (n : ℕ) :
    summandData (a := n) (b := n) (wordComplex k n []).1 = {(0, Diagram.id n, 0, 0)} :=
  summands_single _ _ _

/-- A word of one piece has the summands of straight strands on top of those of the piece. -/
theorem summands_one (n : ℕ) (p : PlanarPiece) :
    summandData (a := n) (b := p.after n) (wordComplex k n [p]).1 =
      Set.image2 stackData {((0 : ℤ), Diagram.id (p.after n), (0 : ℕ), (0 : ℤ))}
        (summandData (a := n) (b := p.after n) (pieceComplex k n p).1) :=
  (summands_cons n p []).trans (congrArg₂ _ (summands_nil _) rfl)

/-- The piece of a cup. -/
theorem summands_cup {n i : ℕ} (h : i ≤ n) :
    summandData (a := n) (b := n + 2) (pieceComplex k n (.cup i)).1 =
      {(0, Diagram.cupAt i h, 0, 0)} :=
  (congrArg (fun X : TangleKom k (n + (n + 2)) => summandData (a := n) (b := n + 2) X.1)
    (dif_pos h)).trans (summands_single _ _ _)

/-- The piece of a cap. -/
theorem summands_cap {n i : ℕ} (h : i + 1 < n) :
    summandData (a := n) (b := n - 2) (pieceComplex k n (.cap i)).1 =
      {(0, capDiagram n i h, 0, 0)} :=
  (congrArg (fun X : TangleKom k (n + (n - 2)) => summandData (a := n) (b := n - 2) X.1)
    (dif_pos h)).trans (summands_single _ _ _)

/-- The piece of a crossing. -/
theorem summands_crossing {n i : ℕ} (h : i + 1 < n) (o : Bool) :
    summandData (a := n) (b := n) (pieceComplex k n (.cross i o)).1 =
      {(0, crossingDiagram i h (!o) false, 0, 0), (1, crossingDiagram i h (!o) true, 0, 1)} :=
  (congrArg (fun X : TangleKom k (n + n) => summandData (a := n) (b := n) X.1)
    (dif_pos h)).trans (summandData_signedCrossing i h (!o) 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp))

/-- A cup followed by a cap is one circle. -/
theorem summands_circle :
    summandData (a := 0) (b := 0) (wordComplex k 0 [.cup 0, .cap 0]).1 =
      {(0, Diagram.id 0, 1, 0)} := by
  refine ((summands_cons 0 _ _).trans (congrArg₂ _ ((summands_one 2 _).trans
    (congrArg₂ _ rfl (summands_cap (by decide)))) (summands_cup (Nat.le_refl 0)))).trans ?_
  erw [Set.image2_singleton, Set.image2_singleton]
  exact Set.singleton_eq_singleton_iff.2
    (data_eq rfl (by decide) (by decide) rfl)

/-- A cup beside a strand and a cap on the other pair straighten. -/
theorem summands_zigzag :
    summandData (a := 1) (b := 1) (wordComplex k 1 [.cup 1, .cap 0]).1 =
      {(0, Diagram.id 1, 0, 0)} := by
  refine ((summands_cons 1 _ _).trans (congrArg₂ _ ((summands_one 3 _).trans
    (congrArg₂ _ rfl (summands_cap (by decide)))) (summands_cup (Nat.le_refl 1)))).trans ?_
  erw [Set.image2_singleton, Set.image2_singleton]
  exact Set.singleton_eq_singleton_iff.2
    (data_eq rfl (by decide) (by decide) rfl)

/-- A cup on the left and a cap on the right pair straighten too. -/
theorem summands_zigzag_left :
    summandData (a := 1) (b := 1) (wordComplex k 1 [.cup 0, .cap 1]).1 =
      {(0, Diagram.id 1, 0, 0)} := by
  refine ((summands_cons 1 _ _).trans (congrArg₂ _ ((summands_one 3 _).trans
    (congrArg₂ _ rfl (summands_cap (by decide)))) (summands_cup (Nat.zero_le 1)))).trans ?_
  erw [Set.image2_singleton, Set.image2_singleton]
  exact Set.singleton_eq_singleton_iff.2
    (data_eq rfl (by decide) (by decide) rfl)

/-- A crossing right of a strand leaves that strand straight: the turnback is on the other two. -/
theorem summands_cross_right :
    summandData (a := 3) (b := 3) (wordComplex k 3 [.cross 1 true]).1 =
      {(0, Diagram.id 3, 0, 0), (1, Diagram.cupCap 1 (by decide : 1 + 1 < 3), 0, 1)} := by
  refine ((summands_one 3 _).trans (congrArg₂ _ rfl (summands_crossing (by decide) true))).trans ?_
  erw [Set.image2_singleton_left, Set.image_pair]
  refine congrArg₂ (fun x y => ({x, y} : Set _)) (data_eq rfl ?_ ?_ rfl) (data_eq rfl ?_ ?_ rfl) <;>
    decide

/-- A crossing with the bit has straight strands in degree `0`, and a turnback in degree `1`. -/
theorem summands_cross :
    summandData (a := 2) (b := 2) (wordComplex k 2 [.cross 0 true]).1 =
      {(0, Diagram.id 2, 0, 0), (1, Diagram.cupCap 0 (by decide : 0 + 1 < 2), 0, 1)} := by
  refine ((summands_one 2 _).trans (congrArg₂ _ rfl (summands_crossing (by decide) true))).trans ?_
  erw [Set.image2_singleton_left, Set.image_pair]
  refine congrArg₂ (fun x y => ({x, y} : Set _)) (data_eq rfl ?_ ?_ rfl) (data_eq rfl ?_ ?_ rfl) <;>
    decide

/-- Without the bit the turnback comes first. -/
theorem summands_cross_false :
    summandData (a := 2) (b := 2) (wordComplex k 2 [.cross 0 false]).1 =
      {(0, Diagram.cupCap 0 (by decide : 0 + 1 < 2), 0, 0), (1, Diagram.id 2, 0, 1)} := by
  refine ((summands_one 2 _).trans
    (congrArg₂ _ rfl (summands_crossing (by decide) false))).trans ?_
  erw [Set.image2_singleton_left, Set.image_pair]
  refine congrArg₂ (fun x y => ({x, y} : Set _)) (data_eq rfl ?_ ?_ rfl) (data_eq rfl ?_ ?_ rfl) <;>
    decide

/-- A crossing with no room has no summand. -/
theorem summands_no_room :
    summandData (a := 1) (b := 1) (wordComplex k 1 [.cross 0 true]).1 = ∅ := by
  refine ((summands_one 1 _).trans (congrArg₂ _ rfl ?_)).trans Set.image2_empty_right
  exact (congrArg (fun X : TangleKom k (1 + 1) => summandData (a := 1) (b := 1) X.1)
    (dif_neg (show ¬ 0 + 1 < 1 by decide))).trans
      (Set.range_eq_empty_iff.2 ⟨fun x => x.2.elim⟩)

/-- The empty tower is straight strands, and a stage without pieces is straight strands with its
shifts. -/
theorem summands_straight_tower : ∀ (n : ℕ) (h q : ℤ),
    summandData (a := n) (b := n) (towerComplex k n []).1 = {(0, Diagram.id n, 0, 0)} ∧
      summandData (a := n) (b := n) (towerComplex k n [(h, q, [])]).1 =
        {(h, Diagram.id n, 0, q)} :=
  fun _ _ _ => ⟨summands_single _ _ _, summands_single _ _ _⟩

/-- The shifts of the stages of a tower add. -/
theorem summands_circle_tower : ∀ h q h' q' : ℤ,
    summandData (a := 0) (b := 0) (towerComplex k 0 [(h, q, [.cup 0]), (h', q', [.cap 0])]).1 =
      {(h' + h, Diagram.id 0, 1, q' + q)} := by
  intro h q h' q'
  refine ((summandData_stackComplex (a := 0) (b := 2) (c := 0)
    (TangleKom.shift h' q' (wordComplex k 2 [.cap 0])).2
    (TangleKom.shift h q (wordComplex k 0 [.cup 0])).2).trans (congrArg₂ _
    ((summandData_shiftedComplex (a := 2) (b := 0) h' q' _).trans (congrArg _
      ((summands_one 2 _).trans (congrArg₂ _ rfl (summands_cap (by decide))))))
    ((summandData_shiftedComplex (a := 0) (b := 2) h q _).trans (congrArg _
      ((summands_one 0 _).trans (congrArg₂ _ rfl (summands_cup (Nat.le_refl 0)))))))).trans ?_
  erw [Set.image2_singleton, Set.image_singleton, Set.image2_singleton, Set.image_singleton,
    Set.image2_singleton]
  simp only [stackData, zero_add]
  refine Set.singleton_eq_singleton_iff.2 (data_eq rfl ?_ ?_ rfl) <;> dsimp only <;> decide

/-- Half of the crossings, rounded down, comes off both degrees of a balanced stage. -/
theorem summands_balanced :
    summandData (a := 2) (b := 2)
        (towerComplex k 2 [TowerStage.balanced [.cross 0 true]]).1 =
      {(0, Diagram.id 2, 0, 0), (1, Diagram.cupCap 0 (by decide : 0 + 1 < 2), 0, 1)} := by
  refine ((summandData_shiftedComplex (a := 2) (b := 2) _ _ _).trans
    (congrArg _ summands_cross)).trans ?_
  rw [Set.image_pair]
  simp [PlanarPiece.crossings]

omit [Nontrivial k] in
/-- **The second move**: a crossing and the opposite crossing are straight strands moved by one. -/
theorem crossing_cancel {n i : ℕ} (h : i + 1 < n) (o : Bool) :
    Nonempty (HomotopyEquiv (wordComplex k n [.cross i o, .cross i (!o)]).1
      (BddTangleComplex.shift (BddTangleComplex.id (R := k) (N := n)) 1).1) := by
  have h₁ : IsCrossingWord n [PlanarPiece.cross i (!o)] :=
    fun q hq => ⟨i, !o, h, List.mem_singleton.1 hq⟩
  have h₂ : IsCrossingWord n [PlanarPiece.cross i o, PlanarPiece.cross i (!o)] := fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨i, o, h, rfl⟩
    · exact h₁ q hq
  have e := mk_crossingWordKom_cons (k := k) h₂ h₁
  have h₀ : IsCrossingWord n ([] : List PlanarPiece) := fun q hq => by simp at hq
  rw [mk_crossingWordKom_cons (k := k) h₁ h₀,
    mk_crossingWordKom_nil, one_mul] at e
  have e' := mk_crossing_mul_crossing (k := k) h (!o)
  rw [Bool.not_not] at e'
  exact StackClass.mk_eq_mk.1 (e.trans e')

omit [Nontrivial k] in
/-- An equivalence without a shift is a homotopy equivalence. -/
theorem homotopyEquiv_of_isShiftEquiv_zero {n b b' : ℕ} {X : TangleKom k (n + b)}
    {Y : TangleKom k (n + b')} (h : IsShiftEquiv k 0 X Y) :
    ∃ e : b' = b, Nonempty (HomotopyEquiv X.1 (castTop e Y).1) := by
  obtain ⟨rfl, ⟨f⟩⟩ := h
  obtain ⟨z⟩ := nonempty_shift_zero Y
  exact ⟨rfl, ⟨f.trans (HomotopyEquiv.ofIso z)⟩⟩

omit [Nontrivial k] in
/-- **The bracket turns putting words one on another into stacking.** -/
theorem wordComplex_append (n : ℕ) (v w : List PlanarPiece) :
    ∃ e : wordAfter (wordAfter n v) w = wordAfter n (v ++ w),
      Nonempty (HomotopyEquiv (wordComplex k n (v ++ w)).1
        (castTop e ((wordComplex k (wordAfter n v) w).stack (wordComplex k n v))).1) :=
  homotopyEquiv_of_isShiftEquiv_zero (isShiftEquiv_wordComplex_append n v w)

omit [Nontrivial k] in
/-- **Stacking respects homotopy equivalence.** -/
theorem stack_homotopyEquiv {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (e : HomotopyEquiv X.1 X'.1) (f : HomotopyEquiv Y.1 Y'.1) :
    Nonempty (HomotopyEquiv (X.stack Y).1 (X'.stack Y').1) :=
  nonempty_homotopyEquiv_stackComplex (hc := Or.inl rfl) X.2 Y.2 X'.2 Y'.2 ⟨e⟩ ⟨f⟩

omit [Nontrivial k] in
/-- **The third move.** -/
theorem braid_move {n i : ℕ} (h : i + 2 < n) (o : Bool) :
    Nonempty (HomotopyEquiv (wordComplex k n [.cross i o, .cross (i + 1) o, .cross i o]).1
      (wordComplex k n [.cross (i + 1) o, .cross i o, .cross (i + 1) o]).1) :=
  let ⟨_, e⟩ := homotopyEquiv_of_isShiftEquiv_zero (isShiftEquiv_r3 (k := k) o h)
  e

omit [Nontrivial k] in
/-- A tower of one word without shifts is the bracket of the word. -/
theorem towerComplex_word (n : ℕ) (w : List PlanarPiece) :
    Nonempty ((towerComplex k n [(0, 0, w)]).1 ≅ (wordComplex k n w).1) :=
  let ⟨e⟩ := nonempty_toKom_iso (k := k) (n := n) (0, 0, w)
  let ⟨z⟩ := nonempty_shift_zero (wordComplex k n w)
  ⟨e ≪≫ z⟩

omit [Nontrivial k] in
/-- **A tower without shifts is the bracket of its words, one after another.** -/
theorem towerComplex_two_words (n : ℕ) (v w : List PlanarPiece) :
    IsShiftEquiv k 0 (towerComplex k n [(0, 0, v), (0, 0, w)]) (wordComplex k n (v ++ w)) := by
  obtain ⟨e⟩ := towerComplex_word (k := k) (wordAfter n v) w
  obtain ⟨f⟩ := towerComplex_word (k := k) n v
  exact (IsShiftEquiv.of_iso (stackMapIso e f)).trans (isShiftEquiv_wordComplex_append n v w).symm

omit [Nontrivial k] in
/-- **The second move in a tower**: a crossing in one stage and the opposite crossing in the next
are straight strands moved by one, so the stages are joined with their differentials. -/
theorem tower_crossing_cancel {n i : ℕ} (h : i + 1 < n) (o : Bool) :
    Nonempty (HomotopyEquiv
      (towerComplex k n [(0, 0, [.cross i o]), (0, 0, [.cross i (!o)])]).1
      (BddTangleComplex.shift (BddTangleComplex.id (R := k) (N := n)) 1).1) := by
  obtain ⟨_, ⟨e⟩⟩ := homotopyEquiv_of_isShiftEquiv_zero
    (towerComplex_two_words (k := k) n [.cross i o] [.cross i (!o)])
  obtain ⟨f⟩ := crossing_cancel (k := k) h o
  exact ⟨e.trans f⟩

omit [Nontrivial k] in
/-- **The sign of Equation (3)**: beside an upper summand of degree one, as the turned smoothing
of an upper crossing, the lower differential enters with a minus. -/
theorem wordComplex_lower_sign (n : ℕ) (p : PlanarPiece) (v : List PlanarPiece) {r s : ℤ}
    (z : AboveIndex (stackFamily (wordComplex k (p.after n) v).1 (pieceComplex k n p).1) r)
    (w : AboveIndex (stackFamily (wordComplex k (p.after n) v).1 (pieceComplex k n p).1) s)
    (h : upperSummand z.1 = upperSummand w.1) (h1 : ((upperSummand z.1).1 : ℤ) = 1) :
    (wordComplex k n (p :: v)).1.d r s z w ≫ (stackSummandIso w.1).hom =
      (stackSummandIso z.1).hom ≫ (-stackMap (summandId (wordComplex k (p.after n) v).1
          (upperSummand z.1) (upperSummand w.1))
        (summandD (pieceComplex k n p).1 (lowerSummand z.1) (lowerSummand w.1))) :=
  (stack_d_lower (wordComplex k (p.after n) v) (pieceComplex k n p) z w h).trans (by
    simp [h1] <;> rfl)

omit [Nontrivial k] in
/-- **The upper differential enters without a sign**, and both parts add up: the entry is that of
Equation (3) for the upper factor first. -/
theorem wordComplex_entries (n : ℕ) (p : PlanarPiece) (v : List PlanarPiece) {r s : ℤ}
    (z : AboveIndex (stackFamily (wordComplex k (p.after n) v).1 (pieceComplex k n p).1) r)
    (w : AboveIndex (stackFamily (wordComplex k (p.after n) v).1 (pieceComplex k n p).1) s) :
    (wordComplex k n (p :: v)).1.d r s z w ≫ (stackSummandIso w.1).hom =
      (stackSummandIso z.1).hom ≫
        (stackMap (summandD (wordComplex k (p.after n) v).1 (upperSummand z.1) (upperSummand w.1))
            (summandId (pieceComplex k n p).1 (lowerSummand z.1) (lowerSummand w.1)) +
          (((upperSummand z.1).1 : ℤ).negOnePow : ℤ) •
            stackMap (summandId (wordComplex k (p.after n) v).1 (upperSummand z.1)
                (upperSummand w.1))
              (summandD (pieceComplex k n p).1 (lowerSummand z.1) (lowerSummand w.1))) :=
  stackComplex_d_apply (hc := Or.inl rfl) (hX := (wordComplex k (p.after n) v).2)
    (hY := (pieceComplex k n p).2) z w

omit [Nontrivial k] in
/-- **The differential of a crossing is the saddle**: an undotted surface of degree `-1` from the
smoothing at height `0` to that at height `1`, whose quantum shift is one higher. -/
theorem crossing_differential {n i : ℕ} (h : i + 1 < n) (o : Bool) :
    ∃ e : (pieceComplex k n (.cross i o)).1 ≅
        twoTermOf (sh := ComplexShape.up ℤ) (crossingEdge k i h (!o) 0)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (pieceComplex k n (.cross i o)).1.d 0 1 = e.hom.f 0 ≫
          ((HomologicalComplex.doubleXIso₀ _ _).hom ≫
            (Mat_.embedding _).map (crossingEdge k i h (!o) 0) ≫
            (HomologicalComplex.doubleXIso₁ _ _ (by decide)).inv) ≫ e.inv.f 1 ∧
      ShiftedDotted.IsSaddleHom (crossingEdge k i h (!o) 0) := by
  have e0 : pieceComplex k n (.cross i o) =
      ⟨signedCrossing k i h (!o) 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩ := dif_pos h
  refine ⟨eqToIso (congrArg Subtype.val e0), ?_, ShiftedDotted.isSaddleHom_crossingEdge i h _ 0⟩
  rw [← HomologicalComplex.double_d _ _ (by decide : (0 : ℤ) ≠ 1)]
  simp [← HomologicalComplex.comp_f]

omit [Nontrivial k] in
/-- **An orientation only moves the bracket**: a crossing with the bit `false`, moved down by one
in height and in degree, is the complex of an elementary negative crossing in the heights `-1`
and `0`. -/
theorem crossing_negative {n i : ℕ} (h : i + 1 < n) :
    Nonempty ((TangleKom.shift (-1) (-1) (pieceComplex k n (.cross i false))).1 ≅
      crossingComplex k i h) := by
  have e0 : pieceComplex k n (.cross i false) =
      ⟨signedCrossing k i h true 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩ := dif_pos h
  rw [e0, crossingComplex_eq_signedCrossing]
  refine nonempty_shiftedComplex_twoTermOf (n := n + n) (p := -1) (q := 0) (a := -1)
    (ShiftedDotted.shiftBy k (n + n) (-1)) (crossingEdge k i h true 0) (crossingEdge k i h true (-1))
    (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_)) (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_))
    ?_ (by simp) (by simp)
  · show (crossingObj k i h true false 0).shift + -1 = (crossingObj k i h true false (-1)).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · show (crossingObj k i h true true (0 + 1)).shift + -1 =
      (crossingObj k i h true true (-1 + 1)).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · simp only [eqToIso.hom]
    exact ShiftedDotted.eqToHom_square _ _ _ _ HEq.rfl

end FoamCat.TangleComplexTest

end
