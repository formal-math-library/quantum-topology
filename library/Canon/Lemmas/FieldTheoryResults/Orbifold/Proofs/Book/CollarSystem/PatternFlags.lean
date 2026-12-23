/-
The barycentric flags of a pattern of triangles.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagComplex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PrismSides

/-!
# The flags of a pattern

Each triangle of a pattern has six flags: a corner, the middle of an edge at it and the centre.
They are the bottoms of six pieces of the prism over it.  With the colours `0`, `1`, `2` for
corners, middles and centres the flags of all triangles form a flag complex, although the pattern
itself need not be simplicial.

## Main definitions

* `FieldTheoryResults.Orbifold.flagLabel`: the labels of the three colours on a flag.
* `FieldTheoryResults.Orbifold.SurfacePattern.flagComplex`: the flag complex of a pattern.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.flagComplex_tri`: the triangle of a flag.
-/

open Set Function
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The piece of the prism with the flag as its bottom. -/
def flagPiece (j : Fin 6) : Fin 10 :=
  ![4, 5, 6, 7, 8, 9] j

/-- The labels below of a flag: its corner, middle and centre. -/
def flagLabel (j : Fin 6) (c : Fin 3) : Fin 10 :=
  pieceLabel (flagPiece j) c.succ

/-- The flag with the other corner of the edge. -/
def flagAcrossCorner : Fin 6 → Fin 6 :=
  ![2, 4, 0, 5, 1, 3]

/-- The flag with the other edge at the corner. -/
def flagAcrossMiddle : Fin 6 → Fin 6 :=
  ![1, 0, 3, 2, 5, 4]

/-- The flag on a neighbouring triangle, after a permutation of the corners. -/
def flagAcrossSide (σ : Equiv.Perm (Fin 3)) (j : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun j' => decide (∀ c : Fin 3,
    flagLabel j' c = relabelPrism σ (flagLabel j c))).getD 0

/-- The colour of a label below. -/
def labelColour : Fin 10 → Fin 3 :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]

/-- Flags across a corner or a middle share the other two labels and differ in sign. -/
theorem flagAcross_spec : ∀ j : Fin 6,
    flagAcrossCorner (flagAcrossCorner j) = j ∧ flagAcrossMiddle (flagAcrossMiddle j) = j ∧
      (∀ c : Fin 3, c ≠ 0 → flagLabel (flagAcrossCorner j) c = flagLabel j c) ∧
      (∀ c : Fin 3, c ≠ 1 → flagLabel (flagAcrossMiddle j) c = flagLabel j c) ∧
      sideOpposite (flagPiece (flagAcrossCorner j)) = sideOpposite (flagPiece j) ∧
      pieceAgrees (flagPiece (flagAcrossCorner j)) = !pieceAgrees (flagPiece j) ∧
      pieceAgrees (flagPiece (flagAcrossMiddle j)) = !pieceAgrees (flagPiece j) := by
  decide

/-- Across a side lies the flag with the moved labels. -/
theorem flagAcrossSide_spec : ∀ (j : Fin 6) (k : Fin 3),
    (∀ c, flagLabel (flagAcrossSide (edgeTransfer (sideOpposite (flagPiece j)) k) j) c =
      relabelPrism (edgeTransfer (sideOpposite (flagPiece j)) k) (flagLabel j c)) ∧
    sideOpposite (flagPiece (flagAcrossSide (edgeTransfer (sideOpposite (flagPiece j)) k) j)) = k ∧
    flagAcrossSide (edgeTransfer k (sideOpposite (flagPiece j)))
      (flagAcrossSide (edgeTransfer (sideOpposite (flagPiece j)) k) j) = j ∧
    (pieceAgrees (flagPiece j) == decide (sideOpposite (flagPiece j) = 1)) =
      (pieceAgrees (flagPiece (flagAcrossSide (edgeTransfer (sideOpposite (flagPiece j)) k) j)) ==
        decide (k = 1)) := by
  decide +kernel

/-- The colours of the labels of a flag. -/
theorem labelColour_flagLabel : ∀ j c, labelColour (flagLabel j c) = c := by
  decide

/-- The middle of a flag is on the side that misses the opposite corner. -/
theorem labelHas_flagLabel : ∀ (j : Fin 6) (c : Fin 3), c ≠ 2 →
    labelHas (flagLabel j c) (sideOpposite (flagPiece j)) = false := by
  decide

/-- The middles of flags are known by their sides. -/
theorem flagLabel_middle_eq_of_side : ∀ j j' : Fin 6,
    sideOpposite (flagPiece j) = sideOpposite (flagPiece j') → flagLabel j 1 = flagLabel j' 1 := by
  decide

/-- A flag at the side opposite a corner that keeps the labels off that corner. -/
theorem exists_flag_at_side : ∀ (j : Fin 6) (k : Fin 3), ∃ j' : Fin 6,
    sideOpposite (flagPiece j') = k ∧
      ∀ c, labelHas (flagLabel j c) k = true ∨ flagLabel j' c = flagLabel j c := by
  decide +kernel

/-- The labels below of every piece lie on one flag. -/
theorem exists_flag_of_piece : ∀ j : Fin 10, ∃ j' : Fin 6, ∀ a : Fin 4,
    (pieceLabel j a : ℕ) < 3 ∨ ∃ c, flagLabel j' c = pieceLabel j a := by
  decide +kernel

/-- Flags are known by their corner and middle, and found by one of them. -/
theorem flag_eq_of_label : ∀ j j' : Fin 6,
    (flagLabel j 1 = flagLabel j' 1 → j' = j ∨ j' = flagAcrossCorner j) ∧
      (flagLabel j 0 = flagLabel j' 0 → j' = j ∨ j' = flagAcrossMiddle j) ∧
      (flagLabel j 0 = flagLabel j' 0 → flagLabel j 1 = flagLabel j' 1 → j' = j) := by
  decide

/-- The flags of a triangle form one hexagon. -/
theorem flag_hexagon : ∀ j : Fin 6,
    j = 0 ∨ j = flagAcrossMiddle 0 ∨ j = flagAcrossCorner 0 ∨
      j = flagAcrossCorner (flagAcrossMiddle 0) ∨ j = flagAcrossMiddle (flagAcrossCorner 0) ∨
      j = flagAcrossMiddle (flagAcrossCorner (flagAcrossMiddle 0)) := by
  decide

/-- Labels of the corners below carry unit coordinates. -/
theorem corner_of_flagLabel : ∀ j : Fin 6, ∃ r : Fin 3,
    flagLabel j 0 = 3 + r.castLE (by decide) := by
  decide

/-- A corner label is at that corner of the triangle. -/
theorem labelPoint_corner (r : Fin 3) :
    labelPoint (3 + r.castLE (by decide)) = stdSimplex.vertex r := by
  refine Subtype.ext (funext fun l => ?_)
  fin_cases r <;> fin_cases l <;> simp [labelPoint, labelCoord]

/-- The weights on the labels of a point of a flag. -/
def flagWeight (j : Fin 6) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 10)) :=
  ⟨stdSimplex.map (flagLabel j), stdSimplex.continuous_map _⟩

/-- The place in the triangle of a point of a flag. -/
def flagPlace (j : Fin 6) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) :=
  prismBase.comp (flagWeight j)

/-- Coordinates of the place. -/
theorem flagPlace_apply (j : Fin 6) (y : stdSimplex ℝ (Fin 3)) (r : Fin 3) :
    flagPlace j y r = ∑ c, y c * labelCoord (flagLabel j c) r :=
  spanMap_map _ _ y r

/-- The colours recover the point. -/
theorem map_labelColour_flagWeight (j : Fin 6) (y : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map labelColour (flagWeight j y) = y := by
  show stdSimplex.map labelColour (stdSimplex.map (flagLabel j) y) = y
  rw [stdSimplex.map_comp_apply,
    show labelColour ∘ flagLabel j = id from funext (labelColour_flagLabel j),
    stdSimplex.map_id_apply]

/-- The weight at a label of a colour is the weight of the colour. -/
theorem flagWeight_label (j : Fin 6) (y : stdSimplex ℝ (Fin 3)) (c : Fin 3) :
    flagWeight j y (flagLabel j c) = y c := by
  show stdSimplex.map (flagLabel j) y (flagLabel j c) = y c
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hinj : Injective (flagLabel j) := fun a b h => by
    rw [← labelColour_flagLabel j a, h, labelColour_flagLabel]
  exact Finset.sum_eq_single c (fun b hb hne => absurd (hinj (Finset.mem_filter.1 hb).2) hne)
    fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩)).elim

/-- Weights of a flag lie on its piece, off the labels above. -/
theorem flagWeight_support (j : Fin 6) (y : stdSimplex ℝ (Fin 3)) :
    (∀ l, (∀ a, pieceLabel (flagPiece j) a ≠ l) → flagWeight j y l = 0) ∧
      prismHeight (flagWeight j y) = 0 := by
  have h : ∀ l, (∀ c, flagLabel j c ≠ l) → flagWeight j y l = 0 := fun l hl => by
    show stdSimplex.map (flagLabel j) y l = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.1 ha).2 (hl a)
  refine ⟨fun l hl => h l fun c => hl c.succ, ?_⟩
  rw [prismHeight_eq_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · refine h l fun c e => ?_
    have : ∀ (j : Fin 6) (c : Fin 3), 3 ≤ (flagLabel j c : ℕ) := by decide
    have := this j c
    rw [e] at this
    omega
  · rfl

/-- Equal places on one triangle have equal points and weights. -/
theorem flagWeight_eq_of_flagPlace_eq {j j' : Fin 6} {y y' : stdSimplex ℝ (Fin 3)}
    (h : flagPlace j y = flagPlace j' y') : y = y' ∧ flagWeight j y = flagWeight j' y' := by
  have hw : flagWeight j y = flagWeight j' y' :=
    eq_of_prism_eq (flagWeight_support j y).1 (flagWeight_support j' y').1 h
      ((flagWeight_support j y).2.trans (flagWeight_support j' y').2.symm)
  exact ⟨by rw [← map_labelColour_flagWeight j y, hw, map_labelColour_flagWeight], hw⟩

/-- Every place is the place of a point of a flag. -/
theorem exists_flagPlace (x : stdSimplex ℝ (Fin 3)) : ∃ j y, flagPlace j y = x := by
  obtain ⟨k, v, hv, hh⟩ := exists_prism_eq x (s := 0) ⟨le_rfl, zero_le_one⟩
  set w := stdSimplex.map (pieceLabel k) v
  obtain ⟨j, hj⟩ := exists_flag_of_piece k
  have hinj : Injective (flagLabel j) := fun a b h => by
    rw [← labelColour_flagLabel j a, h, labelColour_flagLabel]
  have h3 : ∀ l : Fin 10, (l : ℕ) < 3 → w l = 0 := fun l hl => by
    have hz := hh
    rw [prismHeight_eq_sum] at hz
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by
      split_ifs
      · exact stdSimplex.zero_le w l
      · exact le_rfl).1 hz l (Finset.mem_univ l)
    rwa [if_pos hl] at this
  obtain ⟨y, hy⟩ := exists_map_eq_of_support hinj (w := w) fun l hl => by
    by_cases h : ∃ a, pieceLabel k a = l
    · obtain ⟨a, rfl⟩ := h
      rcases hj a with ha | ⟨c, hc⟩
      · exact h3 _ ha
      · exact absurd hc (hl c)
    · exact map_pieceLabel_eq_zero k v fun a e => h ⟨a, e⟩
  exact ⟨j, y, by rw [← hv]; exact congrArg prismBase hy⟩

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- The triangle of a flag. -/
def flagTri (f : Fin P.card × Fin 6) : C(stdSimplex ℝ (Fin 3), S.carrier) :=
  (P.tri f.1).comp (flagPlace f.2)

/-- The neighbour of a flag across the edge opposite a colour. -/
def flagAdj (c : Fin 3) (f : Fin P.card × Fin 6) : Fin P.card × Fin 6 :=
  ![(f.1, flagAcrossCorner f.2), (f.1, flagAcrossMiddle f.2),
    ((P.mate (f.1, sideOpposite (flagPiece f.2))).1,
      flagAcrossSide (P.opposite (f.1, sideOpposite (flagPiece f.2))) f.2)] c

/-- The edge of the triangle on which a flag has its middle. -/
def flagEdge (f : Fin P.card × Fin 6) : Fin P.card × Fin 3 :=
  (f.1, sideOpposite (flagPiece f.2))

/-- Across the side the edge becomes its mate, and labels move with the transfer. -/
theorem flagAdj_two (f : Fin P.card × Fin 6) :
    P.flagEdge (P.flagAdj 2 f) = P.mate (P.flagEdge f) ∧
      ∀ c, flagLabel (P.flagAdj 2 f).2 c =
        relabelPrism (P.opposite (P.flagEdge f)) (flagLabel f.2 c) :=
  ⟨Prod.ext rfl (flagAcrossSide_spec f.2 _).2.1, (flagAcrossSide_spec f.2 _).1⟩

/-- Neighbours are mutual. -/
theorem flagAdj_flagAdj (c : Fin 3) (f : Fin P.card × Fin 6) :
    P.flagAdj c (P.flagAdj c f) = f := by
  fin_cases c
  · exact Prod.ext rfl (flagAcross_spec f.2).1
  · exact Prod.ext rfl (flagAcross_spec f.2).2.1
  · have h := (P.flagAdj_two f).1
    refine Prod.ext ?_ ?_
    · show (P.mate (P.flagEdge (P.flagAdj 2 f))).1 = f.1
      rw [h, P.mate_mate]
      rfl
    · show flagAcrossSide (P.opposite (P.flagEdge (P.flagAdj 2 f))) _ = f.2
      rw [h, opposite, P.mate_mate]
      exact (flagAcrossSide_spec f.2 _).2.2.1

/-- A flag agrees with the orientation or not. -/
def flagPositive (f : Fin P.card × Fin 6) : Bool :=
  P.positive f.1 == pieceAgrees (flagPiece f.2)

/-- Neighbours have opposite signs. -/
theorem flagPositive_flagAdj (c : Fin 3) (f : Fin P.card × Fin 6) :
    P.flagPositive (P.flagAdj c f) = !P.flagPositive f := by
  fin_cases c
  · show (P.positive f.1 == pieceAgrees (flagPiece (flagAcrossCorner f.2))) = _
    rw [(flagAcross_spec f.2).2.2.2.2.2.1, flagPositive]
    cases P.positive f.1 <;> cases pieceAgrees (flagPiece f.2) <;> rfl
  · show (P.positive f.1 == pieceAgrees (flagPiece (flagAcrossMiddle f.2))) = _
    rw [(flagAcross_spec f.2).2.2.2.2.2.2, flagPositive]
    cases P.positive f.1 <;> cases pieceAgrees (flagPiece f.2) <;> rfl
  · exact (show ∀ x x' y y' : Bool, ∀ a a' : Bool, (x == a) = !(x' == a') →
        (y == a) = (y' == a') → (x' == y') = !(x == y) by decide) _ _ _ _ _ _
      (P.direction (P.flagEdge f)) (flagAcrossSide_spec f.2 (P.mate (P.flagEdge f)).2).2.2.2

/-- Across an edge through a point the point stays. -/
theorem flagTri_flagAdj {c : Fin 3} {f : Fin P.card × Fin 6} {y : stdSimplex ℝ (Fin 3)}
    (hc : y c = 0) : P.flagTri (P.flagAdj c f) y = P.flagTri f y := by
  have hsame : ∀ j j' : Fin 6, (∀ b, b ≠ c → flagLabel j' b = flagLabel j b) →
      flagPlace j' y = flagPlace j y := fun j j' h => Subtype.ext (funext fun r => by
    show flagPlace j' y r = flagPlace j y r
    rw [flagPlace_apply, flagPlace_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne b c with rfl | hb
    · simp [hc]
    · rw [h b hb])
  fin_cases c
  · exact congrArg (P.tri f.1) (hsame _ _ (flagAcross_spec f.2).2.2.1)
  · exact congrArg (P.tri f.1) (hsame _ _ (flagAcross_spec f.2).2.2.2.1)
  · have hk : flagPlace f.2 y (P.flagEdge f).2 = 0 := by
      rw [flagPlace_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases eq_or_ne b 2 with rfl | hb
      · exact mul_eq_zero_of_left hc _
      · rw [flagEdge, labelCoord_eq, labelHas_flagLabel f.2 b hb]
        simp
    have hplace : flagPlace (P.flagAdj 2 f).2 y =
        stdSimplex.map (P.opposite (P.flagEdge f)) (flagPlace f.2 y) := by
      show prismBase (stdSimplex.map _ y) = stdSimplex.map _ (prismBase (stdSimplex.map _ y))
      rw [← prismBase_relabelPrism, stdSimplex.map_comp_apply]
      exact congrArg (fun g => prismBase (stdSimplex.map g y)) (funext (P.flagAdj_two f).2)
    show P.tri _ (flagPlace (P.flagAdj 2 f).2 y) = _
    rw [hplace]
    exact (P.tri_eq_of_step (P.step_transfer (i := f.1) hk)).symm

/-- Steps round a point keep it. -/
theorem flagTri_eq_of_eqvGen {y : stdSimplex ℝ (Fin 3)} {f g : Fin P.card × Fin 6}
    (h : EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b) f g) :
    P.flagTri f y = P.flagTri g y := by
  induction h with
  | rel a b hab =>
    obtain ⟨c, hc, rfl⟩ := hab
    exact (P.flagTri_flagAdj hc).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih ih' => exact ih.trans ih'

/-- Flags of one triangle with equal weights are joined round the point. -/
theorem eqvGen_flag_same {i : Fin P.card} {j j' : Fin 6} {y : stdSimplex ℝ (Fin 3)}
    (h : flagWeight j y = flagWeight j' y) :
    EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b) (i, j) (i, j') := by
  have hlab : ∀ c, y c ≠ 0 → flagLabel j c = flagLabel j' c := fun c hc => by
    by_contra hne
    refine hc ?_
    rw [← flagWeight_label j y c, h]
    show stdSimplex.map (flagLabel j') y (flagLabel j c) = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2 fun e => ?_
    have : b = c := by rw [← labelColour_flagLabel j' b, e, labelColour_flagLabel]
    subst this
    exact hne e.symm
  have hA : y 0 = 0 → ∀ k, EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b)
      (i, k) (i, flagAcrossCorner k) := fun h0 k => .rel _ _ ⟨0, h0, rfl⟩
  have hB : y 1 = 0 → ∀ k, EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b)
      (i, k) (i, flagAcrossMiddle k) := fun h1 k => .rel _ _ ⟨1, h1, rfl⟩
  obtain ⟨hcor, hmid, hboth⟩ := flag_eq_of_label j j'
  by_cases h0 : y 0 = 0 <;> by_cases h1 : y 1 = 0
  · have hall : ∀ k, EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b)
        (i, 0) (i, k) := fun k => by
      rcases flag_hexagon k with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl _
      · exact hB h1 0
      · exact hA h0 0
      · exact (hB h1 0).trans _ _ _ (hA h0 _)
      · exact (hA h0 0).trans _ _ _ (hB h1 _)
      · exact ((hB h1 0).trans _ _ _ (hA h0 _)).trans _ _ _ (hB h1 _)
    exact (hall j).symm.trans _ _ _ (hall j')
  · rcases hcor (hlab 1 h1) with rfl | rfl
    · exact .refl _
    · exact hA h0 j
  · rcases hmid (hlab 0 h0) with rfl | rfl
    · exact .refl _
    · exact hB h1 j
  · rw [hboth (hlab 0 h0) (hlab 1 h1)]
    exact .refl _

/-- Equal points of flags are equal points joined round them. -/
theorem eq_of_flagTri_eq {f g : Fin P.card × Fin 6} {y y' : stdSimplex ℝ (Fin 3)}
    (h : P.flagTri f y = P.flagTri g y') :
    y = y' ∧ EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b) f g := by
  suffices H : ∀ z z', EqvGen P.Step z z' → ∀ j y j' y', flagPlace j y = z.2 →
      flagPlace j' y' = z'.2 →
      y = y' ∧ EqvGen (fun a b => ∃ c, (y : Fin 3 → ℝ) c = 0 ∧ P.flagAdj c a = b)
        (z.1, j) (z'.1, j') from
    H _ _ (P.eqvGen_step (x := (f.1, flagPlace f.2 y)) (x' := (g.1, flagPlace g.2 y')) h)
      f.2 y g.2 y' rfl rfl
  intro z z' hz
  induction hz with
  | rel z z' hzz =>
    intro j y j' y' hy hy'
    obtain ⟨k, q, hq, rfl⟩ := hzz
    have hk : flagPlace j y k = 0 := by rw [hy, hq]; exact stdSimplex.map_succAbove_apply_self k q
    have hz0 : ∀ c, labelHas (flagLabel j c) k = true → y c = 0 := fun c hc => by
      rw [flagPlace_apply] at hk
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        mul_nonneg (y.2.1 c) ((labelPoint (flagLabel j c)).2.1 k)).1 hk c (Finset.mem_univ c)
      refine (mul_eq_zero.1 this).resolve_right ?_
      show labelCoord (flagLabel j c) k ≠ 0
      rw [labelCoord_eq, if_pos hc]
      have hs : ∀ l, labelSize l ≠ 0 := by decide
      exact inv_ne_zero (Nat.cast_ne_zero.2 (hs _))
    obtain ⟨s, hs, hlab⟩ := exists_flag_at_side j k
    have hw : flagWeight j y = flagWeight s y := by
      refine Subtype.ext (funext fun l => ?_)
      show stdSimplex.map (flagLabel j) y l = stdSimplex.map (flagLabel s) y l
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases hlab c with hc | hc
      · simp [hz0 c hc]
      · rw [hc]
    have hy2 : y 2 = 0 := hz0 2 (by
      have : ∀ (j : Fin 6) (k : Fin 3), labelHas (flagLabel j 2) k = true := by decide
      exact this j k)
    subst hs
    set e := P.flagEdge (z.1, s)
    set s' := (P.flagAdj 2 (z.1, s)).2
    have hplace : flagPlace s' y = flagPlace j' y' := by
      rw [hy']
      show prismBase (stdSimplex.map (flagLabel s') y) = _
      rw [show flagLabel s' = relabelPrism (P.opposite e) ∘ flagLabel s from
          funext (P.flagAdj_two (z.1, s)).2, ← stdSimplex.map_comp_apply,
        prismBase_relabelPrism, show prismBase (stdSimplex.map (flagLabel s) y) = z.2 from
          (congrArg prismBase hw).symm.trans hy, hq,
        stdSimplex.map_comp_apply]
      exact congrArg (fun g => stdSimplex.map g q)
        (funext fun l => edgeTransfer_succAbove _ _ l)
    obtain ⟨rfl, hw'⟩ := flagWeight_eq_of_flagPlace_eq hplace
    exact ⟨rfl, (P.eqvGen_flag_same hw).trans _ _ _
      ((EqvGen.rel _ _ ⟨2, hy2, rfl⟩).trans _ _ _ (P.eqvGen_flag_same hw'))⟩
  | refl z =>
    intro j y j' y' hy hy'
    obtain ⟨rfl, hw⟩ := flagWeight_eq_of_flagPlace_eq (hy.trans hy'.symm)
    exact ⟨rfl, P.eqvGen_flag_same hw⟩
  | symm z z' _ ih =>
    intro j y j' y' hy hy'
    obtain ⟨rfl, hg⟩ := ih j' y' j y hy' hy
    exact ⟨rfl, hg.symm⟩
  | trans z w z' _ _ ih ih' =>
    intro j y j' y' hy hy'
    obtain ⟨k, v, hv⟩ := exists_flagPlace w.2
    obtain ⟨rfl, hg⟩ := ih j y k v hy hv
    obtain ⟨rfl, hg'⟩ := ih' k y j' y' hv hy'
    exact ⟨rfl, hg.trans _ _ _ hg'⟩

/-- Round the centre the triangle stays, and round a middle the edge up to its mate. -/
theorem flag_invariants {f g : Fin P.card × Fin 6} {c : Fin 3}
    (h : P.flagTri f (stdSimplex.vertex c) = P.flagTri g (stdSimplex.vertex c)) :
    (c = 2 → f.1 = g.1) ∧
      (c = 1 → P.flagEdge g = P.flagEdge f ∨ P.flagEdge g = P.mate (P.flagEdge f)) := by
  have hgen := (P.eq_of_flagTri_eq h).2
  have hne : ∀ {a : Fin 3}, (stdSimplex.vertex c : stdSimplex ℝ (Fin 3)) a = 0 → a ≠ c := by
    rintro a ha rfl
    simp [stdSimplex.vertex] at ha
  have key : ∀ a b, EqvGen (fun a b => ∃ d,
      ((stdSimplex.vertex c : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) d = 0 ∧ P.flagAdj d a = b) a b →
      (c = 2 → a.1 = b.1) ∧
        (c = 1 → P.flagEdge b = P.flagEdge a ∨ P.flagEdge b = P.mate (P.flagEdge a)) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨d, hd, rfl⟩ := hab
      refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> subst hc <;> have := hne hd <;> fin_cases d
      · rfl
      · rfl
      · exact absurd rfl this
      · exact .inl (Prod.ext rfl (flagAcross_spec a.2).2.2.2.2.1)
      · exact absurd rfl this
      · exact .inr (P.flagAdj_two a).1
    | refl => exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
    | symm a b _ ih =>
      refine ⟨fun hc => (ih.1 hc).symm, fun hc => ?_⟩
      rcases ih.2 hc with e | e
      · exact .inl e.symm
      · exact .inr (by rw [e, P.mate_mate])
    | trans a b d _ _ ih ih' =>
      refine ⟨fun hc => (ih.1 hc).trans (ih'.1 hc), fun hc => ?_⟩
      rcases ih.2 hc with e | e <;> rcases ih'.2 hc with e' | e' <;> rw [e] at e'
      · exact .inl e'
      · exact .inr e'
      · exact .inr e'
      · exact .inl (by rw [e', P.mate_mate])
  exact key f g hgen

/-- No edge of a triangle is glued to another edge of it. -/
theorem eq_of_mate_eq {i : Fin P.card} {k k' : Fin 3} (h : P.mate (i, k) = (i, k')) : k' = k := by
  by_contra hne
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, k.succAbove l ≠ k'.succAbove l :=
    (show ∀ k k' : Fin 3, k' ≠ k → ∃ l : Fin 2, k.succAbove l ≠ k'.succAbove l by decide) k k' hne
  have he := P.tri_edge (i, k) (stdSimplex.vertex l)
  rw [h] at he
  exact hl (P.vertex_injective i (by simpa using he))

/-- Two flags with the same vertices at a point agree there. -/
theorem flagTri_simplicial (f g : Fin P.card × Fin 6) (y : stdSimplex ℝ (Fin 3))
    (h : ∀ a, y a ≠ 0 → P.flagTri f (stdSimplex.vertex a) = P.flagTri g (stdSimplex.vertex a)) :
    P.flagTri f y = P.flagTri g y := by
  have same : ∀ f g : Fin P.card × Fin 6, f.1 = g.1 →
      (y 1 ≠ 0 → P.flagEdge f = P.flagEdge g) →
      (∀ a, y a ≠ 0 →
        P.flagTri f (stdSimplex.vertex a) = P.flagTri g (stdSimplex.vertex a)) →
      P.flagTri f y = P.flagTri g y := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hii hedge h
    obtain rfl : i = i' := hii
    refine congrArg (P.tri i) (Subtype.ext (funext fun r => ?_))
    show flagPlace j y r = flagPlace j' y r
    rw [flagPlace_apply, flagPlace_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : y a = 0
    · simp [ha]
    congr 2
    fin_cases a
    · obtain ⟨b, hb⟩ := corner_of_flagLabel j
      obtain ⟨b', hb'⟩ := corner_of_flagLabel j'
      have hv : ∀ (j : Fin 6) b, flagLabel j 0 = 3 + Fin.castLE (by decide) b →
          P.flagTri (i, j) (stdSimplex.vertex 0) = P.tri i (stdSimplex.vertex b) := by
        intro j b hb
        refine congrArg (P.tri i) (Subtype.ext (funext fun r => ?_))
        show flagPlace j _ r = _
        rw [flagPlace_apply, ← labelPoint_corner b, Fin.sum_univ_three, ← hb]
        simp [stdSimplex.vertex, labelPoint]
      obtain rfl : b = b' := P.vertex_injective i
        ((hv j b hb).symm.trans ((h 0 ha).trans (hv j' b' hb')))
      exact hb.trans hb'.symm
    · exact flagLabel_middle_eq_of_side j j' (congrArg Prod.snd (hedge ha))
    · exact (show ∀ j j' : Fin 6, flagLabel j 2 = flagLabel j' 2 by decide) j j'
  by_cases h2 : y 2 = 0
  · by_cases h1 : y 1 = 0
    · have h0 : y 0 = 1 := by
        have := stdSimplex.sum_eq_one y
        rw [Fin.sum_univ_three] at this
        linarith
      obtain rfl : y = stdSimplex.vertex 0 := Subtype.ext (funext fun r => by
        fin_cases r <;> simp <;> assumption)
      exact h 0 (by rw [h0]; exact one_ne_zero)
    · rcases (P.flag_invariants (h 1 h1)).2 rfl with e | e
      · exact same f g (congrArg Prod.fst e).symm (fun _ => e.symm) h
      · rw [← P.flagTri_flagAdj (f := g) h2]
        have e' : P.flagEdge (P.flagAdj 2 g) = P.flagEdge f := by
          rw [(P.flagAdj_two g).1, e, P.mate_mate]
        refine same f _ (congrArg Prod.fst e').symm (fun _ => e'.symm) fun a ha => ?_
        rw [h a ha]
        refine (P.flagTri_flagAdj ?_).symm
        fin_cases a <;> first
          | exact absurd h2 ha
          | simp [stdSimplex.vertex]
  · have hi := (P.flag_invariants (h 2 h2)).1 rfl
    refine same f g hi (fun h1 => ?_) h
    rcases (P.flag_invariants (h 1 h1)).2 rfl with e | e
    · exact e.symm
    · refine Prod.ext hi ((P.eq_of_mate_eq (i := f.1) (k := (P.flagEdge f).2) ?_).symm)
      show P.mate (P.flagEdge f) = _
      rw [← e]
      exact Prod.ext hi.symm rfl

/-- The flag complex of a pattern. -/
def flagComplex : FlagComplex S.carrier (Fin P.card × Fin 6) where
  tri := P.flagTri
  adj := P.flagAdj
  positive := P.flagPositive
  adj_adj := P.flagAdj_flagAdj
  positive_adj := P.flagPositive_flagAdj
  surjective p := by
    obtain ⟨i, x, rfl⟩ := P.surjective p
    obtain ⟨j, y, rfl⟩ := exists_flagPlace x
    exact ⟨(i, j), y, rfl⟩
  eq_iff f g y y' := ⟨P.eq_of_flagTri_eq, fun ⟨hy, h⟩ => hy ▸ P.flagTri_eq_of_eqvGen h⟩
  simplicial := P.flagTri_simplicial

/-- The triangle of a flag in the pattern. -/
theorem flagComplex_tri (i : Fin P.card) (j : Fin 6) (y : stdSimplex ℝ (Fin 3)) :
    P.flagComplex.tri (i, j) y =
      P.tri i (prismBase (stdSimplex.map (flagLabel j) y)) :=
  rfl

end SurfacePattern

end FieldTheoryResults.Orbifold
