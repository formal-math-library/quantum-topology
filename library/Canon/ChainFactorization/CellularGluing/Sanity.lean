/-
Tests for boundary, gluing and disjoint union of cells of open–closed surfaces.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitLaws
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Respects
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare
import Canon.Lemmas.ChainFactorization.Cellular.GlueAssoc
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabellingRight
import Canon.Lemmas.ChainFactorization.Cellular.LeibnizRule
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Strips

/-!
# Tests for the operations on cells

The boundary `CellList.boundarySum` of a surface and the composite `CellList.glueSum` of two, on the
basic cells, with two branes `false` and `true` so that the labels show:

* gluing two thin strips or two thin annuli gives the thin one; a thin annulus is neutral for an
  annulus with open boundaries and keeps their order and labels;
* an annulus with one open boundary glued into a cap gives the disc, with more it gives `0`, as the
  cell of the disc with these boundaries has lower dimension, and glued into an annulus with a free
  boundary it is summed over the orders, the branes following the inserted boundaries; two discs
  glued at one boundary give the disc without marked points;
* a disc with three boundaries has no boundary, one with four or five degenerates into the
  diagonals of the polygon, and an annulus with two into the two cyclic orders; a marked point in
  the gap between two boundaries of an annulus becomes parallel to either;
* disjoint union numbers the boundaries of the second cell after those of the first.

Both operations change with the orientation of a surface by its sign.  The boundary of the boundary
vanishes, the boundary is a derivation for gluing, and gluing is associative with the thin cells as
units.  Further: cuts and distributions of short words; with four branes, each new node lies
between the branes that it separates and the two signs differ for every power of the determinant;
the hexagons of discs and of annuli; an item in front gives its degree to the sign; along a circle
with three corners the further point goes to each corner once, with the sign of its position.

The last two parts follow the source.  Along open boundaries gluing puts the two surfaces side by
side with a node at each boundary; discs with one or two marked points forget a point, glue two
points to each other or change nothing.  The boundaries of discs and of annuli are the sums over
pairs of branes of section 6.3.
-/

namespace ChainFactorization.CellularGluingTests

open CellList CellItem

section Fits

variable {B : Type*} {α β : OpenClosedBoundary B}

/-- What `IsNodal` asks of one item of a list. -/
def Fits (l : CellList α β) :
    CellItem B (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) → Prop
  | .freeDisc _ => True
  | .disc w => w ≠ []
  | .annulus _ w => w ≠ []
  | .edge a b => l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a
  | .closedIn _ a => l.labelBefore a = none ∧ l.labelAfter a = none
  | .openIn o a => l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o)
  | .openOut o a => l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o)

instance [DecidableEq B] (l : CellList α β) : DecidablePred (Fits l) := fun x => by
  cases x <;> dsimp only [Fits] <;> infer_instance

/-- A criterion that can be computed, for lists with at most one incoming circle. -/
theorem isNodal_of_fits (l : CellList α β) (h : (l.slots.Nodup ∧
      (l.flatMap CellItem.ends).Perm l.slots) ∧
      ((l.filterMap CellItem.annulusIndex).Perm (List.finRange β.numClosed) ∧
      ((l.filterMap CellItem.closedInIndex).map Prod.fst).Perm (List.finRange α.numClosed) ∧
      l.closedInSlots.length ≤ 1) ∧
      (((l.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α.numOpen) ∧
      ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen)) ∧
      (∀ x ∈ l, Fits l x) ∧ ∀ a ∈ l.slots, l.labelAfter a = none →
        ∃ k ∈ List.range l.slots.length, l.faceStep^[k] a ∈ l.closedInSlots) : l.IsNodal := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄, h₅⟩, ⟨h₆, h₇⟩, h₈, h₉⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₆, h₇, fun w hw => h₈ _ hw, fun c w hw => h₈ _ hw,
    fun a b hx => h₈ _ hx, fun o a hx => h₈ _ hx, fun o a hx => h₈ _ hx, fun c a hx => h₈ _ hx,
    fun a ha e => by
      obtain ⟨k, -, hk⟩ := h₉ a ha e
      exact ⟨_, hk, k, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩,
    fun a ha b hb _ => by
      match l.closedInSlots, h₅, ha, hb with
      | [x], _, ha, hb => rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]⟩

end Fits

/-! ### Laws -/

section Laws

variable (K : Type) [CommRing K] {B : Type} (d : ℤ) {α β γ δ : OpenClosedBoundary B}

/-- The boundary depends on a surface only up to the relations between cells: it changes with the
orientation by its sign, and absorbing a small disc does not change it. -/
theorem boundarySum_relation {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal) (hl' : l'.IsNodal)
    (hd : l'.degree d = l.degree d) (h : CellRelation d l c l') :
    boundarySum K d l = (c : K) • boundarySum K d l' :=
  (respects_boundarySum K d l c l' hl h).1 hl' hd

/-- The composite depends on both surfaces only up to the relations between cells. -/
theorem glueSum_relation {l l' : CellList α β} {r r' : CellList β γ} {b c : ℤ} (hl : l.IsNodal)
    (hl' : l'.IsNodal) (hr : r.IsNodal) (hr' : r'.IsNodal) (hd : l'.degree d = l.degree d)
    (he : r'.degree d = r.degree d) (h : CellRelation d l b l') (h' : CellRelation d r c r') :
    glueSum K d l r = ((b * c : ℤ) : K) • glueSum K d l' r' := by
  have e : glueSum K d l r = (b : K) • glueSum K d l' r :=
    (respects_glueSum_left K d hr l b l' hl h).1 hl' hd
  have e' : glueSum K d l' r = (c : K) • glueSum K d l' r' :=
    (respects_glueSum_right K d hl' r c r' hr h').1 hr' he
  rw [e, e', Int.cast_mul]
  exact smul_smul (M := K) (α := SurfaceChains K d α γ) _ _ _

/-- The boundary of the boundary vanishes: the signs of the two orders of degenerating twice are
opposite. -/
theorem boundarySum_square (l : CellList α β) :
    signedSum K (boundarySum K d) (boundaryTerms d l) = 0 :=
  signedSum_boundarySum_boundaryTerms K d l

/-- The Leibniz rule: the boundary of a composite is the composite with the boundary of the second
surface, which stands in front, plus that with the boundary of the first, signed by the degree of
the second. -/
theorem boundarySum_composite {l : CellList α β} {r : CellList β γ} (hl : l.IsNodal)
    (hr : r.IsNodal) :
    signedSum K (boundarySum K d) (glueTerms d l r) =
      signedSum K (fun t => glueSum K d l t) (boundaryTerms d r) +
        (((r.degree d).negOnePow : ℤ) : K) •
          signedSum K (fun t => glueSum K d t r) (boundaryTerms d l) :=
  signedSum_boundarySum_glueTerms K d hl hr

/-- Gluing is associative. -/
theorem glueSum_associative {l : CellList α β} {r : CellList β γ} {s : CellList γ δ}
    (hl : l.IsNodal) (hr : r.IsNodal) (hs : s.IsNodal) :
    signedSum K (fun t => glueSum K d t s) (glueTerms d l r) =
      signedSum K (fun t => glueSum K d l t) (glueTerms d r s) :=
  signedSum_glueSum_assoc K d hl hr hs

/-- The thin strips and annuli are units on both sides. -/
theorem glueSum_units {l : CellList α β} (hl : l.IsNodal) :
    glueSum K d (relabelling α α (Equiv.refl _) (Equiv.refl _)) l = chainClass K d l ∧
      glueSum K d l (relabelling β β (Equiv.refl _) (Equiv.refl _)) = chainClass K d l :=
  ⟨glueSum_relabelling_left hl, glueSum_relabelling_right hl⟩

end Laws

/-! ### Values -/

/-- One closed boundary. -/
abbrev circle : OpenClosedBoundary Bool := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- No boundary. -/
abbrev nothing : OpenClosedBoundary Bool := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- One open boundary from `false` to `true`. -/
abbrev chord : OpenClosedBoundary Bool := ⟨0, 1, fun _ => false, fun _ => true⟩

/-- Two open boundaries, from `false` to `true` and back. -/
abbrev loops : OpenClosedBoundary Bool := ⟨0, 2, ![false, true], ![true, false]⟩

/-- One open boundary from `true` to itself. -/
abbrev loop : OpenClosedBoundary Bool := ⟨0, 1, fun _ => true, fun _ => true⟩

/-- `n` open boundaries from `true` to itself. -/
abbrev points (n : ℕ) : OpenClosedBoundary Bool := ⟨0, n, fun _ => true, fun _ => true⟩

/-- The disc with `n` incoming boundaries. -/
abbrev polygon (n : ℕ) : CellList (points n) nothing :=
  .disc ((List.range n).map fun i => (i, some true)) ::
    (List.finRange n).map fun o => .openIn o o.val

/-- The thin strip. -/
abbrev strip : CellList chord chord :=
  relabelling chord chord (Equiv.refl _) (Equiv.refl _)

/-- The thin annulus. -/
abbrev cylinder : CellList circle circle :=
  relabelling circle circle (Equiv.refl _) (Equiv.refl _)

/-- The annulus with one incoming open boundary. -/
abbrev annulusOne : CellList loop circle := [.annulus 0 [(0, some true)], .openIn 0 0]

/-- The annulus with two incoming open boundaries. -/
abbrev annulusTwo : CellList loops circle :=
  [.annulus 0 [(0, some true), (1, some false)], .openIn 0 0, .openIn 1 1]

/-- The disc bounded by an incoming closed boundary. -/
abbrev cap : CellList circle nothing := [.disc [(0, none)], .closedIn 0 0]

/-- The annulus between an incoming closed boundary and a free boundary on the brane `true`. -/
abbrev rim : CellList circle nothing :=
  [.disc [(0, none), (1, some true), (2, none)], .edge 1 2, .closedIn 0 0]

/-- Two thin strips glue to two discs with two slots joined by an edge, in which the branes stay on
their sides; as a chain this is the thin strip. -/
theorem glueTerms_strip_strip (d : ℤ) :
    glueTerms d strip strip =
      [(0, [.disc [(1, some true), (5, some false)], .openOut 0 5,
        .disc [(0, some true), (4, some false)], .edge 1 4, .openIn 0 0])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K d strip strip =
        chainClass K d strip :=
  ⟨rfl, fun _ _ _ => glueSum_relabelling_left (isNodal_of_fits _ (by decide))⟩

/-- Two thin annuli glue to the thin annulus, with sign `+1`. -/
theorem glueTerms_cylinder_cylinder :
    glueTerms 1 cylinder cylinder = [(0, [.annulus 0 [(2, none)], .closedIn 0 2])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K 1 cylinder cylinder =
        chainClass K 1 cylinder :=
  ⟨rfl, fun _ _ _ => glueSum_relabelling_left (isNodal_of_fits _ (by decide))⟩

/-- A thin annulus is neutral for the annulus with two open boundaries: one term, of even
exponent, with the boundaries in the same order. -/
theorem glueTerms_annulus_cylinder :
    glueTerms 1 annulusTwo cylinder =
      [(2, [.annulus 0 [(0, some true), (2, some false)], .openIn 0 0, .openIn 1 2])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K 1 annulusTwo cylinder =
        chainClass K 1 annulusTwo :=
  ⟨rfl, fun _ _ _ => glueSum_relabelling_right (isNodal_of_fits _ (by decide))⟩

/-- An annulus with one open boundary glued into a cap is the disc with that boundary. -/
theorem glueTerms_annulus_cap :
    glueTerms 1 annulusOne cap = [(0, [.disc [(0, some true)], .openIn 0 0])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K 1 annulusOne cap =
        chainClass K 1 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [glueSum, h]
  simp [signedSum]

/-- An annulus with two open boundaries glued into a cap is `0`: its cell collapses. -/
theorem glueTerms_annulus_cap_eq_nil (d : ℤ) :
    glueTerms d annulusTwo cap = [] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K d annulusTwo cap = 0 := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [glueSum, h]
  simp [signedSum]

/-- Slots put on a component raise the dimension of its cell by their number exactly if it is an
annulus or a disc with at least three slots.  On a smaller disc the cell collapses. -/
theorem cellDim_insert_iff {B W CI OI OO : Type} (x : CellItem B W CI OI OO) (hx : x.word ≠ [])
    (i : ℕ) {P : List (ℕ × Option B)} (hP : P ≠ []) :
    (x.modifyWord fun w => w.take i ++ P ++ w.drop i).cellDim = x.cellDim + P.length ↔
      x.isStable := by
  have hP := List.length_pos_iff.2 hP
  have hw (w : List (ℕ × Option B)) : (w.take i ++ P ++ w.drop i).length = w.length + P.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  cases x with
  | disc w =>
    have := List.length_pos_iff.2 hx
    simp only [modifyWord, cellDim, hw, isStable, word, decide_eq_true_eq] at this ⊢
    omega
  | annulus c w => simp only [modifyWord, cellDim, hw, isStable, iff_true]; omega
  | _ => exact absurd rfl hx

/-- So an annulus with any number `n ≥ 2` of slots glued into a cap is `0`.  As a surface the
composite is the disc with these slots, whose cell has lower dimension than the pair. -/
theorem glueSum_annulus_cap_collapse (K : Type) [CommRing K] (d : ℤ) {α : OpenClosedBoundary Bool}
    (p q : ℕ × Option Bool) (w : List (ℕ × Option Bool)) (l : CellList α circle) :
    glueSum K d (.annulus 0 (p :: q :: w) :: l) cap = 0 ∧
      CellList.degree (.disc (p :: q :: w) :: l) d <
        CellList.degree (.annulus 0 (p :: q :: w) :: l) d + CellList.degree cap d := by
  constructor
  · have h : glueTerms d (.annulus 0 (p :: q :: w) :: l) cap =
        (glueClosed d (pairList (.annulus 0 (p :: q :: w) :: l) cap) 0
          (0, pairList (.annulus 0 (p :: q :: w) :: l) cap)).map fun t => (t.1, t.2.filterMap
            (CellList.glueItem (pairList (.annulus 0 (p :: q :: w) :: l) cap))) := by
      simp [glueTerms, List.finRange_succ]
    rw [glueClosed_pairList _ d (isNodal_of_fits _ (by decide))] at h
    rw [glueSum, h]
    rfl
  · simp [CellList.degree, CellItem.degree, cellDim, detCount]
    omega

/-- A disc with two incoming boundaries, two of whose corners meet in a node. -/
abbrev pinchedDisc (w : List (ℕ × Option Bool)) : CellList loops nothing :=
  [.disc w, .edge 3 5, .openIn 0 0, .openIn 1 2]

/-- Glued into the annulus with a free boundary, the second boundary stands before or after the
node, and the corners met after it change their brane to the one that follows it. -/
theorem glueTerms_annulus_rim :
    glueTerms 1 annulusTwo rim =
      [(4, pinchedDisc [(0, some true), (3, some true), (5, some true), (2, some false)]),
       (2, pinchedDisc [(0, some true), (2, some false), (3, some true), (5, some false)])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K 1 annulusTwo rim =
        chainClass K 1
          (pinchedDisc [(0, some true), (3, some true), (5, some true), (2, some false)]) +
        chainClass K 1
          (pinchedDisc [(0, some true), (2, some false), (3, some true), (5, some false)]) := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [glueSum, h]
  simp [signedSum, Int.negOnePow_def]

/-- The disc with three boundaries has no boundary. -/
theorem boundaryTerms_triangle (d : ℤ) :
    boundaryTerms d (polygon 3) = [] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      boundarySum K d (polygon 3) = 0 := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [boundarySum, h]
  simp [signedSum]

/-- The disc with four boundaries degenerates along the two diagonals, with opposite signs. -/
theorem boundaryTerms_square :
    boundaryTerms 0 (polygon 4) =
      [(5, [.disc [(2, some true), (0, some true), (5, some true)],
          .disc [(3, some true), (4, some true), (1, some true)], .edge 0 1,
          .openIn 0 2, .openIn 1 3, .openIn 2 4, .openIn 3 5]),
       (4, [.disc [(2, some true), (3, some true), (0, some true)],
          .disc [(4, some true), (5, some true), (1, some true)], .edge 0 1,
          .openIn 0 2, .openIn 1 3, .openIn 2 4, .openIn 3 5])] :=
  rfl

/-- The disc with five boundaries has one term for each of the five diagonals, each one degree
lower, also with coefficients in `det^d`. -/
theorem boundaryTerms_pentagon :
    ((boundaryTerms 1 (polygon 5)).map fun t => CellList.degree t.2 1) = List.replicate 5 2 ∧
      CellList.degree (polygon 5) 1 = 3 :=
  ⟨rfl, rfl⟩

/-- With coefficients in `det` the sign of a diagonal changes exactly when an odd number of
boundaries moves to the new disc, and with these signs the boundary of the boundary cancels. -/
theorem boundaryTerms_pentagon_twist :
    ((boundaryTerms 0 (polygon 5)).map (fun t => t.1 % 2) = [1, 1, 0, 1, 1] ∧
      (boundaryTerms 1 (polygon 5)).map (fun t => t.1 % 2) = [1, 0, 0, 0, 1]) ∧
    ∀ (K : Type) [Field K] [CharZero K] (d : ℤ),
      signedSum K (boundarySum K d) (boundaryTerms d (polygon 5)) = 0 :=
  ⟨⟨rfl, rfl⟩, fun K _ _ d => signedSum_boundarySum_boundaryTerms K d _⟩

/-- An annulus that meets a disc in a node on the brane `b`; the disc has two incoming boundaries,
in the order of the slots `p` and `q`. -/
abbrev annulusFace (b : Bool) (p q : ℕ × Option Bool) : CellList loops circle :=
  [.annulus 0 [(0, some b)], .disc [p, q, (1, some b)], .edge 0 1, .openIn 0 2, .openIn 1 3]

/-- The annulus with two boundaries degenerates into the annulus with one node and the disc with
the two boundaries in either cyclic order; its boundary is their difference, whatever the power of
the determinant. -/
theorem boundaryTerms_annulus (d : ℤ) :
    boundaryTerms d annulusTwo =
      [(3, annulusFace true (3, some false) (2, some true)),
       (2, annulusFace false (2, some true) (3, some false))] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      boundarySum K d annulusTwo =
        chainClass K d (annulusFace false (2, some true) (3, some false)) -
        chainClass K d (annulusFace true (3, some false) (2, some true)) := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [boundarySum, h]
  simp [signedSum, Int.negOnePow_def, pow_succ, sub_eq_neg_add]

/-- The annulus with the marked point in the gap between its two open boundaries: it faces a node
with a disc of one slot. -/
abbrev annulusGap : CellList loops circle :=
  [.annulus 0 [(2, some false), (0, some true), (1, some false)], .disc [(3, some false)],
    .edge 2 3, .openIn 0 0, .openIn 1 1]

/-- The marked point in the gap gives a cell. -/
theorem isNodal_annulusGap : annulusGap.IsNodal := isNodal_of_fits _ (by decide)

/-- The marked point in the gap is a cell one degree above the annulus with the marked point
parallel to an open boundary; in its boundary the marked point becomes parallel to either open
boundary, with coefficient `+1`, or the two open boundaries meet while it stays in the gap, with
`-1`. -/
theorem boundarySum_annulusGap (K : Type) [Field K] [CharZero K] :
    (CellList.degree annulusGap 0 = 2 ∧ CellList.degree annulusTwo 0 = 1) ∧
    boundarySum K 0 annulusGap =
      -chainClass K 0 ([.annulus 0 [(4, some false), (0, some false)],
          .disc [(2, some true), (3, some false), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3] : CellList loops circle) +
        (chainClass K 0 ([.annulus 0 [(0, some false), (2, some true)],
          .openIn 0 2, .openIn 1 0] : CellList loops circle) +
        chainClass K 0 annulusTwo) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  have hterms : boundaryTerms 0 annulusGap =
      [(3, [.annulus 0 [(4, some false), (0, some false)],
          .disc [(2, some true), (3, some false), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]),
       (5, [.annulus 0 [(0, some false)],
          .disc [(2, some true), (3, some false), (4, some false), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]),
       (4, [.annulus 0 [(0, some false), (2, some true)],
          .disc [(3, some false), (4, some false), (1, some true)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]),
       (5, [.annulus 0 [(0, some true)],
          .disc [(3, some false), (4, some false), (2, some true), (1, some true)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]),
       (4, [.annulus 0 [(0, some true), (3, some false)],
          .disc [(4, some false), (2, some true), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]),
       (3, [.annulus 0 [(0, some false)],
          .disc [(4, some false), (2, some true), (3, some false), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3])] := rfl
  -- the faces with a disc of four slots next to the disc with one vanish
  have hzero : ∀ p w, 4 ≤ w.length → 4 ∈ w.map Prod.fst →
      chainClass K 0 ([.annulus 0 p, .disc w, .edge 0 1, .disc [(5, some false)], .edge 4 5,
        .openIn 0 2, .openIn 1 3] : CellList loops circle) = 0 := fun p w h₁ h₂ =>
    chainClass_eq_zero_of_hasUnit (a := 4) (b := 5) ⟨⟨some false, by simp⟩, by simp, .disc w,
      by simp,
      .inl ⟨w, rfl, h₁, h₂⟩⟩
  -- the disc with one slot is absorbed, and then the disc with two slots
  have hnear : chainClass K 0 ([.annulus 0 [(0, some false), (2, some true)],
      .disc [(3, some false), (4, some false), (1, some true)], .edge 0 1,
      .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3] : CellList loops circle) =
      chainClass K 0 ([.annulus 0 [(0, some false), (2, some true)],
          .openIn 0 2, .openIn 1 0] : CellList loops circle) := by
    have hl := (isNodal_boundaryTerms 0 isNodal_annulusGap (t := (4, _))
      (by rw [hterms]; exact .tail _ (.tail _ (.head _)))).1
    obtain ⟨e₁, h₁⟩ := chainClass_step (K := K) (c := 1) hl
      (CellRelation.rotate (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some false), (2, some true)]]
        [.edge 0 1, .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3]
        (3, some false) [(4, some false), (1, some true)])
    rw [Units.val_one, Int.cast_one, chains_one_smul] at e₁
    refine e₁.trans ((chainClass_move_block (α := loops) (β := circle)
      [.annulus 0 [(0, some false), (2, some true)]]
      [.disc [(4, some false), (1, some true), (3, some false)], .edge 0 1]
      [.disc [(5, some false)], .edge 4 5] [.openIn 0 2, .openIn 1 3] rfl).trans ?_)
    have hl₂ : CellList.IsNodal ([.annulus 0 [(0, some false), (2, some true)]] ++
        ([.disc [(5, some false)], .edge 4 5] ++
          ([.disc [(4, some false), (1, some true), (3, some false)], .edge 0 1] ++
            [.openIn 0 2, .openIn 1 3])) : CellList loops circle) := h₁.of_perm
        (((List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])).append_right [_, _]).cons _)
    obtain ⟨e₂, h₂⟩ := chainClass_step (K := K) (c := 1) hl₂
      (CellRelation.absorbUnit (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some false), (2, some true)]] [.edge 0 1, .openIn 0 2, .openIn 1 3]
        4 5 (some false) (some false) (1, some true) (3, some false) rfl rfl)
    obtain ⟨e₃, -⟩ := chainClass_step (K := K) (c := 1) h₂
      (CellRelation.absorbBivalent (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some false), (2, some true)]] [.openIn 0 2, .openIn 1 3]
        1 3 0 (some true) (some false) (by decide))
    rw [Units.val_one, Int.cast_one, chains_one_smul] at e₂ e₃
    exact e₂.trans e₃
  have hfar : chainClass K 0 ([.annulus 0 [(0, some true), (3, some false)],
      .disc [(4, some false), (2, some true), (1, some false)], .edge 0 1,
      .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3] : CellList loops circle) =
      chainClass K 0 annulusTwo := by
    have hl := (isNodal_boundaryTerms 0 isNodal_annulusGap (t := (4, _))
      (by rw [hterms]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).1
    refine (chainClass_move_block (α := loops) (β := circle)
      [.annulus 0 [(0, some true), (3, some false)]]
      [.disc [(4, some false), (2, some true), (1, some false)], .edge 0 1]
      [.disc [(5, some false)], .edge 4 5] [.openIn 0 2, .openIn 1 3] rfl).trans ?_
    have hl₂ : CellList.IsNodal ([.annulus 0 [(0, some true), (3, some false)]] ++
        ([.disc [(5, some false)], .edge 4 5] ++
          ([.disc [(4, some false), (2, some true), (1, some false)], .edge 0 1] ++
            [.openIn 0 2, .openIn 1 3])) : CellList loops circle) := hl.of_perm
        (((List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])).append_right [_, _]).cons _)
    obtain ⟨e₂, h₂⟩ := chainClass_step (K := K) (c := 1) hl₂
      (CellRelation.absorbUnit (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some true), (3, some false)]] [.edge 0 1, .openIn 0 2, .openIn 1 3]
        4 5 (some false) (some false) (2, some true) (1, some false) rfl rfl)
    obtain ⟨e₃, h₃⟩ := chainClass_step (K := K) (c := 1) h₂
      (CellRelation.rotate (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some true), (3, some false)]] [.edge 0 1, .openIn 0 2, .openIn 1 3]
        (2, some true) [(1, some false)])
    obtain ⟨e₄, h₄⟩ := chainClass_step (K := K) (c := 1) h₃
      (CellRelation.absorbBivalent (d := 0) (α := loops) (β := circle)
        [.annulus 0 [(0, some true), (3, some false)]] [.openIn 0 2, .openIn 1 3]
        1 2 0 (some false) (some true) (by decide))
    obtain ⟨e₅, -⟩ := chainClass_step (K := K) (c := 1) h₄
      (CellRelation.rename (d := 0) _ (Equiv.swap 1 3))
    rw [Units.val_one, Int.cast_one, chains_one_smul] at e₂ e₃ e₄ e₅
    exact e₂.trans (e₃.trans (e₄.trans e₅))
  rw [boundarySum, hterms]
  simp [signedSum, Int.negOnePow_def, pow_succ, hnear, hfar, hzero]

/-- Two equal signs cancel. -/
theorem sign_smul_sign_smul {K M : Type*} [Ring K] [AddCommGroup M] [Module K M] {c c' : ℤˣ}
    (h : c = c') (x : M) : ((c : ℤ) : K) • ((c' : ℤ) : K) • x = x := by
  rw [h, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul]

/-- Two discs with one boundary each, glued there, are the disc without marked points. -/
theorem glueSum_two_discs (K : Type) [Field K] [CharZero K] (d : ℤ) :
    glueSum K d ([.disc [(0, some true)], .openOut 0 0] : CellList nothing loop)
        ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) =
      chainClass K d ([.freeDisc true] : CellList nothing nothing) := by
  have h : CellList.IsNodal ([.disc [(1, some true)], .disc [(0, some true)], .edge 1 0] :
      CellList nothing nothing) := isNodal_of_fits _ (by decide)
  obtain ⟨e₁, h₁⟩ := chainClass_step (K := K) h (CellRelation.exchange (d := d)
    (α := nothing) (β := nothing) [.disc [(1, some true)]] [] (.disc [(0, some true)]) (.edge 1 0))
  obtain ⟨e₂, h₂⟩ := chainClass_step (K := K) h₁ (CellRelation.reverse (d := d)
    (α := nothing) (β := nothing) [.disc [(1, some true)]] [.disc [(0, some true)]] 1 0)
  obtain ⟨e₃, -⟩ := chainClass_step (K := K) (c := 1) h₂ (CellRelation.absorbUnitPair (d := d)
    (α := nothing) (β := nothing) [] [] 0 1 true (some true) rfl)
  rw [glueSum, show glueTerms d ([.disc [(0, some true)], .openOut 0 0] : CellList nothing loop)
      ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) =
      [(0, [.disc [(1, some true)], .disc [(0, some true)], .edge 1 0])] from rfl]
  rw [Units.val_one, Int.cast_one, chains_one_smul] at e₃
  refine Eq.trans (by simp [signedSum]) (e₁.trans ((congrArg _ (e₂.trans
    (congrArg _ e₃))).trans
      (sign_smul_sign_smul (K := K) (M := SurfaceChains K d nothing nothing) ?_ _)))
  simp [CellItem.degree, cellDim, detCount]

/-- Disjoint union numbers the boundaries of the second cell after those of the first. -/
theorem union_caps :
    union (α'' := ⟨2, 0, Fin.elim0, Fin.elim0⟩) (β'' := nothing) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cap cap =
      [.disc [(0, none)], .closedIn 0 0, .disc [(1, none)], .closedIn 1 1] :=
  rfl

/-- The slots of the two degenerations of the square, in the order of their components. -/
theorem slots_boundaryTerms_square :
    (boundaryTerms 0 (polygon 4)).map (fun t => t.2.slots) =
      [[2, 0, 5, 3, 4, 1], [2, 3, 0, 4, 5, 1]] :=
  rfl

/-- Glued strips keep their slots, one at each end and two at the new node. -/
theorem ends_glueTerms_strip_strip :
    (glueTerms 1 strip strip).map (fun t => t.2.flatMap CellItem.ends) = [[5, 1, 4, 0]] :=
  rfl

/-- An annulus with two open boundaries has no room on a cap. -/
theorem length_glueTerms_annulus_cap :
    (glueTerms 1 annulusTwo cap).length = 0 :=
  rfl

/-- An annulus with two open boundaries has two places on the rim. -/
theorem length_glueTerms_annulus_rim :
    (glueTerms 1 annulusTwo rim).length = 2 :=
  rfl

/-- The exponents and the slots of the two places on the rim. -/
theorem slots_glueTerms_annulus_rim :
    (glueTerms 1 annulusTwo rim).map (fun t => (t.1, t.2.slots)) =
      [(4, [0, 3, 5, 2]), (2, [0, 2, 3, 5])] :=
  rfl

/-- On the pentagon the second boundary cancels ten terms in pairs. -/
theorem boundaryTerms_pentagon_twice :
    ((boundaryTerms 1 (polygon 5)).flatMap fun t => boundaryTerms 1 t.2).length = 10 :=
  rfl

/-- A relabelling sends the open boundaries as the bijection says. -/
theorem relabelling_swap :
    (relabelling loops ⟨0, 2, ![true, false], ![false, true]⟩ (Equiv.refl _)
        (Equiv.swap 0 1)).filterMap CellItem.openOutIndex = [(1, 2), (0, 6)] :=
  rfl

end ChainFactorization.CellularGluingTests

namespace ChainFactorization.CellularGluing.Sanity

open CellItem CellList CellularGluingTests

/-- An object with `c` closed and `o` open boundaries, one brane. -/
abbrev object (c o : ℕ) : OpenClosedBoundary Unit := ⟨c, o, fun _ => (), fun _ => ()⟩

/-- An object with `o` open boundaries between the branes `s` and `t`. -/
abbrev openObject {o : ℕ} (s t : Fin o → Fin 4) : OpenClosedBoundary (Fin 4) := ⟨0, o, s, t⟩

/-- A slot followed by the only brane. -/
abbrev slot (i : ℕ) : ℕ × Option Unit := (i, some ())

/-! ### Cutting and distributing -/

/-- A word of three letters is cut in ten ways, each giving it back. -/
theorem cuts_three : (cuts [1, 2, 3]).length = 10 ∧
    ∀ x ∈ cuts [1, 2, 3], x.1 ++ x.2.1 ++ x.2.2 = [1, 2, 3] := by
  decide

/-- Two letters in order over three rooms, the middle one closed. -/
theorem distributions_three : distributions [true, false, true] [1, 2] =
    [[[], [], [1, 2]], [[1], [], [2]], [[1, 2], [], []]] := rfl

/-! ### Degenerations -/

/-- The disc with the four branes and all marked points incoming. -/
abbrev quad : CellList (openObject ![3, 0, 1, 2] ![0, 1, 2, 3]) (openObject ![] ![]) :=
  [.disc [(0, some 0), (1, some 1), (2, some 2), (3, some 3)],
    .openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3]

/-- The square cut into two triangles with the given corners. -/
abbrev triangles (v w : List (ℕ × Option (Fin 4))) :
    CellList (openObject ![3, 0, 1, 2] ![0, 1, 2, 3]) (openObject ![] ![]) :=
  [.disc v, .disc w, .edge 0 1, .openIn 0 2, .openIn 1 3, .openIn 2 4, .openIn 3 5]

/-- The square splits in its two ways; each new node lies between the branes it separates. -/
theorem boundary_quad (d : ℤ) : boundaryTerms d quad =
    [(5 + d * 2, triangles [(2, some 0), (0, some 2), (5, some 3)]
        [(3, some 1), (4, some 2), (1, some 0)]),
      (4 + d * 2, triangles [(2, some 0), (3, some 1), (0, some 3)]
        [(4, some 2), (5, some 3), (1, some 1)])] := by
  simp [boundaryTerms, splitList, CellItem.splitTerms, CellItem.splitWord, lastBrane, cuts,
    CellItem.mapSlots, List.range_succ]

/-- The two ends of the interval of discs with four marked points have opposite signs: the
boundary of the square is the difference of the two. -/
theorem boundary_quad_signs (d : ℤ) :
    (boundaryTerms d quad).map (fun t => (t.1.negOnePow : ℤ)) = [-1, 1] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      boundarySum K d quad =
        chainClass K d (triangles [(2, some 0), (3, some 1), (0, some 3)]
          [(4, some 2), (5, some 3), (1, some 1)]) -
        chainClass K d (triangles [(2, some 0), (0, some 2), (5, some 3)]
          [(3, some 1), (4, some 2), (1, some 0)]) := by
  have h5 : Odd (5 + d * 2) := ⟨2 + d, by ring⟩
  have h4 : Even (4 + d * 2) := ⟨2 + d, by ring⟩
  refine ⟨?_, fun K _ _ => ?_⟩
  · rw [boundary_quad]
    simp [Int.negOnePow_odd _ h5, Int.negOnePow_even _ h4]
  · rw [boundarySum, boundary_quad]
    simp [signedSum, (Int.natAbs_odd.2 h5).neg_one_pow, (Int.natAbs_even.2 h4).neg_one_pow,
      sub_eq_neg_add]

/-- Five marked points give the five sides of the pentagon, six the nine pairs of blocks. -/
theorem boundary_pentagon_hexagon :
    (boundaryTerms 1 ([.disc [slot 0, slot 1, slot 2, slot 3, slot 4]] :
      CellList (object 0 5) (object 0 0))).length = 5 ∧
    (boundaryTerms 1 ([.disc [slot 0, slot 1, slot 2, slot 3, slot 4, slot 5]] :
      CellList (object 0 6) (object 0 0))).length = 9 :=
  ⟨rfl, rfl⟩

/-- The annulus with three points has the six faces of the hexagon, every one of codimension one. -/
theorem boundary_annulus_three :
    (boundaryTerms 1 ([.annulus 0 [slot 0, slot 1, slot 2]] :
        CellList (object 0 3) (object 1 0))).map (fun t => CellList.degree t.2 1) =
      [1, 1, 1, 1, 1, 1] :=
  rfl

/-- A disc with three incoming boundaries and an outgoing one, which stands in front. -/
abbrev outgoingFirst : CellList (object 0 3) (object 0 1) :=
  [.openOut 0 0, .disc [slot 0, slot 1, slot 2, slot 3], .openIn 0 1, .openIn 1 2, .openIn 2 3]

/-- The same boundaries on two discs with the slots `v` and `w`, which meet in a node. -/
abbrev outgoingFace (v w : List ℕ) : CellList (object 0 3) (object 0 1) :=
  [.openOut 0 2, .disc (v.map slot), .disc (w.map slot), .edge 0 1, .openIn 0 3, .openIn 1 4,
    .openIn 2 5]

/-- An outgoing open boundary in front of the disc that degenerates contributes its degree. -/
theorem boundary_koszul :
    (boundaryTerms 1 outgoingFirst).map Prod.fst = [6, 5] ∧
    (boundaryTerms 0 outgoingFirst).map Prod.fst = [5, 4] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      boundarySum K 1 outgoingFirst =
        chainClass K 1 (outgoingFace [2, 0, 5] [3, 4, 1]) -
        chainClass K 1 (outgoingFace [2, 3, 0] [4, 5, 1]) := by
  refine ⟨rfl, rfl, fun K _ _ => ?_⟩
  rw [boundarySum, show boundaryTerms 1 outgoingFirst =
    [(6, outgoingFace [2, 0, 5] [3, 4, 1]), (5, outgoingFace [2, 3, 0] [4, 5, 1])] from rfl]
  simp [signedSum, Int.negOnePow_def, pow_succ, sub_eq_add_neg]

/-! ### Gluing -/

/-- The annulus with two incoming open boundaries. -/
abbrev annulusPoints : CellList (object 0 2) (object 1 0) :=
  [.annulus 0 [slot 0, slot 1], .openIn 0 0, .openIn 1 1]

/-- Two annuli joined by a node and a closed boundary around both. -/
abbrev twoAnnuli : CellList (object 1 0) (object 2 0) :=
  [.annulus 0 [(0, none), (1, none)], .closedIn 0 0, .edge 1 2, .annulus 1 [(2, none)]]

/-- Two annuli with the slots `v` and `w`, joined by a node. -/
abbrev joinedAnnuli (v w : List ℕ) : CellList (object 0 2) (object 2 0) :=
  [.annulus 0 (v.map slot), .edge 3 5, .annulus 1 (w.map slot), .openIn 0 0, .openIn 1 2]

/-- The further point of an annulus glued in around two annuli goes to each of the three corners,
after the marked point, on the other annulus or before the marked point. -/
theorem glue_three_corners :
    glueTerms 1 annulusPoints twoAnnuli =
      [(3, joinedAnnuli [0, 3, 2] [5]), (2, joinedAnnuli [0, 3] [5, 2]),
        (2, joinedAnnuli [0, 2, 3] [5])] ∧
    ∀ (K : Type) [Field K] [CharZero K],
      glueSum K 1 annulusPoints twoAnnuli =
        -chainClass K 1 (joinedAnnuli [0, 3, 2] [5]) +
        (chainClass K 1 (joinedAnnuli [0, 3] [5, 2]) +
          chainClass K 1 (joinedAnnuli [0, 2, 3] [5])) := by
  refine (and_iff_left_of_imp ?_).2 rfl
  intro h K _ _
  rw [glueSum, h]
  simp [signedSum, Int.negOnePow_def, pow_succ]

/-- The branes along the glued circle: a corner takes the brane of the last point before it. -/
theorem cornerLabels_two :
    cornerLabels (some (0 : Fin 4)) [(7, []), (8, [(1, some 1), (2, some 2)]), (9, [])] =
      [(7, some 0), (8, some 0), (9, some 2)] :=
  rfl

end ChainFactorization.CellularGluing.Sanity

namespace Supplements.CellularGluingTests

open ChainFactorization CellItem CellList ChainFactorization.CellularGluingTests Finset

variable {B : Type} {α β γ : OpenClosedBoundary B}

/-! ### Open boundaries -/

section Open

/-- The surfaces `l` and `r` side by side, `r` in front, with a node at each open boundary in `β`;
the slots of `l` get even numbers and those of `r` odd ones. -/
def joined (l : CellList α β) (r : CellList β γ) : CellList α γ :=
  r.filterMap (fun
    | .freeDisc b => some (.freeDisc b)
    | .disc w => some (.disc (w.map (Prod.map (2 * · + 1) id)))
    | .annulus c w => some (.annulus c (w.map (Prod.map (2 * · + 1) id)))
    | .edge a b => some (.edge (2 * a + 1) (2 * b + 1))
    | .openOut o a => some (.openOut o (2 * a + 1))
    | .openIn _ _ | .closedIn _ _ => none) ++
  l.filterMap (fun
    | .freeDisc b => some (.freeDisc b)
    | .disc w => some (.disc (w.map (Prod.map (2 * ·) id)))
    | .edge a b => some (.edge (2 * a) (2 * b))
    | .openIn o a => some (.openIn o (2 * a))
    | .closedIn c a => some (.closedIn c (2 * a))
    | .openOut o a =>
      ((r.filterMap openInIndex).lookup o).map fun b => .edge (2 * b + 1) (2 * a)
    | .annulus _ _ => none)

/-- No boundary. -/
abbrev noBoundary : OpenClosedBoundary B := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- One open boundary from `a` to `b`. -/
abbrev interval (a b : B) : OpenClosedBoundary B := ⟨0, 1, fun _ => a, fun _ => b⟩

/-- Two open boundaries, from `a` to `b` and back. -/
abbrev intervals₂ (a b : B) : OpenClosedBoundary B := ⟨0, 2, ![a, b], ![b, a]⟩

/-- Three open boundaries, from `a` to `b`, back and from `a` to `b` again. -/
abbrev intervals₃ (a b : B) : OpenClosedBoundary B := ⟨0, 3, ![a, b, a], ![b, a, b]⟩

/-- The disc with one outgoing point. -/
abbrev discOut (a : B) : CellList noBoundary (interval a a) := [.disc [(0, some a)], .openOut 0 0]

/-- The disc with two outgoing points. -/
abbrev discOut₂ (a b : B) : CellList noBoundary (intervals₂ a b) :=
  [.disc [(0, some a), (1, some b)], .openOut 0 0, .openOut 1 1]

/-- The disc with two incoming points. -/
abbrev discIn₂ (a b : B) : CellList (intervals₂ a b) noBoundary :=
  [.openIn 0 0, .openIn 1 1, .disc [(0, some b), (1, some a)]]

/-- The disc with an incoming and an outgoing point. -/
abbrev discInOut (a b : B) : CellList (interval a b) (interval a b) :=
  [.disc [(0, some b), (2, some a)], .openOut 0 2, .openIn 0 0]

/-- That disc beside the one with two outgoing points. -/
abbrev discsOut (a b : B) : CellList (interval a b) (intervals₃ a b) :=
  [.disc [(0, some b), (1, some a)], .openOut 0 1, .openIn 0 0,
    .disc [(2, some b), (3, some a)], .openOut 1 2, .openOut 2 3]

/-- The disc with two incoming points beside that with an incoming and an outgoing one. -/
abbrev discsIn (a b : B) : CellList (intervals₃ a b) (interval a b) :=
  [.disc [(0, some b), (1, some a)], .openOut 0 1, .openIn 2 0,
    .disc [(2, some b), (3, some a)], .openIn 0 2, .openIn 1 3]

/-- Items of a surface without incoming boundaries, in every `G(α, γ)`. -/
abbrev itemsOut (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen))) :
    CellList α γ :=
  l.map (mapIndex id Empty.elim Empty.elim id)

/-- Items of a surface without outgoing boundaries. -/
abbrev itemsIn (l : List (CellItem B Empty (Fin α.numClosed) (Fin α.numOpen) Empty)) :
    CellList α γ :=
  l.map (mapIndex Empty.elim id id Empty.elim)

theorem isNodal_discOut (a : B) : IsNodal (discOut a) := by
  refine isNodal_of_fits _ ⟨⟨show [0].Nodup by decide, .refl _⟩,
    ⟨.refl _, .refl _, Nat.zero_le _⟩, ⟨.refl _, .refl _⟩, ?_, fun x hx h => ?_⟩
  · simp only [discOut, List.forall_mem_cons]
    exact ⟨by simp [Fits], ⟨rfl, rfl⟩, by simp⟩
  · obtain rfl : x = 0 := by simpa [slots, word] using hx
    cases h

theorem isNodal_discs₂ (a b : B) : IsNodal (discOut₂ a b) ∧ IsNodal (discIn₂ a b) := by
  refine ⟨isNodal_of_fits _ ⟨⟨show [0, 1].Nodup by decide, .refl _⟩,
    ⟨.refl _, .refl _, Nat.zero_le _⟩, ⟨.refl _, .refl _⟩, ?_, fun x hx h => ?_⟩,
    isNodal_of_fits _ ⟨⟨show [0, 1].Nodup by decide, .refl _⟩,
    ⟨.refl _, .refl _, Nat.zero_le _⟩, ⟨.refl _, .refl _⟩, ?_, fun x hx h => ?_⟩⟩
  · simp only [discOut₂, List.forall_mem_cons]
    exact ⟨by simp [Fits], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩
  · obtain rfl | rfl : x = 0 ∨ x = 1 := by simpa [slots, word] using hx
    all_goals cases h
  · simp only [discIn₂, List.forall_mem_cons]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp [Fits], by simp⟩
  · obtain rfl | rfl : x = 0 ∨ x = 1 := by simpa [slots, word] using hx
    all_goals cases h

theorem isNodal_discs (a b : B) : IsNodal (discsOut a b) ∧ IsNodal (discsIn a b) := by
  refine ⟨isNodal_of_fits _ ⟨⟨show [0, 1, 2, 3].Nodup by decide,
    show [1, 0, 2, 3].Perm [0, 1, 2, 3] by decide⟩, ⟨.refl _, .refl _, Nat.zero_le _⟩,
    ⟨.refl _, .refl _⟩, ?_, fun x hx h => ?_⟩,
    isNodal_of_fits _ ⟨⟨show [0, 1, 2, 3].Nodup by decide,
    show [1, 0, 2, 3].Perm [0, 1, 2, 3] by decide⟩, ⟨.refl _, .refl _, Nat.zero_le _⟩,
    ⟨show ([2, 0, 1] : List (Fin 3)).Perm [0, 1, 2] by decide, .refl _⟩, ?_, fun x hx h => ?_⟩⟩
  · simp only [discsOut, List.forall_mem_cons]
    exact ⟨by simp [Fits], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp [Fits], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩
  · obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa [slots, word] using hx
    all_goals cases h
  · simp only [discsIn, List.forall_mem_cons]
    exact ⟨by simp [Fits], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp [Fits], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩
  · obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa [slots, word] using hx
    all_goals cases h

theorem glueRightItem_itemsOut
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen))) :
    (itemsOut l : CellList β γ).filterMap glueRightItem =
      (itemsOut l : CellList α γ).map (mapSlots (2 * · + 1)) := by
  simp only [itemsOut, List.filterMap_map, List.map_map]
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun x _ => ?_
  cases x <;> first | rfl | contradiction

theorem glueLeftItem_itemsIn (s : Fin β.numOpen → Option ℕ)
    (l : List (CellItem B Empty (Fin α.numClosed) (Fin α.numOpen) Empty)) :
    (itemsIn l : CellList α β).filterMap (glueLeftItem s) =
      (itemsIn l : CellList α γ).map (mapSlots (2 * ·)) := by
  simp only [itemsIn, List.filterMap_map, List.map_map]
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun x _ => ?_
  cases x <;> first | rfl | contradiction

variable (K : Type) [CommRing K] (d : ℤ)

/-- Slots may be renumbered. -/
theorem chainClass_renumber {g : ℕ → ℕ} (hg : g.Injective) {l : CellList α γ}
    (h : IsNodal (l.map (mapSlots g))) : chainClass K d (l.map (mapSlots g)) = chainClass K d l := by
  have hi := Function.leftInverse_invFun hg
  have hw : Prod.map (Function.invFun g) (id : Option B → Option B) ∘ Prod.map g id = id := by
    rw [Prod.map_comp_map, hi.comp_eq_id, Function.comp_id, Prod.map_id]
  rw [← chainClass_map_mapSlots_of_injOn h (g := Function.invFun g), List.map_map]
  · refine congrArg _ ((List.map_congr_left fun x _ => ?_).trans (List.map_id l))
    cases x <;> simp [mapSlots, hw, hi _]
  · simp only [slots, List.flatMap_map, word_mapSlots, ← List.map_flatMap, List.map_map,
      List.mem_map]
    rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ h
    exact congrArg g (by simpa [hi _] using h)

/-- Along open boundaries, as in the source, two surfaces have a single composite, without a
sign. -/
theorem glueSum_open (hβ : β.numClosed = 0) (l : CellList α β) (r : CellList β γ) :
    glueSum K d l r = chainClass K d (joined l r) := by
  rw [glueSum_eq_chainClass K d hβ]
  refine congrArg (chainClass K d) (congrArg₂ (· ++ ·) (List.filterMap_congr fun x _ => ?_)
    (List.filterMap_congr fun x _ => ?_)) <;> cases x <;> rfl

/-- Gluing the disc with two outgoing points onto the two incoming points of a surface glues these
to each other. -/
theorem glueSum_discOut₂ (a b : B) (x y : ℕ)
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen)))
    (h : IsNodal (.openIn 0 x :: .openIn 1 y :: itemsOut l : CellList (intervals₂ a b) γ)) :
    glueSum K d (discOut₂ a b) (.openIn 0 x :: .openIn 1 y :: itemsOut l) =
      chainClass K d (itemsOut l ++ [.edge y x]) := by
  rw [glueSum_eq_chainClass K d rfl]
  have h₀ := IsNodal.openGlue rfl (isNodal_discs₂ a b).1 h
  have e₀ : openGlue (discOut₂ a b) (.openIn 0 x :: .openIn 1 y :: itemsOut l :
      CellList (intervals₂ a b) γ) = (itemsOut l).map (mapSlots (2 * · + 1)) ++
        .disc [(0, some a), (2, some b)] :: .edge (2 * x + 1) 0 :: [.edge (2 * y + 1) 2] := by
    rw [← glueRightItem_itemsOut (β := intervals₂ a b)]
    rfl
  rw [e₀] at h₀ ⊢
  obtain ⟨e₁, h₁⟩ := chainClass_step_one (K := K) h₀
    (.absorbBivalent (d := d) _ [.edge (2 * y + 1) 2] 0 2 (2 * x + 1) _ _ (by omega))
  have e₂ : ((itemsOut l).map (mapSlots (2 * · + 1)) ++ [.edge (2 * y + 1) 2] :
      CellList noBoundary γ).map (mapEnds fun z => if z = 2 then 2 * x + 1 else z) =
        (itemsOut l ++ [.edge y x] : CellList noBoundary γ).map (mapSlots (2 * · + 1)) := by
    rw [List.map_append, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun z _ => ?_) (by simp [mapEnds, mapSlots])
    cases z <;> simp [mapEnds, mapSlots]
  rw [e₂] at e₁ h₁
  exact e₁.trans (chainClass_renumber K d (fun m n h => by simpa using h) h₁)

/-- Gluing the two outgoing points of a surface onto the disc with two incoming points glues them to
each other. -/
theorem glueSum_discIn₂ (a b : B) (x y : ℕ)
    (l : List (CellItem B Empty (Fin α.numClosed) (Fin α.numOpen) Empty))
    (h : IsNodal (.openOut 0 x :: .openOut 1 y :: itemsIn l : CellList α (intervals₂ a b))) :
    glueSum K d (.openOut 0 x :: .openOut 1 y :: itemsIn l) (discIn₂ a b) =
      chainClass K d (.edge y x :: itemsIn l) := by
  rw [glueSum_eq_chainClass K d rfl]
  have h₀ := IsNodal.openGlue rfl h (isNodal_discs₂ a b).2
  have e₀ : openGlue (.openOut 0 x :: .openOut 1 y :: itemsIn l : CellList α (intervals₂ a b))
      (discIn₂ a b) = [.disc [(1, some b), (3, some a)]] ++ .edge 1 (2 * x) :: .edge 3 (2 * y) ::
        (itemsIn l).map (mapSlots (2 * ·)) := by
    rw [← glueLeftItem_itemsIn (inSlot (discIn₂ a b))]
    rfl
  rw [e₀] at h₀ ⊢
  obtain ⟨e₁, h₁⟩ := chainClass_step (K := K) h₀
    (.reverse (d := d) [.disc [(1, some b), (3, some a)]] _ 1 (2 * x))
  obtain ⟨e₂, h₂⟩ := chainClass_step_one (K := K) h₁
    (.absorbBivalent (d := d) [] (.edge 3 (2 * y) :: _) 1 3 (2 * x) _ _ (by omega))
  have e₃ : ([] ++ .edge 3 (2 * y) :: (itemsIn l).map (mapSlots (2 * ·)) :
      CellList α noBoundary).map (mapEnds fun z => if z = 3 then 2 * x else z) =
        [] ++ .edge (2 * x) (2 * y) :: (itemsIn l).map (mapSlots (2 * ·)) := by
    rw [List.nil_append, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [mapEnds]; omega) (List.map_congr_left fun z _ => ?_)
    cases z <;> simp [mapEnds, mapSlots] <;> omega
  rw [e₃] at e₂ h₂
  obtain ⟨e₄, h₄⟩ := chainClass_step (K := K) h₂ (.reverse (d := d) [] _ (2 * x) (2 * y))
  refine (e₁.trans (congrArg _ (e₂.trans e₄))).trans
    ((sign_smul_sign_smul (K := K) (M := SurfaceChains K d α noBoundary) rfl _).trans ?_)
  exact chainClass_renumber K d (l := .edge y x :: itemsIn l) (fun m n h => by simpa using h) h₄

/-- Gluing the disc with an incoming and an outgoing point, at either, changes nothing. -/
theorem glueSum_discInOut (a b : B) :
    (∀ r : CellList (interval a b) γ, r.IsNodal →
      glueSum K d (discInOut a b) r = chainClass K d r) ∧
    ∀ l : CellList α (interval a b), l.IsNodal →
      glueSum K d l (discInOut a b) = chainClass K d l :=
  ⟨fun _ hr => glueSum_relabelling_left hr, fun _ hl => glueSum_relabelling_right hl⟩

/-- The discs with two outgoing and with two incoming points make the annulus without marked
points. -/
theorem glueSum_discs₂ (a b : B) : glueSum K d (discOut₂ a b) (discIn₂ a b) =
    chainClass K d ([.disc [(0, some b), (1, some a)], .edge 1 0] :
      CellList (noBoundary : OpenClosedBoundary B) noBoundary) :=
  glueSum_discOut₂ K d a b 0 1 [.disc [(0, some b), (1, some a)]] (isNodal_discs₂ a b).2

/-- Glued at one point, as in figure 8, they make the disc with an incoming and an outgoing
point. -/
theorem glueSum_discs (a b : B) :
    glueSum K d (discsOut a b) (discsIn a b) = chainClass K d (discInOut a b) := by
  rw [glueSum_eq_chainClass K d rfl]
  have h₀ := IsNodal.openGlue rfl (isNodal_discs a b).1 (isNodal_discs a b).2
  have e₀ : openGlue (discsOut a b) (discsIn a b) =
    [.disc [(1, some b), (3, some a)], .openOut 0 3, .disc [(5, some b), (7, some a)],
      .disc [(0, some b), (2, some a)], .edge 5 2, .openIn 0 0, .disc [(4, some b), (6, some a)],
      .edge 7 4, .edge 1 6] := rfl
  rw [e₀] at h₀ ⊢
  -- the disc with two outgoing points
  obtain ⟨e₁, h₁⟩ := chainClass_step_one (K := K) (d := d) h₀
    (.absorbBivalent [.disc [(1, some b), (3, some a)], .openOut 0 3,
      .disc [(5, some b), (7, some a)], .disc [(0, some b), (2, some a)], .edge 5 2, .openIn 0 0]
      [.edge 1 6] 4 6 7 (some b) (some a) (by decide))
  -- the disc beside it
  obtain ⟨e₂, h₂⟩ := chainClass_step_one (K := K) (d := d) h₁
    (.rotate [.disc [(1, some b), (3, some a)], .openOut 0 3, .disc [(5, some b), (7, some a)]]
      [.edge 5 2, .openIn 0 0, .edge 1 7] (0, some b) [(2, some a)])
  obtain ⟨e₃, h₃⟩ := chainClass_step_one (K := K) (d := d) h₂
    (.absorbBivalent [.disc [(1, some b), (3, some a)], .openOut 0 3,
      .disc [(5, some b), (7, some a)]] [.openIn 0 0, .edge 1 7] 2 0 5 (some a) (some b)
      (by decide))
  -- the disc with two incoming points
  obtain ⟨e₄, h₄⟩ := chainClass_step_one (K := K) (d := d) h₃
    (.rotate [.disc [(1, some b), (3, some a)], .openOut 0 3] [.openIn 0 5, .edge 1 7]
      (5, some b) [(7, some a)])
  have e₅ := chainClass_move_block (K := K) (d := d) (α := interval a b) (β := interval a b)
    [.disc [(1, some b), (3, some a)], .openOut 0 3, .disc [(7, some a), (5, some b)]]
    [.openIn 0 5] [.edge 1 7] [] (by
      simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
  obtain ⟨e₆, h₆⟩ := chainClass_step_one (K := K) (d := d)
    (h₄.of_perm ((List.Perm.swap _ _ []).append_left [_, _, _]))
    (.absorbBivalent [.disc [(1, some b), (3, some a)], .openOut 0 3] [.openIn 0 5] 7 5 1
      (some a) (some b) (by decide))
  refine e₁.trans ?_
  refine e₂.trans ?_
  refine e₃.trans ?_
  refine e₄.trans ?_
  refine e₅.trans ?_
  refine e₆.trans ?_
  exact chainClass_renumber K d (g := (· + 1)) (l := discInOut a b)
    (fun m n h => by simpa using h) h₆

theorem openGlue_discOut (a : B) (x : ℕ)
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen))) :
    openGlue (discOut a) (.openIn 0 x :: itemsOut l : CellList (interval a a) γ) =
      (itemsOut l).map (mapSlots (2 * · + 1)) ++ [.disc [(0, some a)], .edge (2 * x + 1) 0] := by
  rw [← glueRightItem_itemsOut (β := interval a a)]
  rfl

/-- Gluing the disc with one outgoing point onto a point of a triangle forgets that point. -/
theorem glueSum_discOut (a : B) (x y : ℕ) (p : ℕ × Option B)
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen)))
    (h : IsNodal (.openIn 0 x :: .disc [(x, some a), p, (y, some a)] :: itemsOut l :
      CellList (interval a a) γ)) :
    glueSum K d (discOut a) (.openIn 0 x :: .disc [(x, some a), p, (y, some a)] :: itemsOut l) =
      chainClass K d (.disc [p, (y, some a)] :: itemsOut l) := by
  rw [glueSum_eq_chainClass K d rfl]
  have h₀ := IsNodal.openGlue rfl (isNodal_discOut a) h
  have e₀ := openGlue_discOut (γ := γ) a x (.disc [(x, some a), p, (y, some a)] :: l)
  rw [show itemsOut (.disc [(x, some a), p, (y, some a)] :: l) =
    (.disc [(x, some a), p, (y, some a)] :: itemsOut l : CellList (interval a a) γ) from rfl] at e₀
  rw [e₀] at h₀ ⊢
  have e₁ := chainClass_move_block (K := K) (d := d) (α := noBoundary) (β := γ) []
    [.disc [(0, some a)], .edge (2 * x + 1) 0]
    ((itemsOut (.disc [(x, some a), p, (y, some a)] :: l)).map (mapSlots (2 * · + 1))) []
    (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
  rw [List.nil_append, List.nil_append, List.append_nil, List.append_nil] at e₁
  obtain ⟨e₂, h₂⟩ := chainClass_step_one (K := K) (h₀.of_perm List.perm_append_comm)
    (.absorbUnit (d := d) [] ((itemsOut l).map (mapSlots (2 * · + 1))) (2 * x + 1) 0
      (some a) (some a) (2 * p.1 + 1, p.2) (2 * y + 1, some a) rfl rfl)
  refine e₁.symm.trans (e₂.trans ?_)
  exact chainClass_renumber K d (l := .disc [p, (y, some a)] :: itemsOut l)
    (fun m n h => by simpa using h) h₂

/-- Glued onto a disc with more points, or onto a point of an annulus other than the first, it
gives `0`: when that point is forgotten the cell collapses. -/
theorem glueSum_discOut_eq_zero (a : B) (x : ℕ) (w : List (ℕ × Option B))
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen))) :
    (4 ≤ w.length → x ∈ w.map Prod.fst → glueSum K d (discOut a)
      (.openIn 0 x :: .disc w :: itemsOut l : CellList (interval a a) γ) = 0) ∧
    ∀ c, x ∈ w.tail.map Prod.fst → glueSum K d (discOut a)
      (.openIn 0 x :: .annulus c w :: itemsOut l : CellList (interval a a) γ) = 0 := by
  have hx' {w : List (ℕ × Option B)} (hx : x ∈ w.map Prod.fst) :
      2 * x + 1 ∈ (w.map (Prod.map (2 * · + 1) id)).map Prod.fst := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem hz, rfl⟩
  refine ⟨fun hw hx => ?_, fun c hx => ?_⟩ <;> rw [glueSum_eq_chainClass K d rfl]
  · exact (congrArg _ (openGlue_discOut a x (.disc w :: l))).trans
      (chainClass_eq_zero_of_hasUnit (a := 2 * x + 1) (b := 0) ⟨⟨some a, by simp⟩, by simp,
        .disc (w.map (Prod.map (2 * · + 1) id)), List.mem_append_left _ (.head _),
        .inl ⟨_, rfl, by simpa, hx' hx⟩⟩)
  · exact (congrArg _ (openGlue_discOut a x (.annulus c w :: l))).trans
      (chainClass_eq_zero_of_hasUnit (a := 2 * x + 1) (b := 0) ⟨⟨some a, by simp⟩, by simp,
        .annulus c (w.map (Prod.map (2 * · + 1) id)), List.mem_append_left _ (.head _),
        .inr ⟨_, _, rfl, by rw [← List.map_tail]; exact hx' hx⟩⟩)

end Open

/-! ### The formulas for discs and annuli -/

section Faces

/-- The brane `λ_k` after the slot number `k` of a word. -/
def brane (w : List (ℕ × Option B)) (k : ℕ) : Option B := w[k]?.bind Prod.snd

/-- The slots `0` and `1` are kept free for a new node. -/
abbrev up (w : List (ℕ × Option B)) : List (ℕ × Option B) := w.map (Prod.map (· + 2) id)

/-- `D(λ_j, …, λ_i) ∗ D(λ_i, …, λ_j)`: the slots between the branes `λ_i` and `λ_j` of the disc `w`
leave for a second disc. -/
def discFace (w : List (ℕ × Option B)) (l : CellList α β) (i j : ℕ) : CellList α β :=
  .disc (w.take (i + 1) ++ (0, brane w j) :: w.drop (j + 1)) ::
    .disc ((w.drop (i + 1)).take (j - i) ++ [(1, brane w i)]) :: .edge 0 1 :: l

/-- `A(λ_0, …, λ_i, λ_j, …) ∗ D(λ_i, …, λ_j)`: these slots leave an annulus. -/
def annulusFace₁ (c : Fin β.numClosed) (w : List (ℕ × Option B)) (l : CellList α β) (i j : ℕ) :
    CellList α β :=
  .annulus c (w.take (i + 1) ++ (0, brane w j) :: w.drop (j + 1)) ::
    .disc ((w.drop (i + 1)).take (j - i) ++ [(1, brane w i)]) :: .edge 0 1 :: l

/-- `A(λ_j, …, λ_i) ∗ D(λ_i, …, λ_0, …, λ_j)`: the slots between `λ_j` and `λ_i` stay on the annulus,
whose marked point now faces the node. -/
def annulusFace₂ (c : Fin β.numClosed) (w : List (ℕ × Option B)) (l : CellList α β) (j i : ℕ) :
    CellList α β :=
  .annulus c ((0, brane w j) :: (w.drop (j + 1)).take (i - j)) ::
    .disc (w.drop (i + 1) ++ w.take (j + 1) ++ [(1, brane w i)]) :: .edge 0 1 :: l

/-- A sum over the cuts of a word with a first piece, by the last positions of the first two
pieces. -/
theorem cutSum_eq_sum {E M : Type*} [AddCommMonoid M] (F : List E → List E → List E → M)
    (h : ∀ B R, F [] B R = 0) (w : List E) :
    cutSum F w = ∑ i ∈ range w.length, ∑ j ∈ Ico i w.length,
      F (w.take (i + 1)) ((w.drop (i + 1)).take (j - i)) (w.drop (j + 1)) := by
  have hsum (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
  simp only [cutSum, wordSum_eq_sum_range, hsum]
  rw [sum_range_succ']
  simp only [List.take_zero, h, sum_const_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_Ico_eq_sum_range]
  have hi := mem_range.1 hi
  rw [List.length_drop, show w.length - (i + 1) + 1 = w.length - i by omega]
  refine sum_congr rfl fun k _ => ?_
  rw [List.drop_drop, Nat.add_sub_cancel_left, show i + 1 + k = i + k + 1 by omega]

theorem lastBrane_take (w : List (ℕ × Option B)) {k : ℕ} (hk : k < w.length) :
    lastBrane (w.take (k + 1)) = brane w k := by
  simp [lastBrane, brane, List.getLast?_take, hk]

theorem lastBrane_take_drop (w : List (ℕ × Option B)) {i j : ℕ} (hij : i < j) (hj : j < w.length) :
    lastBrane ((w.drop (i + 1)).take (j - i)) = brane w j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [show i + k + 1 - i = k + 1 by omega, lastBrane_take _ (by simp; omega), brane, brane,
    List.getElem?_drop, show i + 1 + k = i + k + 1 by omega]

theorem splitList_eq_nil (d : ℤ) {l : CellList α β} (hl : ∀ x ∈ l, x.word = []) :
    splitList d (l.map (mapSlots (· + 2))) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, splitList, ih fun y hy => hl y (.tail _ hy), List.map_nil, List.append_nil,
      List.map_eq_nil_iff]
    have := hl x (.head _)
    cases x <;> simp_all [word, splitTerms, cuts, mapSlots]

variable (K : Type) [CommRing K] (d : ℤ)

/-- If the other items have no slots, only the first one degenerates. -/
theorem boundarySum_cons (x : CellItem B (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)) {l : CellList α β} (hl : ∀ x ∈ l, x.word = []) :
    boundarySum K d (x :: l) = signedSum K
      (fun t => chainClass K d (t ++ l.map (mapSlots (· + 2))))
      ((x.mapSlots (· + 2)).splitTerms d) := by
  rw [boundarySum, boundaryTerms, List.map_cons, splitList, splitList_eq_nil d hl, List.map_nil,
    List.append_nil]
  exact signedSum_map_snd (K := K) (chainClass K d) (· ++ l.map (mapSlots (· + 2))) _

/-- The formula of the source for discs: the sum of `± D(λ_j, …, λ_i) ∗ D(λ_i, …, λ_j)` over
`0 ≤ i < j ≤ n - 1` with `j - i ≥ 2`.  The pair `(0, n - 1)`, for which the first disc would have two
slots, is left out. -/
theorem boundarySum_disc (w : List (ℕ × Option B)) {l : CellList α β} (hl : ∀ x ∈ l, x.word = []) :
    boundarySum K d (.disc w :: l) =
      ∑ i ∈ range w.length, ∑ j ∈ Ico (i + 2) w.length with (i, j) ≠ (0, w.length - 1),
        (((i + 1 + (j - i) * (w.length - j + d) : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (discFace (up w) (l.map (mapSlots (· + 2))) i j) := by
  classical
  have hn : (up w).length = w.length := by simp
  rw [boundarySum_cons K d _ hl, mapSlots_disc, signedSum_splitTerms_disc,
    cutSum_eq_sum _ (by simp [CutCond]), hn]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_filter]
  have hi := mem_range.1 hi
  have key (j : ℕ) (hj : j < w.length) (hij : i ≤ j) :
      CutCond (2 ≤ ·) ((up w).take (i + 1)) (((up w).drop (i + 1)).take (j - i))
        ((up w).drop (j + 1)) ↔ i + 2 ≤ j ∧ (i, j) ≠ (0, w.length - 1) := by
    have h0 : (up w).take (i + 1) ≠ [] := by
      rw [← List.length_pos_iff, List.length_take]; omega
    simp only [CutCond, h0, ne_eq, not_false_eq_true, true_and, List.length_take, List.length_drop,
      hn, Prod.mk.injEq]
    omega
  rw [← sum_subset (Ico_subset_Ico_left (Nat.le_add_right i 2)) fun j hj hj' => if_neg ?_]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hij, hj⟩ := mem_Ico.1 hj
    refine if_congr ((key j hj (by omega)).trans (and_iff_right hij)) (congrArg₂ _ ?_ ?_) rfl
    · rw [sign, cutExponent, List.length_take, List.length_take, List.length_drop, List.length_drop,
        hn, min_eq_left hi, min_eq_left (by omega), Nat.cast_sub (by omega), Nat.cast_sub hj]
      push_cast
      ring_nf
    · rw [cutItems, discFace, lastBrane_take _ (hn ▸ hi), lastBrane_take_drop _ (by omega) (hn ▸ hj)]
      rfl
  · rw [mem_Ico] at hj hj'
    rw [key j hj.2 hj.1]
    omega

/-- The formula (6.3.1) of the source for annuli. -/
theorem boundarySum_annulus (c : Fin β.numClosed) (w : List (ℕ × Option B)) {l : CellList α β}
    (hl : ∀ x ∈ l, x.word = []) :
    boundarySum K d (.annulus c w :: l) =
      (∑ i ∈ range w.length, ∑ j ∈ Ico (i + 2) w.length,
        (((i + 1 + (j - i) * (w.length - j) : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (annulusFace₁ c (up w) (l.map (mapSlots (· + 2))) i j)) +
      ∑ j ∈ range w.length, ∑ i ∈ Ico j w.length with (j, i) ≠ (0, w.length - 1),
        ((((j + 1) * (w.length - j) + w.length - 1 - i : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (annulusFace₂ c (up w) (l.map (mapSlots (· + 2))) j i) := by
  classical
  have hn : (up w).length = w.length := by simp
  have h0 {i : ℕ} (hi : i < w.length) : (up w).take (i + 1) ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]; omega
  rw [boundarySum_cons K d _ hl, show mapSlots (· + 2) (.annulus c w) = (.annulus c (up w) :
    CellItem B (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) from rfl,
    signedSum_splitTerms_annulus, cutSum_eq_sum _ (by simp [CutCond]),
    cutSum_eq_sum _ (by simp [WrapCond]), hn]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun j hj => ?_)
  · have hi := mem_range.1 hi
    have key (j : ℕ) (hj : j < w.length) (hij : i ≤ j) :
        CutCond (fun _ => True) ((up w).take (i + 1)) (((up w).drop (i + 1)).take (j - i))
          ((up w).drop (j + 1)) ↔ i + 2 ≤ j := by
      simp only [CutCond, h0 hi, ne_eq, not_false_eq_true, true_and, and_true, List.length_take,
        List.length_drop, hn]
      omega
    rw [← sum_subset (Ico_subset_Ico_left (Nat.le_add_right i 2)) fun j hj hj' => if_neg ?_]
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨hij, hj⟩ := mem_Ico.1 hj
      rw [if_pos ((key j hj (by omega)).2 hij)]
      refine congrArg₂ _ ?_ ?_
      · rw [sign, cutExponent, List.length_take, List.length_take, List.length_drop,
          List.length_drop, hn, min_eq_left hi, min_eq_left (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub hj]
        push_cast
        ring_nf
      · rw [cutItems, annulusFace₁, lastBrane_take _ (hn ▸ hi),
          lastBrane_take_drop _ (by omega) (hn ▸ hj)]
        rfl
    · rw [mem_Ico] at hj hj'
      rw [key j hj.2 hj.1]
      omega
  · have hj := mem_range.1 hj
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hij, hi⟩ := mem_Ico.1 hi
    refine if_congr ?_ (congrArg₂ _ ?_ ?_) rfl
    · simp only [WrapCond, h0 hj, ne_eq, not_false_eq_true, true_and, List.length_take,
        List.length_drop, hn, Prod.mk.injEq]
      omega
    · rw [sign, wrapExponent, List.length_take, List.length_take, List.length_drop,
        List.length_drop, hn, min_eq_left hj, min_eq_left (by omega), Nat.cast_sub hij,
        Nat.cast_sub hi]
      push_cast
      ring_nf
    · have hP : (up w).take (j + 1) ++ ((up w).drop (j + 1)).take (i - j) =
          (up w).take (i + 1) := by
        rw [← List.take_add]; congr 1; omega
      rw [wrapItems, annulusFace₂, hP, lastBrane_take _ (hn ▸ hj), lastBrane_take _ (hn ▸ hi)]
      rfl

/-- The boundary of an annulus with `n` slots consists of surfaces whose annuli have less. -/
theorem boundarySum_annulus_mem (c : Fin β.numClosed) (w : List (ℕ × Option B)) {l : CellList α β}
    (hl : ∀ x ∈ l, x.word = []) :
    boundarySum K d (.annulus c w :: l) ∈ Submodule.span K {x | ∃ t : CellList α β,
      x = chainClass K d t ∧ ∀ c' w', .annulus c' w' ∈ t → w'.length < w.length} := by
  have hl' {n : ℕ} (hn : 0 < n) (c' : Fin β.numClosed) (w' : List (ℕ × Option B))
      (h : .annulus c' w' ∈ l.map (mapSlots (· + 2))) : w'.length < n := by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    have := congrArg word e
    rw [word_mapSlots, hl x hx] at this
    rw [← show _ = w' from this]
    exact hn
  rw [boundarySum_annulus K d c w hl]
  refine add_mem (sum_mem fun i hi => sum_mem fun j hj => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl, fun c' w' h => ?_⟩)) (sum_mem fun j hj => sum_mem fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, fun c' w' h => ?_⟩))
  · simp only [annulusFace₁, List.mem_cons, annulus.injEq, reduceCtorEq, false_or] at h
    rw [mem_range] at hi
    rw [mem_Ico] at hj
    obtain ⟨rfl, rfl⟩ | h := h
    · simp
      omega
    · exact hl' (by omega) c' w' h
  · simp only [annulusFace₂, List.mem_cons, annulus.injEq, reduceCtorEq, false_or] at h
    rw [mem_range] at hj
    rw [mem_filter, mem_Ico] at hi
    obtain ⟨rfl, rfl⟩ | h := h
    · simp at hi ⊢
      omega
    · exact hl' (by omega) c' w' h

end Faces

end Supplements.CellularGluingTests
