/-
A link diagram cut open around a small tangle that it contains.
-/
import Canon.Lemmas.BarNatan.RegionTree
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.TangleOutside
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Perm.FirstReturn
import Canon.BarNatan.Movie

/-!
# A diagram cut open around a small tangle

A record of a link diagram contains a small tangle such as a monogon, a bigon or a triangle when
some of its crossings carry the arcs of the tangle between its crossings and the inside of the
tangle is a region that touches nothing else.  Outside a small disk around the tangle and small
disks around the other crossings the diagram is a planar arc diagram: its faces and pieces are
those of the diagram, but for the inner face, and its regions are those of the diagram, but for
the inner one.

## Main definitions

* `BarNatan.OrientedTangleDiagram.IsCutShape`: the tangles that are cut out.
* `BarNatan.OrientedTangleDiagram.Subtangle`: a tangle contained in a diagram.
* `BarNatan.OrientedTangleDiagram.Subtangle.code`: the diagram outside the disks.
-/

noncomputable section

open CombinatorialMapB
open Equiv (Perm)

namespace BarNatan

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The circles without the outer one are the cycles of the rotation when every hole carries a
marked point. -/
theorem numCycles_rotPerm_of_zero (hk : k = 0) (hks : ∀ i, 0 < ks i) :
    Diagram.numCycles (rotPerm ι ks k) = Fintype.card ι := by
  subst hk
  rw [Diagram.numCycles_eq_natCard, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x : ArcEnd ι ks 0 => Sum.elim Fin.elim0 (fun y => y.1) x)
      fun x y h => ?_) ⟨?_, fun i => ⟨⟦Sum.inr ⟨i, ⟨0, hks i⟩⟩⟧, rfl⟩⟩)
  · refine Equiv.Perm.sameCycle_one.1 (sameCycle_map (f := rotPerm ι ks 0) (g := 1)
      (fun x : ArcEnd ι ks 0 => Sum.elim Fin.elim0 (fun y => y.1) x) (fun a => ?_) h)
    rcases a with q | ⟨i, p⟩
    · exact q.elim0
    · rfl
  · refine fun a b => Quotient.inductionOn₂ a b fun x y h => Quotient.sound
      (sameCycle_rotPerm_of_circle_eq ?_)
    rcases x with q | ⟨i, p⟩
    · exact q.elim0
    rcases y with q | ⟨j, p'⟩
    · exact q.elim0
    · exact congrArg some h

/-- The circles are the cycles of the rotation when each carries a marked point. -/
theorem numCycles_rotPerm_of_pos (hk : 0 < k) (hks : ∀ i, 0 < ks i) :
    Diagram.numCycles (rotPerm ι ks k) = Fintype.card ι + 1 := by
  rw [Diagram.numCycles_eq_natCard, ← Fintype.card_option, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift circle fun x y h => ?_) ⟨?_, fun c => ?_⟩)
  · exact Equiv.Perm.sameCycle_one.1 (sameCycle_map (f := rotPerm ι ks k) (g := 1) circle
      (fun a => (circle_rotPerm a).symm) h)
  · exact fun a b => Quotient.inductionOn₂ a b fun x y h => Quotient.sound
      (sameCycle_rotPerm_of_circle_eq h)
  · rcases c with _ | i
    exacts [⟨⟦Sum.inl ⟨0, hk⟩⟧, rfl⟩, ⟨⟦Sum.inr ⟨i, ⟨0, hks i⟩⟩⟧, rfl⟩]

/-- Twice the arcs are the marked points. -/
theorem two_mul_numCycles_pairPerm (D : ArcDiagram ι ks k) :
    2 * Diagram.numCycles D.pairPerm = Fintype.card (ArcEnd ι ks k) := by
  rw [Diagram.numCycles_eq_numOrbits]
  exact two_mul_numOrbits_involution D.pairPerm D.pair_pair D.pair_ne

end ArcDiagram

namespace OrientedTangleDiagram

open ArcDiagram

variable {s₀ : List Bool}

/-- A tangle that is cut out of a diagram: no closed curves, one piece, every end next to a
crossing, and its regions are one at each end and one inside. -/
structure IsCutShape (L : OrientedTangleDiagram s₀) : Prop where
  /-- No closed curve lies in it. -/
  loops_eq : L.arcs.loops = 0
  /-- It has an end. -/
  length_pos : 0 < s₀.length
  /-- The arc at an end leads to a crossing. -/
  pair_end : ∀ q, ∃ y, L.arcs.pair (Sum.inl q) = Sum.inr y
  /-- It is connected. -/
  numPieces_eq : L.arcs.numPieces = 1
  /-- There is one region for each end and one more. -/
  regions_eq : L.regions = s₀.length + 1
  /-- The regions at different ends are different. -/
  region_end_injective : Function.Injective fun q => L.region (Sum.inl q)
  /-- There is a single region that is at no end. -/
  region_inner_unique : ∀ y y', (∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)) →
    (∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y')) →
      L.region (Sum.inr y) = L.region (Sum.inr y')

/-- The place in `U` of a dart of `L`, for given crossings and rotations. -/
def subtangleDart {U : OrientedTangleDiagram []} {L : OrientedTangleDiagram s₀}
    (e : Fin L.numCrossings → Fin U.numCrossings) (r : Fin L.numCrossings → Fin 4)
    (y : Σ _ : Fin L.numCrossings, Fin 4) : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨e y.1, y.2 + r y.1⟩

/-- A diagram contains a tangle: its crossings are among those of the diagram, the arcs between
them, heights and directions are kept, and the inner region touches nothing else. -/
structure Subtangle (U : OrientedTangleDiagram []) (L : OrientedTangleDiagram s₀) where
  /-- The crossings of the tangle in the diagram. -/
  crossing : Fin L.numCrossings → Fin U.numCrossings
  /-- The turn of the darts at each crossing. -/
  rot : Fin L.numCrossings → Fin 4
  /-- Different crossings are different. -/
  crossing_injective : Function.Injective crossing
  /-- The arcs between the crossings are arcs of the diagram. -/
  pair_eq : ∀ y y', L.arcs.pair (Sum.inr y) = Sum.inr y' →
    U.arcs.pair (subtangleDart crossing rot y) = subtangleDart crossing rot y'
  /-- The heights are kept. -/
  oddOver_eq : ∀ c, U.oddOver (crossing c) = (L.oddOver c != decide (rot c = 1 ∨ rot c = 3))
  /-- The directions are kept. -/
  start_eq : ∀ y, U.start (subtangleDart crossing rot y) = L.start (Sum.inr y)
  /-- A dart inside. -/
  innerDart : Σ _ : Fin L.numCrossings, Fin 4
  /-- Its region is at no end. -/
  innerDart_ne : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr innerDart)
  /-- No other dart is at the inner region. -/
  region_ne : ∀ x, (∀ y y', L.arcs.pair (Sum.inr y) = Sum.inr y' →
      x ≠ subtangleDart crossing rot y) →
    U.region x ≠ U.region (subtangleDart crossing rot innerDart)
  /-- The inner region is not the outer one. -/
  base_ne : U.base none ≠ U.region (subtangleDart crossing rot innerDart)
  /-- No closed curve is at the inner region. -/
  sides_ne : ∀ l, U.region (subtangleDart crossing rot innerDart) ∉ U.sides l

namespace Subtangle

variable {U : OrientedTangleDiagram []} {L : OrientedTangleDiagram s₀} (S : Subtangle U L)
  (hL : IsCutShape L)

/-- The place of a dart of the tangle. -/
abbrev dart (y : Σ _ : Fin L.numCrossings, Fin 4) :
    ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
  subtangleDart S.crossing S.rot y

theorem dart_injective : Function.Injective S.dart := by
  rintro ⟨c, p⟩ ⟨c', p'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
  obtain rfl := S.crossing_injective h1
  exact congrArg (Sigma.mk c) (add_right_cancel (eq_of_heq h2))

/-- The rotation commutes with the places. -/
theorem rotPerm_dart (c : Fin L.numCrossings) (p : Fin 4) :
    rotPerm _ _ _ (S.dart ⟨c, p⟩) = S.dart ⟨c, finRotate 4 p⟩ := by
  show (Sum.inr ⟨_, finRotate 4 (p + S.rot c)⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
    Sum.inr ⟨_, finRotate 4 p + S.rot c⟩
  rw [finRotate_apply, finRotate_apply, add_right_comm]

/-- A marked point on an arc between two crossings of the tangle. -/
def Inner (x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) : Prop :=
  ∃ y y', L.arcs.pair (Sum.inr y) = Sum.inr y' ∧ x = S.dart y

theorem inner_dart_iff (y : Σ _ : Fin L.numCrossings, Fin 4) :
    S.Inner (S.dart y) ↔ ∃ y', L.arcs.pair (Sum.inr y) = Sum.inr y' :=
  ⟨fun ⟨z, z', hz, h⟩ => ⟨z', S.dart_injective h ▸ hz⟩, fun ⟨y', h⟩ => ⟨y, y', h, rfl⟩⟩

theorem inner_pair {x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0}
    (h : S.Inner (U.arcs.pair x)) : S.Inner x := by
  obtain ⟨y, y', hy, he⟩ := h
  refine ⟨y', y, ?_, ?_⟩
  · rw [← hy, L.arcs.pair_pair]
  · rw [← U.arcs.pair_pair x, he]
    exact S.pair_eq y y' hy

/-- The dart at the end of the arc from an end of the tangle. -/
def endDart (q : Fin s₀.length) : Σ _ : Fin L.numCrossings, Fin 4 := (hL.pair_end q).choose

include hL in
theorem pair_inl (q : Fin s₀.length) : L.arcs.pair (Sum.inl q) = Sum.inr (endDart hL q) :=
  (hL.pair_end q).choose_spec

include hL in
theorem pair_endDart (q : Fin s₀.length) : L.arcs.pair (Sum.inr (endDart hL q)) = Sum.inl q := by
  rw [← pair_inl hL q, L.arcs.pair_pair]

include hL in
theorem endDart_injective : Function.Injective (endDart hL) := fun q q' h => by
  have h' := pair_endDart hL q
  rw [h, pair_endDart hL q'] at h'
  exact (Sum.inl_injective h').symm

theorem not_inner_endDart (q : Fin s₀.length) : ¬ S.Inner (S.dart (endDart hL q)) := fun h => by
  obtain ⟨y', hy'⟩ := (S.inner_dart_iff _).1 h
  rw [pair_endDart hL q] at hy'
  exact Sum.inl_ne_inr hy'

/-! ### The marked points outside -/

/-- The crossings outside the tangle. -/
abbrev Rest : Type := {c : Fin U.numCrossings // c ∉ Set.range S.crossing}

instance : Fintype S.Rest := Fintype.ofFinite _

/-- The number of crossings outside. -/
abbrev restCount : ℕ := Fintype.card S.Rest

/-- The crossings outside, numbered. -/
def restCrossing : Fin S.restCount ≃ S.Rest := (Fintype.equivFin S.Rest).symm

/-- The strings around the crossings outside. -/
abbrev restStrings (j : Fin S.restCount) : List Bool :=
  dartString fun p => U.start (Sum.inr ⟨(S.restCrossing j).1, p⟩)

/-- The strings around the holes: the tangle's first. -/
abbrev strings : Fin (S.restCount + 1) → List Bool := withActiveString s₀ S.restStrings

/-- The marked points outside the disks. -/
abbrev CutEnd : Type :=
  ArcEnd (Fin (S.restCount + 1)) (fun i => (S.strings i).length) ([] : List Bool).length

theorem length_strings_pos (i : Fin (S.restCount + 1)) (hL : IsCutShape L) :
    0 < (S.strings i).length := by
  cases i using Fin.cases with
  | zero => exact hL.length_pos
  | succ j => exact Nat.succ_pos _

/-- A marked point outside, as a dart of the diagram. -/
def up : S.CutEnd → ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
  Sum.elim (fun q => Fin.elim0 q) fun x =>
    Fin.cases (motive := fun i => Fin (S.strings i).length →
        ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)
      (fun q => S.dart (endDart hL q)) (fun j p => Sum.inr ⟨(S.restCrossing j).1, p⟩) x.1 x.2

theorem up_injective : Function.Injective (S.up hL) := by
  rintro (q | ⟨i, p⟩) z' h
  · exact Fin.elim0 q
  rcases z' with q' | ⟨i', p'⟩
  · exact Fin.elim0 q'
  cases i using Fin.cases with
  | zero =>
    cases i' using Fin.cases with
    | zero =>
      obtain rfl : p = p' := endDart_injective hL (S.dart_injective h)
      rfl
    | succ j' =>
      exact absurd ⟨_, (Sigma.mk.inj (Sum.inr.inj h)).1⟩ (S.restCrossing j').2
  | succ j =>
    cases i' using Fin.cases with
    | zero =>
      exact absurd ⟨_, (Sigma.mk.inj (Sum.inr.inj h)).1.symm⟩ (S.restCrossing j).2
    | succ j' =>
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl : j = j' :=
        Fin.ext (congrArg Fin.val (S.restCrossing.injective (Subtype.ext h1)))
      obtain rfl : p = p' := eq_of_heq h2
      rfl

theorem not_inner_up (x : S.CutEnd) : ¬ S.Inner (S.up hL x) := by
  rcases x with q | ⟨i, p⟩
  · exact Fin.elim0 q
  cases i using Fin.cases with
  | zero => exact S.not_inner_endDart hL p
  | succ j =>
    rintro ⟨y, y', -, h⟩
    exact (S.restCrossing j).2 ⟨_, (Sigma.mk.inj (Sum.inr.inj h)).1.symm⟩

include hL in
theorem exists_up_eq {x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0} (h : ¬ S.Inner x) :
    ∃ z, S.up hL z = x := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  by_cases hc : c ∈ Set.range S.crossing
  · obtain ⟨c, rfl⟩ := hc
    obtain ⟨p', rfl⟩ : ∃ p', p' + S.rot c = p := ⟨p - S.rot c, sub_add_cancel p (S.rot c)⟩
    rcases hy : L.arcs.pair (Sum.inr ⟨c, p'⟩) with q | y'
    · refine ⟨Sum.inr ⟨0, q⟩, ?_⟩
      have := congrArg L.arcs.pair hy
      rw [L.arcs.pair_pair, pair_inl hL q] at this
      exact congrArg S.dart (Sum.inr_injective this).symm
    · exact absurd ⟨_, _, hy, rfl⟩ h
  · obtain ⟨j, hj⟩ := S.restCrossing.surjective ⟨c, hc⟩
    exact ⟨Sum.inr ⟨j.succ, p⟩, congrArg (fun a => (Sum.inr ⟨a, p⟩ :
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) (congrArg Subtype.val hj)⟩

/-- The marked points outside are the darts on no arc inside. -/
def outerEquiv : S.CutEnd ≃ {x // ¬ S.Inner x} :=
  Equiv.ofBijective (fun z => ⟨S.up hL z, S.not_inner_up hL z⟩)
    ⟨fun _ _ h => S.up_injective hL (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
      exact ⟨z, rfl⟩⟩

/-- The arcs outside the disks. -/
def arcs : ArcDiagram (Fin (S.restCount + 1)) (fun i => (S.strings i).length)
    ([] : List Bool).length where
  pair z := (S.outerEquiv hL).symm
    ⟨U.arcs.pair (S.up hL z), fun h => S.not_inner_up hL z (S.inner_pair h)⟩
  pair_pair z := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    show U.arcs.pair _ = S.up hL z
    rw [show S.up hL ((S.outerEquiv hL).symm _) = _ from
      congrArg Subtype.val ((S.outerEquiv hL).apply_symm_apply
        ⟨U.arcs.pair (S.up hL z), fun h => S.not_inner_up hL z (S.inner_pair h)⟩)]
    exact U.arcs.pair_pair _
  pair_ne z h := by
    rw [Equiv.symm_apply_eq] at h
    exact U.arcs.pair_ne _ (congrArg Subtype.val h)
  loops := U.arcs.loops

theorem up_pair (z : S.CutEnd) : S.up hL ((S.arcs hL).pair z) = U.arcs.pair (S.up hL z) :=
  congrArg Subtype.val ((S.outerEquiv hL).apply_symm_apply
    ⟨U.arcs.pair (S.up hL z), fun h => S.not_inner_up hL z (S.inner_pair h)⟩)

/-! ### The faces -/

/-- A step around a face of the tangle. -/
abbrev faceStep (L : OrientedTangleDiagram s₀) :
    Perm (ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length) :=
  rotPerm _ _ _ * L.arcs.pairPerm

/-- A step around a face of the diagram. -/
abbrev diagramStep (U : OrientedTangleDiagram []) :
    Perm (ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) :=
  rotPerm _ _ _ * U.arcs.pairPerm

theorem diagramStep_dart {y y' : Σ _ : Fin L.numCrossings, Fin 4}
    (h : L.arcs.pair (Sum.inr y) = Sum.inr y') :
    diagramStep U (S.dart y) = S.dart ⟨y'.1, finRotate 4 y'.2⟩ := by
  show rotPerm _ _ _ (U.arcs.pair (S.dart y)) = _
  rw [S.pair_eq y y' h]
  exact S.rotPerm_dart _ _

include hL in
/-- Around a face with an end one comes from a dart to the dart before that end along arcs
inside. -/
theorem exists_path {y : Σ _ : Fin L.numCrossings, Fin 4} {q : Fin s₀.length}
    (hq : L.region (Sum.inr y) = L.region (Sum.inl q)) :
    ∃ n : ℕ, (diagramStep U ^ n) (S.dart y) = S.dart (endDart hL (finRotate _ q)) ∧
      ∀ i < n, S.Inner ((diagramStep U ^ i) (S.dart y)) := by
  have hball : ∀ a b, L.arcs.ball (circle a) (Fintype.card (Fin L.numCrossings)) =
      L.arcs.ball (circle b) (Fintype.card (Fin L.numCrossings)) := fun a b =>
    Finset.card_le_one.1 hL.numPieces_eq.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  obtain ⟨N, hN⟩ := (L.outside.toPlanarArcCode.sameCycle_of_region_eq
    (hball (Sum.inr y) (Sum.inl q)) hq).exists_nat_pow_eq
  change (faceStep L ^ N) (Sum.inr y) = Sum.inl q at hN
  induction N generalizing y with
  | zero => exact absurd hN Sum.inr_ne_inl
  | succ N ih =>
    rw [pow_succ, Equiv.Perm.mul_apply] at hN
    have hface : L.region (faceStep L (Sum.inr y)) = L.region (Sum.inr y) :=
      L.isRegions.2.1 (Sum.inr y)
    rcases hy : L.arcs.pair (Sum.inr y) with q' | y'
    · refine ⟨0, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      have hstep : faceStep L (Sum.inr y) = Sum.inl ((finRotate _).symm q') :=
        congrArg (rotPerm _ _ _) hy
      rw [hstep, hq] at hface
      have hqq : (finRotate _).symm q' = q := hL.region_end_injective hface
      rw [← hqq, Equiv.apply_symm_apply, pow_zero, Equiv.Perm.one_apply]
      refine congrArg S.dart ?_
      have := congrArg L.arcs.pair hy
      rw [L.arcs.pair_pair, pair_inl hL q'] at this
      exact Sum.inr_injective this
    · have hstep : faceStep L (Sum.inr y) = Sum.inr ⟨y'.1, finRotate 4 y'.2⟩ :=
        congrArg (rotPerm _ _ _) hy
      rw [hstep] at hN hface
      obtain ⟨n, hn, hi⟩ := ih (hface.trans hq) hN
      refine ⟨n + 1, ?_, fun i hi' => ?_⟩
      · rw [pow_succ, Equiv.Perm.mul_apply, S.diagramStep_dart hy, hn]
      · rcases i with _ | i
        · exact ⟨y, y', hy, rfl⟩
        · rw [pow_succ, Equiv.Perm.mul_apply, S.diagramStep_dart hy]
          exact hi i (Nat.lt_of_succ_lt_succ hi')

/-- The region of the diagram is the same all along a face. -/
theorem region_pow (n : ℕ) (x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) :
    U.region ((diagramStep U ^ n) x) = U.region x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (U.isRegions.2.1 _).trans ih

include hL in
/-- A dart of the tangle at an end's region is at the region of the next arc out. -/
theorem region_dart_of_end {y : Σ _ : Fin L.numCrossings, Fin 4} {q : Fin s₀.length}
    (hq : L.region (Sum.inr y) = L.region (Sum.inl q)) :
    U.region (S.dart y) = U.region (S.dart (endDart hL (finRotate _ q))) := by
  obtain ⟨n, hn, -⟩ := S.exists_path hL hq
  rw [← hn, region_pow]

include hL in
/-- The face inside stays inside. -/
theorem exists_inner_step {y : Σ _ : Fin L.numCrossings, Fin 4}
    (hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)) :
    ∃ y', L.arcs.pair (Sum.inr y) = Sum.inr y' ∧
      faceStep L (Sum.inr y) = Sum.inr ⟨y'.1, finRotate 4 y'.2⟩ ∧
      L.region (Sum.inr ⟨y'.1, finRotate 4 y'.2⟩) = L.region (Sum.inr y) := by
  have hface : L.region (faceStep L (Sum.inr y)) = L.region (Sum.inr y) :=
    L.isRegions.2.1 (Sum.inr y)
  rcases h : L.arcs.pair (Sum.inr y) with q' | y'
  · rw [show faceStep L (Sum.inr y) = Sum.inl ((finRotate _).symm q') from
      congrArg (rotPerm _ _ _) h] at hface
    exact absurd hface (hy _)
  · have hstep : faceStep L (Sum.inr y) = Sum.inr ⟨y'.1, finRotate 4 y'.2⟩ :=
      congrArg (rotPerm _ _ _) h
    exact ⟨y', rfl, hstep, hstep ▸ hface⟩

include hL in
/-- The darts of the inner region of the tangle are on one face of the diagram. -/
theorem sameCycle_innerDart {y : Σ _ : Fin L.numCrossings, Fin 4}
    (hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)) :
    (diagramStep U).SameCycle (S.dart S.innerDart) (S.dart y) := by
  obtain ⟨N, hN⟩ := (L.outside.toPlanarArcCode.sameCycle_of_region_eq
    (x := Sum.inr S.innerDart) (y := Sum.inr y)
    (Finset.card_le_one.1 hL.numPieces_eq.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (hL.region_inner_unique _ _ S.innerDart_ne hy)).exists_nat_pow_eq
  change (faceStep L ^ N) (Sum.inr S.innerDart) = Sum.inr y at hN
  suffices ∀ (N : ℕ) z, (∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr z)) →
      (faceStep L ^ N) (Sum.inr z) = Sum.inr y → (diagramStep U).SameCycle (S.dart z) (S.dart y)
    from this N _ S.innerDart_ne hN
  intro N
  induction N with
  | zero =>
    intro z _ hz
    rw [show z = y from Sum.inr_injective hz]
  | succ N ih =>
    intro z hzne hz
    obtain ⟨z', hp, hs, hr⟩ := exists_inner_step hL hzne
    rw [pow_succ, Equiv.Perm.mul_apply, hs] at hz
    have h := ih _ (fun q => hr ▸ hzne q) hz
    rw [← S.diagramStep_dart hp] at h
    exact Equiv.Perm.sameCycle_apply_left.1 h

include hL in
/-- The darts of the inner region of the tangle are at the inner region of the diagram. -/
theorem region_dart_of_inner {y : Σ _ : Fin L.numCrossings, Fin 4}
    (hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)) :
    U.region (S.dart y) = U.region (S.dart S.innerDart) :=
  (U.outside.toPlanarArcCode.region_eq_of_sameCycle (S.sameCycle_innerDart hL hy)).symm

/-- The inner region of the diagram. -/
abbrev innerRegion : Fin U.regions := U.region (S.dart S.innerDart)

theorem region_up_ne (z : S.CutEnd) : U.region (S.up hL z) ≠ S.innerRegion :=
  S.region_ne _ fun y y' hy he => S.not_inner_up hL z ⟨y, y', hy, he⟩

/-- A step around a face outside the disks. -/
abbrev cutStep : Perm S.CutEnd := rotPerm _ _ _ * (S.arcs hL).pairPerm

/-- The faces outside are the first returns of the faces of the diagram. -/
theorem exists_pow_up (z : S.CutEnd) :
    ∃ n : ℕ, 0 < n ∧ (diagramStep U ^ n) (S.up hL z) = S.up hL (S.cutStep hL z) ∧
      ∀ i, 0 < i → i < n → (diagramStep U ^ i) (S.up hL z) ∉ Set.range (S.up hL) := by
  have hg : diagramStep U (S.up hL z) = rotPerm _ _ _ (S.up hL ((S.arcs hL).pair z)) := by
    rw [up_pair]
    rfl
  change ∃ n : ℕ, 0 < n ∧ (diagramStep U ^ n) (S.up hL z) =
    S.up hL (rotPerm _ _ _ ((S.arcs hL).pair z)) ∧ _
  generalize (S.arcs hL).pair z = w at hg ⊢
  rcases w with q | ⟨i, p⟩
  · exact Fin.elim0 q
  cases i using Fin.cases with
  | succ j =>
    exact ⟨1, one_pos, by rw [pow_one, hg]; rfl, fun i h h' => absurd h' (by omega)⟩
  | zero =>
    let y : Σ _ : Fin L.numCrossings, Fin 4 :=
      ⟨(endDart hL p).1, finRotate 4 (endDart hL p).2⟩
    have hg' : diagramStep U (S.up hL z) = S.dart y := hg.trans (S.rotPerm_dart _ _)
    have hreg : L.region (Sum.inr y) = L.region (Sum.inl p) := by
      have h := L.isRegions.2.1 (Sum.inl p)
      rw [pair_inl hL p] at h
      exact h
    obtain ⟨n, hn, hi⟩ := S.exists_path hL hreg
    refine ⟨n + 1, n.succ_pos, ?_, fun i hi0 hin => ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply, hg', hn]
      rfl
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ, Equiv.Perm.mul_apply, hg']
      rintro ⟨w, hw⟩
      exact S.not_inner_up hL w (hw ▸ hi i (by omega))

/-- Outside there is one face fewer. -/
theorem numFaces_arcs : (S.arcs hL).numFaces + 1 = U.arcs.numFaces := by
  classical
  have hiff : ∀ a b, (S.cutStep hL).SameCycle a b ↔
      (diagramStep U).SameCycle (S.up hL a) (S.up hL b) := by
    intro a b
    refine ⟨fun h => ?_, fun h => Equiv.Perm.sameCycle_of_first_return _ _ _ (S.up_injective hL)
      (S.exists_pow_up hL) a b h⟩
    refine Equiv.Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun u v => (diagramStep U).SameCycle (S.up hL u) (S.up hL v))
      ⟨fun u => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun u => ?_) h
    obtain ⟨n, -, hn, -⟩ := S.exists_pow_up hL u
    rw [← hn]
    exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)
  have hone : Nat.card {c : Quotient (Perm.SameCycle.setoid (diagramStep U)) //
      ∀ z, c ≠ Quotient.mk _ (S.up hL z)} = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟦S.dart S.innerDart⟧, fun z h => S.region_up_ne hL z
      (U.outside.toPlanarArcCode.region_eq_of_sameCycle (Quotient.exact h)).symm⟩, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    refine Subtype.ext (Quotient.sound (Equiv.Perm.SameCycle.symm ?_))
    by_cases hx : S.Inner x
    · obtain ⟨y, y', -, rfl⟩ := hx
      by_cases hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)
      · exact S.sameCycle_innerDart hL hy
      · obtain ⟨q, hq⟩ := not_forall_not.1 hy
        obtain ⟨n, hn, -⟩ := S.exists_path hL hq.symm
        refine absurd (Quotient.sound ?_) (hc (Sum.inr ⟨0, finRotate _ q⟩))
        exact ⟨n, by rw [zpow_natCast]; exact hn⟩
    · obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
      exact absurd rfl (hc z)
  have h := Setoid.card_quotient_eq_add_card_not_range
    (Perm.SameCycle.setoid (diagramStep U)) (Perm.SameCycle.setoid (S.cutStep hL)) (S.up hL) hiff
  rw [hone] at h
  unfold ArcDiagram.numFaces
  rw [Diagram.numCycles_eq_natCard, Diagram.numCycles_eq_natCard]
  exact h.symm

/-! ### The pieces and the counts -/

/-- Outside there are the same pieces. -/
theorem numPieces_arcs : (S.arcs hL).numPieces = U.arcs.numPieces := by
  classical
  let G : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 → (S.arcs hL).ArcPiece := fun x =>
    if h : x ∈ Set.range (S.up hL) then (S.arcs hL).arcPieceOf h.choose
    else (S.arcs hL).arcPieceOf (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩)
  have hG : ∀ z, G (S.up hL z) = (S.arcs hL).arcPieceOf z := fun z => by
    have h : S.up hL z ∈ Set.range (S.up hL) := ⟨z, rfl⟩
    simp only [G, dif_pos h]
    exact congrArg _ (S.up_injective hL h.choose_spec)
  have hhole : ∀ p : Fin s₀.length, (S.arcs hL).arcPieceOf (Sum.inr ⟨0, p⟩) =
      (S.arcs hL).arcPieceOf (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩) := fun p =>
    Subtype.ext rfl
  have hin : ∀ y, G (S.dart y) = (S.arcs hL).arcPieceOf (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩) := by
    intro y
    by_cases h : S.dart y ∈ Set.range (S.up hL)
    · obtain ⟨z, hz⟩ := h
      rw [← hz, hG]
      rcases z with q | ⟨i, p⟩
      · exact Fin.elim0 q
      cases i using Fin.cases with
      | zero => exact hhole p
      | succ j => exact absurd ⟨_, (Sigma.mk.inj (Sum.inr.inj hz)).1.symm⟩ (S.restCrossing j).2
    · simp only [G, dif_neg h]
  have hGpair : ∀ x, G (U.arcs.pair x) = G x := by
    intro x
    by_cases hx : S.Inner x
    · obtain ⟨y, y', hy, rfl⟩ := hx
      rw [S.pair_eq y y' hy, hin, hin]
    · obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
      rw [← up_pair, hG, hG, arcPieceOf_pair]
  have hGrot : ∀ x, G (rotPerm _ _ _ x) = G x := by
    intro x
    by_cases hx : S.Inner x
    · obtain ⟨⟨c, p⟩, y', hy, rfl⟩ := hx
      rw [S.rotPerm_dart, hin, hin]
    · obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
      rcases z with q | ⟨i, p⟩
      · exact Fin.elim0 q
      cases i using Fin.cases with
      | zero =>
        show G (rotPerm _ _ _ (S.dart (endDart hL p))) = G (S.dart (endDart hL p))
        rw [show rotPerm _ _ _ (S.dart (endDart hL p)) = _ from S.rotPerm_dart _ _, hin, hin]
      | succ j =>
        exact (hG (rotPerm _ _ _ (Sum.inr ⟨j.succ, p⟩))).trans
          ((arcPieceOf_rotPerm _ _).trans (hG _).symm)
  have hin' : ∀ y, U.arcs.arcPieceOf (S.dart y) =
      U.arcs.arcPieceOf (S.dart (endDart hL ⟨0, hL.length_pos⟩)) := by
    intro y
    let H : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length → U.arcs.ArcPiece :=
      Sum.elim (fun q => U.arcs.arcPieceOf (S.dart (endDart hL q)))
        fun y => U.arcs.arcPieceOf (S.dart y)
    have hHpair : ∀ x, H (L.arcs.pair x) = H x := by
      rintro (q | y)
      · rw [pair_inl hL q]; rfl
      · rcases hy : L.arcs.pair (Sum.inr y) with q | y'
        · have := congrArg L.arcs.pair hy
          rw [L.arcs.pair_pair, pair_inl hL q] at this
          rw [Sum.inr_injective this]
          rfl
        · exact (congrArg U.arcs.arcPieceOf (S.pair_eq y y' hy)).symm.trans
            (U.arcs.arcPieceOf_pair _)
    have hHrot : ∀ x, H (rotPerm _ _ _ x) = H x := by
      rintro (q | ⟨c, p⟩)
      · set q₁ := (finRotate s₀.length).symm q
        have hreg : L.region (Sum.inr ⟨(endDart hL q₁).1, finRotate 4 (endDart hL q₁).2⟩) =
            L.region (Sum.inl q₁) := by
          have h := L.isRegions.2.1 (Sum.inl q₁)
          rw [pair_inl hL q₁] at h
          exact h
        obtain ⟨n, hn, -⟩ := S.exists_path hL hreg
        show U.arcs.arcPieceOf (S.dart (endDart hL q₁)) = U.arcs.arcPieceOf (S.dart (endDart hL q))
        rw [show finRotate _ q₁ = q from Equiv.apply_symm_apply _ _] at hn
        rw [← hn, ← U.arcs.arcPieceOf_eq_of_sameCycle (Equiv.Perm.sameCycle_pow_right.2
            (Equiv.Perm.SameCycle.refl _ _))]
        exact ((congrArg U.arcs.arcPieceOf (S.rotPerm_dart _ _)).symm.trans
          (U.arcs.arcPieceOf_rotPerm _)).symm
      · exact (congrArg U.arcs.arcPieceOf (S.rotPerm_dart c p)).symm.trans
          (U.arcs.arcPieceOf_rotPerm _)
    exact L.arcs.apply_eq_of_arcPieceOf_eq hHpair hHrot (x := Sum.inr y)
      (y := Sum.inl ⟨0, hL.length_pos⟩) (Subtype.ext (Finset.card_le_one.1 hL.numPieces_eq.le _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  show Finset.card _ = Finset.card _
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.ofBijective
    (fun P : (S.arcs hL).ArcPiece =>
      U.arcs.arcPieceOf (S.up hL (Function.surjInv (S.arcs hL).arcPieceOf_surjective P)))
    ⟨fun P Q h => ?_, fun P => ?_⟩)
  · have h' := U.arcs.apply_eq_of_arcPieceOf_eq hGpair hGrot h
    rw [hG, hG, Function.surjInv_eq (S.arcs hL).arcPieceOf_surjective,
      Function.surjInv_eq (S.arcs hL).arcPieceOf_surjective] at h'
    exact h'
  · obtain ⟨x, rfl⟩ := U.arcs.arcPieceOf_surjective P
    have key : ∀ z, U.arcs.arcPieceOf (S.up hL
        (Function.surjInv (S.arcs hL).arcPieceOf_surjective ((S.arcs hL).arcPieceOf z))) =
        U.arcs.arcPieceOf (S.up hL z) := by
      intro z
      refine (S.arcs hL).apply_eq_of_arcPieceOf_eq
        (G := fun z => U.arcs.arcPieceOf (S.up hL z)) (fun z => ?_) (fun z => ?_)
        (Function.surjInv_eq (S.arcs hL).arcPieceOf_surjective _)
      · rw [up_pair, arcPieceOf_pair]
      · rcases z with q | ⟨i, p⟩
        · exact Fin.elim0 q
        cases i using Fin.cases with
        | zero => exact (hin' _).trans (hin' _).symm
        | succ j => exact U.arcs.arcPieceOf_rotPerm (Sum.inr ⟨(S.restCrossing j).1, p⟩)
    by_cases hx : S.Inner x
    · obtain ⟨y, y', -, rfl⟩ := hx
      exact ⟨_, (key (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩)).trans (hin' y).symm⟩
    · obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
      exact ⟨_, key z⟩

theorem restCount_add : S.restCount + L.numCrossings = U.numCrossings := by
  classical
  have h := Fintype.card_subtype_compl fun c : Fin U.numCrossings => c ∈ Set.range S.crossing
  have h1 : Fintype.card {c : Fin U.numCrossings // c ∈ Set.range S.crossing} = L.numCrossings :=
    (Fintype.card_congr (Equiv.ofInjective _ S.crossing_injective).symm).trans (Fintype.card_fin _)
  have h2 := Fintype.card_subtype_le fun c : Fin U.numCrossings => c ∈ Set.range S.crossing
  rw [h1, Fintype.card_fin] at h h2
  have h3 : S.restCount = Fintype.card {c : Fin U.numCrossings // ¬ c ∈ Set.range S.crossing} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- The arcs outside can be drawn. -/
theorem isDrawable_arcs : (S.arcs hL).IsDrawable := by
  classical
  have hU := U.isRegions.1
  have hLd := L.isRegions.1
  have hLc := L.isRegions.2.2.2.2
  have e1 := two_mul_numCycles_pairPerm U.arcs
  have e2 := two_mul_numCycles_pairPerm L.arcs
  have e3 := two_mul_numCycles_pairPerm (S.arcs hL)
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at e1 e2
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_succ] at e3
  have h4 : ∀ j, (S.restStrings j).length = 4 := fun j => rfl
  simp only [Fin.cons_succ, Fin.cons_zero, h4, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, List.length_nil] at e3
  have hn := S.restCount_add
  have hF := S.numFaces_arcs hL
  have hP := S.numPieces_arcs hL
  have r1 := numCycles_rotPerm_of_zero (ι := Fin U.numCrossings) (ks := fun _ => 4) (k := 0) rfl
    fun _ => Nat.succ_pos 3
  have r2 := numCycles_rotPerm_of_pos (ι := Fin L.numCrossings) (ks := fun _ => 4)
    (k := s₀.length) hL.length_pos fun _ => Nat.succ_pos 3
  have r3 := numCycles_rotPerm_of_zero (ι := Fin (S.restCount + 1))
    (ks := fun i => (S.strings i).length) (k := ([] : List Bool).length) rfl
    fun i => S.length_strings_pos i hL
  simp only [Fintype.card_fin] at r1 r2 r3
  have hl := hL.loops_eq
  have hr := hL.regions_eq
  have hp := hL.numPieces_eq
  unfold IsDrawable at hU hLd ⊢
  rw [r3]
  rw [r2] at hLd
  simp only [List.length_nil] at e1 hU
  rw [r1] at hU
  omega

/-! ### The regions -/

/-- The number of regions outside. -/
abbrev cutRegions : ℕ := Fintype.card {r : Fin U.regions // r ≠ S.innerRegion}

/-- A region other than the inner one, outside. -/
def cutRegion (r : {r : Fin U.regions // r ≠ S.innerRegion}) : Fin S.cutRegions :=
  Fintype.equivFin _ r

/-- A region outside as a region of the diagram. -/
def oldRegion (a : Fin S.cutRegions) : Fin U.regions := ((Fintype.equivFin _).symm a).1

theorem oldRegion_cutRegion (r : {r : Fin U.regions // r ≠ S.innerRegion}) :
    S.oldRegion (S.cutRegion r) = r.1 :=
  congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply r)

theorem oldRegion_injective : Function.Injective S.oldRegion :=
  Subtype.val_injective.comp (Fintype.equivFin _).symm.injective

theorem oldRegion_ne (a : Fin S.cutRegions) : S.oldRegion a ≠ S.innerRegion :=
  ((Fintype.equivFin {r : Fin U.regions // r ≠ S.innerRegion}).symm a).2

/-- The regions at the base points. -/
def cutBase : Option (Fin (S.restCount + 1)) → Fin S.cutRegions
  | none => S.cutRegion ⟨U.base none, S.base_ne⟩
  | some i => S.cutRegion ⟨U.region (S.up hL (Sum.inr ⟨i, ⟨0, S.length_strings_pos i hL⟩⟩)),
      S.region_up_ne hL _⟩

/-- The regions at the marked points. -/
def endRegion (z : S.CutEnd) : Fin S.cutRegions :=
  S.cutRegion ⟨U.region (S.up hL z), S.region_up_ne hL z⟩

theorem oldRegion_endRegion (z : S.CutEnd) :
    S.oldRegion (S.endRegion hL z) = U.region (S.up hL z) :=
  S.oldRegion_cutRegion _

/-- The regions next to the closed curves. -/
def cutSides (l : Fin U.arcs.loops) : Sym2 (Fin S.cutRegions) :=
  (U.sides l).pmap (P := fun r => r ≠ S.innerRegion) (fun r hr => S.cutRegion ⟨r, hr⟩)
    fun r hr he => S.sides_ne l (show S.innerRegion ∈ U.sides l from he ▸ hr)

theorem map_oldRegion_cutSides (l : Fin U.arcs.loops) :
    (S.cutSides l).map S.oldRegion = U.sides l := by
  unfold cutSides
  have key : ∀ (e : Sym2 (Fin U.regions)) (h : ∀ r ∈ e, r ≠ S.innerRegion),
      (e.pmap (P := fun r => r ≠ S.innerRegion) (fun r hr => S.cutRegion ⟨r, hr⟩) h).map
        S.oldRegion = e := by
    refine Sym2.ind fun a b h => ?_
    rw [Sym2.pmap_pair, Sym2.map_mk, S.oldRegion_cutRegion, S.oldRegion_cutRegion]
  exact key _ _

theorem endRegion_cutStep (z : S.CutEnd) :
    S.endRegion hL (S.cutStep hL z) = S.endRegion hL z := by
  obtain ⟨n, -, hn, -⟩ := S.exists_pow_up hL z
  refine S.oldRegion_injective ?_
  rw [oldRegion_endRegion, oldRegion_endRegion, ← hn, region_pow]

/-- The regions outside the disks are those of the diagram but the inner one. -/
theorem isRegions_arcs : (S.arcs hL).IsRegions S.cutRegions (S.endRegion hL) (S.cutBase hL)
    S.cutSides := by
  classical
  refine ⟨S.isDrawable_arcs hL, fun z => S.endRegion_cutStep hL z, ⟨fun q => Fin.elim0 q,
    fun i p hp => ?_⟩, fun f hpair hsides a b => ?_, ?_⟩
  · obtain rfl : p = ⟨0, S.length_strings_pos i hL⟩ := Fin.ext hp
    rfl
  · -- the colour of the segments of the tangle's hole
    have hseg : ∀ p : Fin s₀.length, f (S.endRegion hL (Sum.inr ⟨0, p⟩)) =
        f (S.endRegion hL (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩)) := fun p =>
      apply_eq_of_apply_finRotate (fun p => f (S.endRegion hL (Sum.inr ⟨0, p⟩))) (fun p => by
        have h := S.endRegion_cutStep hL ((S.arcs hL).pair (Sum.inr ⟨0, p⟩))
        have hp' : S.cutStep hL ((S.arcs hL).pair (Sum.inr ⟨0, p⟩)) =
            Sum.inr ⟨0, finRotate _ p⟩ :=
          congrArg (rotPerm _ _ _) ((S.arcs hL).pair_pair (Sum.inr ⟨0, p⟩))
        rw [hp'] at h
        exact (congrArg f h).trans (hpair _)) p _
    set c₀ := f (S.endRegion hL (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩))
    let g : Fin U.regions → Bool := fun r =>
      if hr : r = S.innerRegion then c₀ else f (S.cutRegion ⟨r, hr⟩)
    have hg : ∀ a, g (S.oldRegion a) = f a := fun a => by
      simp only [g, dif_neg (S.oldRegion_ne a)]
      exact congrArg f (S.oldRegion_injective (S.oldRegion_cutRegion _))
    have hgin : ∀ y, g (U.region (S.dart y)) = c₀ := by
      intro y
      by_cases hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)
      · exact dif_pos (S.region_dart_of_inner hL hy)
      · obtain ⟨q, hq⟩ := not_forall_not.1 hy
        rw [S.region_dart_of_end hL hq.symm]
        exact (congrArg g (S.oldRegion_endRegion hL (Sum.inr ⟨0, finRotate _ q⟩)).symm).trans
          ((hg _).trans (hseg _))
    have key := U.isRegions.2.2.2.1 g (fun x => ?_) (fun l => ?_) (S.oldRegion a) (S.oldRegion b)
    · rwa [hg, hg] at key
    · by_cases hx : S.Inner x
      · obtain ⟨y, y', hy, rfl⟩ := hx
        rw [S.pair_eq y y' hy, hgin, hgin]
      · obtain ⟨z, rfl⟩ := S.exists_up_eq hL hx
        rw [← up_pair, ← oldRegion_endRegion, ← oldRegion_endRegion, hg, hg]
        exact hpair z
    · rw [← S.map_oldRegion_cutSides l, Sym2.map_map, funext (f := g ∘ S.oldRegion) (g := f) hg]
      exact hsides l
  · have hF := S.numFaces_arcs hL
    have hP := S.numPieces_arcs hL
    have hU := U.isRegions.2.2.2.2
    have hc : S.cutRegions = U.regions - 1 := by
      rw [cutRegions, Fintype.card_subtype_compl (fun r => r = S.innerRegion),
        Fintype.card_fin, Fintype.card_subtype_eq]
    have hpos : 0 < U.regions := Fin.pos S.innerRegion
    show _ + U.arcs.loops + 1 = _
    omega

/-- **The diagram outside a small disk around the tangle and the crossings outside it.** -/
def code : OrientedPlanarArcCode (Fin (S.restCount + 1)) S.strings [] :=
  .mk (.mk (S.arcs hL) S.cutRegions (S.endRegion hL) (S.cutBase hL) S.cutSides
    (S.isRegions_arcs hL))
    (fun l => S.cutRegion ⟨U.left l,
      fun h => S.sides_ne l (show S.innerRegion ∈ U.sides l from h ▸ U.left_mem l)⟩)
    (fun l => by
      show _ ∈ S.cutSides l
      have h := U.left_mem l
      rw [← S.map_oldRegion_cutSides l, Sym2.mem_map] at h
      obtain ⟨a, ha, he⟩ := h
      convert ha using 1
      exact S.oldRegion_injective ((S.oldRegion_cutRegion _).trans he.symm))
    fun z => by
      have hs : ∀ w, isStart S.strings [] w = U.start (S.up hL w) := by
        rintro (q | ⟨i, p⟩)
        · exact Fin.elim0 q
        cases i using Fin.cases with
        | zero =>
          show (!s₀.get p) = U.start (S.dart (endDart hL p))
          rw [S.start_eq, ← pair_inl hL p, L.start_pair]
          exact congrArg (!·) (L.start_outer p).symm
        | succ j =>
          exact isStart_dartString_eq (s := ([] : List Bool))
            (fun (_ : Fin 1) p => U.start (Sum.inr ⟨(S.restCrossing j).1, p⟩))
            (Sum.inr ⟨0, p⟩)
      show isStart S.strings [] ((S.arcs hL).pair z) = !isStart S.strings [] z
      rw [hs, hs, up_pair]
      exact U.start_pair _

end Subtangle

end OrientedTangleDiagram

end BarNatan

end
