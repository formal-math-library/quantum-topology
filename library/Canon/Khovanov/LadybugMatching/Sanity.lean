/-
Tests for the ladybug matching as a bijection between the circles of the two surgeries.
-/
import Canon.Khovanov.LadybugMatching
import Canon.Khovanov.LadybugLeft
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.LadybugBijection
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.Khovanov.LadybugLeft

/-!
# Tests for the ladybug matching as a bijection

* Link: `IsLadybugMatching` is the relation `KhovanovB.LadybugMatched` of the same library, read
  along a bijection of the circles of a ladybug configuration.
* The surgery along either arc of a ladybug configuration of a diagram leaves exactly two
  circles, there are two bijections between the two pairs of circles, and exactly one of them is
  the ladybug matching.
* The matching does not depend on the order of the two arcs: the matching read from the second
  arc to the first is the inverse bijection.
* The other bijection is the one that the left pair gives: a bijection is the ladybug matching
  exactly when it sends no circle to its partner under `KhovanovB.LadybugMatchedLeft`.
* Values: for two overlapping round circles the matching is listed on the circles through the
  darts of the two crossings, and the bijection that exchanges the images is not the matching.
* Nothing is a ladybug matching where there is no ladybug configuration: the Hopf link diagram
  has none.
-/

namespace KhovanovB

namespace IsLadybugMatchingSanity

open Diagram

/-- Two round circles, one lying over the other: the Hopf link diagram with the crossing `0`
changed.  Its two crossings form a ladybug configuration at the state `00`. -/
abbrev overlap : PD :=
  Example.hopf.crossingChange (0 : Fin 2)

/-- The standard diagram of the Hopf link, with two crossings. -/
abbrev hopf : PD :=
  Example.hopf

/-- Link. A bijection is the ladybug matching exactly when the two crossings form a ladybug
configuration and every circle is related to its image by `KhovanovB.LadybugMatched`. -/
theorem isLadybugMatching_iff (D : PD) (s : D.State) (a b : D.Crossing)
    (e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) :
    IsLadybugMatching D s a b e ↔
      IsLadybug D s a b ∧ ∀ Z, LadybugMatched D s a b Z.1 (e Z).1 :=
  Iff.rfl

/-- Property. The surgery along the first arc of a ladybug configuration of a diagram leaves
exactly two circles through its crossing: the circles `Z₁₁` and `Z₁₂` of the source. -/
theorem card_circles_fst {D : PD} {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) :
    Nat.card {Z : D.Circle (Function.update s a true) //
      ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} = 2 :=
  LadybugFace.card_through (LadybugFace.split_fst D.isPlanar h.2.1 h.2.2.2.1)

/-- Property. The surgery along the second arc of a ladybug configuration of a diagram
leaves exactly two circles through its crossing: the circles `Z₂₁` and `Z₂₂` of the source. -/
theorem card_circles_snd {D : PD} {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) :
    Nat.card {Z : D.Circle (Function.update s b true) //
      ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)} = 2 :=
  LadybugFace.card_through
    (LadybugFace.split_fst D.isPlanar h.2.2.1 fun i j => (h.2.2.2.1 j i).symm)

/-- Property. A ladybug configuration of a diagram has exactly one ladybug matching. -/
theorem existsUnique_isLadybugMatching {D : PD} {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) : ∃! e, IsLadybugMatching D s a b e := by
  obtain ⟨e, he, hu⟩ :=
    LadybugFace.existsUnique_equiv_matched D.isPlanar h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact ⟨e, ⟨h, he⟩, fun e' he' => hu e' he'.2⟩

/-- Property. Of the two bijections between the two pairs of circles of a ladybug configuration
of a diagram, one is the ladybug matching and the other is not. -/
theorem card_equiv_and_card_isLadybugMatching {D : PD} {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) :
    Nat.card ({Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) = 2 ∧
      Nat.card {e // IsLadybugMatching D s a b e} = 1 := by
  constructor
  · have h1 := card_circles_fst h
    have h2 := card_circles_snd h
    have : Finite {Z : D.Circle (Function.update s a true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} :=
      Nat.finite_of_card_ne_zero (by rw [h1]; decide)
    have : Finite {Z : D.Circle (Function.update s b true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)} :=
      Nat.finite_of_card_ne_zero (by rw [h2]; decide)
    have e := Finite.equivFinOfCardEq h1
    have e' := Finite.equivFinOfCardEq h2
    rw [Nat.card_congr (Equiv.equivCongr e e'), Nat.card_eq_fintype_card, Fintype.card_equiv
      (Equiv.refl _)]
    decide
  · obtain ⟨e, he, hu⟩ := existsUnique_isLadybugMatching h
    have : Unique {e // IsLadybugMatching D s a b e} :=
      ⟨⟨⟨e, he⟩⟩, fun x => Subtype.ext (hu x.1 x.2)⟩
    exact Nat.card_unique

/-- Property. The matching does not depend on the order of the two arcs: read from the second
arc to the first, the ladybug matching is the inverse bijection. -/
theorem isLadybugMatching_symm {D : PD} {s : D.State} {a b : D.Crossing}
    {e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}}
    (he : IsLadybugMatching D s a b e) : IsLadybugMatching D s b a e.symm := by
  obtain ⟨h, hm⟩ := he
  refine ⟨⟨h.1.symm, h.2.2.1, h.2.1, fun i j => (h.2.2.2.1 j i).symm,
    LadybugFace.ne_swap D.isPlanar h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩, fun W => ?_⟩
  have k := hm (e.symm W)
  rw [Equiv.apply_symm_apply] at k
  exact (LadybugFace.matched_symm D.isPlanar h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 _ _).1 k

/-- Property. The other bijection is that of the left pair: at a ladybug configuration of a
diagram a bijection is the ladybug matching exactly when it sends no circle to the circle
that contains the same arc of the left pair. -/
theorem isLadybugMatching_iff_not_ladybugMatchedLeft {D : PD} {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b)
    (e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) :
    IsLadybugMatching D s a b e ↔ ∀ Z, ¬ LadybugMatchedLeft D s a b Z.1 (e Z).1 := by
  have key : ∀ Z, LadybugMatchedLeft D s a b Z.1 (e Z).1 ↔ ¬ LadybugMatched D s a b Z.1 (e Z).1 :=
    fun Z => (LadybugFace.left_iff_not_right D.isPlanar h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 _ _).trans
      ⟨fun k => k.2.2, fun k => ⟨Z.2, (e Z).2, k⟩⟩
  constructor
  · exact fun he Z hl => (key Z).1 hl (he.2 Z)
  · exact fun he => ⟨h, fun Z => by_contra fun k => he Z ((key Z).2 k)⟩

/-- Example. The two crossings `a < b` of two overlapping round circles form a ladybug
configuration at the state `00`. -/
theorem isLadybug_overlap (a b : overlap.Crossing) (hab : a < b) :
    IsLadybug overlap (fun _ => false) a b := by
  revert a b
  decide

/-- Example. Two overlapping round circles have a ladybug matching at the state `00`, and only
one. -/
theorem existsUnique_isLadybugMatching_overlap (a b : overlap.Crossing) (hab : a < b) :
    ∃! e, IsLadybugMatching overlap (fun _ => false) a b e :=
  existsUnique_isLadybugMatching (isLadybug_overlap a b hab)

/-- Value. The ladybug matching of two overlapping round circles, with crossings `a < b`: the
circle through the dart `(a, 0)` after the surgery at `a` goes to the circle through the dart
`(b, 1)` after the surgery at `b`, and the circle through the dart `(a, 2)` goes to the circle
through the dart `(b, 0)`. -/
theorem isLadybugMatching_overlap_apply (a b : overlap.Crossing) (hab : a < b)
    (e : {Z : overlap.Circle (Function.update (fun _ => false) a true) //
          ∃ i : ZMod 4, Z = overlap.dartCircle (Function.update (fun _ => false) a true) (a, i)} ≃
        {Z : overlap.Circle (Function.update (fun _ => false) b true) //
          ∃ i : ZMod 4, Z = overlap.dartCircle (Function.update (fun _ => false) b true) (b, i)})
    (he : IsLadybugMatching overlap (fun _ => false) a b e) :
    (e ⟨overlap.dartCircle _ (a, 0), 0, rfl⟩).1 = overlap.dartCircle _ (b, 1) ∧
      (e ⟨overlap.dartCircle _ (a, 2), 2, rfl⟩).1 = overlap.dartCircle _ (b, 0) := by
  have key : ∀ a b : overlap.Crossing, a < b → ∀ j : ZMod 4,
      (LadybugMatched overlap (fun _ => false) a b (overlap.dartCircle _ (a, 0))
          (overlap.dartCircle _ (b, j)) →
        overlap.dartCircle (Function.update (fun _ => false) b true) (b, j) =
          overlap.dartCircle _ (b, 1)) ∧
      (LadybugMatched overlap (fun _ => false) a b (overlap.dartCircle _ (a, 2))
          (overlap.dartCircle _ (b, j)) →
        overlap.dartCircle (Function.update (fun _ => false) b true) (b, j) =
          overlap.dartCircle _ (b, 0)) := by
    decide +kernel
  constructor
  · have k := he.2 ⟨overlap.dartCircle _ (a, 0), 0, rfl⟩
    obtain ⟨j, hj⟩ := (e ⟨overlap.dartCircle _ (a, 0), 0, rfl⟩).2
    rw [hj] at k ⊢
    exact (key a b hab j).1 k
  · have k := he.2 ⟨overlap.dartCircle _ (a, 2), 2, rfl⟩
    obtain ⟨j, hj⟩ := (e ⟨overlap.dartCircle _ (a, 2), 2, rfl⟩).2
    rw [hj] at k ⊢
    exact (key a b hab j).2 k

/-- Non-example. For two overlapping round circles, a bijection that sends the circle through
the dart `(a, 0)` to the circle through the dart `(b, 0)` is not the ladybug matching: it is the
bijection of the left pair. -/
theorem not_isLadybugMatching_overlap_of_apply (a b : overlap.Crossing) (hab : a < b)
    (e : {Z : overlap.Circle (Function.update (fun _ => false) a true) //
          ∃ i : ZMod 4, Z = overlap.dartCircle (Function.update (fun _ => false) a true) (a, i)} ≃
        {Z : overlap.Circle (Function.update (fun _ => false) b true) //
          ∃ i : ZMod 4, Z = overlap.dartCircle (Function.update (fun _ => false) b true) (b, i)})
    (h0 : (e ⟨overlap.dartCircle _ (a, 0), 0, rfl⟩).1 = overlap.dartCircle _ (b, 0)) :
    ¬ IsLadybugMatching overlap (fun _ => false) a b e := by
  intro he
  have k := (isLadybugMatching_overlap_apply a b hab e he).1
  rw [h0] at k
  have key : ∀ a b : overlap.Crossing, a < b →
      overlap.dartCircle (Function.update (fun _ => false) b true) (b, 0) ≠
        overlap.dartCircle _ (b, 1) := by
    decide
  exact key a b hab k

/-- Non-example. Without a ladybug configuration there is no ladybug matching. -/
theorem not_isLadybugMatching_of_not_isLadybug {D : PD} {s : D.State} {a b : D.Crossing}
    (h : ¬ IsLadybug D s a b)
    (e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) :
    ¬ IsLadybugMatching D s a b e :=
  fun he => h he.1

/-- Non-example. The Hopf link diagram has no ladybug configuration, in any state, and so no
ladybug matching: the surgeries at its two crossings both join two circles, or both cut one. -/
theorem not_isLadybugMatching_hopf (s : hopf.State) (a b : hopf.Crossing)
    (e : {Z : hopf.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = hopf.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : hopf.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = hopf.dartCircle (Function.update s b true) (b, i)}) :
    ¬ IsLadybugMatching hopf s a b e := by
  refine not_isLadybugMatching_of_not_isLadybug ?_ e
  revert s a b
  decide

end IsLadybugMatchingSanity

end KhovanovB
