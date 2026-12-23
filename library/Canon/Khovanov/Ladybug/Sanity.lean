/-
Tests for ladybug configurations and the ladybug matching.
-/
import Canon.Khovanov.Ladybug
import Canon.Khovanov.Basic
import Canon.Lemmas.Khovanov.LadybugBetween
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for ladybug configurations and the ladybug matching

Three diagrams are used.

* `overlap`: the Hopf diagram with one crossing changed, that is, two round circles of which one
  lies over the other.  Its state `00` is one circle met twice by each of the two surgery arcs,
  one arc inside and one outside: the basic ladybug configuration.
* `twist`: the trefoil diagram with one crossing changed, a diagram of the unknot with three
  crossings, in which ladybug configurations occur at states with one `1`-smoothing.
* `curls`: a diagram of the unknot with two curls whose state `00` is one circle with two
  surgery arcs that do not alternate.

The general tests concern planar codes: the symmetry of the configuration in its two crossings,
the numbers of circles of the four states of the square, the fact that the matching is a
bijection between the two circles through the crossings of one intermediate state and those of
the other, and the fact that the matching is the same whether the right pair is located from
the first crossing or from the second.

The configurations are also tested against the Khovanov differential, as in Lemma 5.7 of
Lipshitz and Sarkar: between two generators over opposite corners of a face of the cube there
are four generators when the face is a ladybug configuration, and at most two otherwise.  This
is computed on three diagrams and proved for every planar code.
-/

namespace KhovanovB

namespace LadybugSanity

/-- Two round circles, one lying over the other: the Hopf diagram with the crossing `0`
changed. -/
def overlap : Diagram.PD :=
  Diagram.Example.hopf.crossingChange (0 : Fin 2)

/-- A diagram of the unknot with three crossings: the trefoil diagram with the crossing `0`
changed. -/
def twist : Diagram.PD :=
  Diagram.Example.trefoilLeft.crossingChange (0 : Fin 3)

/-- A diagram of the unknot with two curls. -/
def curls : Diagram.PD :=
  Diagram.Example.twoCrossingUnknot.crossingChange (0 : Fin 2)

/-- Example. In the state `00` of two overlapping circles the two crossings form a ladybug
configuration. -/
theorem isLadybug_overlap (a b : overlap.Crossing) (hab : a < b) :
    IsLadybug overlap (fun _ => false) a b := by
  revert a b
  decide

/-- Value. The ladybug configurations of two overlapping circles: the two crossings, in either
order, at the state `00`; at the other states one of the crossings carries the
`1`-smoothing. -/
theorem isLadybug_overlap_iff (s : overlap.State) (a b : overlap.Crossing) :
    IsLadybug overlap s a b ↔ a ≠ b ∧ ∀ c, s c = false := by
  revert s a b
  decide +kernel

/-- Example. The mirror image of two overlapping circles has the same ladybug
configuration. -/
theorem isLadybug_mirror_overlap (a b : overlap.mirror.Crossing) (hab : a < b) :
    IsLadybug overlap.mirror (fun _ => false) a b := by
  revert a b
  decide

/-- Value. The ladybug configurations of the three-crossing diagram `twist`: the crossings `a`
and `b` form one at the state `s` exactly when one of them is the crossing `0` and `s` has the
`1`-smoothing at the third crossing only. -/
theorem isLadybug_twist_iff (s : twist.State) (a b : twist.Crossing) :
    IsLadybug twist s a b ↔
      a ≠ b ∧ (a.val = 0 ∨ b.val = 0) ∧ ∀ c, s c = decide (c ≠ a ∧ c ≠ b) := by
  revert s a b
  decide +kernel

/-- Non-example. The Hopf diagram has no ladybug configuration: the two crossings never lie on a
single circle while both carry the `0`-smoothing. -/
theorem not_isLadybug_hopf (s : Diagram.Example.hopf.State) (a b : Diagram.Example.hopf.Crossing) :
    ¬ IsLadybug Diagram.Example.hopf s a b := by
  revert s a b
  decide +kernel

/-- Non-example. In the state `00` of the diagram `curls` all darts lie on one circle, but the
two crossings do not form a ladybug configuration: the ends of the two surgery arcs do not
alternate along the circle. -/
theorem not_isLadybug_curls :
    (∀ d d' : curls.Dart, curls.dartCircle (fun _ => false) d = curls.dartCircle (fun _ => false) d') ∧
      ∀ a b : curls.Crossing, ¬ IsLadybug curls (fun _ => false) a b := by
  decide +kernel

/-- The number of the generators between two generators `x` and `y`: the enhanced states that
occur in the Khovanov differential of `x` and have `y` in their differential. -/
def between (D : Diagram.PD) (x y : EnhancedState D) : ℕ :=
  (Finset.univ.filter fun m : EnhancedState D =>
    differentialCoeff D m x ≠ 0 ∧ differentialCoeff D y m ≠ 0).card

/-- Value. For two overlapping circles there are four generators between the generator of the
state `00` with the label `1` and the generator of the state `11` with the label `x`: two over
each of the states `10` and `01`. -/
theorem between_overlap :
    between overlap ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => true⟩ = 4 := by
  decide +kernel

/-- Value. On the diagram `curls`, whose two surgery arcs do not alternate, some pair of
generators over the states `00` and `11` has exactly two generators between its members. -/
theorem between_curls :
    ∃ x y : EnhancedState curls, (∀ c, x.state c = false) ∧ (∀ c, y.state c = true) ∧
      between curls x y = 2 := by
  decide +kernel

/-- Property. On each of the diagrams `overlap`, `curls` and the Hopf diagram, let the
generators `x` and `y` lie over opposite corners of the face of the cube spanned by the crossings
`a` and `b`.  Then there are no, two or four generators between them.  There are four exactly
when there is one and the two crossings form a ladybug configuration, and in that case the
circle through the crossings carries the label `1` in `x` and the label `x` in `y`. -/
theorem between_eq_four_iff :
    ∀ D ∈ [overlap, curls, Diagram.Example.hopf], ∀ (x y : EnhancedState D) (a b : D.Crossing),
      a ≠ b → x.state a = false → x.state b = false →
      y.state = Function.update (Function.update x.state a true) b true →
      (between D x y = 0 ∨ between D x y = 2 ∨ between D x y = 4) ∧
        (between D x y = 4 ↔ between D x y ≠ 0 ∧ IsLadybug D x.state a b) ∧
        (between D x y = 4 → x.label (D.dartCircle x.state (a, 0)) = false ∧
          y.label (D.dartCircle y.state (a, 0)) = true) := by
  unfold between
  decide +kernel

/-- Property (Lemma 5.7 of Lipshitz and Sarkar). On a planar code, let the generators `x` and `y`
lie over opposite corners of the face of the cube spanned by the crossings `a` and `b`.  Then
there are no, two or four generators between them, and there are four exactly when there is one
and the two crossings form a ladybug configuration. -/
theorem between_eq_four_iff_of_isPlanar {D : Diagram.PD} (hD : D.IsPlanar)
    (x y : EnhancedState D) (a b : D.Crossing) (hab : a ≠ b) (hxa : x.state a = false)
    (hxb : x.state b = false)
    (hy : y.state = Function.update (Function.update x.state a true) b true) :
    (between D x y = 0 ∨ between D x y = 2 ∨ between D x y = 4) ∧
      (between D x y = 4 ↔ between D x y ≠ 0 ∧ IsLadybug D x.state a b) :=
  LadybugBetween.card_between hD x y a b hab hxa hxb hy

/-- Non-example. A crossing does not form a ladybug configuration with itself. -/
theorem not_isLadybug_self (D : Diagram.PD) (s : D.State) (a : D.Crossing) :
    ¬ IsLadybug D s a a :=
  fun h => h.1 rfl

/-- Property. For a planar code a ladybug configuration is symmetric in its two crossings. -/
theorem isLadybug_symm {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) : IsLadybug D s b a :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun i j => (h.2.2.2.1 j i).symm,
    LadybugFace.ne_swap hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

/-- Property. In a ladybug configuration of a planar code the surgery along either arc cuts the
circle in two, and the surgery along both arcs gives back as many circles as before. -/
theorem card_circle_of_isLadybug {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) :
    Fintype.card (D.Circle (Function.update s a true)) = Fintype.card (D.Circle s) + 1 ∧
      Fintype.card (D.Circle (Function.update s b true)) = Fintype.card (D.Circle s) + 1 ∧
      Fintype.card (D.Circle (Function.update (Function.update s a true) b true)) =
        Fintype.card (D.Circle s) := by
  have h' := isLadybug_symm hD h
  have k := LadybugFace.card_circle hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have k' := LadybugFace.card_circle hD h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2
  exact ⟨k.1, k'.1, k.2⟩

/-- Value. The ladybug matching of two overlapping circles `a < b`: after the surgery at `a` the
circle through the dart `(a, 0)` is matched with the circle that passes through the dart `(b, 1)`
after the surgery at `b`. -/
theorem ladybugMatched_overlap_pair (a b : overlap.Crossing) (hab : a < b) :
    LadybugMatched overlap (fun _ => false) a b (overlap.dartCircle _ (a, 0))
      (overlap.dartCircle _ (b, 1)) := by
  revert a b
  decide

/-- Value. The whole ladybug matching of two overlapping circles `a < b`, read on the darts at
the two crossings: the circle through the dart `(a, i)` after the surgery at `a` is matched with
the circle through the dart `(b, j)` after the surgery at `b` exactly when `i` is `0` or `1` and
`j` is `1` or `2`, or neither holds. -/
theorem ladybugMatched_overlap (a b : overlap.Crossing) (hab : a < b) (i j : ZMod 4) :
    LadybugMatched overlap (fun _ => false) a b (overlap.dartCircle _ (a, i))
        (overlap.dartCircle _ (b, j)) ↔
      ((i = 0 ∨ i = 1) ↔ (j = 1 ∨ j = 2)) := by
  revert a b i j
  decide +kernel

/-- Property. For a planar code the matching does not depend on the crossing from which the
right pair is located: the circles matched at a ladybug configuration of `a` and `b` are the
circles matched at the same configuration read as one of `b` and `a`. -/
theorem ladybugMatched_symm {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatched D s a b Z₁ Z₂ ↔ LadybugMatched D s b a Z₂ Z₁ :=
  LadybugFace.matched_symm hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 Z₁ Z₂

/-- Property. A circle is matched with at most one circle. -/
theorem ladybugMatched_right_unique {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) {Z₁ : D.Circle (Function.update s a true)}
    {Z₂ Z₂' : D.Circle (Function.update s b true)} (h₁ : LadybugMatched D s a b Z₁ Z₂)
    (h₂ : LadybugMatched D s a b Z₁ Z₂') : Z₂ = Z₂' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h₁
  obtain ⟨j, hj, e, rfl⟩ := h₂
  rw [LadybugFace.right_inj_fst hD h.2.1 h.2.2.2.1 hi hj e]

/-- Property. At most one circle is matched with a given circle. -/
theorem ladybugMatched_left_unique {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) {Z₁ Z₁' : D.Circle (Function.update s a true)}
    {Z₂ : D.Circle (Function.update s b true)} (h₁ : LadybugMatched D s a b Z₁ Z₂)
    (h₂ : LadybugMatched D s a b Z₁' Z₂) : Z₁ = Z₁' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h₁
  obtain ⟨j, hj, rfl, e⟩ := h₂
  rw [LadybugFace.right_inj_snd hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hi hj e]

/-- Property. After the surgery at the first crossing, each circle through that crossing is
matched with a circle. -/
theorem exists_ladybugMatched_fst {D : Diagram.PD} {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) (i : ZMod 4) :
    ∃ Z₂, LadybugMatched D s a b (D.dartCircle (Function.update s a true) (a, i)) Z₂ := by
  obtain ⟨j, hj, e⟩ := LadybugFace.exists_right_fst h.2.1 i
  exact ⟨_, j, hj, e, rfl⟩

/-- Property. After the surgery at the second crossing, each circle through that crossing is
matched with a circle. -/
theorem exists_ladybugMatched_snd {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) (j : ZMod 4) :
    ∃ Z₁, LadybugMatched D s a b Z₁ (D.dartCircle (Function.update s b true) (b, j)) := by
  obtain ⟨r, hr, e⟩ :=
    LadybugFace.exists_right_snd hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 j
  exact ⟨_, r, hr, rfl, e⟩

/-- Property. Matched circles pass through the two crossings. -/
theorem through_of_ladybugMatched {D : Diagram.PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) {Z₁ : D.Circle (Function.update s a true)}
    {Z₂ : D.Circle (Function.update s b true)} (hm : LadybugMatched D s a b Z₁ Z₂) :
    (∃ i, Z₁ = D.dartCircle (Function.update s a true) (a, i)) ∧
      ∃ j, Z₂ = D.dartCircle (Function.update s b true) (b, j) := by
  obtain ⟨i, -, rfl, rfl⟩ := hm
  exact ⟨⟨i, rfl⟩, LadybugFace.through_snd hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i⟩

end LadybugSanity

end KhovanovB
