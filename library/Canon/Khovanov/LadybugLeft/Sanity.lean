/-
Tests for the left pair of a ladybug configuration and the Khovanov functor made with it.
-/
import Canon.Khovanov.LadybugLeft
import Canon.Khovanov.BurnsideFunctor
import Canon.Khovanov.BurnsideFunctor.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.OverlapCurlCode
import Canon.Lemmas.Diagram.OverlapCurlTurnedCode
import Canon.Lemmas.Khovanov.LadybugLeft
import Canon.Lemmas.Khovanov.BurnsideExistsLeft
import Canon.Lemmas.Khovanov.BurnsideDegree
import Canon.Lemmas.Khovanov.SpectrumTurnOver

/-!
# Tests for the left pair and its Khovanov functor

Two diagrams with ladybug configurations are used.

* `overlap`: two round circles of which one lies over the other, the Hopf link diagram with one
  crossing changed.  Its state `00` is one circle met twice by each of the two surgery arcs.
* `curl`: the same two circles with a curl on one of them, a third crossing whose `0`-smoothing
  cuts off a small circle.  The small circle hangs on one of the four arcs into which the ends of
  the two surgery arcs cut the circle of the state `000`, and so tells these arcs apart.

The matching of the left pair is computed on `overlap`, where it is the bijection that the right
pair does not give, and the same is proved for every ladybug configuration of a planar code:
the left pair matches exactly the circles through the two crossings that the ladybug matching
`KhovanovB.LadybugMatched` does not match.  Its arcs leave the first crossing along the
overcrossing strand, it is a bijection, and it is the same located from either crossing.

The Khovanov functor made with the left pair is compared with `KhovanovB.IsBurnsideFunctor`.

* On a diagram without ladybug configurations the two properties are the same; the values at
  the vertices and on the edges of the two diagrams of the unknot with one crossing are listed.
* Every planar code has a functor with the property, in every set of quantum gradings.
* On the two-dimensional faces the composition bijections are determined by the matching of the
  left pair; for `overlap` the rule is read off on the labels.
* The bijections from the values of a functor to the generators are not part of the functor, so
  that the rule on `overlap` speaks of some such bijections.  On `overlap` a functor has one
  property exactly when it has the other: exchanging the two circles of one state between the
  ends of the ladybug face changes the bijections and turns one matching into the other.  On
  `curl`, in the quantum grading `0`, the numbers of neighbours along the edges tell the
  generators over each vertex apart, the bijections are unique, and no functor has both
  properties: there the choice of the pair changes the functor.
* Turning a diagram over exchanges the two pairs.  The diagram `curlTurned` is `curl` seen from
  the other side of the plane; it has the same circles, generators and differential, its left
  pair is the right pair of `curl`, and its Khovanov functors made with the left pair are the
  Khovanov functors of `curl` made with the right pair.
* The same holds for every diagram `D` and the code `D.turnOver` of `D` seen from the other side
  of the sphere: the matching of the left pair of `D` is the ladybug matching of `D.turnOver`,
  and the Khovanov functors of `D` made with the left pair are the Khovanov functors of
  `D.turnOver`.
-/

namespace KhovanovB

namespace LadybugLeftSanity

open CategoryTheory Diagram

/-- Two round circles, one lying over the other: the Hopf link diagram with the crossing `0`
changed.  Its two crossings form a ladybug configuration at the state `00`. -/
abbrev overlap : PD :=
  Example.hopf.crossingChange (0 : Fin 2)

/-- Two round circles, one lying over the other, with a curl on one of them: the crossings `0`
and `1` are those of `overlap`, the crossing `2` is the curl, and its `0`-smoothing cuts off a
small circle. -/
abbrev curl : PD :=
  { numCrossings := 3
    edge := Example.overlapCurlEdge
    edge_edge := Example.overlapCurlEdge_edge
    edge_ne := Example.overlapCurlEdge_ne
    isOver := PD.overOfOdd fun c => decide (c = 1)
    isOver_rot := PD.overOfOdd_rot _
    loops := 0 }

/-- An orientation of the diagram `curl`.  The crossings `1` and `2` are positive and the
crossing `0` is negative, so that the quantum grading of a generator is its degree. -/
abbrev curlOrientation : curl.Orientation :=
  ⟨Example.outOf fun c => if c.1 = 0 then 1 else if c.1 = 1 then 3 else 0, by decide, by decide,
    fun i => i.elim0⟩

/-- The generators over the state `s` with quantum grading in `J`, for the tests. -/
abbrev Gen (D : PD) (o : D.Orientation) (J : Set ℤ) (s : D.State) : Type :=
  {l : D.Circle s → Bool //
    (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J}

/-! ### The matching of the left pair -/

/-- Example. In the state `00` of two overlapping circles with crossings `a < b`, the left pair
matches the circle through the dart `(a, 0)` after the surgery at `a` with the circle through
the dart `(b, 0)` after the surgery at `b`. -/
theorem ladybugMatchedLeft_overlap_pair (a b : overlap.Crossing) (hab : a < b) :
    LadybugMatchedLeft overlap (fun _ => false) a b (overlap.dartCircle _ (a, 0))
      (overlap.dartCircle _ (b, 0)) := by
  revert a b
  decide

/-- Non-example. The left pair does not match the circle through the dart `(a, 0)` with the
circle through the dart `(b, 1)`: these two are matched by the right pair. -/
theorem not_ladybugMatchedLeft_overlap_pair (a b : overlap.Crossing) (hab : a < b) :
    ¬ LadybugMatchedLeft overlap (fun _ => false) a b (overlap.dartCircle _ (a, 0))
      (overlap.dartCircle _ (b, 1)) := by
  revert a b
  decide

/-- Value. The whole matching of the left pair of two overlapping circles `a < b`, read on the
darts at the two crossings: the circle through the dart `(a, i)` after the surgery at `a` is
matched with the circle through the dart `(b, j)` after the surgery at `b` exactly when one of
the two conditions, `i` is `0` or `1`, and `j` is `1` or `2`, holds and the other fails.  The
ladybug matching of the right pair matches them exactly when both hold or both fail.  The
answer is the same when the pair is located from the crossing `b`. -/
theorem ladybugMatchedLeft_overlap (a b : overlap.Crossing) (hab : a < b) (i j : ZMod 4) :
    (LadybugMatchedLeft overlap (fun _ => false) a b (overlap.dartCircle _ (a, i))
        (overlap.dartCircle _ (b, j)) ↔
      ¬ ((i = 0 ∨ i = 1) ↔ (j = 1 ∨ j = 2))) ∧
    (LadybugMatchedLeft overlap (fun _ => false) b a (overlap.dartCircle _ (b, j))
        (overlap.dartCircle _ (a, i)) ↔
      ¬ ((i = 0 ∨ i = 1) ↔ (j = 1 ∨ j = 2))) := by
  revert a b i j
  decide +kernel

/-- Value. The curl does not change the matching: in the state `000` of the diagram `curl` the
left pair of the crossings `0` and `1` matches the same circles through the crossings as for two
overlapping circles, and it matches the small circle of the curl, which passes through the dart
`(2, 1)`, with no circle. -/
theorem ladybugMatchedLeft_curl (i j : ZMod 4) :
    (LadybugMatchedLeft curl (fun _ => false) ⟨0, by decide⟩ ⟨1, by decide⟩
        (curl.dartCircle _ (⟨0, by decide⟩, i)) (curl.dartCircle _ (⟨1, by decide⟩, j)) ↔
      ¬ ((i = 0 ∨ i = 1) ↔ (j = 1 ∨ j = 2))) ∧
    ∀ Z₂, ¬ LadybugMatchedLeft curl (fun _ => false) ⟨0, by decide⟩ ⟨1, by decide⟩
      (curl.dartCircle _ (⟨2, by decide⟩, 1)) Z₂ := by
  revert i j
  decide +kernel

/-- Property. The arcs of the left pair leave the first crossing along its overcrossing strand:
at a crossing `a` with the `0`-smoothing, two circles are matched by the left pair exactly when
one dart of the overcrossing strand of `a` lies on both.  For the right pair it is a dart of the
undercrossing strand. -/
theorem ladybugMatchedLeft_iff_exists_isOver (D : PD) {s : D.State} {a : D.Crossing}
    (hsa : s a = false) (b : D.Crossing) (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatchedLeft D s a b Z₁ Z₂ ↔
      ∃ i : ZMod 4, D.isOver (a, i) = true ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, i) := by
  have key : ∀ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ↔ D.isOver (a, i) = true := by
    intro i
    rw [LadybugFace.smooth_eq_pred_iff, hsa]
    cases D.isOver (a, i) <;> simp
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (key i).1 hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (key i).2 hi, h⟩

/-- Property. The two pairs give the two bijections: at a ladybug configuration of a planar
code, the left pair matches exactly those circles through the first crossing after the surgery
there and through the second crossing after the surgery there that the ladybug matching of the
right pair does not match. -/
theorem ladybugMatchedLeft_iff_not_ladybugMatched {D : PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatchedLeft D s a b Z₁ Z₂ ↔
      (∃ i : ZMod 4, Z₁ = D.dartCircle (Function.update s a true) (a, i)) ∧
        (∃ j : ZMod 4, Z₂ = D.dartCircle (Function.update s b true) (b, j)) ∧
        ¬ LadybugMatched D s a b Z₁ Z₂ :=
  LadybugFace.left_iff_not_right hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 Z₁ Z₂

/-- Property. For a planar code the matching does not depend on the crossing from which the
left pair is located: the circles matched at a ladybug configuration of `a` and `b` are the
circles matched at the same configuration read as one of `b` and `a`. -/
theorem ladybugMatchedLeft_symm {D : PD} (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatchedLeft D s a b Z₁ Z₂ ↔ LadybugMatchedLeft D s b a Z₂ Z₁ :=
  LadybugFace.left_symm hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 Z₁ Z₂

/-- Property. A circle is matched with at most one circle. -/
theorem ladybugMatchedLeft_right_unique {D : PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) {Z₁ : D.Circle (Function.update s a true)}
    {Z₂ Z₂' : D.Circle (Function.update s b true)} (h₁ : LadybugMatchedLeft D s a b Z₁ Z₂)
    (h₂ : LadybugMatchedLeft D s a b Z₁ Z₂') : Z₂ = Z₂' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h₁
  obtain ⟨j, hj, e, rfl⟩ := h₂
  rw [LadybugFace.left_inj_fst hD h.2.1 h.2.2.2.1 hi hj e]

/-- Property. At most one circle is matched with a given circle. -/
theorem ladybugMatchedLeft_left_unique {D : PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) {Z₁ Z₁' : D.Circle (Function.update s a true)}
    {Z₂ : D.Circle (Function.update s b true)} (h₁ : LadybugMatchedLeft D s a b Z₁ Z₂)
    (h₂ : LadybugMatchedLeft D s a b Z₁' Z₂) : Z₁ = Z₁' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h₁
  obtain ⟨j, hj, rfl, e⟩ := h₂
  rw [LadybugFace.left_inj_snd hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hi hj e]

/-- Property. After the surgery at the first crossing, each circle through that crossing is
matched with a circle. -/
theorem exists_ladybugMatchedLeft_fst {D : PD} {s : D.State} {a b : D.Crossing}
    (h : IsLadybug D s a b) (i : ZMod 4) :
    ∃ Z₂, LadybugMatchedLeft D s a b (D.dartCircle (Function.update s a true) (a, i)) Z₂ := by
  obtain ⟨j, hj, e⟩ := LadybugFace.exists_left_fst h.2.1 i
  exact ⟨_, j, hj, e, rfl⟩

/-- Property. After the surgery at the second crossing, each circle through that crossing is
matched with a circle. -/
theorem exists_ladybugMatchedLeft_snd {D : PD} (hD : D.IsPlanar) {s : D.State}
    {a b : D.Crossing} (h : IsLadybug D s a b) (j : ZMod 4) :
    ∃ Z₁, LadybugMatchedLeft D s a b Z₁ (D.dartCircle (Function.update s b true) (b, j)) := by
  obtain ⟨r, hr, e⟩ :=
    LadybugFace.exists_left_snd hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 j
  exact ⟨_, r, hr, rfl, e⟩

/-! ### The Khovanov functor made with the left pair -/

/-- Property. On a diagram without ladybug configurations no pair is chosen, and the Khovanov
functors made with the left pair are the Khovanov functors. -/
theorem isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug {D : PD}
    (hD : ∀ (s : D.State) (a b : D.Crossing), ¬ IsLadybug D s a b) (o : D.Orientation)
    (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctorLeft D o J F ↔ IsBurnsideFunctor D o J F := by
  constructor
  · rintro ⟨e, he, -⟩
    exact ⟨e, he, fun s a b hl => absurd hl (hD s a b)⟩
  · rintro ⟨e, he, -⟩
    exact ⟨e, he, fun s a b hl => absurd hl (hD s a b)⟩

/-- Example. A planar diagram has a Khovanov functor made with the left pair in every set of
quantum gradings: the functor of the cube of labellings whose quantum grading lies in the set,
with the matching of the left pair on the ladybug faces. -/
theorem exists_isBurnsideFunctorLeft_of_isPlanar {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (J : Set ℤ) : ∃ F, IsBurnsideFunctorLeft D o J F := by
  obtain ⟨F, e, he, hf⟩ := exists_cubeFunctorLeft_of_isPlanar hD
    (fun s l => (EnhancedState.mk s l).qDegree +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J)
    (fun s c l l' _ hl h0 => by
      have hq := (incidence_ne_zero hD h0).2
      rw [hq]
      exact hl)
  exact ⟨F, e, he, hf⟩

/-- Example. The diagram of the left-handed trefoil, with any orientation, has a Khovanov
functor made with the left pair in every set of quantum gradings. -/
theorem exists_isBurnsideFunctorLeft_trefoilLeft (o : Example.trefoilLeft.Orientation)
    (J : Set ℤ) : ∃ F, IsBurnsideFunctorLeft Example.trefoilLeft o J F :=
  exists_isBurnsideFunctorLeft_of_isPlanar (by decide) o J

/-- Example. The diagram of two overlapping circles has a ladybug configuration at the state
`00`; with any orientation it has a Khovanov functor made with the left pair in all quantum
gradings. -/
theorem exists_isBurnsideFunctorLeft_overlap (o : overlap.Orientation) :
    ∃ F, IsBurnsideFunctorLeft overlap o Set.univ F :=
  exists_isBurnsideFunctorLeft_of_isPlanar (by decide) o Set.univ

/-- Value. A Khovanov functor made with the left pair of the diagram of the unknot with one
negative crossing has, at the vertices `0` and `1` of the cube, `0` and `1` elements in the
quantum grading `1`, then `1` and `2` elements in the quantum grading `-1`, then `1` and `1`
elements in the quantum grading `-3`, and none in the quantum grading `3`. -/
theorem card_obj_kinkNeg
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsBurnsideFunctorLeft Example.kinkNeg Example.kinkNegOrientation {1} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsBurnsideFunctorLeft Example.kinkNeg Example.kinkNegOrientation {-1} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 2) ∧
      (IsBurnsideFunctorLeft Example.kinkNeg Example.kinkNegOrientation {-3} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsBurnsideFunctorLeft Example.kinkNeg Example.kinkNegOrientation {3} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) := by
  have hD : ∀ (s : Example.kinkNeg.State) (a b : Example.kinkNeg.Crossing),
      ¬ IsLadybug Example.kinkNeg s a b := by decide
  have key := BurnsideFunctorSanity.card_obj_kinkNeg F
  exact ⟨fun h => key.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.2.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.2.2
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h)⟩

/-- Value. A Khovanov functor made with the left pair of the diagram of the unknot with one
positive crossing has, at the vertices `0` and `1` of the cube, `1` and `1` elements in the
quantum grading `3`, then `2` and `1` elements in the quantum grading `1`, then `1` and `0`
elements in the quantum grading `-1`, and none in the quantum grading `-3`. -/
theorem card_obj_kink
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {3} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {1} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 2 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {-1} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) ∧
      (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {-3} F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) := by
  have hD : ∀ (s : Example.kink.State) (a b : Example.kink.Crossing),
      ¬ IsLadybug Example.kink s a b := by decide
  have key := BurnsideFunctorSanity.card_obj_kink F
  exact ⟨fun h => key.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.2.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.2.2
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h)⟩

/-- Value. For the diagram of the unknot with one positive crossing, where the edge of the cube
merges two circles into one, the correspondence of the edge has one element in the quantum
grading `3`, for the entry `1 ⊗ 1` to `1` of the multiplication, two elements in the quantum
grading `1`, for `1 ⊗ x` and `x ⊗ 1` to `x`, and none in the quantum grading `-1`, where
`x ⊗ x` goes to `0`. -/
theorem card_map_kink_of_grading
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0})
    (s : Example.kink.State) (c : Example.kink.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kink.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {3} F →
        Nat.card (F.map f).carrier = 1) ∧
      (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {1} F →
        Nat.card (F.map f).carrier = 2) ∧
      (IsBurnsideFunctorLeft Example.kink Example.kinkOrientation {-1} F →
        Nat.card (F.map f).carrier = 0) := by
  have hD : ∀ (s : Example.kink.State) (a b : Example.kink.Crossing),
      ¬ IsLadybug Example.kink s a b := by decide
  have key := BurnsideFunctorSanity.card_map_kink_of_grading F s c hc f
  exact ⟨fun h => key.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.1
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h),
    fun h => key.2.2
      ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ F).1 h)⟩

/-- Non-example. For the diagram of the unknot with one positive crossing, the functor that has
all generators at the vertices and no elements between different vertices is not a Khovanov
functor made with the left pair: the Khovanov differential of this diagram does not vanish. -/
theorem not_isBurnsideFunctorLeft_discrete_kink :
    ¬ IsBurnsideFunctorLeft Example.kink Example.kinkOrientation Set.univ
      (CubeChains.discreteFunctor (Gen Example.kink Example.kinkOrientation Set.univ)) := by
  have hD : ∀ (s : Example.kink.State) (a b : Example.kink.Crossing),
      ¬ IsLadybug Example.kink s a b := by decide
  intro h
  exact BurnsideFunctorSanity.not_isBurnsideFunctor_discrete_kink
    ((isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD _ _ _).1 h)

/-- Value. In all quantum gradings the value of a Khovanov functor made with the left pair at a
vertex consists of all Khovanov generators over the vertex: for a state with `k` circles it has
`2 ^ k` elements. -/
theorem card_obj_univ {D : PD} {o : D.Orientation}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctorLeft D o Set.univ F) (s : D.State) :
    Nat.card (F.obj ⟨⟨s⟩⟩).carrier = 2 ^ Fintype.card (D.Circle s) := by
  obtain ⟨e, -, -⟩ := h
  rw [Nat.card_congr ((e s).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- Property. For a Khovanov functor of a planar diagram made with the left pair and two
crossings `a ≠ b` with the `0`-smoothing in the state `s`, a composable pair through the vertex
`s + a` and a composable pair through the vertex `s + b` are identified by the two composition
bijections exactly when they have the same source and the same target and, in case the crossings
form a ladybug configuration, their middle generators carry equal labels on the circles that the
left pair matches.  So the listed values determine the composition bijections on all
two-dimensional faces. -/
theorem exists_equiv_mapComp_eq_iff {D : PD} (hD : D.IsPlanar) {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctorLeft D o J F) :
    ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ Gen D o J s,
      ∀ (s : D.State) (a b : D.Crossing), a ≠ b → s a = false → s b = false →
        ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
          (f₂ : (⟨⟨Function.update s a true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
          (g₂ : (⟨⟨Function.update s b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
          (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
            (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 ∧
              (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 ∧
              (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
                (e _ ((F.map f₁).target p.1.2)).1 Z₁ =
                  (e _ ((F.map g₁).target q.1.2)).1 Z₂) := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, fun s a b hab hsa hsb f₁ f₂ g₁ g₂ p q =>
    mapComp_eq_iff_of_clauses_left hD he hf hab hsa hsb f₁ f₂ g₁ g₂ p q⟩

/-- The state `00` of two overlapping circles. -/
abbrev s₀ : overlap.State := fun _ => false

/-- The crossing `0` of two overlapping circles. -/
abbrev a₀ : overlap.Crossing := ⟨0, by decide⟩

/-- The crossing `1` of two overlapping circles. -/
abbrev b₀ : overlap.Crossing := ⟨1, by decide⟩

/-- Value. The matching of the left pair in a Khovanov functor of two overlapping circles made
with it, in all quantum gradings.  There are bijections `e` to the generators for which a
composable pair through the vertex `10` and a composable pair through the vertex `01` with the
same source and the same target are identified by the composition bijections exactly when their
middle generators carry the same label on the circles through the dart `(0, 0)`, which lies on
the overcrossing strand, and exactly when they carry different labels on the circles through the
dart `(0, 1)`.  For the Khovanov functor of the right pair the two darts change places.  There
are pairs that are identified, and pairs with the same source and the same target that are
not. -/
theorem mapComp_eq_iff_overlap (o : overlap.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsBurnsideFunctorLeft overlap o Set.univ F)
    (f₁ : (⟨⟨Function.update (Function.update s₀ a₀ true) b₀ true⟩⟩ :
      LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨Function.update s₀ a₀ true⟩⟩)
    (f₂ : (⟨⟨Function.update s₀ a₀ true⟩⟩ :
      LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨Function.update (Function.update s₀ a₀ true) b₀ true⟩⟩ :
      LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨Function.update s₀ b₀ true⟩⟩)
    (g₂ : (⟨⟨Function.update s₀ b₀ true⟩⟩ :
      LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩) :
    ∃ e : ∀ s : overlap.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ Gen overlap o Set.univ s,
      (∀ (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 →
        (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 →
        ((F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
            (e _ ((F.map f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 0)) =
              (e _ ((F.map g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 0))) ∧
          ((F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
            (e _ ((F.map f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 1)) ≠
              (e _ ((F.map g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 1)))) ∧
      (∃ (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q) ∧
      ∃ (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 ∧
          (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 ∧
          (F.mapComp f₁ f₂).toEquiv p ≠ (F.mapComp g₁ g₂).toEquiv q := by
  obtain ⟨e, he, hf⟩ := h
  have hD : overlap.IsPlanar := by decide
  have hab : a₀ ≠ b₀ := by decide
  have hlady : IsLadybug overlap s₀ a₀ b₀ := by decide
  have hu : Function.update (Function.update s₀ a₀ true) b₀ true =
      Function.update (Function.update s₀ b₀ true) a₀ true := by decide
  have key0 : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (ly' : overlap.Circle (Function.update s₀ b₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update s₀ b₀ true, ly'⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ b₀ true, ly'⟩ ≠ 0 →
      ((∀ Z₁ Z₂, LadybugMatchedLeft overlap s₀ a₀ b₀ Z₁ Z₂ → ly Z₁ = ly' Z₂) ↔
        ly (overlap.dartCircle _ (a₀, 0)) = ly' (overlap.dartCircle _ (a₀, 0))) := by
    decide +kernel
  have key1 : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (ly' : overlap.Circle (Function.update s₀ b₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update s₀ b₀ true, ly'⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ b₀ true, ly'⟩ ≠ 0 →
      ((∀ Z₁ Z₂, LadybugMatchedLeft overlap s₀ a₀ b₀ Z₁ Z₂ → ly Z₁ = ly' Z₂) ↔
        ly (overlap.dartCircle _ (a₀, 1)) ≠ ly' (overlap.dartCircle _ (a₀, 1))) := by
    decide +kernel
  have hiff : ∀ (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
      (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 →
      (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 →
      ((F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
          (e _ ((F.map f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 0)) =
            (e _ ((F.map g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 0))) ∧
        ((F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
          (e _ ((F.map f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 1)) ≠
            (e _ ((F.map g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 1))) := by
    intro p q hs ht
    have i1 := incidence_ne_zero_of_edges he (show s₀ a₀ = false from rfl) rfl f₂ p.1.1
    have i2 := incidence_ne_zero_of_edges he
      (show Function.update s₀ a₀ true b₀ = false by decide) rfl f₁ p.1.2
    have j1 := incidence_ne_zero_of_edges he (show s₀ b₀ = false from rfl) rfl g₂ q.1.1
    have j2 := incidence_ne_zero_of_edges he
      (show Function.update s₀ b₀ true a₀ = false by decide) hu g₁ q.1.2
    rw [← p.2] at i1
    rw [← q.2, ← ht] at j1
    rw [← hs] at j2
    have k0 := key0 _ _ _ _ i1 i2 j1 j2
    have k1 := key1 _ _ _ _ i1 i2 j1 j2
    rw [mapComp_eq_iff_of_clauses_left hD he hf hab rfl rfl f₁ f₂ g₁ g₂ p q]
    exact ⟨⟨fun h3 => k0.1 (h3.2.2 hlady), fun h4 => ⟨hs, ht, fun _ => k0.2 h4⟩⟩,
      ⟨fun h3 => k1.1 (h3.2.2 hlady), fun h4 => ⟨hs, ht, fun _ => k1.2 h4⟩⟩⟩
  -- two middle generators, over `10` and over `01`, with different labels at the dart `(0, 0)`
  obtain ⟨m, m', hm1, hm2, hm3, hm4, hmm⟩ :
      ∃ (m : overlap.Circle (Function.update s₀ a₀ true) → Bool)
        (m' : overlap.Circle (Function.update s₀ b₀ true) → Bool),
        differentialCoeff overlap ⟨Function.update s₀ a₀ true, m⟩ ⟨s₀, fun _ => false⟩ ≠ 0 ∧
        differentialCoeff overlap
          ⟨Function.update (Function.update s₀ a₀ true) b₀ true, fun _ => true⟩
          ⟨Function.update s₀ a₀ true, m⟩ ≠ 0 ∧
        differentialCoeff overlap ⟨Function.update s₀ b₀ true, m'⟩ ⟨s₀, fun _ => false⟩ ≠ 0 ∧
        differentialCoeff overlap
          ⟨Function.update (Function.update s₀ a₀ true) b₀ true, fun _ => true⟩
          ⟨Function.update s₀ b₀ true, m'⟩ ≠ 0 ∧
        m (overlap.dartCircle _ (a₀, 0)) ≠ m' (overlap.dartCircle _ (a₀, 0)) := by
    decide +kernel
  obtain ⟨X, hX⟩ : ∃ X, (e (Function.update (Function.update s₀ a₀ true) b₀ true) X).1 =
      fun _ => true := ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, (e (Function.update s₀ a₀ true) Y).1 = m :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', (e (Function.update s₀ b₀ true) Y').1 = m' :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, (e s₀ Z).1 = fun _ => false :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  have c1 := he (Function.update s₀ a₀ true) b₀ (by decide) f₁ X Y
  rw [hX, hY, if_neg hm2] at c1
  obtain ⟨⟨t₁, ht₁⟩⟩ := (Nat.card_pos_iff.1 (c1 ▸ Nat.one_pos)).1
  have c2 := he s₀ a₀ rfl f₂ Y Z
  rw [hY, hZ, if_neg hm1] at c2
  obtain ⟨⟨t₂, ht₂⟩⟩ := (Nat.card_pos_iff.1 (c2 ▸ Nat.one_pos)).1
  have c3 := card_fibre_of_edges he (show Function.update s₀ b₀ true a₀ = false by decide) hu
    g₁ X Y'
  rw [hX, hY', if_neg (show incidence overlap _ _ ≠ 0 from hm4)] at c3
  obtain ⟨⟨u₁, hu₁⟩⟩ := (Nat.card_pos_iff.1 (c3 ▸ Nat.one_pos)).1
  have c4 := he s₀ b₀ rfl g₂ Y' Z
  rw [hY', hZ, if_neg hm3] at c4
  obtain ⟨⟨u₂, hu₂⟩⟩ := (Nat.card_pos_iff.1 (c4 ▸ Nat.one_pos)).1
  let p : (F.map f₁ ≫ F.map f₂).carrier := ⟨(t₂, t₁), ht₁.2.trans ht₂.1.symm⟩
  let q' : (F.map g₁ ≫ F.map g₂).carrier := ⟨(u₂, u₁), hu₁.2.trans hu₂.1.symm⟩
  refine ⟨e, hiff, ⟨p, (F.mapComp g₁ g₂).toEquiv.symm ((F.mapComp f₁ f₂).toEquiv p),
    (Equiv.apply_symm_apply _ _).symm⟩, p, q', ht₁.1.trans hu₁.1.symm, ht₂.2.trans hu₂.2.symm,
    fun hpq => ?_⟩
  have h1 := ((hiff p q' (ht₁.1.trans hu₁.1.symm) (ht₂.2.trans hu₂.2.symm)).1).1 hpq
  have hp : (F.map f₁).target p.1.2 = Y := ht₁.2
  have hq : (F.map g₁).target q'.1.2 = Y' := hu₁.2
  rw [hp, hq, hY, hY'] at h1
  exact hmm h1

/-- The permutation of the circles of a state of `overlap` that exchanges the circles through
the darts `0` and `3` of the crossing `0`.  These two darts lie on one circle, except in the
state in which the crossing `0` alone has the `1`-smoothing: there they lie on the two circles
of the state. -/
def overlapSwap (s : overlap.State) : Equiv.Perm (overlap.Circle s) :=
  Equiv.swap (overlap.dartCircle s (⟨0, by decide⟩, 0)) (overlap.dartCircle s (⟨0, by decide⟩, 3))

/-- Property. For two overlapping circles the two pairs differ by a symmetry: exchanging the two
circles of the state in which the crossing `0` alone has the `1`-smoothing turns the matching of
the left pair into the ladybug matching of the right pair. -/
theorem ladybugMatchedLeft_overlap_iff_ladybugMatched_overlapSwap :
    ∀ (s : overlap.State) (a b : overlap.Crossing), IsLadybug overlap s a b →
      ∀ Z₁ Z₂, LadybugMatchedLeft overlap s a b Z₁ Z₂ ↔
        LadybugMatched overlap s a b (overlapSwap _ Z₁) (overlapSwap _ Z₂) := by
  decide +kernel

/-- The exchange `overlapSwap` of circles keeps the quantum degree of a generator. -/
theorem qDegree_overlapSwap :
    ∀ (s : overlap.State) (l : overlap.Circle s → Bool),
      (EnhancedState.mk s (l ∘ overlapSwap s)).qDegree = (EnhancedState.mk s l).qDegree := by
  decide +kernel

/-- The exchange `overlapSwap` of circles keeps the coefficients of the Khovanov differential:
the two circles that it exchanges are the two circles of a splitting, and they are merged
again along the other edge. -/
theorem differentialCoeff_overlapSwap :
    ∀ (s : overlap.State) (c : overlap.Crossing) (l : overlap.Circle s → Bool)
      (l' : overlap.Circle (Function.update s c true) → Bool),
      differentialCoeff overlap ⟨Function.update s c true, l' ∘ overlapSwap _⟩
          ⟨s, l ∘ overlapSwap s⟩ =
        differentialCoeff overlap ⟨Function.update s c true, l'⟩ ⟨s, l⟩ := by
  decide +kernel

/-- The bijection of the generators of `overlap` over a state, with quantum grading in `J`, that
relabels the circles by `overlapSwap`. -/
def overlapSwapGen (o : overlap.Orientation) (J : Set ℤ) (s : overlap.State) :
    Gen overlap o J s ≃ Gen overlap o J s where
  toFun l := ⟨l.1 ∘ overlapSwap s, by
    have h := l.2
    rwa [← qDegree_overlapSwap s l.1] at h⟩
  invFun l := ⟨l.1 ∘ overlapSwap s, by
    have h := l.2
    rwa [← qDegree_overlapSwap s l.1] at h⟩
  left_inv l := Subtype.ext (funext fun Z => by simp [overlapSwap])
  right_inv l := Subtype.ext (funext fun Z => by simp [overlapSwap])

/-- Property. For two overlapping circles the choice of the pair does not change the functors:
a functor on the cube is a Khovanov functor made with the left pair exactly when it is a
Khovanov functor made with the right pair, in every set of quantum gradings.  The bijections to
the generators are not the same for the two: they differ by the exchange of the two circles of
one of the two states between the ends of the ladybug face. -/
theorem isBurnsideFunctorLeft_overlap_iff (o : overlap.Orientation) (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctorLeft overlap o J F ↔ IsBurnsideFunctor overlap o J F := by
  constructor
  · rintro ⟨e, he, hf⟩
    refine ⟨fun s => (e s).trans (overlapSwapGen o J s), ?_, ?_⟩
    · intro s c hc f x y
      rw [he s c hc f x y]
      change _ = if differentialCoeff overlap ⟨_, (e _ x).1 ∘ overlapSwap _⟩
        ⟨s, (e s y).1 ∘ overlapSwap s⟩ = 0 then 0 else 1
      rw [differentialCoeff_overlapSwap]
    · intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
      have hZ' : LadybugMatchedLeft overlap s a b (overlapSwap _ Z₁) (overlapSwap _ Z₂) := by
        rw [ladybugMatchedLeft_overlap_iff_ladybugMatched_overlapSwap s a b hl]
        simpa [overlapSwap] using hZ
      exact hf s a b hl f₁ f₂ g₁ g₂ p q hpq _ _ hZ'
  · rintro ⟨e, he, hf⟩
    refine ⟨fun s => (e s).trans (overlapSwapGen o J s), ?_, ?_⟩
    · intro s c hc f x y
      rw [he s c hc f x y]
      change _ = if differentialCoeff overlap ⟨_, (e _ x).1 ∘ overlapSwap _⟩
        ⟨s, (e s y).1 ∘ overlapSwap s⟩ = 0 then 0 else 1
      rw [differentialCoeff_overlapSwap]
    · intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
      exact hf s a b hl f₁ f₂ g₁ g₂ p q hpq _ _
        ((ladybugMatchedLeft_overlap_iff_ladybugMatched_overlapSwap s a b hl Z₁ Z₂).1 hZ)

/-- The state `000` of the diagram `curl`. -/
abbrev t₀ : curl.State := fun _ => false

/-- The crossing `0` of the diagram `curl`. -/
abbrev c₀ : curl.Crossing := ⟨0, by decide⟩

/-- The crossing `1` of the diagram `curl`. -/
abbrev c₁ : curl.Crossing := ⟨1, by decide⟩

/-- In the quantum grading `0` of the diagram `curl`, two generators over one state are equal as
soon as, for each crossing with the `0`-smoothing, they occur in the Khovanov differential of
equally many generators over the state changed at that crossing. -/
theorem eq_of_card_incidence_ne_zero_eq_curl :
    ∀ (s : curl.State) (l l' : curl.Circle s → Bool),
      (EnhancedState.mk s l).qDegree = 0 → (EnhancedState.mk s l').qDegree = 0 →
      (∀ c : curl.Crossing, s c = false →
        (Finset.univ.filter fun l₁ : curl.Circle (Function.update s c true) → Bool =>
            incidence curl ⟨s, l⟩ ⟨Function.update s c true, l₁⟩ ≠ 0).card =
          (Finset.univ.filter fun l₁ : curl.Circle (Function.update s c true) → Bool =>
            incidence curl ⟨s, l'⟩ ⟨Function.update s c true, l₁⟩ ≠ 0).card) →
      l = l' := by
  decide +kernel

/-- Non-example. The choice of the pair changes the functor: for the diagram `curl`, in the
quantum grading `0`, no functor is at once a Khovanov functor, made with the right pair, and a
Khovanov functor made with the left pair.  In this grading the numbers of neighbours along the
edges tell the generators over each vertex apart, so that the bijections to the generators are
unique, and on the ladybug face of the crossings `0` and `1` the two pairs ask for different
identifications. -/
theorem not_isBurnsideFunctor_and_isBurnsideFunctorLeft_curl
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube curl.numCrossings))
      Burnside.FiniteSet.{0}) :
    ¬ (IsBurnsideFunctor curl curlOrientation {0} F ∧
      IsBurnsideFunctorLeft curl curlOrientation {0} F) := by
  rintro ⟨⟨e, he, hf⟩, ⟨e', he', hf'⟩⟩
  have hD : curl.IsPlanar := by decide
  have hp : (Finset.univ.filter fun c => curl.sign curlOrientation c = 1).card = 2 := by decide
  have hn : (Finset.univ.filter fun c => curl.sign curlOrientation c = -1).card = 1 := by
    decide
  have hmem : ∀ (s : curl.State) (l : curl.Circle s → Bool),
      (EnhancedState.mk s l).qDegree +
          (Finset.univ.filter fun c => curl.sign curlOrientation c = 1).card -
          2 * (Finset.univ.filter fun c => curl.sign curlOrientation c = -1).card ∈
        ({0} : Set ℤ) ↔ (EnhancedState.mk s l).qDegree = 0 := by
    intro s l
    rw [Set.mem_singleton_iff, hp, hn]
    constructor <;> intro h <;> push_cast at h ⊢ <;> omega
  -- the two families of bijections give the same generators
  have hee : ∀ (s : curl.State) (x : (F.obj ⟨⟨s⟩⟩).carrier), (e' s x).1 = (e s x).1 := by
    intro s x
    refine eq_of_card_incidence_ne_zero_eq_curl s _ _ ((hmem s _).1 (e' s x).2)
      ((hmem s _).1 (e s x).2) fun c hc => ?_
    exact card_incidence_ne_zero_eq_of_edges
      (fun s c l l' _ hl h0 => by
        have hq := (incidence_ne_zero hD h0).2
        rw [hq]
        exact hl)
      he' he hc (BurnsideFunctorSanity.edgeHom s c hc) x
  have hlady : IsLadybug curl t₀ c₀ c₁ := by decide
  -- the generators `x ⊗ x` over `110`, a generator over `100` with the label `1` on one of the
  -- two circles through the crossing `0` only, and the generator over `000` with the label `x`
  -- on the small circle only, joined by the differential
  obtain ⟨lz, hlz⟩ : ∃ lz : curl.Circle t₀ → Bool,
      lz = fun Z => decide (Z = curl.dartCircle t₀ (⟨2, by decide⟩, 1)) := ⟨_, rfl⟩
  obtain ⟨ly, hly⟩ : ∃ ly : curl.Circle (Function.update t₀ c₀ true) → Bool,
      ly = fun Z => decide (Z ≠ curl.dartCircle (Function.update t₀ c₀ true) (c₀, 0)) := ⟨_, rfl⟩
  obtain ⟨lx, hlx⟩ :
      ∃ lx : curl.Circle (Function.update (Function.update t₀ c₀ true) c₁ true) → Bool,
        lx = fun _ => true := ⟨_, rfl⟩
  have hz : (EnhancedState.mk t₀ lz).qDegree = 0 := by
    subst hlz
    decide +kernel
  have hy : (EnhancedState.mk (Function.update t₀ c₀ true) ly).qDegree = 0 := by
    subst hly
    decide +kernel
  have hx : (EnhancedState.mk (Function.update (Function.update t₀ c₀ true) c₁ true)
      lx).qDegree = 0 := by
    subst hlx
    decide +kernel
  have h1 : differentialCoeff curl ⟨Function.update t₀ c₀ true, ly⟩ ⟨t₀, lz⟩ ≠ 0 := by
    subst hlz hly
    decide +kernel
  have h2 : differentialCoeff curl ⟨Function.update (Function.update t₀ c₀ true) c₁ true, lx⟩
      ⟨Function.update t₀ c₀ true, ly⟩ ≠ 0 := by
    subst hly hlx
    decide +kernel
  have hno : ∀ ly' : curl.Circle (Function.update t₀ c₁ true) → Bool,
      ¬ ((∀ Z₁ Z₂, LadybugMatched curl t₀ c₀ c₁ Z₁ Z₂ → ly Z₁ = ly' Z₂) ∧
        ∀ Z₁ Z₂, LadybugMatchedLeft curl t₀ c₀ c₁ Z₁ Z₂ → ly Z₁ = ly' Z₂) := by
    subst hly
    decide +kernel
  obtain ⟨X, hX⟩ : ∃ X, (e (Function.update (Function.update t₀ c₀ true) c₁ true) X).1 = lx :=
    ⟨(e _).symm ⟨lx, (hmem _ _).2 hx⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, (e (Function.update t₀ c₀ true) Y).1 = ly :=
    ⟨(e _).symm ⟨ly, (hmem _ _).2 hy⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, (e t₀ Z).1 = lz :=
    ⟨(e _).symm ⟨lz, (hmem _ _).2 hz⟩, by rw [Equiv.apply_symm_apply]⟩
  -- the four edges of the face
  let f₁ := BurnsideFunctorSanity.edgeHom (Function.update t₀ c₀ true) c₁ (by decide)
  let f₂ := BurnsideFunctorSanity.edgeHom t₀ c₀ rfl
  let g₁ : (⟨⟨Function.update (Function.update t₀ c₀ true) c₁ true⟩⟩ :
      LocallyDiscrete (Burnside.Cube curl.numCrossings)) ⟶ ⟨⟨Function.update t₀ c₁ true⟩⟩ :=
    (show (⟨Function.update (Function.update t₀ c₀ true) c₁ true⟩ :
        Burnside.Cube curl.numCrossings) ⟶ ⟨Function.update t₀ c₁ true⟩ from ⟨⟨fun i => by
      change Function.update t₀ c₁ true i ≤ Function.update (Function.update t₀ c₀ true) c₁ true i
      revert i
      decide⟩⟩).toLoc
  let g₂ := BurnsideFunctorSanity.edgeHom t₀ c₁ rfl
  -- one element of each edge through the vertex `100`
  have k1 := he (Function.update t₀ c₀ true) c₁ (by decide) f₁ X Y
  rw [hX, hY, if_neg h2] at k1
  obtain ⟨⟨t₁, ht₁⟩⟩ := (Nat.card_pos_iff.1 (k1 ▸ Nat.one_pos)).1
  have k2 := he t₀ c₀ rfl f₂ Y Z
  rw [hY, hZ, if_neg h1] at k2
  obtain ⟨⟨t₂, ht₂⟩⟩ := (Nat.card_pos_iff.1 (k2 ▸ Nat.one_pos)).1
  -- the pair through `100` and the pair through `010` identified with it
  let p : (F.map f₁ ≫ F.map f₂).carrier := ⟨(t₂, t₁), ht₁.2.trans ht₂.1.symm⟩
  let q : (F.map g₁ ≫ F.map g₂).carrier :=
    (F.mapComp g₁ g₂).toEquiv.symm ((F.mapComp f₁ f₂).toEquiv p)
  have r := hf t₀ c₀ c₁ hlady f₁ f₂ g₁ g₂ p q (Equiv.apply_symm_apply _ _).symm
  have r' := hf' t₀ c₀ c₁ hlady f₁ f₂ g₁ g₂ p q (Equiv.apply_symm_apply _ _).symm
  have hpY : (F.map f₁).target p.1.2 = Y := ht₁.2
  rw [hpY, hY] at r
  rw [hpY, hee, hee, hY] at r'
  exact hno _ ⟨r, r'⟩

/-- Example. The diagram `curl` has, in the quantum grading `0`, a Khovanov functor made with
the left pair, and it is not a Khovanov functor made with the right pair. -/
theorem exists_isBurnsideFunctorLeft_and_not_isBurnsideFunctor_curl :
    ∃ F, IsBurnsideFunctorLeft curl curlOrientation {0} F ∧
      ¬ IsBurnsideFunctor curl curlOrientation {0} F := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctorLeft_of_isPlanar (D := curl) (by decide)
    curlOrientation {0}
  exact ⟨F, hF, fun h => not_isBurnsideFunctor_and_isBurnsideFunctorLeft_curl F ⟨h, hF⟩⟩

/-! ### The diagram seen from the other side of the plane -/

/-- The diagram `curl` seen from the other side of the plane: the four ends at each crossing are
met in the opposite cyclic order, the end `i` being the former end `-i`, and over and under are
exchanged.  It is a diagram of the same link, turned over by a half-turn about a line of the
plane, with the same crossings in the same order. -/
abbrev curlTurned : PD :=
  { numCrossings := 3
    edge := Example.overlapCurlTurnedEdge
    edge_edge := Example.overlapCurlTurnedEdge_edge
    edge_ne := Example.overlapCurlTurnedEdge_ne
    isOver := PD.overOfOdd fun c => !decide (c = 1)
    isOver_rot := PD.overOfOdd_rot _
    loops := 0 }

/-- The orientation `curlOrientation` of the diagram `curl`, seen from the other side of the
plane. -/
abbrev curlTurnedOrientation : curlTurned.Orientation :=
  ⟨fun d => curlOrientation.out (d.1, -d.2), by decide, by decide, fun i => i.elim0⟩

/-- The circle of a state of `curl` that a circle of the same state of `curlTurned` is: the
circle through the same ends of the crossings. -/
def turnCircle (s : curl.State) : curlTurned.Circle s → curl.Circle s
  | Sum.inl d => curl.dartCircle s (d.1.1, -d.1.2)
  | Sum.inr l => l.elim0

/-- The circle of a state of `curlTurned` that a circle of the same state of `curl` is. -/
def turnCircleInv (s : curl.State) : curl.Circle s → curlTurned.Circle s
  | Sum.inl d => curlTurned.dartCircle s (d.1.1, -d.1.2)
  | Sum.inr l => l.elim0

/-- Example. The diagram `curl` seen from the other side is a planar code, and where `curl` has
an overcrossing strand it has an undercrossing strand. -/
theorem curlTurned_isPlanar_and_isOver :
    curlTurned.IsPlanar ∧ ∀ d : curl.Dart, curlTurned.isOver d = !curl.isOver (d.1, -d.2) := by
  decide

/-- The two diagrams have the same circles in every state: a circle of `curlTurned` through the
end `i` of a crossing is the circle of `curl` through its end `-i`, and the two maps between the
sets of circles are inverse to each other. -/
theorem turnCircle_dartCircle :
    (∀ (s : curl.State) (d : curl.Dart),
        turnCircle s (curlTurned.dartCircle s d) = curl.dartCircle s (d.1, -d.2)) ∧
      (∀ (s : curl.State) (Z : curlTurned.Circle s), turnCircleInv s (turnCircle s Z) = Z) ∧
      ∀ (s : curl.State) (Z : curl.Circle s), turnCircle s (turnCircleInv s Z) = Z := by
  decide +kernel

/-- Property. Seen from the other side of the plane, the left pair is the right pair: in every
state of the diagram `curl`, and for all crossings `a` and `b`, two circles of the diagram seen
from the other side are matched by the left pair exactly when the same two circles of `curl` are
matched by the ladybug matching, which is made with the right pair. -/
theorem ladybugMatchedLeft_curlTurned_iff :
    ∀ (s : curl.State) (a b : curl.Crossing) (Z₁ : curlTurned.Circle (Function.update s a true))
      (Z₂ : curlTurned.Circle (Function.update s b true)),
      LadybugMatchedLeft curlTurned s a b Z₁ Z₂ ↔
        LadybugMatched curl s a b (turnCircle _ Z₁) (turnCircle _ Z₂) := by
  decide +kernel

/-- The two diagrams have the same ladybug configurations. -/
theorem isLadybug_curlTurned_iff :
    ∀ (s : curl.State) (a b : curl.Crossing),
      IsLadybug curlTurned s a b ↔ IsLadybug curl s a b := by
  decide +kernel

/-- The two diagrams have the same Khovanov generators with the same quantum degrees. -/
theorem qDegree_turnCircle :
    ∀ (s : curl.State) (l : curl.Circle s → Bool),
      (EnhancedState.mk (D := curlTurned) s (l ∘ turnCircle s)).qDegree =
        (EnhancedState.mk (D := curl) s l).qDegree := by
  decide +kernel

/-- The two diagrams have the same Khovanov differential. -/
theorem differentialCoeff_turnCircle :
    ∀ (s : curl.State) (c : curl.Crossing) (l : curl.Circle s → Bool)
      (l' : curl.Circle (Function.update s c true) → Bool),
      differentialCoeff curlTurned ⟨Function.update s c true, l' ∘ turnCircle _⟩
          ⟨s, l ∘ turnCircle s⟩ =
        differentialCoeff curl ⟨Function.update s c true, l'⟩ ⟨s, l⟩ := by
  decide +kernel

/-- The two oriented diagrams have the same numbers of positive and of negative crossings. -/
theorem card_sign_curlTurned :
    (Finset.univ.filter fun c => curlTurned.sign curlTurnedOrientation c = 1).card =
        (Finset.univ.filter fun c => curl.sign curlOrientation c = 1).card ∧
      (Finset.univ.filter fun c => curlTurned.sign curlTurnedOrientation c = -1).card =
        (Finset.univ.filter fun c => curl.sign curlOrientation c = -1).card := by
  decide

/-- The bijection from the generators of `curl` over a state, with quantum grading in `J`, to
those of `curlTurned`: a labelling of the circles is carried along `turnCircle`. -/
def turnGen (J : Set ℤ) (s : curl.State) :
    Gen curl curlOrientation J s ≃ Gen curlTurned curlTurnedOrientation J s where
  toFun l := ⟨l.1 ∘ turnCircle s, by
    obtain ⟨l, hl⟩ := l
    change (EnhancedState.mk (D := curlTurned) s (l ∘ turnCircle s)).qDegree +
      (Finset.univ.filter fun c => curlTurned.sign curlTurnedOrientation c = 1).card -
      2 * (Finset.univ.filter fun c => curlTurned.sign curlTurnedOrientation c = -1).card ∈ J
    rw [qDegree_turnCircle s l, card_sign_curlTurned.1, card_sign_curlTurned.2]
    exact hl⟩
  invFun l := ⟨l.1 ∘ turnCircleInv s, by
    obtain ⟨l, hl⟩ := l
    have e : (l ∘ turnCircleInv s) ∘ turnCircle s = l :=
      funext fun Z => by simp [turnCircle_dartCircle.2.1]
    have h3 := qDegree_turnCircle s (l ∘ turnCircleInv s)
    rw [e] at h3
    change (EnhancedState.mk (D := curl) s (l ∘ turnCircleInv s)).qDegree +
      (Finset.univ.filter fun c => curl.sign curlOrientation c = 1).card -
      2 * (Finset.univ.filter fun c => curl.sign curlOrientation c = -1).card ∈ J
    rw [← h3, ← card_sign_curlTurned.1, ← card_sign_curlTurned.2]
    exact hl⟩
  left_inv l := Subtype.ext (funext fun Z => by simp [turnCircle_dartCircle.2.2])
  right_inv l := Subtype.ext (funext fun Z => by simp [turnCircle_dartCircle.2.1])

/-- Property. Turning the diagram over exchanges the two Khovanov functors: a functor on the
cube is a Khovanov functor, made with the left pair, of the diagram `curl` seen from the other
side of the plane exactly when it is a Khovanov functor, made with the right pair, of `curl`, in
every set of quantum gradings.  The two diagrams have the same generators and the same
differential, and the left pair of one is the right pair of the other.  In the quantum grading
`0` no functor is a Khovanov functor of `curl` for both pairs, so that here the left pair is
told from the right pair. -/
theorem isBurnsideFunctorLeft_curlTurned_iff (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube curl.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctorLeft curlTurned curlTurnedOrientation J F ↔
      IsBurnsideFunctor curl curlOrientation J F := by
  constructor
  · rintro ⟨e, he, hf⟩
    refine ⟨fun s => (e s).trans (turnGen J s).symm, ?_, ?_⟩
    · intro s c hc f x y
      refine (he s c hc f x y).trans ?_
      have key := differentialCoeff_turnCircle s c
        ((e s y).1 ∘ turnCircleInv s) ((e _ x).1 ∘ turnCircleInv _)
      have e1 : ((e s y).1 ∘ turnCircleInv s) ∘ turnCircle s = (e s y).1 :=
        funext fun Z => by simp [turnCircle_dartCircle.2.1]
      have e2 : ((e (Function.update s c true) x).1 ∘ turnCircleInv _) ∘ turnCircle _ =
          (e (Function.update s c true) x).1 :=
        funext fun Z => by simp [turnCircle_dartCircle.2.1]
      rw [e1, e2] at key
      rw [key]
      rfl
    · intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
      have hZ' : LadybugMatchedLeft curlTurned s a b (turnCircleInv _ Z₁)
          (turnCircleInv _ Z₂) := by
        rw [ladybugMatchedLeft_curlTurned_iff, turnCircle_dartCircle.2.2,
          turnCircle_dartCircle.2.2]
        exact hZ
      exact hf s a b ((isLadybug_curlTurned_iff s a b).2 hl) f₁ f₂ g₁ g₂ p q hpq _ _ hZ'
  · rintro ⟨e, he, hf⟩
    refine ⟨fun s => (e s).trans (turnGen J s), ?_, ?_⟩
    · intro s c hc f x y
      refine (he s c hc f x y).trans ?_
      rw [← differentialCoeff_turnCircle s c (e s y).1 (e _ x).1]
      rfl
    · intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
      exact hf s a b ((isLadybug_curlTurned_iff s a b).1 hl) f₁ f₂ g₁ g₂ p q hpq _ _
        ((ladybugMatchedLeft_curlTurned_iff s a b Z₁ Z₂).1 hZ)

/-! ### Every diagram seen from the other side of the sphere -/

/-- Property. Seen from the other side of the sphere a left turn is a right turn, so the left
pair of a diagram is the right pair of the diagram turned over: two circles are matched by the
left pair exactly when the same two circles of the diagram turned over are matched by the
ladybug matching, which is made with the right pair.  No hypothesis on the state or on the two
crossings is needed. -/
theorem ladybugMatchedLeft_iff_ladybugMatched_turnOver (D : PD) (s : D.State)
    (a b : D.Crossing) (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatchedLeft D s a b Z₁ Z₂ ↔
      LadybugMatched D.turnOver s a b (D.turnOverCircle (Function.update s a true) Z₁)
        (D.turnOverCircle (Function.update s b true) Z₂) :=
  (ladybugMatched_turnOver_iff D s a b Z₁ Z₂).symm

/-- Property. A functor on the cube is a Khovanov functor of an oriented diagram made with the
left pair exactly when it is a Khovanov functor, made with the right pair, of the diagram turned
over, in every set of quantum gradings. -/
theorem isBurnsideFunctorLeft_iff_isBurnsideFunctor_turnOver (D : PD) (o : D.Orientation)
    (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctorLeft D o J F ↔ IsBurnsideFunctor D.turnOver o.turnOver J F :=
  isBurnsideFunctorLeft_iff_turnOver D o J F

end LadybugLeftSanity

end KhovanovB
