/-
Tests of checkerboard colourings of link diagrams.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Alternating
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Diagram.Pieces

/-!
# Tests of checkerboard colourings

* Every diagram on the sphere has a checkerboard colouring.
* Examples: on the standard diagrams of the left-handed trefoil and of the figure-eight knot the
  corners swept by the undercrossing strand, turned counterclockwise onto the overcrossing
  strand, are the corners of the black regions of a checkerboard colouring; on the trefoil the
  black regions are then the three regions with two corners.
* A colouring with one colour only is not a checkerboard colouring, nor is a colouring that
  changes across every arc but also along the boundary of a region.
* The four corners at a crossing alternate in colour, so that at a crossing the colouring shows
  one of two patterns; swapping the colours gives a checkerboard colouring with the other pattern
  at each crossing; a diagram in one piece has exactly two checkerboard colourings.
* So has a diagram in several pieces, once their places on the sphere are given; every colouring of
  the code is one for suitable places.
* The colouring by the overcrossing strands is a checkerboard colouring exactly when the diagram
  is alternating; on an alternating diagram in one piece the same pattern occurs at every
  crossing, and on a diagram that is not alternating both patterns occur.
-/

namespace Diagram

namespace PD

namespace CheckerboardColouringSanity

open LinkPoly

variable {D : PD} {χ χ' : D.Dart → Bool}

/-! ### Existence and examples -/

/-- Every link diagram on the sphere has a checkerboard colouring. -/
theorem exists_isCheckerboardColouring (hD : D.IsPlanar) : ∃ χ, D.IsCheckerboardColouring χ :=
  hD.exists_checkerboard

/-- A checkerboard colouring of the standard diagram of the left-handed trefoil: the black corners
are those swept by the undercrossing strand when it is turned counterclockwise onto the
overcrossing strand. -/
theorem trefoilLeft_isOver :
    HomflyExample.trefoilLeft.IsCheckerboardColouring HomflyExample.trefoilLeft.isOver := by
  decide

/-- In this colouring of the trefoil the black regions are the three regions with two corners, and
the white regions are the two regions with three corners. -/
theorem trefoilLeft_isOver_iff (d : HomflyExample.trefoilLeft.Dart) :
    (HomflyExample.trefoilLeft.isOver d = true ↔
        (HomflyExample.trefoilLeft.nextCorner ^ 2) d = d) ∧
      (HomflyExample.trefoilLeft.isOver d = false ↔
        (HomflyExample.trefoilLeft.nextCorner ^ 3) d = d) := by
  revert d
  decide

/-- A checkerboard colouring of the standard diagram of the figure-eight knot. -/
theorem figureEight_isOver :
    HomflyExample.figureEight.IsCheckerboardColouring HomflyExample.figureEight.isOver := by
  decide

/-! ### Colourings that are not checkerboard colourings -/

/-- A colouring with one colour only is not a checkerboard colouring of a diagram with a
crossing. -/
theorem not_isCheckerboardColouring_const (c : D.Crossing) (b : Bool) :
    ¬ D.IsCheckerboardColouring fun _ => b := fun h => by
  have h1 := h.2 (c, 0)
  cases b <;> simp at h1

/-- On the diagram of the unknot with one crossing, the colouring that is black at the corners `0`
and `3` changes across both arcs, but it is not a checkerboard colouring: the corners `0` and `2`
lie in one region. -/
theorem kinkPos_not_isCheckerboardColouring :
    (∀ d : HomflyExample.kinkPos.Dart,
        decide ((HomflyExample.kinkPos.edge d).2 = 0 ∨ (HomflyExample.kinkPos.edge d).2 = 3) =
          !decide (d.2 = 0 ∨ d.2 = 3)) ∧
      ¬ HomflyExample.kinkPos.IsCheckerboardColouring fun d => decide (d.2 = 0 ∨ d.2 = 3) := by
  decide

/-! ### Regions and corners -/

/-- A checkerboard colouring gives one colour to each region: two corners on the boundary walk of
one region have the same colour. -/
theorem IsCheckerboardColouring.eq_of_sameCycle (h : D.IsCheckerboardColouring χ) {d d' : D.Dart}
    (hs : D.nextCorner.SameCycle d d') : χ d = χ d' :=
  CombinatorialMapB.eq_of_sameCycle h.1 hs

/-- In a diagram with a checkerboard colouring the two sides of an arc are different regions. -/
theorem IsCheckerboardColouring.not_sameCycle_edge (h : D.IsCheckerboardColouring χ) (d : D.Dart) :
    ¬ D.nextCorner.SameCycle d (D.edge d) := fun hs => by
  have h1 := IsCheckerboardColouring.eq_of_sameCycle h hs
  rw [h.2] at h1
  cases hd : χ d <;> simp [hd] at h1

/-- The four corners at a crossing alternate in colour. -/
theorem IsCheckerboardColouring.apply_rot (h : D.IsCheckerboardColouring χ) (d : D.Dart) :
    χ (D.rot d) = !χ d :=
  D.checkerboard_rot h.1 h.2 d

/-- Opposite corners at a crossing have the same colour. -/
theorem IsCheckerboardColouring.apply_opp (h : D.IsCheckerboardColouring χ) (d : D.Dart) :
    χ (D.opp d) = χ d :=
  D.checkerboard_opp h.1 h.2 d

/-- Swapping black and white in a checkerboard colouring gives a checkerboard colouring. -/
theorem IsCheckerboardColouring.not (h : D.IsCheckerboardColouring χ) :
    D.IsCheckerboardColouring fun d => !χ d :=
  ⟨fun d => congrArg (!·) (h.1 d), fun d => congrArg (!·) (h.2 d)⟩

/-- At a crossing a checkerboard colouring shows one of two patterns: either the black corners are
the two corners swept by the undercrossing strand when it is turned counterclockwise onto the
overcrossing strand, or they are the two corners swept by the overcrossing strand when it is
turned counterclockwise onto the undercrossing strand. -/
theorem IsCheckerboardColouring.pattern (h : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    (∀ i, χ (c, i) = D.isOver (c, i)) ∨ ∀ i, χ (c, i) = !D.isOver (c, i) := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      (∀ i, f i = g i) ∨ ∀ i, f i = !g i := by decide
  exact key (fun j => χ (c, j)) (fun j => D.isOver (c, j))
    (fun j => IsCheckerboardColouring.apply_rot h (c, j)) (D.isOver_rot c)

/-! ### The colourings of a diagram in one piece -/

/-- A colouring of the darts that changes neither around the crossings nor along the arcs is
constant on each piece of the diagram. -/
theorem eq_of_reachable {f : D.Dart → Bool} (hr : ∀ d, f (D.rot d) = f d)
    (he : ∀ d, f (D.edge d) = f d) {d d' : D.Dart} (h : Relation.ReflTransGen D.Adj d.1 d'.1) :
    f d = f d' := by
  have key : ∀ g : ZMod 4 → Bool, (∀ j, g (j + 1) = g j) → ∀ i, g i = g 0 := by decide
  have h0 : ∀ x : D.Dart, f x = f (x.1, 0) := fun x =>
    key (fun j => f (x.1, j)) (fun j => hr (x.1, j)) x.2
  have hreach : ∀ c c' : D.Crossing, Relation.ReflTransGen D.Adj c c' →
      f (c, 0) = f (c', 0) := by
    intro c c' hcc
    induction hcc with
    | refl => rfl
    | @tail b c' _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      rw [ih, ← h0 (b, i), ← he (b, i), h0 (D.edge (b, i))]
  rw [h0 d, h0 d']
  exact hreach _ _ h

/-- A colouring of the darts that changes neither around the crossings nor along the arcs is
constant on a diagram in one piece. -/
theorem eq_of_rot_of_edge (hD : D.numPieces ≤ 1) {f : D.Dart → Bool}
    (hr : ∀ d, f (D.rot d) = f d) (he : ∀ d, f (D.edge d) = f d) (d d' : D.Dart) :
    f d = f d' :=
  eq_of_reachable hr he (D.reachable_of_numPieces_eq_one
    (le_antisymm hD (D.numPieces_pos_iff.2 d.1.pos)) d.1 d'.1)

/-- A diagram in one piece has only two checkerboard colourings, which differ by swapping black
and white. -/
theorem IsCheckerboardColouring.eq_or_eq_not (hD : D.numPieces ≤ 1)
    (h : D.IsCheckerboardColouring χ) (h' : D.IsCheckerboardColouring χ') :
    (∀ d, χ' d = χ d) ∨ ∀ d, χ' d = !χ d := by
  have hr : ∀ d, (χ (D.rot d) ^^ χ' (D.rot d)) = (χ d ^^ χ' d) := fun d => by
    rw [IsCheckerboardColouring.apply_rot h, IsCheckerboardColouring.apply_rot h']
    cases χ d <;> cases χ' d <;> rfl
  have he : ∀ d, (χ (D.edge d) ^^ χ' (D.edge d)) = (χ d ^^ χ' d) := fun d => by
    rw [h.2, h'.2]
    cases χ d <;> cases χ' d <;> rfl
  by_cases hc : 0 < D.numCrossings
  · have hconst := eq_of_rot_of_edge hD (f := fun d => χ d ^^ χ' d) hr he
    cases h0 : (χ (⟨0, hc⟩, 0) ^^ χ' (⟨0, hc⟩, 0))
    · refine Or.inl fun d => ?_
      have h1 := hconst d (⟨0, hc⟩, 0)
      rw [h0] at h1
      revert h1
      cases χ d <;> cases χ' d <;> simp
    · refine Or.inr fun d => ?_
      have h1 := hconst d (⟨0, hc⟩, 0)
      rw [h0] at h1
      revert h1
      cases χ d <;> cases χ' d <;> simp
  · exact Or.inl fun d => absurd d.1.pos hc

/-! ### The places of the pieces -/

/-- The pieces of the diagram `D` lie on the sphere around one common region, and `out c` is the
corner with which the piece of the crossing `c` touches this region. -/
def IsPlacing (D : PD) (out : D.Crossing → D.Dart) : Prop :=
  ∀ c, Relation.ReflTransGen D.Adj c (out c).1 ∧
    ∀ c', Relation.ReflTransGen D.Adj c c' → out c' = out c

/-- A code does not say where the pieces of the diagram lie on the sphere.  Every checkerboard
colouring of the code is one of the diagram on the sphere for suitable places of the pieces: they
lie around one region, of a colour that may be chosen. -/
theorem IsCheckerboardColouring.exists_isPlacing (h : D.IsCheckerboardColouring χ) (b : Bool) :
    ∃ out, IsPlacing D out ∧ ∀ c, χ (out c) = b := by
  let p : D.Crossing → D.Crossing := fun c =>
    (D.ball c D.numCrossings).min' ⟨c, D.self_mem_ball c _⟩
  have hp : ∀ c, Relation.ReflTransGen D.Adj c (p c) := fun c =>
    (D.mem_ball_iff _ _).1 (Finset.min'_mem _ _)
  have hpp : ∀ {c c'}, Relation.ReflTransGen D.Adj c c' → p c' = p c := fun {c c'} hc => by
    have := (D.ball_eq_ball_iff c c').2 hc
    simp only [p, this]
  refine ⟨fun c => (p c, if χ (p c, 0) = b then 0 else 1), fun c => ⟨hp c, fun c' hc => ?_⟩,
    fun c => ?_⟩
  · simp only [hpp hc]
  · have h1 : χ (p c, 1) = !χ (p c, 0) := IsCheckerboardColouring.apply_rot h (p c, 0)
    dsimp only
    split_ifs with h0
    · exact h0
    · rw [h1]
      revert h0
      cases χ (p c, 0) <;> cases b <;> simp

/-- With the places of its pieces given, a diagram on the sphere has exactly two checkerboard
colourings, one for each colour of the common region. -/
theorem existsUnique_isCheckerboardColouring {out : D.Crossing → D.Dart} (ho : IsPlacing D out)
    (b : Bool) : ∃! χ : D.Dart → Bool, D.IsCheckerboardColouring χ ∧ ∀ c, χ (out c) = b := by
  obtain ⟨χ, hχ⟩ := exists_isCheckerboardColouring D.isPlanar
  have hadj : ∀ d : D.Dart, out (D.edge d).1 = out d.1 := fun d =>
    (ho d.1).2 _ (.single ⟨d.2, rfl⟩)
  have hout : ∀ c, out (out c).1 = out c := fun c => (ho c).2 _ (ho c).1
  refine ⟨fun d => χ d ^^ χ (out d.1) ^^ b, ⟨⟨fun d => ?_, fun d => ?_⟩, fun c => ?_⟩, ?_⟩
  · have h1 : (D.nextCorner d).1 = (D.edge d).1 := rfl
    simp only [hχ.1 d, h1, hadj]
  · simp only [hχ.2 d, hadj]
    cases χ d <;> cases χ (out d.1) <;> cases b <;> rfl
  · simp only [hout]
    cases χ (out c) <;> cases b <;> rfl
  · rintro χ' ⟨h', hb⟩
    funext d
    have h2 := eq_of_reachable (f := fun d => χ d ^^ χ' d) (fun d => by
      simp only [IsCheckerboardColouring.apply_rot hχ, IsCheckerboardColouring.apply_rot h']
      cases χ d <;> cases χ' d <;> rfl) (fun d => by
      simp only [hχ.2, h'.2]
      cases χ d <;> cases χ' d <;> rfl) (d := d) (d' := out d.1) (ho d.1).1
    simp only [hb] at h2
    revert h2
    cases χ d <;> cases χ' d <;> cases χ (out d.1) <;> cases b <;> simp

/-- Two curls side by side form a diagram in two pieces, and its two pieces can be coloured
separately: it has a checkerboard colouring and a second one that agrees with the first at one
curl and is swapped at the other. -/
theorem twoCurls_isCheckerboardColouring :
    Example.twoCurls.IsCheckerboardColouring Example.twoCurls.isOver ∧
      Example.twoCurls.IsCheckerboardColouring
        fun d => Example.twoCurls.isOver d ^^ decide (d.1.val = 0) := by
  decide

open Finset in
/-- The code of two curls has four checkerboard colourings.  Two of them are those of two curls side
by side, with one region outside both, and the other two are those of a curl inside a lobe of the
other one. -/
theorem card_twoCurls :
    #{χ : Example.twoCurls.Dart → Bool | Example.twoCurls.IsCheckerboardColouring χ} = 4 ∧
      #{χ : Example.twoCurls.Dart → Bool | Example.twoCurls.IsCheckerboardColouring χ ∧
        χ ((0 : Fin 2), 0) = χ ((1 : Fin 2), 0)} = 2 ∧
      #{χ : Example.twoCurls.Dart → Bool | Example.twoCurls.IsCheckerboardColouring χ ∧
        χ ((0 : Fin 2), 1) = χ ((1 : Fin 2), 0)} = 2 := by
  decide +kernel

/-! ### Alternating diagrams -/

/-- The colouring that is black at the corners swept by the undercrossing strand, turned
counterclockwise onto the overcrossing strand, is a checkerboard colouring exactly when the
diagram is alternating. -/
theorem isCheckerboardColouring_isOver_iff :
    D.IsCheckerboardColouring D.isOver ↔ D.IsAlternating := by
  refine ⟨fun h => h.2, fun h => ⟨fun d => ?_, h⟩⟩
  change D.isOver (D.rot (D.edge d)) = D.isOver d
  change D.isOver ((D.edge d).1, (D.edge d).2 + 1) = D.isOver d
  rw [D.isOver_rot, h d, Bool.not_not]

/-- On an alternating diagram in one piece a checkerboard colouring shows the same pattern at
every crossing. -/
theorem IsCheckerboardColouring.eq_isOver_or_of_isAlternating (hA : D.IsAlternating)
    (hD : D.numPieces ≤ 1) (h : D.IsCheckerboardColouring χ) :
    (∀ d, χ d = D.isOver d) ∨ ∀ d, χ d = !D.isOver d :=
  IsCheckerboardColouring.eq_or_eq_not hD (isCheckerboardColouring_isOver_iff.2 hA) h

/-- On a diagram that is not alternating every checkerboard colouring shows both patterns. -/
theorem IsCheckerboardColouring.exists_pattern_of_not_isAlternating (hA : ¬ D.IsAlternating)
    (h : D.IsCheckerboardColouring χ) :
    (∃ c, ∀ i, χ (c, i) = D.isOver (c, i)) ∧ ∃ c, ∀ i, χ (c, i) = !D.isOver (c, i) := by
  obtain ⟨d, hd⟩ := not_forall.1 hA
  have hd' : D.isOver (D.edge d) = D.isOver d := by
    revert hd
    cases D.isOver (D.edge d) <;> cases D.isOver d <;> simp
  have h2 := h.2 d
  rcases IsCheckerboardColouring.pattern h d.1 with h1 | h1 <;>
    rcases IsCheckerboardColouring.pattern h (D.edge d).1 with h3 | h3
  · exfalso
    have e1 := h1 d.2
    have e3 := h3 (D.edge d).2
    rw [e1, e3, hd'] at h2
    revert h2
    cases D.isOver d <;> simp
  · exact ⟨⟨d.1, h1⟩, ⟨(D.edge d).1, h3⟩⟩
  · exact ⟨⟨(D.edge d).1, h3⟩, ⟨d.1, h1⟩⟩
  · exfalso
    have e1 := h1 d.2
    have e3 := h3 (D.edge d).2
    rw [e1, e3, hd'] at h2
    revert h2
    cases D.isOver d <;> simp

/-- The standard diagram of the knot `8_19` is not alternating, so each of its checkerboard
colourings shows both patterns. -/
theorem knot819_pattern (χ : HomflyExample.knot819.Dart → Bool)
    (h : HomflyExample.knot819.IsCheckerboardColouring χ) :
    (∃ c, ∀ i, χ (c, i) = HomflyExample.knot819.isOver (c, i)) ∧
      ∃ c, ∀ i, χ (c, i) = !HomflyExample.knot819.isOver (c, i) :=
  IsCheckerboardColouring.exists_pattern_of_not_isAlternating (by decide) h

end CheckerboardColouringSanity

end PD

end Diagram
