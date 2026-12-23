import Canon.GaussDiagram.KnotRealizable
import Canon.GaussDiagram.Realizable.Sanity
import Canon.Lemmas.GaussDiagram.ArcBalance

/-!
# Tests for realizable Gauss diagrams of knots

* Examples: the Gauss diagram without arrows (the round circle), one arrow with neighbouring ends
  and either sign (a circle with a kink), two such arrows of one sign, and the Gauss diagram of
  the standard diagram of a trefoil, with three arrows of either sign.
* Non-example: two arrows which cross each other, whatever their signs; this diagram is joined to
  the diagram without arrows by a Reidemeister move of Gauss diagrams, so realizability is a
  property of the Gauss diagram and not of its class under the moves.
* A realizable Gauss diagram is the Gauss diagram of a plane diagram of some knot in space; it
  has as many arrows as that diagram has crossings, and the sum of its signs is the writhe.
* Realizability does not depend on the numbering of the arrows; it is kept when all arrows are
  turned around and all signs are changed (mirror image) and when the circle is read backwards
  (reversed knot); an even number of arrow ends lies between the two ends of every arrow.
* The notion is the realizability of Gauss diagrams on any number of circles, for one circle.
* The signs and the directions of the arrows matter: on the arc of the circle between the two ends
  of an arrow of a realizable Gauss diagram, the signs of the other arrows that point into the arc
  have the same sum as the signs of those that point out of it.  Hence the three arrows of the
  trefoil diagram are realizable exactly with three equal signs: changing one sign, or two, gives
  a Gauss diagram that is not realizable, although it satisfies the parity condition.
-/

namespace GaussDiagramB

open scoped Manifold

open Diagram Diagram.PlaneDiagram

/-! ### The general notion -/

/-- For one circle this is the realizability of Gauss diagrams on any number of circles by plane
diagrams of links. -/
theorem isKnotRealizable_iff_isRealizable (G : GaussDiagramB 1) :
    G.IsKnotRealizable ↔ G.IsRealizable :=
  Iff.rfl

/-- **The Gauss diagram of a knot diagram**: a Gauss diagram on one circle is realizable exactly
if it is the Gauss diagram of a plane diagram of some knot in space. -/
theorem isKnotRealizable_iff_exists_isDiagramOf (G : GaussDiagramB 1) :
    G.IsKnotRealizable ↔
      ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : PlaneDiagram 1), D.IsDiagramOf K ∧ D.HasGaussDiagram G :=
  isRealizable_iff_exists_isDiagramOf G

/-! ### Examples -/

/-- Example. The Gauss diagram without arrows is realizable: it is the Gauss diagram of the round
circle. -/
theorem isKnotRealizable_noArrows : noArrows.IsKnotRealizable :=
  isRealizable_noArrows

/-- Example. One arrow with neighbouring ends is realizable, whatever its sign: it is the Gauss
diagram of a circle with one kink. -/
theorem isKnotRealizable_oneLoop : ∀ s, (oneLoop s).IsKnotRealizable :=
  isRealizable_oneLoop

/-- Example. Two arrows of the same sign with neighbouring ends, one after the other, are
realizable. -/
theorem isKnotRealizable_twoLoops : ∀ s, (twoLoops s s).IsKnotRealizable :=
  isRealizable_twoLoops

/-- Example. The Gauss diagram of the standard diagram of a trefoil, with three arrows of one
sign, is realizable for either sign: by the left trefoil and by its mirror image. -/
theorem isKnotRealizable_trefoilDiagram : ∀ s, (trefoilDiagram s).IsKnotRealizable :=
  isRealizable_trefoilDiagram

/-! ### A Gauss diagram that is not realizable -/

/-- **Not every Gauss diagram is realizable**: two arrows which cross each other on the circle
do not form the Gauss diagram of a plane knot diagram, whatever their signs. -/
theorem not_isKnotRealizable_crossedBigon :
    ∀ s t, ¬ (crossedBigonDiagram s t).IsKnotRealizable :=
  not_isRealizable_crossedBigon

/-- The diagram without arrows is realizable, and a second Reidemeister move of Gauss diagrams
carries it to two crossed arrows of opposite signs, which are not realizable. -/
theorem virtualEquiv_unknot_crossedBigon_not_isKnotRealizable :
    ∀ s, unknotDiagram.IsKnotRealizable ∧ VirtualEquiv unknotDiagram (crossedBigonDiagram s (-s)) ∧
      ¬ (crossedBigonDiagram s (-s)).IsKnotRealizable :=
  virtualEquiv_unknot_crossedBigon_not_isRealizable

/-! ### Properties -/

/-- The arrows of a realizable Gauss diagram are the crossings of a plane knot diagram: some plane
diagram has as many crossings as the Gauss diagram has arrows, and its writhe is the sum of the
signs of the arrows. -/
theorem IsKnotRealizable.exists_crossingNumber_eq {G : GaussDiagramB 1}
    (h : G.IsKnotRealizable) :
    ∃ D : PlaneDiagram 1, D.crossingNumber = G.arrows ∧ D.writhe = G.writhe :=
  IsRealizable.exists_crossingNumber_eq h

/-- **Gauss diagrams are identified up to renumbering**: a Gauss diagram which differs from a
realizable one by a renumbering of the arrows is realizable. -/
theorem IsKnotRealizable.iso {G G' : GaussDiagramB 1} (h : G.IsKnotRealizable)
    (hiso : G.Iso G') : G'.IsKnotRealizable :=
  IsRealizable.iso h hiso

/-- With a realizable Gauss diagram, the diagram with every arrow turned around and every sign
changed is realizable: it is the Gauss diagram of the mirror image. -/
theorem IsKnotRealizable.mirror {G : GaussDiagramB 1} (h : G.IsKnotRealizable) :
    IsKnotRealizable
      { arrows := G.arrows
        circle := fun i => (G.circle i).map fun e : Fin G.arrows × Bool => (e.1, !e.2)
        nodup := G.mirror.nodup
        mem_iff := G.mirror.mem_iff
        sign := fun a => -G.sign a } :=
  IsRealizable.mirror h

/-- With a realizable Gauss diagram, the diagram with the circle read backwards is realizable:
it is the Gauss diagram of the reversed knot diagram. -/
theorem IsKnotRealizable.reverse {G : GaussDiagramB 1} (h : G.IsKnotRealizable) :
    IsKnotRealizable
      { arrows := G.arrows
        circle := fun i => (G.circle i).reverse
        nodup := G.reverse.nodup
        mem_iff := G.reverse.mem_iff
        sign := G.sign } :=
  IsRealizable.reverse h

/-- **Gauss's parity condition**: on the circle of a realizable Gauss diagram, the walk from one
end of an arrow to its other end takes an odd number of steps, so an even number of arrow ends
lies between the two ends of an arrow. -/
theorem odd_of_isKnotRealizable (G : GaussDiagramB 1) (h : G.IsKnotRealizable)
    (a : Fin G.arrows) (b : Bool) (m : ℕ) (hm : (G.next ^ m) (a, b) = (a, !b)) : Odd m :=
  IsRealizable.odd_of_next_pow_eq h a b m hm

/-- There are realizable Gauss diagrams without arrows, and realizable Gauss diagrams with
exactly one arrow. -/
theorem exists_isKnotRealizable_arrows_eq :
    (∃ G : GaussDiagramB 1, G.IsKnotRealizable ∧ G.arrows = 0) ∧
      ∃ G : GaussDiagramB 1, G.IsKnotRealizable ∧ G.arrows = 1 :=
  ⟨⟨noArrows, isRealizable_noArrows, rfl⟩, ⟨oneLoop 1, isRealizable_oneLoop 1, rfl⟩⟩

/-! ### The signs of the arrows matter -/

/-- The three arrows of the Gauss diagram of the standard diagram of a trefoil, with the signs
`s`, `t` and `u`: along the circle one meets the arrows 0, 1, 2, 0, 1, 2, alternately at a tail
and at a head. -/
abbrev trefoilArrows (s t u : ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (0 : Fin 3), head 1, tail 2, head 0, tail 1, head 2]
  sign := ![s, t, u]
  nodup := by decide
  mem_iff := by decide

/-- With three equal signs these are the arrows of the trefoil diagram. -/
theorem trefoilArrows_eq_trefoilDiagram (s : ℤˣ) : trefoilArrows s s s = trefoilDiagram s :=
  mk_congr rfl (funext fun a => by fin_cases a <;> rfl)

/-- **The arrows across an arrow balance.**  In a realizable Gauss diagram on one circle let `S`
be the set of the arrow ends on the arc of the circle that runs from one end `(a, b)` of an arrow
`a`, included, to its other end, excluded: an end lies in `S` exactly if the end after it is the
other end of `a`, or lies in `S` and is not `(a, b)`.  Then the signs of the arrows other than `a`
whose head lies in `S` and whose tail does not add up to the same number as the signs of those
whose tail lies in `S` and whose head does not: the two lobes into which the crossing of `a` cuts
the knot diagram cross each other as often from the left as from the right. -/
theorem IsKnotRealizable.sum_sign_arc {G : GaussDiagramB 1} (h : G.IsKnotRealizable)
    (S : Fin G.arrows × Bool → Prop) [DecidablePred S] (a : Fin G.arrows) (b : Bool)
    (ha : S (a, b)) (ha' : ¬ S (a, !b))
    (hstep : ∀ x, S x ↔ (S (G.next x) ∧ G.next x ≠ (a, b)) ∨ G.next x = (a, !b)) :
    ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (head a') ∧ ¬ S (tail a')),
        (G.sign a' : ℤ) =
      ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (tail a') ∧ ¬ S (head a')),
        (G.sign a' : ℤ) := by
  obtain ⟨D, hD⟩ := h
  exact hD.sum_sign_arc S a b ha ha' hstep

/-- **Realizability depends on the signs**: the three arrows of the trefoil diagram, with the
signs `s`, `t`, `u`, form a realizable Gauss diagram exactly if the three signs are equal.  So a
Gauss diagram with the arrows of a realizable one and other signs need not be realizable, and the
parity condition, which does not see the signs, is not sufficient. -/
theorem isKnotRealizable_trefoilArrows_iff :
    ∀ s t u : ℤˣ, (trefoilArrows s t u).IsKnotRealizable ↔ s = t ∧ t = u := by
  -- the arcs from the tail to the head of the arrows `0` and `1`
  have arc0 : ∀ (s t u : ℤˣ) (x : Fin 3 × Bool),
      (x = tail 0 ∨ x = head 1 ∨ x = tail 2) ↔
        (((trefoilArrows s t u).next x = tail 0 ∨ (trefoilArrows s t u).next x = head 1 ∨
            (trefoilArrows s t u).next x = tail 2) ∧
          (trefoilArrows s t u).next x ≠ (0, false)) ∨
        (trefoilArrows s t u).next x = (0, !false) := by
    decide
  have arc1 : ∀ (s t u : ℤˣ) (x : Fin 3 × Bool),
      (x = tail 1 ∨ x = head 2 ∨ x = tail 0) ↔
        (((trefoilArrows s t u).next x = tail 1 ∨ (trefoilArrows s t u).next x = head 2 ∨
            (trefoilArrows s t u).next x = tail 0) ∧
          (trefoilArrows s t u).next x ≠ (1, false)) ∨
        (trefoilArrows s t u).next x = (1, !false) := by
    decide
  have out0 : ¬ (((0 : Fin 3), !false) = tail 0 ∨ ((0 : Fin 3), !false) = head 1 ∨
      ((0 : Fin 3), !false) = tail 2) := by decide
  have out1 : ¬ (((1 : Fin 3), !false) = tail 1 ∨ ((1 : Fin 3), !false) = head 2 ∨
      ((1 : Fin 3), !false) = tail 0) := by decide
  -- the balance across the arrows `0` and `1`, read off the signs
  have key : ∀ s t u : ℤˣ,
      ((∑ a' ∈ Finset.univ.filter (fun a' : Fin 3 => a' ≠ 0 ∧
            (head a' = tail 0 ∨ head a' = head 1 ∨ head a' = tail 2) ∧
            ¬ (tail a' = tail 0 ∨ tail a' = head 1 ∨ tail a' = tail 2)),
          ((trefoilArrows s t u).sign a' : ℤ)) =
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin 3 => a' ≠ 0 ∧
            (tail a' = tail 0 ∨ tail a' = head 1 ∨ tail a' = tail 2) ∧
            ¬ (head a' = tail 0 ∨ head a' = head 1 ∨ head a' = tail 2)),
          ((trefoilArrows s t u).sign a' : ℤ)) →
      ((∑ a' ∈ Finset.univ.filter (fun a' : Fin 3 => a' ≠ 1 ∧
            (head a' = tail 1 ∨ head a' = head 2 ∨ head a' = tail 0) ∧
            ¬ (tail a' = tail 1 ∨ tail a' = head 2 ∨ tail a' = tail 0)),
          ((trefoilArrows s t u).sign a' : ℤ)) =
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin 3 => a' ≠ 1 ∧
            (tail a' = tail 1 ∨ tail a' = head 2 ∨ tail a' = tail 0) ∧
            ¬ (head a' = tail 1 ∨ head a' = head 2 ∨ head a' = tail 0)),
          ((trefoilArrows s t u).sign a' : ℤ)) →
      s = t ∧ t = u := by
    decide
  intro s t u
  constructor
  · intro h
    exact key s t u
      (h.sum_sign_arc (fun x => x = tail 0 ∨ x = head 1 ∨ x = tail 2) 0 false (Or.inl rfl) out0
        (arc0 s t u))
      (h.sum_sign_arc (fun x => x = tail 1 ∨ x = head 2 ∨ x = tail 0) 1 false (Or.inl rfl) out1
        (arc1 s t u))
  · rintro ⟨rfl, rfl⟩
    rw [trefoilArrows_eq_trefoilDiagram]
    exact isRealizable_trefoilDiagram s

/-- The arrows of the trefoil diagram with one sign changed are not realizable, whatever the
sign, although they satisfy the parity condition: the walk from one end of an arrow to its other
end takes three steps, so two arrow ends lie between the two ends of every arrow. -/
theorem not_isKnotRealizable_trefoilArrows_neg :
    ∀ s : ℤˣ, ¬ (trefoilArrows s s (-s)).IsKnotRealizable ∧
      ∀ (a : Fin 3) (b : Bool), ((trefoilArrows s s (-s)).next ^ 3) (a, b) = (a, !b) := by
  have key : ∀ s : ℤˣ, ¬ (s = s ∧ s = -s) ∧
      ∀ (a : Fin 3) (b : Bool), ((trefoilArrows s s (-s)).next ^ 3) (a, b) = (a, !b) := by
    decide
  exact fun s => ⟨fun h => (key s).1 ((isKnotRealizable_trefoilArrows_iff s s (-s)).1 h),
    (key s).2⟩

end GaussDiagramB
