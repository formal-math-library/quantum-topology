/-
Tests for realizable Gauss diagrams and for chains of moves through realizable Gauss diagrams.
-/
import Canon.GaussDiagram.Realizable
import Canon.GaussDiagram.Reidemeister.Sanity
import Canon.Virtual.GaussDiagramOf.Sanity
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.GaussDiagram.Parity
import Canon.Lemmas.GaussDiagram.PlaneReidemeister
import Canon.Lemmas.Diagram.ExistsDiagram

/-!
# Tests for realizable Gauss diagrams

The realizable Gauss diagrams of the tests come from four plane curves, the round circle, the
figure-eight curve with its mirror image, a Lissajous curve with two loops and the projection of
the left trefoil, and from two round circles that cross twice.  Between two circles of a
realizable Gauss diagram the arrows of the two directions balance, which excludes the one-arrow
diagram of the virtual Hopf link and the diagrams of two circles that pass over each other in an
unbalanced way; the balanced ones are realizable.
On one circle a realizable Gauss diagram satisfies Gauss's parity condition, which excludes two
arrows that cross each other: the simplest Gauss diagram that is not realizable.

The tests on chains of moves say that `GaussDiagramB.RealizableEquiv.ChainThrough P` is the
relation of being joined by a list of diagrams with the property `P`, each related to the next by
one step in either direction; that for the property that always holds it is virtual equivalence;
and that the diagrams between the two ends matter: two loops are joined to the diagram without
arrows through the diagram with one loop, and not through these two diagrams alone.  A second
move joins the diagram without arrows to two arrows with neighbouring tails and neighbouring heads
exactly when their signs are opposite.  A third move joins the trefoil diagram with one crossing
changed to three kinks exactly for the signs of three strands of the plane, and it joins the
closures of the two sides of the braid relation for six of the eight choices of the three
exponents.

For `GaussDiagramB.RealizableEquiv`, the chains through realizable diagrams, the tests give the
form with a list of realizable diagrams, a chain of two first moves between Gauss diagrams of
plane curves, and the difference from virtual equivalence: a second move leads from the diagram
without arrows to two crossed arrows, so a realizable diagram is equivalent to one that is not
realizable, and no chain through realizable diagrams joins the two.  Two realizable diagrams
need not be joined either: no chain joins the diagram of the Hopf link to the diagram of two
circles that lie one over the other.  The relation is the one that links induce: plane diagrams
related by isotopies of the plane and Reidemeister moves, and so the plane diagrams of isotopic
links in space, have Gauss diagrams joined by a chain through realizable diagrams, which gives a
map from the isotopy classes of links to the classes of Gauss diagrams.
-/

namespace GaussDiagramB

open scoped Manifold

open Diagram Diagram.PlaneDiagram Diagram.Example

variable {n : ℕ}

/-! ### Gauss diagrams used in the tests -/

/-- One circle without arrows: the Gauss diagram of the round circle. -/
abbrev noArrows : GaussDiagramB 1 where
  arrows := 0
  circle := fun _ => Cycle.nil
  sign := fun _ => 1
  nodup := by decide
  mem_iff := by decide

/-- One circle with one arrow of sign `s`, whose two ends are neighbours: a loop. -/
abbrev oneLoop (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 1
  circle := fun _ => ↑[tail (0 : Fin 1), head 0]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- One circle with two loops of signs `s` and `t`, one after the other, each met first at its
tail. -/
abbrev twoLoops (s t : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), head 0, tail 1, head 1]
  sign := ![s, t]
  nodup := by decide
  mem_iff := by decide

/-- Two circles joined by one arrow of sign `s`, from the first circle to the second. -/
abbrev oneBridge (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(↑[tail (0 : Fin 1)] : Cycle (Fin 1 × Bool)), ↑[head (0 : Fin 1)]]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- Two Gauss diagrams with the same number of arrows, the same cyclic words and the same signs
are equal. -/
theorem mk_congr {m : ℕ} {c c' : Fin n → Cycle (Fin m × Bool)} {s s' : Fin m → ℤˣ}
    {hn : ∀ i, (c i).Nodup} {hn' : ∀ i, (c' i).Nodup}
    {hm : ∀ e, ∃ i, ∀ j, e ∈ c j ↔ j = i} {hm' : ∀ e, ∃ i, ∀ j, e ∈ c' j ↔ j = i}
    (hc : c = c') (hs : s = s') :
    (⟨m, c, hn, hm, s⟩ : GaussDiagramB n) = ⟨m, c', hn', hm', s'⟩ := by
  subst hc hs
  rfl

/-! ### Realizable Gauss diagrams -/

/-- A Gauss diagram is realizable exactly if it comes from a link: it is a Gauss diagram of a
plane diagram of some link in space with as many components as the diagram has circles.  For one
circle, it comes from a knot. -/
theorem isRealizable_iff_exists_isDiagramOf (G : GaussDiagramB n) :
    G.IsRealizable ↔
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n), D.IsDiagramOf L ∧ D.HasGaussDiagram G := by
  constructor
  · rintro ⟨D, h⟩
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    exact ⟨L, D, hL, h⟩
  · rintro ⟨-, D, -, h⟩
    exact ⟨D, h⟩

/-- The arrows of a realizable Gauss diagram are the crossings of a plane diagram: some plane
diagram has as many crossings as the Gauss diagram has arrows, and its writhe is the sum of the
signs of the arrows. -/
theorem IsRealizable.exists_crossingNumber_eq {G : GaussDiagramB n} (h : G.IsRealizable) :
    ∃ D : PlaneDiagram n, D.crossingNumber = G.arrows ∧ D.writhe = G.writhe := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, hD.arrows_eq_crossingNumber.symm, hD.writhe_eq.symm⟩

/-- A Gauss diagram without arrows on one circle is realizable: it comes from the round
circle. -/
theorem isRealizable_of_arrows_eq_zero (G : GaussDiagramB 1) (h : G.arrows = 0) :
    G.IsRealizable :=
  ⟨roundPlane, (hasGaussDiagram_iff_arrows_eq_zero roundPlane roundPlane_crossings G).2 h⟩

theorem isRealizable_noArrows : noArrows.IsRealizable :=
  isRealizable_of_arrows_eq_zero _ rfl

/-- Exercise 1.8.5 (a) of the source: with a Gauss diagram, the diagram with every arrow turned
around and every sign changed is realizable; it comes from the mirror image. -/
theorem IsRealizable.mirror {G : GaussDiagramB n} (h : G.IsRealizable) :
    IsRealizable
      { arrows := G.arrows
        circle := fun i => (G.circle i).map fun e : Fin G.arrows × Bool => (e.1, !e.2)
        nodup := G.mirror.nodup
        mem_iff := G.mirror.mem_iff
        sign := fun a => -G.sign a } := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.mirror, hD.mirror⟩

/-- Exercise 1.8.5 (b) of the source: with a Gauss diagram, the diagram with every circle read
backwards is realizable; it comes from the reversed plane diagram. -/
theorem IsRealizable.reverse {G : GaussDiagramB n} (h : G.IsRealizable) :
    IsRealizable
      { arrows := G.arrows
        circle := fun i => (G.circle i).reverse
        nodup := G.reverse.nodup
        mem_iff := G.reverse.mem_iff
        sign := G.sign } := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.reverse, hD.reverse⟩

/-- One arrow with neighbouring ends on one circle is realizable, whatever its sign: it comes
from the figure-eight curve for the sign `1` and from its mirror image for the sign `-1`. -/
theorem isRealizable_oneLoop : ∀ s, (oneLoop s).IsRealizable := by
  intro s
  obtain ⟨D, -, -, h⟩ := exists_hasGaussDiagram_kink
  have h1 : (oneLoop 1).IsRealizable := ⟨D, h⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact h1
  · have h2 := h1.mirror
    convert h2 using 1
    exact mk_congr (funext fun i => by revert i; decide) rfl

/-- Two loops of the same sign, one after the other on one circle, are realizable: for the sign
`-1` they come from the Lissajous curve `t ↦ (sin t, cos 3t)`, and for the sign `1` from its
mirror image, reversed. -/
theorem isRealizable_twoLoops : ∀ s, (twoLoops s s).IsRealizable := by
  intro s
  obtain ⟨D, -, -, h⟩ := exists_hasGaussDiagram_lissajous
  have h1 : (twoLoops (-1) (-1)).IsRealizable := by
    refine ⟨D, ?_⟩
    have e : twoLoops (-1) (-1) = lissajousGauss (-1) :=
      mk_congr rfl (funext fun a => by fin_cases a <;> rfl)
    exact e ▸ h
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h2 := h1.mirror.reverse
    convert h2 using 1
    exact mk_congr (funext fun i => by revert i; decide)
      (funext fun a => by fin_cases a <;> rfl)
  · exact h1

/-- Renumbering the circles and the arrows of a Gauss diagram of a plane diagram gives a Gauss
diagram of the plane diagram with its components relabelled in the same way. -/
theorem hasGaussDiagram_reindex {D : PlaneDiagram n} {G G' : GaussDiagramB n}
    (h : D.HasGaussDiagram G) (ρ : Equiv.Perm (Fin n)) (σ : Fin G.arrows ≃ Fin G'.arrows)
    (hc : ∀ i, (G.circle i).map (Prod.map σ id) = G'.circle (ρ i))
    (hs : ∀ a, G.sign a = G'.sign (σ a)) : (D.reindex ρ.symm).HasGaussDiagram G' := by
  obtain ⟨ends, θ, hcirc, hord, hθ, harr, hsurj⟩ := h
  refine ⟨fun j => (ends (ρ.symm j)).map (Prod.map σ id), fun e => θ (σ.symm e.1, e.2),
    fun j => ?_, fun j => ?_, fun e => hθ _, ?_, ?_⟩
  · have h1 := hc (ρ.symm j)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, hcirc (ρ.symm j)]
    rfl
  · rw [List.pairwise_map]
    refine (hord (ρ.symm j)).imp ?_
    intro e e' h
    simpa using h
  · intro a' i' j' hi hj
    obtain ⟨e, he, hfe⟩ := List.mem_map.1 hi
    obtain ⟨e', he', hfe'⟩ := List.mem_map.1 hj
    have e1 : e = (σ.symm a', false) := by
      rcases e with ⟨a, b⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hfe
      rw [← hfe.1, hfe.2, Equiv.symm_apply_apply]
    have e2 : e' = (σ.symm a', true) := by
      rcases e' with ⟨a, b⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hfe'
      rw [← hfe'.1, hfe'.2, Equiv.symm_apply_apply]
    obtain ⟨hcr, hsg⟩ := harr (σ.symm a') (ρ.symm i') (ρ.symm j') (e1 ▸ he) (e2 ▸ he')
    refine ⟨hcr, ?_⟩
    have h2 : G'.sign a' = G.sign (σ.symm a') := by rw [hs, Equiv.apply_symm_apply]
    rw [h2]
    refine hsg.trans ?_
    show D.localWrithe _ = 1 ↔ (D.reindex ρ.symm).localWrithe _ = 1
    rw [localWrithe_reindex]
    rfl
  · intro i' s j' t hs0 hs1 ht0 ht1 hcr
    obtain ⟨a, ha, ha', e1, e2⟩ := hsurj (ρ.symm i') s (ρ.symm j') t hs0 hs1 ht0 ht1 hcr
    exact ⟨σ a, List.mem_map.2 ⟨(a, false), ha, rfl⟩, List.mem_map.2 ⟨(a, true), ha', rfl⟩,
      by simpa using e1, by simpa using e2⟩

/-- Realizability does not depend on the numbering of the circles and of the arrows: a Gauss
diagram that differs from a realizable one by a renumbering is realizable. -/
theorem IsRealizable.iso {G G' : GaussDiagramB n} (h : G.IsRealizable) (hiso : G.Iso G') :
    G'.IsRealizable := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨ρ, σ, hc, hs⟩ := hiso
  exact ⟨D.reindex ρ.symm, hasGaussDiagram_reindex hD ρ σ hc hs⟩

/-- The plane diagram of the left trefoil, the vertical projection of the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` with the higher branch passing over, has
three negative crossings, and its Gauss diagram is the trefoil diagram with three negative arrows:
around the circle, tails and heads alternate and every arrow is crossed by the two others. -/
theorem hasGaussDiagram_trefoilPlane : trefoilPlane.HasGaussDiagram (trefoilDiagram (-1)) := by
  have hpi := Real.pi_pos
  have hcross : ∀ (i j : Fin 1) {a b : ℕ}, Even a → ((b : ℤ) - a = 3 ∨ (b : ℤ) - a = -3) →
      (trefoilPlane i (trefoilParam a) = trefoilPlane j (trefoilParam b) ∧
        trefoilPlane.IsOver i (trefoilParam a) ∧ ¬ trefoilPlane.IsOver j (trefoilParam b)) ∧
      ((-1 : ℤˣ) = 1 ↔ trefoilPlane.localWrithe (trefoilPlane i (trefoilParam a)) = 1) := by
    intro i j a b ha hab
    have hb : Odd b := by
      rcases ha with ⟨c, rfl⟩
      rcases hab with h | h
      · exact ⟨c + 1, by omega⟩
      · exact ⟨c - 2, by omega⟩
    have heq := (trefoilPlane_trefoilParam_eq j i hab).1.symm
    have ho : trefoilPlane.IsOver i (trefoilParam a) :=
      (trefoilPlane_isOver_iff i _).2 (z_trefoilParam_of_even ha)
    have hu : ¬ trefoilPlane.IsOver j (trefoilParam b) := by
      rw [trefoilPlane_isOver_iff, z_trefoilParam_of_odd hb]
      norm_num
    refine ⟨⟨heq, ho, hu⟩, ?_⟩
    rw [trefoilPlane.localWrithe_eq_neg_one heq ho hu (by
      rw [planeDet_swap, planeDet_deriv_trefoilPlane j i ha hab]
      norm_num)]
    decide
  refine ⟨fun _ => [tail 0, head 1, tail 2, head 0, tail 1, head 2],
    fun e => trefoilParam ((4 * e.1.val + (if e.2 then 3 else 0)) % 6), fun _ => rfl, ?_, ?_, ?_,
    ?_⟩
  · intro i
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, tail, head,
      if_true, if_false, Bool.false_eq_true, trefoilParam]
    norm_num
    refine ⟨hpi, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨a, b⟩
    fin_cases a <;> cases b <;> simp only [trefoilParam] <;> norm_num <;>
      constructor <;> linarith
  · intro a i j _ _
    fin_cases a
    · exact hcross i j (a := 0) (b := 3) (by decide) (by norm_num)
    · exact hcross i j (a := 4) (b := 1) (by decide) (by norm_num)
    · exact hcross i j (a := 2) (b := 5) (by decide) (by norm_num)
  · rintro i s j t hs hs' ht ht' ⟨h, ho, hu⟩
    rw [trefoilPlane_isOver_iff] at ho hu
    obtain ⟨r, hr, q, hq⟩ :=
      exists_trefoilParam_of_cos_eq_zero (cos_three_mul_eq_zero_of_z_eq_one ho)
    have hq0 : q = 0 := by
      have h1 : (-1 : ℝ) < q := by
        simp only [trefoilParam] at hq
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have : (r : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hr
        nlinarith
      have h2 : (q : ℝ) < 1 := by
        simp only [trefoilParam] at hq
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      have h1' : (-1 : ℤ) < q := by exact_mod_cast h1
      have h2' : q < 1 := by exact_mod_cast h2
      omega
    subst hq0
    rw [Int.cast_zero, zero_mul, add_zero] at hq
    subst hq
    have hk : ∃ k : ℤ, trefoilParam r - t = Real.pi + k * (2 * Real.pi) := by
      rcases (TrefoilProjection.same_projection_iff _ _).1 (trefoilPlaneCurve_eq_iff.1 h) with
        ⟨k, hk⟩ | ⟨-, hk⟩
      · exfalso
        apply hu
        have ht : t = trefoilParam r + (-k : ℤ) * (2 * Real.pi) := by push_cast; linarith
        rw [ht, (TrefoilProjection.z_periodic.int_mul (-k)) _]
        exact ho
      · exact hk
    obtain ⟨k, hk⟩ := hk
    have hk' : k = 0 ∨ k = -1 := by
      have h1 : (-2 : ℝ) < k := by
        simp only [trefoilParam] at hk
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      have h2 : (k : ℝ) < 1 := by
        simp only [trefoilParam] at hk
        have : (r : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hr
        nlinarith
      have h1' : (-2 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    have hodd : ∀ m : ℕ, Odd m → TrefoilProjection.z (trefoilParam m) ≠ 1 := fun m hm => by
      rw [z_trefoilParam_of_odd hm]
      norm_num
    interval_cases r
    · rcases hk' with rfl | rfl
      · exfalso
        simp only [trefoilParam] at hk
        push_cast at hk
        linarith
      · refine ⟨0, by simp [tail], by simp [head], by simp, ?_⟩
        show trefoilParam 3 = t
        simp only [trefoilParam] at hk ⊢
        push_cast at hk ⊢
        linarith
    · exact absurd ho (hodd 1 (by decide))
    · rcases hk' with rfl | rfl
      · exfalso
        simp only [trefoilParam] at hk
        push_cast at hk
        linarith
      · refine ⟨2, by simp [tail], by simp [head], by simp, ?_⟩
        show trefoilParam 5 = t
        simp only [trefoilParam] at hk ⊢
        push_cast at hk ⊢
        linarith
    · exact absurd ho (hodd 3 (by decide))
    · rcases hk' with rfl | rfl
      · refine ⟨1, by simp [tail], by simp [head], by simp, ?_⟩
        show trefoilParam 1 = t
        simp only [trefoilParam] at hk ⊢
        push_cast at hk ⊢
        linarith
      · exfalso
        simp only [trefoilParam] at hk
        push_cast at hk
        linarith
    · exact absurd ho (hodd 5 (by decide))

/-- The trefoil diagram with three arrows of one sign, either sign, is realizable: by the plane
diagram of the left trefoil and by its mirror image. -/
theorem isRealizable_trefoilDiagram : ∀ s, (trefoilDiagram s).IsRealizable := by
  have hneg : (trefoilDiagram (-1)).IsRealizable := ⟨trefoilPlane, hasGaussDiagram_trefoilPlane⟩
  have hiso : ∀ s : ℤˣ, (trefoilDiagram s).mirror.Iso (trefoilDiagram (-s)) := by decide
  intro s
  have h := (hneg.mirror).iso (hiso (-1))
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact h
  · exact hneg

/-- Between two circles of a realizable Gauss diagram the arrows balance: the signs of the arrows
from the circle `i` to another circle `j` have the same sum as the signs of the arrows from `j` to
`i`, both sums being the linking number of the two components. -/
theorem IsRealizable.sum_sign_eq_sum_sign {G : GaussDiagramB n} (h : G.IsRealizable) {i j : Fin n}
    (hij : i ≠ j) :
    (∑ a : Fin G.arrows,
        if tail a ∈ G.circle i ∧ head a ∈ G.circle j then (G.sign a : ℤ) else 0) =
      ∑ a : Fin G.arrows,
        if tail a ∈ G.circle j ∧ head a ∈ G.circle i then (G.sign a : ℤ) else 0 := by
  obtain ⟨D, hD⟩ := h
  exact hD.sum_sign_eq_sum_sign hij

/-- Gauss's parity condition: on a circle of a realizable Gauss diagram, the walk from one end of
an arrow to the other end of the same arrow takes an odd number of steps, so an even number of
arrow ends lies between the two ends of an arrow. -/
theorem IsRealizable.odd_of_next_pow_eq {G : GaussDiagramB n} (h : G.IsRealizable)
    (a : Fin G.arrows) (b : Bool) (m : ℕ) (hm : (G.next ^ m) (a, b) = (a, !b)) : Odd m := by
  obtain ⟨D, hD⟩ := h
  exact hD.odd_of_next_pow_eq a b m hm

/-- The simplest Gauss diagram that is not realizable: one circle with two arrows that cross each
other, whatever their signs.  One arrow end lies between the two ends of each arrow. -/
theorem not_isRealizable_crossedBigon : ∀ s t, ¬ (crossedBigonDiagram s t).IsRealizable := by
  have key : ∀ s t : ℤˣ, ((crossedBigonDiagram s t).next ^ 2) (0, false) = (0, !false) := by
    decide
  exact fun s t h => absurd (h.odd_of_next_pow_eq 0 false 2 (key s t)) (by decide)

/-- A realizable diagram may be equivalent to one that is not realizable: a second move on the
diagram without arrows, which is realizable, gives two crossed arrows of opposite signs. -/
theorem virtualEquiv_unknot_crossedBigon_not_isRealizable :
    ∀ s, unknotDiagram.IsRealizable ∧ VirtualEquiv unknotDiagram (crossedBigonDiagram s (-s)) ∧
      ¬ (crossedBigonDiagram s (-s)).IsRealizable :=
  fun s => ⟨isRealizable_of_arrows_eq_zero _ rfl, virtualEquiv_unknot_crossedBigon s,
    not_isRealizable_crossedBigon s (-s)⟩

/-- Not every Gauss diagram is realizable: two circles joined by a single arrow, the Gauss diagram
of the virtual Hopf link, is not. -/
theorem not_isRealizable_oneBridge :
    ∀ s, ¬ (oneBridge s).IsRealizable := by
  rintro s ⟨D, h⟩
  exact not_hasGaussDiagram_arrowGauss D s h

/-- Two circles of which the first passes twice over the second, at crossings of the same sign,
do not form a realizable Gauss diagram; nor do two circles that pass once over each other at
crossings of opposite signs. -/
theorem not_isRealizable_overlapDiagram :
    ∀ s, ¬ (overlapDiagram s s).IsRealizable ∧ ¬ (claspDiagram s (-s)).IsRealizable := by
  have key : ∀ s : ℤˣ,
      ((∑ a : Fin (overlapDiagram s s).arrows,
          if tail a ∈ (overlapDiagram s s).circle 0 ∧ head a ∈ (overlapDiagram s s).circle 1 then
            ((overlapDiagram s s).sign a : ℤ) else 0) ≠
        ∑ a : Fin (overlapDiagram s s).arrows,
          if tail a ∈ (overlapDiagram s s).circle 1 ∧ head a ∈ (overlapDiagram s s).circle 0 then
            ((overlapDiagram s s).sign a : ℤ) else 0) ∧
      ((∑ a : Fin (claspDiagram s (-s)).arrows,
          if tail a ∈ (claspDiagram s (-s)).circle 0 ∧
              head a ∈ (claspDiagram s (-s)).circle 1 then
            ((claspDiagram s (-s)).sign a : ℤ) else 0) ≠
        ∑ a : Fin (claspDiagram s (-s)).arrows,
          if tail a ∈ (claspDiagram s (-s)).circle 1 ∧
              head a ∈ (claspDiagram s (-s)).circle 0 then
            ((claspDiagram s (-s)).sign a : ℤ) else 0) := by
    decide
  exact fun s => ⟨fun h => (key s).1 (h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide)),
    fun h => (key s).2 (h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide))⟩

/-- Two circles of which the first passes twice over the second form a realizable Gauss diagram
exactly if the two crossings have opposite signs.  Such a diagram comes from two round circles in
the plane that cross twice, one of them passing over the other at both crossings: a diagram of the
trivial link with two components. -/
theorem isRealizable_overlapDiagram_iff :
    ∀ s t, (overlapDiagram s t).IsRealizable ↔ s * t = -1 := by
  intro s t
  constructor
  · intro h
    have key : ∀ s t : ℤˣ,
        ((∑ a : Fin (overlapDiagram s t).arrows,
            if tail a ∈ (overlapDiagram s t).circle 0 ∧
                head a ∈ (overlapDiagram s t).circle 1 then
              ((overlapDiagram s t).sign a : ℤ) else 0) =
          ∑ a : Fin (overlapDiagram s t).arrows,
            if tail a ∈ (overlapDiagram s t).circle 1 ∧
                head a ∈ (overlapDiagram s t).circle 0 then
              ((overlapDiagram s t).sign a : ℤ) else 0) → s * t = -1 := by
      decide
    exact key s t (h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide))
  · intro h
    obtain ⟨D, hD, ho, ho', -, -⟩ := exists_hasGaussDiagram_stacked
    have h1 : (underlapDiagram s t).IsRealizable :=
      ⟨D, (hasGaussDiagram_stacked_iff hD ho ho' s t).2 h⟩
    exact h1.iso (iso_overlap_underlap s t).symm

/-- Two circles that pass once over each other form a realizable Gauss diagram exactly if the two
crossings have the same sign.  For the sign `1` the diagram comes from two round circles in the
plane that cross twice, each passing over the other once, a diagram of the Hopf link; for the
sign `-1` it comes from the mirror image. -/
theorem isRealizable_claspDiagram_iff :
    ∀ s t, (claspDiagram s t).IsRealizable ↔ s = t := by
  intro s t
  constructor
  · intro h
    have key : ∀ s t : ℤˣ,
        ((∑ a : Fin (claspDiagram s t).arrows,
            if tail a ∈ (claspDiagram s t).circle 0 ∧
                head a ∈ (claspDiagram s t).circle 1 then
              ((claspDiagram s t).sign a : ℤ) else 0) =
          ∑ a : Fin (claspDiagram s t).arrows,
            if tail a ∈ (claspDiagram s t).circle 1 ∧
                head a ∈ (claspDiagram s t).circle 0 then
              ((claspDiagram s t).sign a : ℤ) else 0) → s = t := by
      decide
    exact key s t (h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide))
  · rintro rfl
    obtain ⟨D, -, -, -, hG, -⟩ := exists_hasGaussDiagram_clasp
    have h1 : (claspDiagram 1 1).IsRealizable := ⟨D, hG⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact h1
    · exact h1.mirror.iso (by decide)

/-! ### Chains of moves through diagrams of one kind -/

/-- The two ends of a chain through diagrams with the property `P` have the property. -/
theorem RealizableEquiv.ChainThrough.and {P : GaussDiagramB n → Prop} {D D' : GaussDiagramB n}
    (h : RealizableEquiv.ChainThrough P D D') : P D ∧ P D' :=
  ⟨h.1, h.2.1⟩

/-- Diagrams joined by a chain through diagrams with the property `P` are virtually
equivalent. -/
theorem RealizableEquiv.ChainThrough.virtualEquiv {P : GaussDiagramB n → Prop}
    {D D' : GaussDiagramB n} (h : RealizableEquiv.ChainThrough P D D') : D.VirtualEquiv D' :=
  Relation.EqvGen.mono (fun _ _ h => h.2.2) _ _ h.2.2

/-- For the property that every Gauss diagram has, the relation is virtual equivalence. -/
theorem chainThrough_true_iff {D D' : GaussDiagramB n} :
    RealizableEquiv.ChainThrough (fun _ => True) D D' ↔ D.VirtualEquiv D' :=
  ⟨fun h => h.virtualEquiv,
    fun h => ⟨trivial, trivial, Relation.EqvGen.mono (fun _ _ h => ⟨trivial, trivial, h⟩) _ _ h⟩⟩

/-- A chain through diagrams with the property `P` is a chain through diagrams with any weaker
property. -/
theorem RealizableEquiv.ChainThrough.mono {P Q : GaussDiagramB n → Prop} (hPQ : ∀ A, P A → Q A)
    {D D' : GaussDiagramB n} (h : RealizableEquiv.ChainThrough P D D') :
    RealizableEquiv.ChainThrough Q D D' :=
  ⟨hPQ _ h.1, hPQ _ h.2.1,
    Relation.EqvGen.mono (fun _ _ h => ⟨hPQ _ h.1, hPQ _ h.2.1, h.2.2⟩) _ _ h.2.2⟩

/-- One step between two diagrams with the property `P` is a chain through such diagrams. -/
theorem VirtualEquiv.Step.chainThrough {P : GaussDiagramB n → Prop} {D D' : GaussDiagramB n}
    (h : VirtualEquiv.Step D D') (hD : P D) (hD' : P D') : RealizableEquiv.ChainThrough P D D' :=
  ⟨hD, hD', Relation.EqvGen.rel _ _ ⟨hD, hD', h⟩⟩

/-- On the diagrams with the property `P` the relation is reflexive. -/
theorem RealizableEquiv.ChainThrough.refl {P : GaussDiagramB n → Prop} {D : GaussDiagramB n}
    (h : P D) : RealizableEquiv.ChainThrough P D D :=
  ⟨h, h, Relation.EqvGen.refl _⟩

/-- The relation is symmetric: the moves are used in both directions. -/
theorem RealizableEquiv.ChainThrough.symm {P : GaussDiagramB n → Prop} {D D' : GaussDiagramB n}
    (h : RealizableEquiv.ChainThrough P D D') : RealizableEquiv.ChainThrough P D' D :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

/-- The relation is transitive: chains can be put end to end. -/
theorem RealizableEquiv.ChainThrough.trans {P : GaussDiagramB n → Prop} {D D' D'' : GaussDiagramB n}
    (h : RealizableEquiv.ChainThrough P D D') (h' : RealizableEquiv.ChainThrough P D' D'') :
    RealizableEquiv.ChainThrough P D D'' :=
  ⟨h.1, h'.2.1, Relation.EqvGen.trans _ _ _ h.2.2 h'.2.2⟩

/-- A quantity that no step between two diagrams with the property `P` changes is the same at the
two ends of a chain through such diagrams. -/
theorem RealizableEquiv.ChainThrough.eq_of_forall_step {P : GaussDiagramB n → Prop} {α : Type*}
    (f : GaussDiagramB n → α)
    (hf : ∀ A B : GaussDiagramB n, P A → P B → VirtualEquiv.Step A B → f A = f B)
    {D D' : GaussDiagramB n} (h : RealizableEquiv.ChainThrough P D D') : f D = f D' := by
  obtain ⟨-, -, h⟩ := h
  induction h with
  | rel A B h => exact hf A B h.1 h.2.1 h.2.2
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- The relation says what its name says: `D` and `D'` are joined by a chain through diagrams with
the property `P` exactly if there is a list of Gauss diagrams that starts with `D` and ends with
`D'`, all of whose members have the property `P`, and in which each diagram and the next differ
by one step, taken in one direction or the other. -/
theorem chainThrough_iff_exists_isChain {P : GaussDiagramB n → Prop}
    {D D' : GaussDiagramB n} :
    RealizableEquiv.ChainThrough P D D' ↔
      ∃ l : List (GaussDiagramB n), (∀ A ∈ D :: l, P A) ∧
        List.IsChain (fun A B => VirtualEquiv.Step A B ∨ VirtualEquiv.Step B A) (D :: l) ∧
        (D :: l).getLast (List.cons_ne_nil _ _) = D' := by
  constructor
  · rintro ⟨hD, -, h⟩
    rw [← Relation.EqvGen.reflTransGen_symmGen] at h
    obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    refine ⟨l, ?_, hl.imp fun A B h => h.imp (fun h => h.2.2) fun h => h.2.2, hlast⟩
    have key : ∀ (l : List (GaussDiagramB n)) (A : GaussDiagramB n), P A →
        List.IsChain (Relation.SymmGen fun A B => P A ∧ P B ∧ VirtualEquiv.Step A B) (A :: l) →
        ∀ B ∈ A :: l, P B := by
      intro l
      induction l with
      | nil =>
        intro A hA _ B hB
        rw [List.mem_singleton] at hB
        exact hB ▸ hA
      | cons C l ih =>
        intro A hA hl B hB
        rw [List.isChain_cons_cons] at hl
        rcases List.mem_cons.1 hB with rfl | hB
        · exact hA
        · exact ih C (hl.1.elim (fun h => h.2.1) fun h => h.1) hl.2 B hB
    exact key l D hD hl
  · rintro ⟨l, hP, hl, hlast⟩
    have hl' : List.IsChain (Relation.SymmGen fun A B => P A ∧ P B ∧ VirtualEquiv.Step A B)
        (D :: l) :=
      hl.imp_of_mem_imp fun A B hA hB h =>
        h.imp (fun h => ⟨hP A hA, hP B hB, h⟩) fun h => ⟨hP B hB, hP A hA, h⟩
    have h := List.relationReflTransGen_of_exists_isChain_cons l hl' hlast
    rw [Relation.EqvGen.reflTransGen_symmGen] at h
    exact ⟨hP D List.mem_cons_self, hP D' (hlast ▸ List.getLast_mem _), h⟩

/-- The diagram without arrows and two loops on one circle are joined through the diagram with
one loop: a chain of two first moves. -/
theorem chainThrough_noArrows_twoLoops :
    ∀ s t, RealizableEquiv.ChainThrough
      (fun A => A = noArrows ∨ A = oneLoop s ∨ A = twoLoops s t)
      noArrows (twoLoops s t) := by
  intro s t
  have h1 : ∀ s, VirtualEquiv.Step noArrows (oneLoop s) := by decide
  have h2 : ∀ s t, VirtualEquiv.Step (oneLoop s) (twoLoops s t) := by decide
  exact ((h1 s).chainThrough (Or.inl rfl) (Or.inr (Or.inl rfl))).trans
    ((h2 s t).chainThrough (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))

/-- The diagrams between the two ends of a chain matter.  The diagram without arrows and two loops
on one circle are virtually equivalent, but no chain joins them through these two diagrams alone:
no single step leads from one of them to the other. -/
theorem not_chainThrough_noArrows_twoLoops :
    ∀ s t, noArrows.VirtualEquiv (twoLoops s t) ∧
      ¬ RealizableEquiv.ChainThrough (fun A => A = noArrows ∨ A = twoLoops s t)
        noArrows (twoLoops s t) := by
  intro s t
  refine ⟨(chainThrough_noArrows_twoLoops s t).virtualEquiv, fun h => ?_⟩
  have hns : ∀ s t, ¬ VirtualEquiv.Step noArrows (twoLoops s t) ∧
      ¬ VirtualEquiv.Step (twoLoops s t) noArrows := by
    decide
  have key := h.eq_of_forall_step (fun A => A.arrows) (by
    rintro A B (rfl | rfl) (rfl | rfl) hs
    · rfl
    · exact absurd hs (hns s t).1
    · exact absurd hs (hns s t).2
    · rfl)
  exact (show (0 : ℕ) ≠ 2 by decide) key

/-- A chain through two diagrams alone is a single step between them, and the third move is such
a step only for the right signs.  The trefoil diagram with one crossing changed and the diagram
with three kinks that the third move on its central triangle makes of it are joined through these
two diagrams exactly when their signs are `(s, -s, s)`: the signs of three strands of the plane
that cross each other in this way. -/
theorem chainThrough_changedTrefoil_threeKinks_iff :
    ∀ s₀ s₁ s₂, RealizableEquiv.ChainThrough
        (fun A => A = changedTrefoilDiagram ![s₀, s₁, s₂] ∨ A = threeKinksDiagram ![s₀, s₁, s₂])
        (changedTrefoilDiagram ![s₀, s₁, s₂]) (threeKinksDiagram ![s₀, s₁, s₂]) ↔
      s₀ = s₂ ∧ s₁ = -s₀ := by
  have hstep : ∀ s₀ s₁ s₂ : ℤˣ,
      (VirtualEquiv.Step (changedTrefoilDiagram ![s₀, s₁, s₂]) (threeKinksDiagram ![s₀, s₁, s₂]) ∨
        VirtualEquiv.Step (threeKinksDiagram ![s₀, s₁, s₂])
          (changedTrefoilDiagram ![s₀, s₁, s₂])) ↔
      s₀ = s₂ ∧ s₁ = -s₀ := by
    decide
  have hkink : ∀ s₀ s₁ s₂ : ℤˣ,
      (∃ a, (threeKinksDiagram ![s₀, s₁, s₂]).next (tail a) = head a) ∧
        ¬ ∃ a, (changedTrefoilDiagram ![s₀, s₁, s₂]).next (tail a) = head a := by
    decide
  intro s₀ s₁ s₂
  constructor
  · intro h
    by_contra hne
    have hns := (hstep s₀ s₁ s₂).not.2 hne
    have key := h.eq_of_forall_step (fun A => ∃ a, A.next (tail a) = head a) (by
      rintro A B (rfl | rfl) (rfl | rfl) hs
      · rfl
      · exact absurd (Or.inl hs) hns
      · exact absurd (Or.inr hs) hns
      · rfl)
    exact (hkink s₀ s₁ s₂).2 (key.mpr (hkink s₀ s₁ s₂).1)
  · intro h
    rcases (hstep s₀ s₁ s₂).2 h with hs | hs
    · exact hs.chainThrough (Or.inl rfl) (Or.inr rfl)
    · exact (hs.chainThrough (Or.inr rfl) (Or.inl rfl)).symm

/-- A chain through two diagrams alone is a single step, in one direction or the other, unless
the two diagrams are equal. -/
theorem chainThrough_pair_iff {D D' : GaussDiagramB n} :
    RealizableEquiv.ChainThrough (fun A => A = D ∨ A = D') D D' ↔
      D = D' ∨ VirtualEquiv.Step D D' ∨ VirtualEquiv.Step D' D := by
  constructor
  · intro h
    by_contra hne
    rw [not_or, not_or] at hne
    have key := h.eq_of_forall_step (fun A => A = D) (by
      rintro A B (rfl | rfl) (rfl | rfl) hst
      · rfl
      · exact absurd hst hne.2.1
      · exact absurd hst hne.2.2
      · rfl)
    exact hne.1 (Eq.mp key rfl).symm
  · rintro (rfl | h | h)
    · exact RealizableEquiv.ChainThrough.refl (Or.inl rfl)
    · exact h.chainThrough (Or.inl rfl) (Or.inr rfl)
    · exact (h.chainThrough (Or.inr rfl) (Or.inl rfl)).symm

/-- The second move needs opposite signs.  The diagram without arrows and the diagram with two
arrows of signs `s` and `t`, whose tails are neighbours and whose heads are neighbours, are joined
through these two diagrams alone exactly when `t = -s`: a strand pushed over another strand
crosses it twice, with opposite signs. -/
theorem chainThrough_unknot_bigon_iff :
    ∀ s t, RealizableEquiv.ChainThrough (fun A => A = unknotDiagram ∨ A = bigonDiagram s t)
        unknotDiagram (bigonDiagram s t) ↔ t = -s := by
  have hstep : ∀ s t : ℤˣ,
      (VirtualEquiv.Step unknotDiagram (bigonDiagram s t) ∨
        VirtualEquiv.Step (bigonDiagram s t) unknotDiagram) ↔ t = -s := by
    decide
  intro s t
  rw [chainThrough_pair_iff, ← hstep s t]
  refine ⟨?_, Or.inr⟩
  rintro (h | h)
  · exact absurd (congrArg GaussDiagramB.arrows h) (show (0 : ℕ) ≠ 2 by decide)
  · exact h

/-- A step between two diagrams with the same number of arrows that are not renumberings of each
other is a third move. -/
theorem VirtualEquiv.Step.isOmega3Move_of_arrows_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.Step D D') (hn : D'.arrows = D.arrows) (hiso : ¬ D.Iso D') :
    VirtualEquiv.IsOmega3Move D D' := by
  rcases h with h | h | h | h
  · exact absurd h hiso
  · exact absurd (hn ▸ h.arrows_eq) (by omega)
  · exact absurd (hn ▸ h.arrows_eq) (by omega)
  · exact h

/-- Chains that are one third move on three strands that run the same way.  The closures of the
braids `σ₁^e₁ σ₂^e₂ σ₁^e₃ σ₁` and `σ₂^e₃ σ₁^e₂ σ₂^e₁ σ₁` are joined through these two diagrams
alone unless the middle exponent differs from the two others, which are equal: in these two cases
no step leads from one diagram to the other. -/
theorem chainThrough_braid_iff :
    ∀ e₁ e₂ e₃, RealizableEquiv.ChainThrough
      (fun A => A = braidDiagram e₁ e₂ e₃ ![e₁, e₂, e₃, 1] ∨
        A = braidDiagram' e₁ e₂ e₃ ![e₁, e₂, e₃, 1])
      (braidDiagram e₁ e₂ e₃ ![e₁, e₂, e₃, 1]) (braidDiagram' e₁ e₂ e₃ ![e₁, e₂, e₃, 1]) ↔
      ¬ (e₁ = e₃ ∧ e₂ ≠ e₁) := by
  intro e₁ e₂ e₃
  have hiso : ∀ e₁ e₂ e₃ : ℤˣ, ¬ Iso (braidDiagram e₁ e₂ e₃ ![e₁, e₂, e₃, 1])
      (braidDiagram' e₁ e₂ e₃ ![e₁, e₂, e₃, 1]) := by
    decide
  rw [← isOmega3Move_braid_iff, chainThrough_pair_iff]
  refine ⟨?_, fun h => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))⟩
  rintro (h | h | h)
  · exact absurd (h ▸ Iso.refl _) (hiso e₁ e₂ e₃)
  · exact h.isOmega3Move_of_arrows_eq rfl (hiso e₁ e₂ e₃)
  · exact (h.isOmega3Move_of_arrows_eq rfl fun h' => hiso e₁ e₂ e₃ h'.symm).symm

/-! ### Chains of moves through realizable diagrams -/

/-- The two ends of a chain through realizable diagrams are realizable. -/
theorem RealizableEquiv.isRealizable {D D' : GaussDiagramB n} (h : D.RealizableEquiv D') :
    D.IsRealizable ∧ D'.IsRealizable :=
  RealizableEquiv.ChainThrough.and h

/-- Diagrams joined by a chain through realizable diagrams are virtually equivalent. -/
theorem RealizableEquiv.virtualEquiv {D D' : GaussDiagramB n} (h : D.RealizableEquiv D') :
    D.VirtualEquiv D' :=
  RealizableEquiv.ChainThrough.virtualEquiv h

/-- A realizable diagram is joined to itself, by the chain without moves. -/
theorem RealizableEquiv.refl {D : GaussDiagramB n} (h : D.IsRealizable) : D.RealizableEquiv D :=
  RealizableEquiv.ChainThrough.refl h

/-- The relation is symmetric: the moves are used in both directions. -/
theorem RealizableEquiv.symm {D D' : GaussDiagramB n} (h : D.RealizableEquiv D') :
    D'.RealizableEquiv D :=
  RealizableEquiv.ChainThrough.symm h

/-- The relation is transitive: chains can be put end to end. -/
theorem RealizableEquiv.trans {D D' D'' : GaussDiagramB n} (h : D.RealizableEquiv D')
    (h' : D'.RealizableEquiv D'') : D.RealizableEquiv D'' :=
  RealizableEquiv.ChainThrough.trans h h'

/-- One step between two realizable diagrams is a chain through realizable diagrams. -/
theorem VirtualEquiv.Step.realizableEquiv {D D' : GaussDiagramB n} (h : VirtualEquiv.Step D D')
    (hD : D.IsRealizable) (hD' : D'.IsRealizable) : D.RealizableEquiv D' :=
  h.chainThrough hD hD'

/-- The relation says what the source says: `D` and `D'` are joined by a chain through realizable
diagrams exactly if there is a list of Gauss diagrams that starts with `D` and ends with `D'`,
all of whose members are realizable, and in which each diagram and the next differ by one
renumbering or Reidemeister move, taken in one direction or the other. -/
theorem realizableEquiv_iff_exists_isChain {D D' : GaussDiagramB n} :
    D.RealizableEquiv D' ↔
      ∃ l : List (GaussDiagramB n), (∀ A ∈ D :: l, A.IsRealizable) ∧
        List.IsChain (fun A B => VirtualEquiv.Step A B ∨ VirtualEquiv.Step B A) (D :: l) ∧
        (D :: l).getLast (List.cons_ne_nil _ _) = D' :=
  chainThrough_iff_exists_isChain

/-- A chain through realizable diagrams: the Gauss diagrams of the round circle, of the mirror
image of the figure-eight curve and of a Lissajous curve with two loops, joined by two first
moves. -/
theorem realizableEquiv_noArrows_twoLoops : noArrows.RealizableEquiv (twoLoops (-1) (-1)) := by
  have h1 : VirtualEquiv.Step noArrows (oneLoop (-1)) := by decide
  have h2 : VirtualEquiv.Step (oneLoop (-1)) (twoLoops (-1) (-1)) := by decide
  exact (h1.realizableEquiv isRealizable_noArrows (isRealizable_oneLoop _)).trans
    (h2.realizableEquiv (isRealizable_oneLoop _) (isRealizable_twoLoops _))

/-- A chain through realizable diagrams does not start at a diagram that is not realizable, not
even the chain without moves. -/
theorem not_realizableEquiv_oneBridge : ∀ s, ¬ (oneBridge s).RealizableEquiv (oneBridge s) :=
  fun s h => not_isRealizable_oneBridge s h.1

/-- Chains through realizable diagrams are fewer than chains of moves: the diagram without arrows
and two crossed arrows of opposite signs are virtually equivalent, by one second move, and no
chain through realizable diagrams joins them. -/
theorem not_realizableEquiv_crossedBigon :
    ∀ s, unknotDiagram.VirtualEquiv (crossedBigonDiagram s (-s)) ∧
      ¬ unknotDiagram.RealizableEquiv (crossedBigonDiagram s (-s)) :=
  fun s => ⟨virtualEquiv_unknot_crossedBigon s,
    fun h => not_isRealizable_crossedBigon s (-s) h.2.1⟩

/-- Two realizable diagrams that no chain joins.  The diagram of the Hopf link and the diagram of
two circles of which the first passes twice over the second are both realizable, and no chain of
moves joins them, through realizable diagrams or not: the sum of the signs of the arrows between
different circles does not change along a chain. -/
theorem not_realizableEquiv_clasp_overlap :
    ∀ s, (claspDiagram s s).IsRealizable ∧ (overlapDiagram s (-s)).IsRealizable ∧
      ¬ (claspDiagram s s).RealizableEquiv (overlapDiagram s (-s)) := by
  have hw : ∀ s : ℤˣ, (claspDiagram s s).mixedWrithe ≠ (overlapDiagram s (-s)).mixedWrithe := by
    decide
  have hs : ∀ s : ℤˣ, s * -s = -1 := by decide
  exact fun s => ⟨(isRealizable_claspDiagram_iff s s).2 rfl,
    (isRealizable_overlapDiagram_iff s (-s)).2 (hs s), fun h => hw s h.virtualEquiv.mixedWrithe_eq⟩

/-! ### Gauss diagrams of the diagrams of isotopic links -/

/-- Reidemeister moves on plane diagrams are Reidemeister moves on Gauss diagrams.  If two plane
diagrams are related by isotopies of the plane and Reidemeister moves, then their Gauss diagrams
are joined by a chain through realizable diagrams: the Gauss diagrams of the plane diagrams
between them. -/
theorem realizableEquiv_of_reidemeisterEquivalent {D D' : PlaneDiagram n}
    (h : D.ReidemeisterEquivalent D') {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G)
    (hG' : D'.HasGaussDiagram G') : G.RealizableEquiv G' :=
  h.realizableEquiv hG hG'

/-- The Gauss diagram of a link is well defined up to chains through realizable diagrams.  If `D`
and `D'` are plane diagrams of two isotopic links in `ℝ³`, with Gauss diagrams `G` and `G'`, then
`G` and `G'` are joined by a chain of renumberings and Reidemeister moves on Gauss diagrams that
goes only through realizable diagrams.  In particular all the Gauss diagrams of all the plane
diagrams of one link are joined in this way. -/
theorem realizableEquiv_of_isDiagramOf
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {D D' : PlaneDiagram n} (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L')
    {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    G.RealizableEquiv G' := by
  obtain ⟨L₁, h1, hD₁⟩ := hD
  obtain ⟨L₂, h2, hD₂⟩ := hD'
  exact Diagram.realizableEquiv_of_isotopic ((h1.symm.trans h).trans h2) hD₁ hD₂ hG hG'

/-- Links give classes of realizable Gauss diagrams.  Every link in `ℝ³` with `n` components has a
plane diagram with a Gauss diagram, which is realizable; and there is a map `φ` from the isotopy
classes of these links to the classes of Gauss diagrams on `n` circles under chains of moves
through realizable diagrams, which sends the class of a link `L` to the class of `G` whenever `G`
is a Gauss diagram of a plane diagram of `L`. -/
theorem exists_map_isotopic_realizableEquiv :
    (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∃ (D : PlaneDiagram n) (G : GaussDiagramB n),
        D.IsDiagramOf L ∧ D.HasGaussDiagram G ∧ G.IsRealizable) ∧
    ∃ φ : Quot (Knot.Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := n)) → Quot (RealizableEquiv (n := n)),
      ∀ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n) (G : GaussDiagramB n),
        D.IsDiagramOf L → D.HasGaussDiagram G → φ (Quot.mk _ L) = Quot.mk _ G := by
  have hex : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∃ (D : PlaneDiagram n) (G : GaussDiagramB n), D.IsDiagramOf L ∧ D.HasGaussDiagram G := by
    intro L
    obtain ⟨D, hD⟩ := L.exists_isDiagramOf
    obtain ⟨G, hG⟩ := D.exists_hasGaussDiagram
    exact ⟨D, G, hD, hG⟩
  refine ⟨fun L => ?_, ?_⟩
  · obtain ⟨D, G, hD, hG⟩ := hex L
    exact ⟨D, G, hD, hG, D, hG⟩
  · choose D₀ G₀ hD₀ hG₀ using hex
    refine ⟨Quot.lift (fun L => Quot.mk _ (G₀ L)) fun L L' h =>
      Quot.sound (realizableEquiv_of_isDiagramOf h (hD₀ L) (hD₀ L') (hG₀ L) (hG₀ L')), ?_⟩
    intro L D G hD hG
    exact Quot.sound (realizableEquiv_of_isDiagramOf (Knot.Link.IsotopicB.refl L) (hD₀ L) hD
      (hG₀ L) hG)

end GaussDiagramB
