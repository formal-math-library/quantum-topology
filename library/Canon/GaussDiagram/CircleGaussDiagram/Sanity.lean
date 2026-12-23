/-
Tests: Gauss diagrams on one circle.
-/
import Canon.GaussDiagram.CircleGaussDiagram
import Canon.GaussDiagram.Reidemeister.Sanity
import Canon.Virtual.GaussDiagramOf.Sanity
import Canon.Virtual.VirtualKnot

/-!
# Tests: Gauss diagrams on a circle

A Gauss diagram is the class of a cyclic word in the ends of numbered arrows.  The tests say when
two words give the same Gauss diagram: exactly if a bijection between the arrows carries one
cyclic word to the other and keeps the signs.  So the starting point of the word and the numbering
of the arrows do not count, while the sign of an arrow, its direction, the direction of the circle
and the way the arrows lie with respect to each other all do.

There is one Gauss diagram without arrows and there are two with one arrow.  The number of arrows
and the sum of the signs are functions of the Gauss diagram.  Every plane knot diagram has exactly
one Gauss diagram, and that of the curve `t ↦ (sin t, cos 3t)` is computed.  Gauss diagrams map
onto virtual knots, and a kink shows that this map identifies different Gauss diagrams.
-/

namespace CircleGaussDiagram

open GaussDiagramB Diagram Diagram.PlaneDiagram

/-! ### Equality of Gauss diagrams -/

/-- Two cyclic words with numbered arrows give the same Gauss diagram exactly if a renumbering
carries one to the other. -/
theorem ofDiagram_eq_iff {D D' : GaussDiagramB 1} : ofDiagram D = ofDiagram D' ↔ D.Iso D' :=
  ⟨fun h => (Equivalence.eqvGen_iff ⟨Iso.refl, Iso.symm, Iso.trans⟩).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Two cyclic words with numbered arrows give the same Gauss diagram exactly if a bijection
between the arrows carries the cyclic word of the first to the cyclic word of the second, tails
to tails and heads to heads, and the sign of each arrow to the sign of its image. -/
theorem ofDiagram_eq_iff_exists_equiv {D D' : GaussDiagramB 1} :
    ofDiagram D = ofDiagram D' ↔
      ∃ σ : Fin D.arrows ≃ Fin D'.arrows,
        (D.circle 0).map (Prod.map σ id) = D'.circle 0 ∧ ∀ a, D.sign a = D'.sign (σ a) := by
  rw [ofDiagram_eq_iff]
  constructor
  · rintro ⟨ρ, σ, h, hs⟩
    refine ⟨σ, ?_, hs⟩
    rw [h 0]
    exact congrArg D'.circle (Subsingleton.elim _ _)
  · rintro ⟨σ, h, hs⟩
    refine ⟨1, σ, fun i => ?_, hs⟩
    rw [Subsingleton.elim i 0, h]
    rfl

/-- Every Gauss diagram is given by a cyclic word with numbered arrows. -/
theorem exists_ofDiagram_eq (G : CircleGaussDiagram) : ∃ D : GaussDiagramB 1, ofDiagram D = G :=
  Quot.exists_rep G

/-- A quantity of cyclic words with numbered arrows that no renumbering changes is a function of
the Gauss diagram, in one way only. -/
theorem existsUnique_lift {α : Type*} (f : GaussDiagramB 1 → α)
    (hf : ∀ D D' : GaussDiagramB 1, D.Iso D' → f D = f D') :
    ∃! g : CircleGaussDiagram → α, ∀ D : GaussDiagramB 1, g (ofDiagram D) = f D :=
  ⟨Quot.lift f hf, fun _ => rfl, fun g hg => funext fun G => by
    obtain ⟨D, rfl⟩ := exists_ofDiagram_eq G
    exact hg D⟩

/-- The number of arrows is a function of the Gauss diagram. -/
theorem exists_arrows :
    ∃ g : CircleGaussDiagram → ℕ, ∀ D : GaussDiagramB 1, g (ofDiagram D) = D.arrows :=
  (existsUnique_lift (fun D => D.arrows) fun _ _ h => h.arrows_eq).exists

/-- The sum of the signs of the arrows is a function of the Gauss diagram. -/
theorem exists_writhe :
    ∃ g : CircleGaussDiagram → ℤ, ∀ D : GaussDiagramB 1, g (ofDiagram D) = D.writhe :=
  (existsUnique_lift (fun D => D.writhe) fun _ _ h => h.writhe_eq).exists

/-! ### What counts and what does not -/

/-- The numbering of the arrows does not count: a kink of sign `1` followed by a kink of sign
`-1` is the same Gauss diagram as a kink of sign `-1` followed by a kink of sign `1`. -/
theorem ofDiagram_twoKinks_comm :
    ofDiagram (twoKinksDiagram 1 (-1)) = ofDiagram (twoKinksDiagram (-1) 1) :=
  ofDiagram_eq_iff.2 (by decide)

/-- The signs count: the kink of sign `1` and the kink of sign `-1` are different Gauss
diagrams. -/
theorem ofDiagram_kink_ne_kink_neg : ofDiagram (kinkDiagram 1) ≠ ofDiagram (kinkDiagram (-1)) :=
  fun h => absurd (ofDiagram_eq_iff.1 h) (by decide)

/-- The direction of each arrow counts: two kinks one after the other, and the same with the
second arrow turned around, are different Gauss diagrams. -/
theorem ofDiagram_twoKinks_ne_turned :
    ofDiagram (twoKinksDiagram 1 1) ≠
      ofDiagram
        ({ arrows := 2, circle := fun _ => ↑[tail (0 : Fin 2), head 0, head 1, tail 1],
            sign := ![1, 1], nodup := by decide, mem_iff := by decide } : GaussDiagramB 1) :=
  fun h => absurd (ofDiagram_eq_iff.1 h) (by decide)

/-- The direction of the circle counts: two kinks one after the other, and the same points met
in the opposite order, are different Gauss diagrams. -/
theorem ofDiagram_twoKinks_ne_reversed :
    ofDiagram (twoKinksDiagram 1 1) ≠
      ofDiagram
        ({ arrows := 2, circle := fun _ => ↑[head (1 : Fin 2), tail 1, head 0, tail 0],
            sign := ![1, 1], nodup := by decide, mem_iff := by decide } : GaussDiagramB 1) :=
  fun h => absurd (ofDiagram_eq_iff.1 h) (by decide)

/-- The position of the arrows with respect to each other counts: two crossed arrows and two
kinks, all of sign `1`, are different Gauss diagrams. -/
theorem ofDiagram_crossedBigon_ne_twoKinks :
    ofDiagram (crossedBigonDiagram 1 1) ≠ ofDiagram (twoKinksDiagram 1 1) :=
  fun h => absurd (ofDiagram_eq_iff.1 h) (by decide)

/-- Gauss diagrams are not taken up to Reidemeister moves: a kink is not the Gauss diagram
without arrows. -/
theorem ofDiagram_kink_ne_unknot (s : ℤˣ) :
    ofDiagram (kinkDiagram s) ≠ ofDiagram unknotDiagram :=
  fun h => absurd (ofDiagram_eq_iff.1 h).arrows_eq Nat.one_ne_zero

/-! ### Gauss diagrams with few arrows -/

/-- There is one Gauss diagram without arrows. -/
theorem ofDiagram_eq_unknot_iff (D : GaussDiagramB 1) :
    ofDiagram D = ofDiagram unknotDiagram ↔ D.arrows = 0 := by
  constructor
  · exact fun h => (ofDiagram_eq_iff.1 h).arrows_eq
  · intro h
    obtain ⟨m, c, hn, hm, sg⟩ := D
    dsimp only at h
    subst h
    refine ofDiagram_eq_iff.2 ⟨1, Equiv.refl _, fun i => ?_, fun a => a.elim0⟩
    have hc : c i = Cycle.nil := by
      induction c i using Quotient.inductionOn' with
      | h l =>
        match l with
        | [] => rfl
        | a :: _ => exact a.1.elim0
    show (c i).map (Prod.map (Equiv.refl (Fin 0)) id) = Cycle.nil
    rw [hc]
    rfl

/-- There are two Gauss diagrams with one arrow, the kinks of sign `1` and `-1`: a Gauss diagram
with one arrow is the kink with the sign of that arrow. -/
theorem exists_ofDiagram_eq_kink (D : GaussDiagramB 1) (h : D.arrows = 1) :
    ∃ s : ℤˣ, ofDiagram D = ofDiagram (kinkDiagram s) := by
  obtain ⟨m, c, hn, hm, sg⟩ := D
  dsimp only at h
  subst h
  have hc : c 0 = (↑[tail (0 : Fin 1), head 0] : Cycle (Fin 1 × Bool)) := by
    have hmem : ∀ e, e ∈ c 0 := fun e => by
      obtain ⟨i, hi⟩ := hm e
      exact (hi 0).2 (Subsingleton.elim _ _)
    have hnd := hn 0
    revert hmem hnd
    induction c 0 using Quotient.inductionOn' with
    | h l =>
      intro hmem hnd
      have hmem' : ∀ e, e ∈ l := hmem
      have hnd' : l.Nodup := hnd
      have hlen : l.length = 2 := by
        have h1 := List.toFinset_card_of_nodup hnd'
        have h2 : l.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun e => List.mem_toFinset.2 (hmem' e)
        rw [h2] at h1
        exact h1.symm
      match l, hlen, hnd' with
      | [a, b], _, hab =>
        have hne : a ≠ b := by
          intro h
          rw [h] at hab
          simp at hab
        have key : ∀ a b : Fin 1 × Bool, a ≠ b →
            (↑[a, b] : Cycle (Fin 1 × Bool)) = ↑[tail (0 : Fin 1), head 0] := by decide
        exact key a b hne
  refine ⟨sg 0, ofDiagram_eq_iff.2 ⟨1, Equiv.refl _, fun i => ?_, fun a => ?_⟩⟩
  · show (c i).map (Prod.map (Equiv.refl (Fin 1)) id) = ↑[tail (0 : Fin 1), head 0]
    rw [Subsingleton.elim i 0, hc]
    rfl
  · exact congrArg sg (Subsingleton.elim _ _)

/-! ### Gauss diagrams of plane knot diagrams -/

/-- Every plane knot diagram has exactly one Gauss diagram. -/
theorem existsUnique_of_planeDiagram (P : PlaneDiagram 1) :
    ∃! G : CircleGaussDiagram,
      ∃ D : GaussDiagramB 1, P.HasGaussDiagram D ∧ ofDiagram D = G := by
  obtain ⟨D, hD⟩ := exists_hasGaussDiagram P
  refine ⟨ofDiagram D, ⟨D, hD, rfl⟩, ?_⟩
  rintro G ⟨D', hD', rfl⟩
  obtain ⟨σ, h, hs⟩ := hD'.exists_equiv hD
  exact ofDiagram_eq_iff.2 ⟨1, σ, h, hs⟩

/-- The Gauss diagram of the plane curve `t ↦ (sin t, cos 3t)`, with the branch through the
parameters `π/6` and `7π/6` above at its two double points: two kinks of sign `-1`, and not two
kinks of sign `1`, and not the two kinks with their arrows turned around. -/
theorem exists_planeDiagram_twoKinks :
    ∃ P : PlaneDiagram 1, (∀ t, P 0 t = !₂[Real.sin t, Real.cos (3 * t)]) ∧
      (∀ s, P.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) ∧
      ∀ D : GaussDiagramB 1, P.HasGaussDiagram D →
        ofDiagram D = ofDiagram (twoKinksDiagram (-1) (-1)) ∧
          ofDiagram D ≠ ofDiagram (twoKinksDiagram 1 1) ∧
          ofDiagram D ≠ ofDiagram
            ({ arrows := 2, circle := fun _ => ↑[head (0 : Fin 2), tail 0, head 1, tail 1],
                sign := ![-1, -1], nodup := by decide, mem_iff := by decide } :
              GaussDiagramB 1) := by
  obtain ⟨P, hP, hover, hG⟩ := exists_hasGaussDiagram_lissajous
  refine ⟨P, hP, hover, fun D hD => ?_⟩
  obtain ⟨σ, h, hs⟩ := hD.exists_equiv hG
  have key : ofDiagram D = ofDiagram (twoKinksDiagram (-1) (-1)) :=
    (ofDiagram_eq_iff.2 ⟨1, σ, h, hs⟩).trans (ofDiagram_eq_iff.2 (by decide))
  rw [key]
  exact ⟨rfl, fun h => absurd (ofDiagram_eq_iff.1 h) (by decide),
    fun h => absurd (ofDiagram_eq_iff.1 h) (by decide)⟩

/-! ### Virtual knots -/

/-- Every virtual knot is the virtual knot of a Gauss diagram: a map from the Gauss diagrams onto
the virtual knots sends the class of a word to its virtual knot.  It is not injective, since it
sends a kink and the Gauss diagram without arrows to the same virtual knot. -/
theorem exists_surjective_virtualKnot :
    ∃ φ : CircleGaussDiagram → Virtual.VirtualKnot,
      (∀ D : GaussDiagramB 1, φ (ofDiagram D) = Virtual.VirtualKnot.ofDiagram D) ∧
        Function.Surjective φ ∧ ¬ Function.Injective φ := by
  refine ⟨Quot.lift Virtual.VirtualKnot.ofDiagram fun D D' h => Quot.sound h.virtualEquiv,
    fun _ => rfl, fun K => ?_, fun hinj => ?_⟩
  · obtain ⟨D, rfl⟩ := Quot.exists_rep K
    exact ⟨ofDiagram D, rfl⟩
  · refine ofDiagram_kink_ne_unknot 1 (hinj ?_)
    exact Quot.sound (virtualEquiv_kink_unknot 1)

end CircleGaussDiagram
