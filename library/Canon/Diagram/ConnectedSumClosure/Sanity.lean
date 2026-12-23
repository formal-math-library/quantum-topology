import Canon.Diagram.ConnectedSumClosure
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.ConnectSumConnected
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.FurtherTheory.SawollekSplit
import Mathlib.Tactic

/-!
# Tests of iterated connected sums of diagrams
-/

namespace Diagram.PD.ConnectedSumClosureSanity

open Example FurtherTheory.Sawollek

/-- A diagram with the property is a sum of itself. -/
theorem isConnectedSumOf_trefoil :
    trefoilLeft.IsConnectedSumOf fun D => D.IsConnected ∧ D.IsAlternating :=
  .of ⟨by decide, by decide⟩ (Iso.refl _)

/-- The two ways of joining two trefoils: one gives an alternating diagram, the other one that is
not alternating, and both are connected sums of alternating diagrams. -/
theorem isConnectedSumOf_two_trefoils :
    ∃ a b a' b',
      (trefoilLeft.connectSum a trefoilRight b).IsAlternating ∧
      ¬ (trefoilLeft.connectSum a' trefoilRight b').IsAlternating ∧
      (trefoilLeft.connectSum a trefoilRight b).IsConnectedSumOf
          (fun D => D.IsConnected ∧ D.IsAlternating) ∧
      (trefoilLeft.connectSum a' trefoilRight b').IsConnectedSumOf
          (fun D => D.IsConnected ∧ D.IsAlternating) := by
  refine ⟨(⟨0, by decide⟩, 1), (⟨0, by decide⟩, 0), (⟨0, by decide⟩, 1), (⟨0, by decide⟩, 1),
    by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals
    exact .sum _ _ (.of ⟨by decide, by decide⟩ (Iso.refl _))
      (.of ⟨by decide, by decide⟩ (Iso.refl _)) (Iso.refl _)

/-- The connected sum of three diagrams is a sum. -/
theorem isConnectedSumOf_three (P : PD → Prop) {D₁ D₂ D₃ : PD} (h₁ : P D₁) (h₂ : P D₂)
    (h₃ : P D₃) (a : D₁.Dart) (b : D₂.Dart) (x : (D₁.connectSum a D₂ b).Dart) (y : D₃.Dart) :
    ((D₁.connectSum a D₂ b).connectSum x D₃ y).IsConnectedSumOf P :=
  .sum x y (.sum a b (.of h₁ (Iso.refl _)) (.of h₂ (Iso.refl _)) (Iso.refl _))
    (.of h₃ (Iso.refl _)) (Iso.refl _)

/-- A sum of diagrams whose crossing numbers are multiples of three has such a number. -/
theorem three_dvd {D : PD} (h : D.IsConnectedSumOf fun D' => 3 ∣ D'.numCrossings) :
    3 ∣ D.numCrossings := by
  induction h with
  | of h e =>
    obtain ⟨-, e, -⟩ := e
    have hc := Fintype.card_congr e
    simp only [Fintype.card_fin] at hc
    rwa [hc]
  | @sum E E₁ E₂ a b _ _ h i₁ i₂ =>
    obtain ⟨-, e, -⟩ := h
    have hc : E.numCrossings = E₁.numCrossings + E₂.numCrossings := by
      simpa [connectSum_numCrossings] using Fintype.card_congr e
    omega

/-- A sum of diagrams with three crossings has a multiple of three crossings. -/
theorem three_dvd_of_three {D : PD} (h : D.IsConnectedSumOf fun D' => D'.numCrossings = 3) :
    3 ∣ D.numCrossings := by
  refine three_dvd ?_
  induction h with
  | of h e => exact .of (dvd_of_eq h.symm) e
  | sum a b _ _ h i₁ i₂ => exact .sum a b i₁ i₂ h

/-- The figure-eight diagram is no connected sum of diagrams with three crossings, the sum of two
trefoils is one. -/
theorem isConnectedSumOf_three_crossings :
    (¬ figureEight.IsConnectedSumOf fun D => D.numCrossings = 3) ∧
      (trefoilLeft.connectSum (⟨0, by decide⟩, 1) trefoilRight (⟨0, by decide⟩, 1)).IsConnectedSumOf
        fun D => D.numCrossings = 3 := by
  refine ⟨fun h => ?_, .sum _ _ (.of rfl (Iso.refl _)) (.of rfl (Iso.refl _)) (Iso.refl _)⟩
  have := three_dvd_of_three h
  have h4 : ¬ (3 ∣ (4 : ℕ)) := by decide
  exact h4 this

/-- The unknot diagram with two crossings is a sum of the two kinks: its code becomes theirs after
a rotation of the labels at each crossing. -/
theorem isConnectedSumOf_twoCrossingUnknot :
    twoCrossingUnknot.IsConnectedSumOf fun D => D = kink ∨ D = kinkNeg := by
  refine .sum (D₁ := kink) (D₂ := kinkNeg) (⟨0, by decide⟩, 2) (⟨0, by decide⟩, 2)
    (.of (Or.inl rfl) (Iso.refl _)) (.of (Or.inr rfl) (Iso.refl _))
    ⟨rfl, Equiv.refl _, ![2, 1], ?_, ?_⟩
  all_goals decide +kernel

/-- Property. A sum of diagrams without circles free of crossings has no such circle. -/
theorem loops_eq_zero {D : PD} (h : D.IsConnectedSumOf fun D' => D'.loops = 0) : D.loops = 0 := by
  induction h with
  | of h e => rw [e.1]; exact h
  | sum a b _ _ h i₁ i₂ => rw [h.1, connectSum_loops, i₁, i₂]

/-- Non-example. The right trefoil is no sum of left trefoils. -/
theorem not_isConnectedSumOf_trefoilRight :
    ¬ trefoilRight.IsConnectedSumOf fun D => D.Iso trefoilLeft := by
  intro h
  have key : ∀ {D : PD}, D.IsConnectedSumOf (fun D' => D'.Iso trefoilLeft) →
      3 ≤ D.numCrossings ∧ (D.numCrossings = 3 → D.Iso trefoilLeft) := by
    intro D hD
    induction hD with
    | of h e =>
      have h' := e.trans h
      obtain ⟨-, f, -⟩ := id h'
      have hc := Fintype.card_congr f
      simp only [Fintype.card_fin] at hc
      exact ⟨le_of_eq (Eq.trans (by decide) hc.symm), fun _ => h'⟩
    | @sum E E₁ E₂ a b _ _ h i₁ i₂ =>
      obtain ⟨-, e, -⟩ := h
      have hc : E.numCrossings = E₁.numCrossings + E₂.numCrossings := by
        simpa [connectSum_numCrossings] using Fintype.card_congr e
      refine ⟨by omega, fun h3 => ?_⟩
      omega
  exact absurd ((key h).2 (by decide)) (by decide +kernel)

/-- The summands keep their crossing signs: the unknot diagram with two kinks of opposite hand is
no sum of kinks of one hand. -/
theorem not_isConnectedSumOf_twoCrossingUnknot :
    ¬ twoCrossingUnknot.IsConnectedSumOf fun D => D = kink := by
  intro h
  have key : ∀ {D : PD}, D.IsConnectedSumOf (fun D' => D' = kink) →
      1 ≤ D.numCrossings ∧
        (D.numCrossings = 1 → (D.numCircles fun _ => false) = kink.numCircles fun _ => false) ∧
        (D.numCrossings = 2 →
          (D.numCircles fun _ => false) + 1 = 2 * kink.numCircles fun _ => false) := by
    intro D hD
    induction hD with
    | of h e =>
      subst h
      obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 e
      have hn := hi.numCrossings_eq
      have hc := hi.numCircles_eq fun _ => false
      have hk : kink.numCrossings = 1 := rfl
      exact ⟨by omega, fun _ => hc, fun h2 => absurd h2 (by omega)⟩
    | @sum E E₁ E₂ a b h₁ h₂ h i₁ i₂ =>
      obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 h
      have hc : E.numCrossings = E₁.numCrossings + E₂.numCrossings := hi.numCrossings_eq
      refine ⟨by omega, fun h1 => absurd h1 (by omega), fun h2 => ?_⟩
      have h3 := hi.numCircles_eq fun _ => false
      have h4 := numCircles_connectSum_add_one (a := a) (b := b) fun _ => false
      have h5 := i₁.2.1 (by omega)
      have h6 := i₂.2.1 (by omega)
      omega
  exact absurd ((key h).2.2 (by decide)) (by decide +kernel)

/-- Relabelling does not matter: the unknot diagram with two crossings, a relabelled sum of two
kinks, is a sum of that one diagram. -/
theorem isConnectedSumOf_relabelled :
    twoCrossingUnknot.IsConnectedSumOf fun D =>
      D = kink.connectSum (⟨0, by decide⟩, 2) kinkNeg (⟨0, by decide⟩, 2) :=
  .of rfl ⟨rfl, Equiv.refl _, ![2, 1], by decide +kernel, by decide +kernel⟩

/-- Property. A relabelled form of a sum is a sum. -/
theorem isConnectedSumOf_relabelling {P : PD → Prop} {D E : PD} (e : D.Iso E)
    (h : E.IsConnectedSumOf P) : D.IsConnectedSumOf P := by
  cases h with
  | of h e' => exact .of h (e.trans e')
  | sum a b h₁ h₂ h => exact .sum a b h₁ h₂ (e.trans h)

/-- Property. Joining along cut arcs connects: a sum of connected diagrams is connected. -/
theorem isConnected_of_sum {D : PD} (h : D.IsConnectedSumOf fun D' => D'.IsConnected) :
    D.IsConnected := by
  induction h with
  | of h e =>
    obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 e
    exact (isConnected_iff_numPieces_add_loops _).2
      (by rw [hi.numPieces_eq, hi.1]; exact (isConnected_iff_numPieces_add_loops _).1 h)
  | sum a b _ _ h i₁ i₂ =>
    obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 h
    exact (isConnected_iff_numPieces_add_loops _).2 (by
      rw [hi.numPieces_eq, hi.1]
      exact (isConnected_iff_numPieces_add_loops _).1
        (isConnected_connectSum (a := a) (b := b) i₁ i₂))

/-- The joining at work on two curls: the two cut arcs become the two arcs between the crossings,
crosswise, and each curl keeps its other arc. -/
theorem edge_connectSum_kinks :
    (((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
        (((0 : Fin 2) : Fin (1 + 1)), 0)).1.val = 1 ∧
        ((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
            (((0 : Fin 2) : Fin (1 + 1)), 0)).2 = 1) ∧
      (((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
          (((0 : Fin 2) : Fin (1 + 1)), 1)).1.val = 1 ∧
        ((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
            (((0 : Fin 2) : Fin (1 + 1)), 1)).2 = 0) ∧
      (((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
          (((0 : Fin 2) : Fin (1 + 1)), 2)).1.val = 0 ∧
        ((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
            (((0 : Fin 2) : Fin (1 + 1)), 2)).2 = 3) ∧
      (((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
          (((1 : Fin 2) : Fin (1 + 1)), 2)).1.val = 1 ∧
        ((kink.connectSum ((0 : Fin 1), 0) kinkNeg ((0 : Fin 1), 0)).edge
            (((1 : Fin 2) : Fin (1 + 1)), 2)).2 = 3) := by
  decide +kernel

/-- Non-example. The Hopf link diagram has as many crossings as two curls together, but it is no
sum of diagrams with one crossing: in such a sum the arcs that are not cut are kept, so some arc
runs from a crossing back to itself. -/
theorem not_isConnectedSumOf_hopf :
    ¬ hopf.IsConnectedSumOf fun D => D.numCrossings = 1 := by
  intro h
  have key : ∀ {D : PD}, D.IsConnectedSumOf (fun D' => D'.numCrossings = 1) →
      0 < D.numCrossings ∧ (D.numCrossings ≤ 2 → ∃ d, (D.edge d).1 = d.1) := by
    intro D hD
    induction hD with
    | @of E E' h e =>
      obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 e
      have hn := hi.numCrossings_eq
      have : Subsingleton E.Crossing := Fin.subsingleton_iff_le_one.2 (by omega)
      exact ⟨by omega, fun _ => ⟨(⟨0, by omega⟩, 0), Subsingleton.elim _ _⟩⟩
    | @sum E E₁ E₂ a b _ _ h i₁ i₂ =>
      obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 h
      have hn : E.numCrossings = E₁.numCrossings + E₂.numCrossings := hi.numCrossings_eq
      refine ⟨by omega, fun h2 => ?_⟩
      have : Subsingleton E₁.Crossing := Fin.subsingleton_iff_le_one.2 (by omega)
      obtain ⟨i, hia, hib⟩ := (by decide : ∀ u v : ZMod 4, ∃ i, i ≠ u ∧ i ≠ v) a.2 (E₁.edge a).2
      have he := connectSum_edge_sumInl_of_ne (a := a) (b := b) (d := (a.1, i))
        (fun e => hia (congrArg Prod.snd e)) fun e => hib (congrArg Prod.snd e)
      refine ⟨hi.dartEquiv.symm (sumInl a b (a.1, i)), ?_⟩
      have h1 := hi.edge_dartEquiv (hi.dartEquiv.symm (sumInl a b (a.1, i)))
      rw [Equiv.apply_symm_apply, he] at h1
      have h3 : hi.dartEquiv.symm (sumInl a b (E₁.edge (a.1, i))) =
          E.edge (hi.dartEquiv.symm (sumInl a b (a.1, i))) := by
        rw [h1, Equiv.symm_apply_apply]
      rw [← h3]
      show f.symm (sumInl a b (E₁.edge (a.1, i))).1 = f.symm (sumInl a b (a.1, i)).1
      exact congrArg (fun c => f.symm (Fin.castAdd E₂.numCrossings c)) (Subsingleton.elim _ _)
  exact absurd ((key h).2 (by decide)) (by decide)

/-! ### Circles without crossings -/

/-- Connected sums in which circles without crossings may be cut as well.  When a circle beside `D₁`
is cut and joined to a diagram `D₂`, which is not empty, the result is `D₁` and `D₂` side by
side. -/
inductive IsWideSumOf (P : PD → Prop) : PD → Prop
  | of {D D' : PD} (h : P D') (e : D.Iso D') : IsWideSumOf P D
  | sum {D D₁ D₂ : PD} (a : D₁.Dart) (b : D₂.Dart) (h₁ : IsWideSumOf P D₁)
      (h₂ : IsWideSumOf P D₂) (h : D.Iso (D₁.connectSum a D₂ b)) : IsWideSumOf P D
  | circle {D D₁ D₂ : PD} (h₁ : IsWideSumOf P D₁.addLoop) (h₂ : IsWideSumOf P D₂)
      (h₀ : 0 < D₂.numCrossings ∨ 0 < D₂.loops) (h : D.Iso (splitCode D₁ D₂)) : IsWideSumOf P D

/-- Two diagrams side by side are connected only if one of them is empty. -/
theorem iso_of_isConnected_splitCode {D₁ D₂ : PD} (h₀ : 0 < D₂.numCrossings ∨ 0 < D₂.loops)
    (h : (splitCode D₁ D₂).IsConnected) : (splitCode D₁ D₂).Iso D₂ := by
  have hc : D₁.numCrossings = 0 := by
    by_contra h1
    let c : D₁.Crossing := ⟨0, Nat.pos_of_ne_zero h1⟩
    obtain ⟨hl, hr⟩ := h.loops_eq_zero_and_reflTransGen (inlCrossing c)
    have hl' : D₁.loops + D₂.loops = 0 := hl
    have h2 : ∀ x, ∃ c', x = inlCrossing (D₂ := D₂) (D₁ := D₁) c' := fun x => by
      induction hr x with
      | refl => exact ⟨c, rfl⟩
      | tail _ hx ih =>
        obtain ⟨c', rfl⟩ := ih
        obtain ⟨i, rfl⟩ := hx
        exact ⟨(D₁.edge (c', i)).1, congrArg Prod.fst (edge_inlDart (c', i))⟩
    obtain ⟨c', hc'⟩ := h2 (inrCrossing ⟨0, by omega⟩)
    exact inlDart_ne_inrDart (c', 0) (⟨0, by omega⟩, 0) (Prod.ext hc'.symm rfl)
  have hl : D₁.loops = 0 := by
    have h1 := (splitCode D₁ D₂).isConnected_iff_numPieces_add_loops.1 h
    have h2 : (splitCode D₁ D₂).numPieces = 0 ↔ D₁.numCrossings + D₂.numCrossings = 0 :=
      numPieces_eq_zero_iff _
    have h3 : (splitCode D₁ D₂).loops = D₁.loops + D₂.loops := rfl
    omega
  have : IsEmpty D₁.Crossing := ⟨fun c => absurd c.pos (by omega)⟩
  have hinj : Function.Injective (inrCrossing (D₁ := D₁) (D₂ := D₂)) := fun c c' hcc =>
    congrArg Prod.fst (inrDart_injective (D₁ := D₁) (a₁ := (c, 0)) (a₂ := (c', 0))
      (Prod.ext hcc rfl))
  have hsurj : Function.Surjective (inrCrossing (D₁ := D₁) (D₂ := D₂)) := fun x => by
    obtain ⟨d, hd⟩ | ⟨d, hd⟩ := exists_inlDart_or_inrDart (D₁ := D₁) (D₂ := D₂) (x, 0)
    · exact isEmptyElim d.1
    · exact ⟨d.1, (congrArg Prod.fst hd).symm⟩
  refine Iso.symm ⟨by show D₂.loops = D₁.loops + D₂.loops; omega,
    Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ => 0, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    exact edge_inrDart (c, i)
  · rw [add_zero]
    exact isOver_inrDart (c, i)

/-- Property. For connected diagrams it makes no difference whether circles without crossings may be
cut: cutting one of them adds nothing. -/
theorem isWideSumOf_iff {P : PD → Prop} {D : PD} (hD : D.IsConnected) :
    IsWideSumOf P D ↔ D.IsConnectedSumOf P := by
  have conn : ∀ {D D' : PD}, D.Iso D' → D.IsConnected → D'.IsConnected := fun e h => by
    obtain ⟨f, r, hi⟩ := (iso_iff _ _).1 e
    exact (isConnected_iff_numPieces_add_loops _).2
      (by rw [← hi.numPieces_eq, ← hi.1]; exact (isConnected_iff_numPieces_add_loops _).1 h)
  constructor
  · intro h
    induction h with
    | of h e => exact .of h e
    | sum a b _ _ h i₁ i₂ =>
      obtain ⟨c₁, c₂⟩ := (conn h hD).of_connectSum
      exact .sum a b (i₁ c₁) (i₂ c₂) h
    | circle _ _ h₀ h _ i₂ =>
      have e := iso_of_isConnected_splitCode h₀ (conn h hD)
      exact isConnectedSumOf_relabelling (h.trans e) (i₂ (conn (h.trans e) hD))
  · intro h
    clear hD
    induction h with
    | of h e => exact .of h e
    | sum a b _ _ h i₁ i₂ => exact .sum a b i₁ i₂ h

end Diagram.PD.ConnectedSumClosureSanity
