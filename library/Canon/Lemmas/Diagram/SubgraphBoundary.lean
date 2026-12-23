import Canon.Diagram.Circle
import Canon.Diagram.StateGraph
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.StateCircles.ComponentsUniv
import Canon.Lemmas.StateCircles.Oriented

/-!
# Spanning subgraphs of the all-A ribbon graph and states

The all-`A` ribbon graph of a diagram code has the circles of the all-`A` state as vertices, the
crossings as edges and, for a checkerboard colouring `χ`, the darts of one colour as half-edges;
the next half-edge at a vertex is reached along the arc and then along the `A`-smoothing, the
other half-edge of an edge is the opposite dart.  A set `T` of crossings is at the same time a
spanning subgraph and the state with the `B`-smoothing exactly at `T`.

* `Diagram.PD.card_sameCycle_boundary`: the cycles of *other half-edge on `T`, then next
  half-edge*, with one circle for each component without crossings, are as many as the circles
  of that state.
* `Diagram.PD.card_circle_components`: the components of the spanning subgraph are as many as
  `StateCircles.numComponentsB` counts, with one for each component without crossings.
* `Diagram.PD.numComponentsB_univ_eq_numPieces`: with all edges, the components are the pieces.
* `Diagram.PD.numCircles_subgraph_le`: the spanning subgraph has no more boundary circles than
  `|T| - V + 2 k` allows.
-/

open StateCircles

namespace Diagram

namespace PD

variable (D : PD)

/-- The smoothing of the state with the `B`-smoothing exactly at the crossings of `T`. -/
theorem smooth_indicator (T : Finset D.Crossing) :
    D.smooth (fun c => decide (c ∈ T)) =
      statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T := by
  funext d
  obtain ⟨c, i⟩ := d
  by_cases h : c ∈ T
  · rw [statePairing_of_mem (cr := (Prod.fst : D.Dart → D.Crossing)) (show (c, i).1 ∈ T from h),
      smooth_apply, smooth_apply, decide_eq_true h]
  · rw [statePairing_of_notMem (cr := (Prod.fst : D.Dart → D.Crossing)) (show (c, i).1 ∉ T from h),
      smooth_apply, smooth_apply, decide_eq_false h]

/-- **Boundary circles of a spanning subgraph of the all-`A` ribbon graph.**  If `next` runs along
an arc and then along the `A`-smoothing and `flip` passes to the opposite dart at the crossings of
`T`, fixing the other darts, then the cycles of `next * flip` on the darts of colour `v`, together
with the components without crossings, are as many as the circles of the state `T`. -/
theorem card_sameCycle_boundary {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {v : Bool} (T : Finset D.Crossing)
    (next flip : Equiv.Perm {d : D.Dart // χ d = v})
    (hnext : ∀ d, (next d).1 = D.smooth (fun _ => false) (D.edge d.1))
    (hflip : ∀ d, (flip d).1 = if d.1.1 ∈ T then D.opp d.1 else d.1) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (next * flip))) + D.loops =
      D.numCircles fun c => decide (c ∈ T) := by
  rw [numCircles_eq, add_left_inj]
  have hρ : ∀ d, ((flip * next) d).1 =
      D.smooth (fun c => decide (c ∈ T)) (D.edge d.1) := by
    intro d
    have hfst : (D.smooth (fun _ => false) (D.edge d.1)).1 = (D.edge d.1).1 := D.smooth_fst _ _
    rw [Equiv.Perm.mul_apply, hflip, hnext, hfst, D.smooth_indicator T]
    by_cases h : (D.edge d.1).1 ∈ T
    · rw [if_pos h, statePairing_of_mem (cr := (Prod.fst : D.Dart → D.Crossing)) h,
        ← D.smooth_true_smooth_false (D.smooth (fun _ => false) (D.edge d.1)),
        D.smooth_involutive]
    · rw [if_neg h, statePairing_of_notMem (cr := (Prod.fst : D.Dart → D.Crossing)) h]
  rw [← card_sameCycle_eq_numCircles D.edge_edge h2 (D.checkerboard_smooth h1 h2 _)
    (D.smooth_involutive _) (flip * next) hρ]
  refine Nat.card_congr (Quotient.congr flip fun a b => ?_)
  show (next * flip).SameCycle a b ↔ (flip * next).SameCycle (flip a) (flip b)
  rw [show flip * next = flip * (next * flip) * flip⁻¹ by group, Equiv.Perm.sameCycle_conj]
  simp

/-- The circles of a state are the classes of darts on one circle, with the components without
crossings. -/
theorem exists_circle_equiv (s : D.State) :
    ∃ e : Quotient (StateCircles.circleSetoid D.edge (D.smooth s)) ⊕ Fin D.loops ≃ D.Circle s,
      ∀ d, e (Sum.inl (Quotient.mk'' d)) = D.dartCircle s d := by
  let f : Quotient (StateCircles.circleSetoid D.edge (D.smooth s)) ⊕ Fin D.loops → D.Circle s :=
    Sum.elim (Quotient.lift (D.dartCircle s)
      fun a b h => (D.dartCircle_eq_iff_circleSetoid s a b).2 h) (D.loopCircle s)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun d => rfl⟩
  · rintro (p | l) (q | l') h
    · induction p using Quotient.inductionOn' with
      | h a =>
      induction q using Quotient.inductionOn' with
      | h b =>
      exact congrArg Sum.inl (Quotient.sound' ((D.dartCircle_eq_iff_circleSetoid s a b).1 h))
    · induction p using Quotient.inductionOn' with
      | h a => exact absurd h (D.dartCircle_ne_loopCircle s a l')
    · induction q using Quotient.inductionOn' with
      | h b => exact absurd h.symm (D.dartCircle_ne_loopCircle s b l)
    · exact congrArg Sum.inr (D.loopCircle_injective s h)
  · intro C
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨Sum.inl (Quotient.mk'' d), rfl⟩
    · exact ⟨Sum.inr l, rfl⟩

/-- The crossing at a dart joins the circles of the dart and of its partner in the other
smoothing, the same pair of circles for the four darts. -/
theorem sym2_dartCircle_smooth_true (d : D.Dart) :
    s(D.dartCircle (fun _ => false) d,
        D.dartCircle (fun _ => false) (D.smooth (fun _ => true) d)) =
      s(D.dartCircle (fun _ => false) (d.1, 0),
        D.dartCircle (fun _ => false) (d.1, 2)) := by
  set q := D.dartCircle (fun _ => false) with hq
  have hA : ∀ x, q (D.smooth (fun _ => false) x) = q x := D.dartCircle_smooth _
  have hBA : ∀ x, q (D.smooth (fun _ => true) x) = q (D.opp x) := fun x => by
    rw [← hA (D.smooth (fun _ => true) x), smooth_false_smooth_true]
  rw [hBA]
  obtain ⟨c, i⟩ := d
  show s(q (c, i), q (c, i + 2)) = s(q (c, 0), q (c, 2))
  have hadj : (q (c, 1) = q (c, 2) ∧ q (c, 3) = q (c, 0)) ∨
      (q (c, 1) = q (c, 0) ∧ q (c, 3) = q (c, 2)) := by
    have e1 := hA (c, 1)
    have e3 := hA (c, 3)
    rw [smooth_apply] at e1 e3
    cases hb : D.oddOver c <;> rw [hb] at e1 e3
    · exact Or.inl ⟨e1.symm, e3.symm⟩
    · exact Or.inr ⟨e1.symm, e3.symm⟩
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  · rfl
  · rcases hadj with ⟨h, h'⟩ | ⟨h, h'⟩
    · show s(q (c, 1), q (c, 3)) = _
      rw [h, h', Sym2.eq_swap]
    · show s(q (c, 1), q (c, 3)) = _
      rw [h, h']
  · exact Sym2.eq_swap
  · rcases hadj with ⟨h, h'⟩ | ⟨h, h'⟩
    · show s(q (c, 3), q (c, 1)) = _
      rw [h, h']
    · show s(q (c, 3), q (c, 1)) = _
      rw [h, h', Sym2.eq_swap]

/-- **Components of a spanning subgraph of the all-`A` ribbon graph.**  The classes of all-`A`
circles under the linking by the crossings of `T` are as many as the components that
`StateCircles` counts, and one for each component without crossings. -/
theorem card_circle_components (T : Finset D.Crossing) :
    Nat.card (Quotient (Relation.EqvGen.setoid fun u v : D.Circle (fun _ => false) =>
        ∃ c ∈ T, s(u, v) = s(D.dartCircle (fun _ => false) (c, 0),
          D.dartCircle (fun _ => false) (c, 2)))) =
      StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops := by
  obtain ⟨e, he⟩ := D.exists_circle_equiv fun _ => false
  set S := Relation.EqvGen.setoid fun u v : D.Circle (fun _ => false) =>
        ∃ c ∈ T, s(u, v) = s(D.dartCircle (fun _ => false) (c, 0),
          D.dartCircle (fun _ => false) (c, 2))
  set G := graphSetoid D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T
  let g : D.Circle (fun _ => false) → Quotient G ⊕ Fin D.loops :=
    fun u => Sum.map (Quotient.mk'' : _ → Quotient G) id (e.symm u)
  have hgd : ∀ d, g (D.dartCircle (fun _ => false) d) =
      Sum.inl (Quotient.mk'' (Quotient.mk'' d)) := fun d => by
    simp [g, ← he]
  have hg : ∀ u v, S u v → g u = g v := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨c, hc, h⟩ := h
      have key : g (D.dartCircle (fun _ => false) (c, 0)) =
          g (D.dartCircle (fun _ => false) (c, 2)) := by
        have h2 : D.dartCircle (fun _ => false) (D.smooth (fun _ => true) (c, 0)) =
            D.dartCircle (fun _ => false) (c, 2) := by
          rw [← D.dartCircle_smooth (fun _ => false) (D.smooth (fun _ => true) (c, 0)),
            smooth_false_smooth_true]
          rfl
        rw [← h2, hgd, hgd]
        exact congrArg Sum.inl (Quotient.sound' (Relation.EqvGen.rel _ _ ⟨(c, 0), hc, rfl, rfl⟩))
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact key.symm
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hG : ∀ p q, G p q → S (e (Sum.inl p)) (e (Sum.inl q)) := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨d, hd, rfl, rfl⟩ := h
      rw [he, he]
      exact Relation.EqvGen.rel _ _ ⟨d.1, hd, D.sym2_dartCircle_smooth_true d⟩
    | refl p => exact Setoid.refl' _ _
    | symm p q _ ih => exact Setoid.symm' _ ih
    | trans p q r _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
  have hsum : Nat.card (Quotient G ⊕ Fin D.loops) = Nat.card (Quotient G) + D.loops := by
    rw [Nat.card_sum, Nat.card_fin]
  refine Eq.trans ?_ hsum
  refine Nat.card_eq_of_bijective (Quotient.lift g hg) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn' with
    | h u =>
    induction q using Quotient.inductionOn' with
    | h w =>
    intro h
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective w
    have h' : Sum.map (Quotient.mk'' : _ → Quotient G) id x =
        Sum.map (Quotient.mk'' : _ → Quotient G) id y := by simpa [g] using h
    rcases x with x | x <;> rcases y with y | y
    · exact Quotient.sound' (hG x y (Quotient.exact' (Sum.inl.inj h')))
    · exact absurd h' Sum.inl_ne_inr
    · exact absurd h' Sum.inr_ne_inl
    · rw [show x = y from Sum.inr.inj h']
  · rintro (p | l)
    · induction p using Quotient.inductionOn' with
      | h u => exact ⟨Quotient.mk'' (e (Sum.inl u)), by simp [g]⟩
    · exact ⟨Quotient.mk'' (e (Sum.inr l)), by simp [g]⟩

/-- A spanning subgraph of the all-`A` ribbon graph has at most `|T| - V + 2 k` boundary circles,
so the exponent of `z` in the Bollobás–Riordan polynomial is not negative. -/
theorem numCircles_subgraph_le (T : Finset D.Crossing) :
    D.numCircles (fun c => decide (c ∈ T)) + D.numCircles (fun _ => false) ≤
      T.card + 2 * (StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
        (D.smooth fun _ => false) (Prod.fst : D.Dart → D.Crossing) T + D.loops) := by
  have h := D.isSmoothingPair.symm.numCircles_add_le T
  rw [← D.smooth_indicator T] at h
  rw [numCircles_eq, numCircles_eq]
  omega

/-- The components of the whole all-`A` state graph are the pieces of the diagram. -/
theorem numComponentsB_univ_eq_numPieces :
    StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) Finset.univ = D.numPieces := by
  rw [StateCircles.numComponentsB_univ, ← D.card_connSetoid]
  congr 2
  refine le_antisymm (Setoid.eqvGen_mono ?_) (Setoid.eqvGen_mono ?_)
  · exact fun x y h => h.imp id Or.symm
  · exact fun x y h => h.imp id Or.symm

/-- For a connected diagram the all-`A` state graph, with the components without crossings, has
one component. -/
theorem IsConnected.numComponentsB_univ_add_loops {D : PD} (hc : D.IsConnected) :
    StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) Finset.univ + D.loops = 1 := by
  rw [D.numComponentsB_univ_eq_numPieces]
  exact D.isConnected_iff_numPieces_add_loops.1 hc

end PD

end Diagram
