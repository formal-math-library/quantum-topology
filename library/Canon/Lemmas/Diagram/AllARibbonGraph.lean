import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Lemmas.Diagram.SubgraphBoundary

/-!
# The all-A ribbon graph and the states of a diagram

The edges of the all-`A` ribbon graph are the crossings, so its spanning subgraphs are the states.
This file reads the invariants of a spanning subgraph off the state.

* `Diagram.PD.exists_allARibbonGraph_edgeEquiv`: the edges are the crossings.
* `Diagram.PD.numBoundary_allARibbonGraph`: boundary circles are state circles.
* `Diagram.PD.numComponentsOn_allARibbonGraph`: components are classes of linked circles.
* `Diagram.PD.nullity_allARibbonGraph`: the nullity.
-/

open StateCircles Combinatorics

namespace Diagram

namespace PD

variable {D : PD} {χ : D.Dart → Bool}

/-- Among the darts `0` and `1` of a crossing one has each colour. -/
theorem IsCheckerboardColouring.exists_colour_eq_false (hχ : D.IsCheckerboardColouring χ)
    (c : D.Crossing) : ∃ i, χ (c, i) = false := by
  cases h : χ (c, 0)
  · exact ⟨0, h⟩
  · refine ⟨0 + 1, ?_⟩
    rw [hχ.apply_add_one, h]
    rfl

/-- The edges of the all-`A` ribbon graph are the crossings of the diagram. -/
theorem exists_allARibbonGraph_edgeEquiv (hχ : D.IsCheckerboardColouring χ) :
    ∃ e : (D.allARibbonGraph χ hχ).Edge ≃ D.Crossing,
      ∀ h, e ((D.allARibbonGraph χ hχ).edgeOf h) = h.1.1 := by
  let f : (D.allARibbonGraph χ hχ).Edge → D.Crossing :=
    Quotient.lift (fun h => h.1.1) fun a b hab => by
      rcases (hab : b = a ∨ b = _) with rfl | rfl <;> rfl
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun h => rfl⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    intro h
    obtain ⟨⟨c, i⟩, ha⟩ := a
    obtain ⟨⟨c', j⟩, hb⟩ := b
    obtain rfl : c = c' := h
    have hne : ∀ k, χ (c, k + 1) = !χ (c, k) := hχ.apply_add_one c
    have key : ∀ (x : ZMod 4 → Bool), (∀ k, x (k + 1) = !x k) → x i = false → x j = false →
        j = i ∨ j = i + 2 := by
      intro x hx hi hj
      have h4 : ∀ j i : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 1 + 1 := by decide
      rcases h4 j i with h | rfl | h | rfl
      · exact Or.inl h
      · rw [hx, hi] at hj; exact absurd hj (by decide)
      · exact Or.inr h
      · rw [hx, hx, hx, hi] at hj; exact absurd hj (by decide)
    apply Quotient.sound
    rcases key (fun k => χ (c, k)) hne ha hb with h | h
    · exact Or.inl (Subtype.ext (Prod.ext rfl h))
    · exact Or.inr (Subtype.ext (Prod.ext rfl h))
  · intro c
    obtain ⟨i, hi⟩ := hχ.exists_colour_eq_false c
    exact ⟨(D.allARibbonGraph χ hχ).edgeOf ⟨(c, i), hi⟩, rfl⟩

/-- The vertices of the all-`A` ribbon graph without half-edges are the components without
crossings. -/
theorem compl_range_vert_allARibbonGraph (hχ : D.IsCheckerboardColouring χ) :
    (Set.range (D.allARibbonGraph χ hχ).vert)ᶜ = Set.range (D.loopCircle fun _ => false) := by
  ext C
  constructor
  · intro hC
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exfalso
      apply hC
      cases hd : χ d
      · exact ⟨⟨d, hd⟩, rfl⟩
      · refine ⟨⟨D.edge d, by rw [hχ.2, hd]; rfl⟩, ?_⟩
        exact D.dartCircle_edge _ d
    · exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩ ⟨h, hh⟩
    exact D.dartCircle_ne_loopCircle _ h.1 l hh

/-- **Boundary circles are state circles.** -/
theorem numBoundary_allARibbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.allARibbonGraph χ hχ).Edge) (T : Finset D.Crossing)
    (hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈ F ↔ h.1.1 ∈ T) :
    (D.allARibbonGraph χ hχ).numBoundary F = D.numCircles fun c => decide (c ∈ T) := by
  rw [RibbonGraph.numBoundary, compl_range_vert_allARibbonGraph, Set.ncard_range_of_injective
    (D.loopCircle_injective _), Nat.card_fin]
  classical
  refine D.card_sameCycle_boundary hχ.1 hχ.2 T _ _ (fun d => rfl) fun d => ?_
  by_cases hd : d.1.1 ∈ T
  · rw [if_pos hd]
    show ((if (D.allARibbonGraph χ hχ).edgeOf d ∈ F then (D.allARibbonGraph χ hχ).flip d else d :
      {d : D.Dart // χ d = false})).1 = D.opp d.1
    rw [if_pos ((hFT d).2 hd)]
    rfl
  · rw [if_neg hd]
    show ((if (D.allARibbonGraph χ hχ).edgeOf d ∈ F then (D.allARibbonGraph χ hχ).flip d else d :
      {d : D.Dart // χ d = false})).1 = d.1
    rw [if_neg (mt (hFT d).1 hd)]

/-- The crossings of `T` link the all-`A` circles as the edges of the spanning subgraph link the
vertices, so both have the same classes. -/
theorem card_linkClasses_allARibbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.allARibbonGraph χ hχ).Edge) (T : Finset D.Crossing)
    (hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈ F ↔ h.1.1 ∈ T) :
    Nat.card (Quotient (Relation.EqvGen.setoid
        fun u v : (D.allARibbonGraph χ hχ).underlyingGraph.vertexSet =>
          ∃ e ∈ F, (D.allARibbonGraph χ hχ).underlyingGraph.IsLink e u v)) =
      StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops := by
  set q := D.dartCircle (fun _ => false) with hq
  have hopp : ∀ d, q (D.opp d) = q (D.smooth (fun _ => true) d) := fun d => by
    rw [← D.smooth_false_smooth_true d, hq, dartCircle_smooth]
  rw [← D.card_circle_components T]
  refine Nat.card_congr (Quotient.congr
    ((Equiv.Set.univ (D.Circle fun _ => false))) fun u v => ?_)
  suffices h : ∀ u v : D.Circle (fun _ => false),
      (∃ e ∈ F, (D.allARibbonGraph χ hχ).underlyingGraph.IsLink e u v) ↔
        ∃ c ∈ T, s(u, v) = s(q (c, 0), q (c, 2)) by
    constructor
    · intro huv
      induction huv with
      | rel x y hxy => exact Relation.EqvGen.rel _ _ ((h x.1 y.1).1 hxy)
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    · intro huv
      suffices key : ∀ x y : D.Circle (fun _ => false),
          Relation.EqvGen (fun a b => ∃ c ∈ T, s(a, b) = s(q (c, 0), q (c, 2))) x y →
          Relation.EqvGen (fun a b : (D.allARibbonGraph χ hχ).underlyingGraph.vertexSet =>
            ∃ e ∈ F, (D.allARibbonGraph χ hχ).underlyingGraph.IsLink e a b)
            (Equiv.Set.univ _ |>.symm x) (Equiv.Set.univ _ |>.symm y) from key _ _ huv
      intro x y hxy
      induction hxy with
      | rel a b hab => exact Relation.EqvGen.rel _ _ ((h a b).2 hab)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  intro u v
  constructor
  · rintro ⟨e, he, h, rfl, rfl, rfl⟩
    refine ⟨h.1.1, (hFT h).1 he, ?_⟩
    show s(q h.1, q (D.opp h.1)) = _
    rw [hopp]
    exact D.sym2_dartCircle_smooth_true h.1
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, hi⟩ := hχ.exists_colour_eq_false c
    have hci := D.sym2_dartCircle_smooth_true (c, i)
    rw [← hq, ← hopp] at hci
    rcases Sym2.eq_iff.1 (h.trans hci.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, (hFT (⟨(c, i), hi⟩ : {d : D.Dart // χ d = false})).2 hc,
        (⟨(c, i), hi⟩ : {d : D.Dart // χ d = false}), rfl, rfl, rfl⟩
    · refine ⟨_, (hFT (⟨(c, i), hi⟩ : {d : D.Dart // χ d = false})).2 hc,
        (⟨D.opp (c, i), (hχ.apply_opp _).trans hi⟩ : {d : D.Dart // χ d = false}), ?_, rfl, ?_⟩
      · exact RibbonGraph.edgeOf_flip _ (⟨(c, i), hi⟩ : {d : D.Dart // χ d = false})
      · exact congrArg q (D.opp_opp (c, i))

/-- The number of components of a spanning subgraph is at most the number of vertices. -/
theorem numComponentsB_add_loops_le (T : Finset D.Crossing) :
    StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops ≤ Nat.card (D.Circle fun _ => false) := by
  rw [← D.card_circle_components T]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

/-- A spanning subgraph has at most as many vertices as components and edges together. -/
theorem card_circle_le_numComponentsB_add (T : Finset D.Crossing) :
    Nat.card (D.Circle fun _ => false) ≤
      StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops + T.card := by
  rw [← D.card_circle_components T]
  have h := Setoid.card_le_card_quotient_add_card_edges
    (fun c : T => D.dartCircle (fun _ => false) (c.1, 0))
    fun c : T => D.dartCircle (fun _ => false) (c.1, 2)
  rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at h
  refine h.trans (Nat.add_le_add_right (Setoid.card_quotient_le_of_le ?_) _)
  refine Setoid.eqvGen_le ?_
  rintro u v ⟨c, hc, huv⟩
  rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Relation.EqvGen.rel _ _ ⟨⟨c, hc⟩, rfl, rfl⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨c, hc⟩, rfl, rfl⟩)

/-- **Components of a spanning subgraph.** -/
theorem numComponentsOn_allARibbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.allARibbonGraph χ hχ).Edge) (T : Finset D.Crossing)
    (hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈ F ↔ h.1.1 ∈ T) :
    (D.allARibbonGraph χ hχ).numComponentsOn F =
      StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops := by
  have h := numComponentsB_add_loops_le T
  rw [RibbonGraph.numComponentsOn, Graph.rank, card_linkClasses_allARibbonGraph hχ F T hFT]
  have hV : (D.allARibbonGraph χ hχ).underlyingGraph.vertexSet.ncard =
      Nat.card (D.Circle fun _ => false) := Set.ncard_univ _
  rw [hV]
  exact Nat.sub_sub_self h

/-- **Rank of a spanning subgraph**: vertices less components. -/
theorem rank_allARibbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.allARibbonGraph χ hχ).Edge) (T : Finset D.Crossing)
    (hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈ F ↔ h.1.1 ∈ T) :
    (D.allARibbonGraph χ hχ).underlyingGraph.rank F = Nat.card (D.Circle fun _ => false) -
      (StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops) := by
  rw [Graph.rank, card_linkClasses_allARibbonGraph hχ F T hFT]
  congr 1
  exact Set.ncard_univ _

/-- **Nullity of a spanning subgraph.** -/
theorem nullity_allARibbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Finset (D.allARibbonGraph χ hχ).Edge) (T : Finset D.Crossing)
    (hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈ (F : Set _) ↔ h.1.1 ∈ T)
    (hcard : F.card = T.card) :
    (D.allARibbonGraph χ hχ).underlyingGraph.nullity F = T.card -
      (Nat.card (D.Circle fun _ => false) -
      (StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) T + D.loops)) := by
  rw [Graph.nullity, rank_allARibbonGraph hχ F T hFT]
  congr 1
  rw [show (D.allARibbonGraph χ hχ).underlyingGraph.edgeSet = Set.univ from rfl, Set.univ_inter,
    Set.ncard_coe_finset, hcard]

/-- The components of the whole underlying graph. -/
theorem numComponentsB_underlyingGraph_allARibbonGraph (hχ : D.IsCheckerboardColouring χ) :
    (D.allARibbonGraph χ hχ).underlyingGraph.numComponentsB =
      StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) Finset.univ + D.loops := by
  rw [← card_linkClasses_allARibbonGraph hχ Set.univ Finset.univ fun h => by simp,
    Graph.numComponentsB]
  simp

end PD

end Diagram
