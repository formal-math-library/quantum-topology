import Canon.Combinatorics.RibbonGraph.BollobasRiordan.Sanity
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Diagram.TuraevGenus.Genus
import Canon.Diagram.StateGraph.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.SubgraphBoundary
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.TuraevGenus.RibbonGraph
import Mathlib.Tactic

/-!
# Tests of the all-A ribbon graph
-/

namespace Diagram.PD.AllARibbonGraphSanity

open Example Combinatorics.RibbonGraph.BollobasRiordanSanity

variable (D : PD) (χ : D.Dart → Bool) (hχ : D.IsCheckerboardColouring χ)

/-- Every diagram has a colouring from which the graph is built. -/
theorem exists_colouring : ∃ χ : D.Dart → Bool, D.IsCheckerboardColouring χ :=
  D.isPlanar.exists_checkerboard

/-- The vertices are the circles of the all-`A` state. -/
theorem card_vertices : Nat.card (D.Circle fun _ => false) = D.numCircles fun _ => false := by
  rw [Nat.card_eq_fintype_card, D.card_circle]

include hχ in
/-- Each crossing gives two half-edges. -/
theorem card_halfEdges : Nat.card {d : D.Dart // χ d = false} = 2 * D.numCrossings := by
  have hcol : ∀ c i, χ (c, i + 1) = !χ (c, i) := hχ.apply_add_one
  have key : ∀ c : D.Crossing, Fintype.card {i : ZMod 4 // χ (c, i) = false} = 2 := by
    intro c
    have k : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = !f i) →
        Fintype.card {i : ZMod 4 // f i = false} = 2 := by decide
    exact k _ (hcol c)
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun c i => χ (c, i) = false),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_congr rfl fun c _ => key c]
  simp [mul_comm]

/-- There is one edge for each crossing. -/
theorem card_edge : Nat.card (D.allARibbonGraph χ hχ).Edge = D.numCrossings := by
  have h := card_halfEdges_in (D.allARibbonGraph χ hχ) Set.univ
  rw [Set.ncard_univ] at h
  have : Nat.card {h : {d : D.Dart // χ d = false} //
      (D.allARibbonGraph χ hχ).edgeOf h ∈ Set.univ} = Nat.card {d : D.Dart // χ d = false} :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun h => Set.mem_univ _)
  rw [this, card_halfEdges D χ hχ] at h
  omega

/-- The edge at a half-edge links the circles that the crossing links in the state graph. -/
theorem isLink_stateGraph (h : {d : D.Dart // χ d = false}) :
    (D.stateGraph fun _ => false).IsLink h.1.1 ((D.allARibbonGraph χ hχ).vert h)
      ((D.allARibbonGraph χ hχ).vert ((D.allARibbonGraph χ hχ).flip h)) :=
  StateGraphSanity.isLink_stateGraph_opp D _ h.1

/-- Every link of the state graph is one of the ribbon graph. -/
theorem exists_link {c : D.Crossing} {u v : D.Circle fun _ => false}
    (h : (D.stateGraph fun _ => false).IsLink c u v) :
    ∃ e, (D.allARibbonGraph χ hχ).underlyingGraph.IsLink e u v := by
  obtain ⟨i, hi⟩ : ∃ i, χ (c, i) = false := by
    cases h0 : χ (c, 0)
    · exact ⟨0, h0⟩
    · exact ⟨0 + 1, by rw [hχ.apply_add_one, h0]; rfl⟩
  rcases (isLink_stateGraph D χ hχ ⟨(c, i), hi⟩).eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, ⟨(c, i), hi⟩, rfl, h1, h2⟩
  · exact ⟨_, ((D.allARibbonGraph χ hχ).underlyingGraph.isLink_symm (Set.mem_univ _)).symm _ _
      ⟨⟨(c, i), hi⟩, rfl, h1, h2⟩⟩

/-- The vertices without half-edges are the components without crossings. -/
theorem card_isolated :
    (Set.range (D.allARibbonGraph χ hχ).vert)ᶜ.ncard = D.loops := by
  have h : (Set.range (D.allARibbonGraph χ hχ).vert)ᶜ = Set.range (D.loopCircle fun _ => false) := by
    ext C
    constructor
    · intro hC
      rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · refine absurd ?_ hC
        cases hd : χ d
        · exact ⟨⟨d, hd⟩, rfl⟩
        · exact ⟨⟨D.edge d, by rw [hχ.2, hd]; rfl⟩, D.dartCircle_edge _ d⟩
      · exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩ ⟨d, hd⟩
      exact D.dartCircle_ne_loopCircle _ _ l hd
  rw [h, Set.ncard_range_of_injective (D.loopCircle_injective _), Nat.card_fin]

/-- The boundary circles of the whole graph, as a count of cycles. -/
theorem numBoundary_univ :
    (D.allARibbonGraph χ hχ).numBoundary Set.univ =
      Diagram.numCycles ((D.allARibbonGraph χ hχ).next *
        Function.Involutive.toPerm (D.allARibbonGraph χ hχ).flip
          (D.allARibbonGraph χ hχ).flip_flip) + D.loops := by
  rw [Combinatorics.RibbonGraph.numBoundary, card_isolated, card_cycles,
    show (D.allARibbonGraph χ hχ).flipOn Set.univ = Function.Involutive.toPerm _
        (D.allARibbonGraph χ hχ).flip_flip from
      Equiv.ext fun h => congrFun (flipOn_univ _) h]

/-- The boundary circles of a spanning subgraph are the circles of the state with the
`B`-smoothing at its crossings. -/
theorem numBoundary_eq_numCircles (T : Finset D.Crossing) :
    (D.allARibbonGraph χ hχ).numBoundary
        ((D.allARibbonGraph χ hχ).edgeOf '' {h | h.1.1 ∈ T}) =
      D.numCircles fun c => decide (c ∈ T) := by
  classical
  have hFT : ∀ h, (D.allARibbonGraph χ hχ).edgeOf h ∈
      (D.allARibbonGraph χ hχ).edgeOf '' {h | h.1.1 ∈ T} ↔ h.1.1 ∈ T := by
    refine fun h => ⟨?_, fun hh => ⟨h, hh, rfl⟩⟩
    rintro ⟨h', hh', e⟩
    rcases (Quotient.exact e : h = h' ∨ h = _) with rfl | rfl <;> exact hh'
  rw [Combinatorics.RibbonGraph.numBoundary, card_isolated]
  refine D.card_sameCycle_boundary hχ.1 hχ.2 T _ _ (fun d => rfl) fun d => ?_
  by_cases hd : d.1.1 ∈ T
  · rw [if_pos hd]
    exact congrArg Subtype.val (if_pos ((hFT d).2 hd))
  · rw [if_neg hd]
    exact congrArg Subtype.val (if_neg (mt (hFT d).1 hd))

/-- The faces of the graph are the circles of the all-`B` state: the graph of the all-`A` state and
that of the all-`B` state are dual. -/
theorem numBoundary_univ_eq_numCircles :
    (D.allARibbonGraph χ hχ).numBoundary Set.univ = D.numCircles fun _ => true := by
  have h := numBoundary_eq_numCircles D χ hχ Finset.univ
  simp only [Finset.mem_univ, Set.ofPred_true, decide_true] at h
  rw [← h, Set.image_univ, Set.range_eq_univ.2]
  exact fun e => Quotient.exists_rep e

/-- A graph in which every two vertices are linked is connected. -/
theorem numComponentsOn_univ_eq_one [Nonempty (D.Circle fun _ => false)]
    (h : ∀ u v : D.Circle fun _ => false, u = v ∨ ∃ c, (D.stateGraph fun _ => false).IsLink c u v) :
    (D.allARibbonGraph χ hχ).numComponentsOn Set.univ = 1 := by
  rw [numComponentsOn_eq]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩,
    ⟨Quotient.mk _ ⟨Classical.arbitrary _, Set.mem_univ _⟩⟩⟩
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      refine Quotient.sound ?_
      rcases h x.1 y.1 with e | ⟨c, e⟩
      · rw [Subtype.ext e]
      · obtain ⟨f, hf⟩ := exists_link D χ hχ e
        exact Relation.EqvGen.rel _ _ ⟨f, Set.mem_univ _, hf⟩

/-- The genus of the graph, from its counts. -/
theorem genus_eq {b : ℕ} (hb : (D.allARibbonGraph χ hχ).numBoundary Set.univ = b)
    (hk : (D.allARibbonGraph χ hχ).numComponentsOn Set.univ = 1) :
    2 * ((D.allARibbonGraph χ hχ).genus : ℤ) =
      2 + (D.numCrossings : ℤ) - D.numCircles (fun _ => false) - b := by
  have h := two_mul_genus (D.allARibbonGraph χ hχ)
  rw [hb, hk, card_vertices, card_edge] at h
  omega

/-- Exchanging the two colours gives the same graph with every cyclic order reversed: there is a
bijection of the half-edges that keeps the vertices and the edges and turns the successor into
the predecessor. -/
theorem exists_reversed_of_swap (hχ' : D.IsCheckerboardColouring fun d => !χ d) :
    ∃ Φ : {d : D.Dart // χ d = false} ≃ {d : D.Dart // (!χ d) = false},
      ∀ h, (D.allARibbonGraph _ hχ').vert (Φ h) = (D.allARibbonGraph χ hχ).vert h ∧
        (D.allARibbonGraph _ hχ').flip (Φ h) = Φ ((D.allARibbonGraph χ hχ).flip h) ∧
        (D.allARibbonGraph _ hχ').next (Φ h) = Φ ((D.allARibbonGraph χ hχ).next.symm h) := by
  let Φ : {d : D.Dart // χ d = false} ≃ {d : D.Dart // (!χ d) = false} :=
    { toFun := fun h => ⟨D.smooth (fun _ => false) h.1, by
        show (!χ (D.smooth (fun _ => false) h.1)) = false
        rw [hχ.apply_smooth, h.2]; rfl⟩
      invFun := fun h => ⟨D.smooth (fun _ => false) h.1, by
        show χ (D.smooth (fun _ => false) h.1) = false
        rw [hχ.apply_smooth]; exact h.2⟩
      left_inv := fun h => Subtype.ext (D.smooth_involutive (fun _ => false) h.1)
      right_inv := fun h => Subtype.ext (D.smooth_involutive (fun _ => false) h.1) }
  refine ⟨Φ, fun h => ⟨D.dartCircle_smooth _ h.1, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · obtain ⟨⟨c, i⟩, _⟩ := h
    show D.opp (D.smooth (fun _ => false) (c, i)) = D.smooth (fun _ => false) (D.opp (c, i))
    have ho : D.isOver (c, i + 2) = D.isOver (c, i) := by
      rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
    simp only [smooth, opp, ho]
    split <;> simp <;> ring
  · show ((D.smoothPerm fun _ => false) * D.edgePerm) (D.smooth (fun _ => false) h.1) =
      D.smooth (fun _ => false)
        ((((D.allARibbonGraph χ hχ).next.symm h : {d : D.Dart // χ d = false})) : D.Dart)
    have e : ((D.allARibbonGraph χ hχ).next.symm h).1 =
        D.edge (D.smooth (fun _ => false) h.1) := by
      have key : (D.allARibbonGraph χ hχ).next
          ⟨D.edge (D.smooth (fun _ => false) h.1), by
            rw [hχ.2, hχ.apply_smooth, h.2]; rfl⟩ = h := by
        refine Subtype.ext ?_
        show D.smooth (fun _ => false) (D.edge (D.edge (D.smooth (fun _ => false) h.1))) = h.1
        rw [D.edge_edge]
        exact D.smooth_involutive _ h.1
      rw [(Equiv.symm_apply_eq _).2 key.symm]
    rw [e]
    rfl

/-- The genus of the graph is the genus of the Turaev surface of the diagram, for every diagram
and colouring. -/
theorem genus_eq_turaevGenus :
    ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus :=
  D.genus_allARibbonGraph hχ

/-- The ribbon graphs of the all-`A` and of the all-`B` state, the latter being the all-`A` state
of the mirror image, have the same genus, and the vertices of the one are as many as the faces of
the other. -/
theorem duality_mirror (χ' : D.mirror.Dart → Bool) (hχ' : D.mirror.IsCheckerboardColouring χ') :
    (D.mirror.allARibbonGraph χ' hχ').genus = (D.allARibbonGraph χ hχ).genus ∧
      (D.allARibbonGraph χ hχ).numBoundary Set.univ =
        Nat.card (D.mirror.Circle fun _ => false) ∧
      (D.mirror.allARibbonGraph χ' hχ').numBoundary Set.univ =
        Nat.card (D.Circle fun _ => false) := by
  have ea : D.mirror.numCircles (fun _ => false) = D.numCircles fun _ => true :=
    D.mirror_numCircles fun _ => false
  have eb : D.mirror.numCircles (fun _ => true) = D.numCircles fun _ => false :=
    D.mirror_numCircles fun _ => true
  have hm : D.mirror.turaevGenus = D.turaevGenus := by
    rw [turaevGenus, turaevGenus, ea, eb, D.mirror_numPieces]
    show (2 * ((D.numPieces : ℤ) + D.loops) + D.numCrossings - _ - _) / 2 = _
    rw [sub_right_comm]
  refine ⟨by exact_mod_cast ((genus_eq_turaevGenus _ _ hχ').trans
    (hm.trans (genus_eq_turaevGenus D χ hχ).symm)), ?_, ?_⟩
  · rw [numBoundary_univ_eq_numCircles, card_vertices, ea]
  · rw [numBoundary_univ_eq_numCircles, card_vertices, eb]

/-- A connected alternating diagram has ribbon graphs of genus zero for both its all-`A` and, from
the mirror image, its all-`B` state. -/
theorem genus_eq_zero_of_isAlternating (hc : D.IsConnected) (ha : D.IsAlternating)
    (χ' : D.mirror.Dart → Bool) (hχ' : D.mirror.IsCheckerboardColouring χ') :
    (D.allARibbonGraph χ hχ).genus = 0 ∧ (D.mirror.allARibbonGraph χ' hχ').genus = 0 := by
  have h0 : D.turaevGenus = 0 :=
    hc.turaevGenus_eq_zero_iff_numCircles.2 (hasMaxCircles_of_isAlternating hc ha).numCircles_add
  have h := genus_eq_turaevGenus D χ hχ
  have hm := (duality_mirror D χ hχ χ' hχ').1
  exact ⟨by omega, by omega⟩

/-- The diagram of the left-handed trefoil: its graph is a planar triangle, with three vertices,
three edges and two boundary circles, as many as the circles of the all-`B` state. -/
theorem trefoilLeft_values
    (hc : trefoilLeft.IsCheckerboardColouring trefoilLeft.isOver) :
    Nat.card (trefoilLeft.Circle fun _ => false) = 3 ∧
      (trefoilLeft.allARibbonGraph _ hc).numBoundary Set.univ =
        trefoilLeft.numCircles (fun _ => true) ∧
      (trefoilLeft.allARibbonGraph _ hc).numBoundary Set.univ = 2 ∧
      ((trefoilLeft.allARibbonGraph _ hc).genus : ℤ) = 0 := by
  have hV : Nat.card (trefoilLeft.Circle fun _ => false) = 3 := by rw [card_vertices]; decide
  have hb : (trefoilLeft.allARibbonGraph _ hc).numBoundary Set.univ = 2 := by
    rw [numBoundary_univ]
    clear hV
    revert hc
    decide +kernel
  have : Nonempty (trefoilLeft.Circle fun _ => false) :=
    ⟨trefoilLeft.dartCircle _ (⟨0, by decide⟩, 0)⟩
  have hg := genus_eq _ _ hc hb (numComponentsOn_univ_eq_one _ _ hc (by decide +kernel))
  have e1 : (trefoilLeft.numCrossings : ℤ) = 3 := rfl
  rw [show trefoilLeft.numCircles (fun _ => false) = 3 by decide] at hg
  refine ⟨hV, by rw [hb]; decide, hb, by omega⟩

/-- The diagram of the right-handed trefoil: two circles joined by three bands, in opposite cyclic
orders on the two, so three boundary circles and genus zero. -/
theorem trefoilRight_values :
    ∀ (χ : trefoilRight.Dart → Bool) (hc : trefoilRight.IsCheckerboardColouring χ),
      Nat.card (trefoilRight.Circle fun _ => false) = 2 ∧
        (trefoilRight.allARibbonGraph χ hc).numBoundary Set.univ = 3 ∧
        ((trefoilRight.allARibbonGraph χ hc).genus : ℤ) = 0 := by
  intro χ hc
  have hV : Nat.card (trefoilRight.Circle fun _ => false) = 2 := by rw [card_vertices]; decide
  have hb : (trefoilRight.allARibbonGraph χ hc).numBoundary Set.univ = 3 := by
    rw [numBoundary_univ_eq_numCircles]; decide
  have : Nonempty (trefoilRight.Circle fun _ => false) :=
    ⟨trefoilRight.dartCircle _ (⟨0, by decide⟩, 0)⟩
  have hg := genus_eq _ _ hc hb (numComponentsOn_univ_eq_one _ _ hc (by decide +kernel))
  have e1 : (trefoilRight.numCrossings : ℤ) = 3 := rfl
  rw [show trefoilRight.numCircles (fun _ => false) = 2 by decide] at hg
  exact ⟨hV, hb, by omega⟩

/-- The Hopf link diagram with one crossing changed: for each of its two colourings the graph has
one vertex, two loops with alternating ends, one boundary circle and genus one, the Turaev genus of
the diagram. -/
theorem hopfChanged_values :
    let P := hopf.crossingChange ⟨0, by decide⟩
    ∀ (χ : P.Dart → Bool) (hc : P.IsCheckerboardColouring χ),
      Nat.card (P.Circle fun _ => false) = 1 ∧
        (P.allARibbonGraph χ hc).numBoundary Set.univ = 1 ∧
        ((P.allARibbonGraph χ hc).genus : ℤ) = 1 ∧
        ((P.allARibbonGraph χ hc).genus : ℤ) = P.turaevGenus := by
  intro P χ hc
  have hV : Nat.card (P.Circle fun _ => false) = 1 := by rw [card_vertices]; decide
  have hk : (P.allARibbonGraph χ hc).numComponentsOn Set.univ = 1 := by
    have : Subsingleton (P.Circle fun _ => false) := (Nat.card_eq_one_iff_unique.1 hV).1
    have : Nonempty (P.Circle fun _ => false) := (Nat.card_eq_one_iff_unique.1 hV).2
    exact numComponentsOn_univ_eq_one P χ hc fun u v => Or.inl (Subsingleton.elim u v)
  have hb : (P.allARibbonGraph χ hc).numBoundary Set.univ = 1 := by
    rw [numBoundary_univ]
    clear hk hV
    revert hc χ
    decide +kernel
  have hg := genus_eq _ _ hc hb hk
  have e1 : (P.numCrossings : ℤ) = 2 := rfl
  rw [show P.numCircles (fun _ => false) = 1 by decide] at hg
  refine ⟨hV, hb, by omega, ?_⟩
  rw [show P.turaevGenus = 1 by decide]
  omega

/-- A curl gives a bridge between two discs, one boundary circle, or a loop with two. -/
theorem kink_values :
    (∀ (χ : kink.Dart → Bool) (hc : kink.IsCheckerboardColouring χ),
      Nat.card (kink.Circle fun _ => false) = 2 ∧
        (kink.allARibbonGraph χ hc).numBoundary Set.univ = 1) ∧
    ∀ (χ : kinkNeg.Dart → Bool) (hc : kinkNeg.IsCheckerboardColouring χ),
      Nat.card (kinkNeg.Circle fun _ => false) = 1 ∧
        (kinkNeg.allARibbonGraph χ hc).numBoundary Set.univ = 2 := by
  refine ⟨fun χ hc => ⟨by rw [card_vertices]; decide, ?_⟩,
    fun χ hc => ⟨by rw [card_vertices]; decide, ?_⟩⟩
  all_goals
    rw [numBoundary_univ]
    revert hc χ
    decide +kernel

/-- A curl beside two circles: the circles are vertices without half-edges. -/
theorem kink_loops_values :
    ∀ (χ : ({ kink with loops := 2 } : PD).Dart → Bool)
      (hc : ({ kink with loops := 2 } : PD).IsCheckerboardColouring χ),
      Nat.card (({ kink with loops := 2 } : PD).Circle fun _ => false) = 4 ∧
        (({ kink with loops := 2 } : PD).allARibbonGraph χ hc).numBoundary Set.univ = 3 := by
  refine fun χ hc => ⟨by rw [card_vertices]; decide, ?_⟩
  rw [numBoundary_univ]
  revert hc χ
  decide +kernel

/-- The order at a vertex: on the right-handed trefoil, with white on the right of each arc, the
half-edge after the one at end `i` of the first crossing is at end `i` of the second crossing for
`i = 0, 1` and of the third for `i = 2, 3`. -/
theorem trefoilRight_next :
    ∀ (χ : trefoilRight.Dart → Bool) (hc : trefoilRight.IsCheckerboardColouring χ)
      (h : {d : trefoilRight.Dart // χ d = false}), h.1.1.val = 0 →
        ((trefoilRight.allARibbonGraph χ hc).next h).1.1.val =
          (if h.1.2 = 0 ∨ h.1.2 = 1 then 1 else 2) ∧
        ((trefoilRight.allARibbonGraph χ hc).next h).1.2 = h.1.2 := by
  intro χ hc h
  show h.1.1.val = 0 → (trefoilRight.smooth (fun _ => false) (trefoilRight.edge h.1)).1.val = _ ∧
    (trefoilRight.smooth (fun _ => false) (trefoilRight.edge h.1)).2 = _
  generalize h.1 = d
  revert d
  decide +kernel

/-- Both trefoil diagrams and the changed Hopf link diagram have colourings, so the values above
are taken: three boundary circles and genus zero, and one boundary circle and genus one. -/
theorem exists_allARibbonGraph_values :
    (∃ (χ : trefoilRight.Dart → Bool) (hc : trefoilRight.IsCheckerboardColouring χ),
      (trefoilRight.allARibbonGraph χ hc).numBoundary Set.univ = 3 ∧
        ((trefoilRight.allARibbonGraph χ hc).genus : ℤ) = 0) ∧
      ∃ (χ : (hopf.crossingChange ⟨0, by decide⟩).Dart → Bool)
        (hc : (hopf.crossingChange ⟨0, by decide⟩).IsCheckerboardColouring χ),
        ((hopf.crossingChange ⟨0, by decide⟩).allARibbonGraph χ hc).numBoundary Set.univ = 1 ∧
          (((hopf.crossingChange ⟨0, by decide⟩).allARibbonGraph χ hc).genus : ℤ) = 1 := by
  obtain ⟨χ, hc⟩ := exists_colouring trefoilRight
  obtain ⟨χ', hc'⟩ := exists_colouring (hopf.crossingChange ⟨0, by decide⟩)
  exact ⟨⟨χ, hc, (trefoilRight_values χ hc).2⟩,
    ⟨χ', hc', (hopfChanged_values χ' hc').2.1, (hopfChanged_values χ' hc').2.2.1⟩⟩

/-! ### The example `8_21` of the source -/

/-- The arcs of the diagram of `8_21` drawn in the source: the crossing `k` is at the band of the
half-edges `2 k + 1` and `2 k + 2` of the source's figure.  The circle through half-edge `2` is
directed anticlockwise and has the other two circles inside it, directed clockwise, and the bands
`13, 14` and `15, 16` outside it. -/
def knot821Edge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (6, 1)
  | (0, 2) => (2, 1)
  | (0, 3) => (2, 0)
  | (1, 0) => (2, 3)
  | (1, 1) => (3, 2)
  | (1, 2) => (7, 2)
  | (1, 3) => (0, 0)
  | (2, 0) => (0, 3)
  | (2, 1) => (0, 2)
  | (2, 2) => (5, 1)
  | (2, 3) => (1, 0)
  | (3, 0) => (4, 3)
  | (3, 1) => (7, 3)
  | (3, 2) => (1, 1)
  | (3, 3) => (5, 0)
  | (4, 0) => (5, 3)
  | (4, 1) => (5, 2)
  | (4, 2) => (6, 0)
  | (4, 3) => (3, 0)
  | (5, 0) => (3, 3)
  | (5, 1) => (2, 2)
  | (5, 2) => (4, 1)
  | (5, 3) => (4, 0)
  | (6, 0) => (4, 2)
  | (6, 1) => (0, 1)
  | (6, 2) => (7, 1)
  | (6, 3) => (7, 0)
  | (7, 0) => (6, 3)
  | (7, 1) => (6, 2)
  | (7, 2) => (1, 2)
  | (7, 3) => (3, 1)

instance isPlanarPairing_knot821Edge : Fact (Diagram.IsPlanarPairing knot821Edge) :=
  ⟨by decide +kernel⟩

/-- The diagram of the knot `8_21` in the source's example. -/
abbrev knot821 : PD :=
  ⟨8, knot821Edge, by decide +kernel, by decide +kernel, PD.overOfOdd (fun _ => false),
    PD.overOfOdd_rot _, 0⟩

/-- The colouring of that diagram with a white exterior. -/
def knot821Colour (d : Fin 8 × ZMod 4) : Bool :=
  if d.1.val < 6 then decide (d.2 = 1 ∨ d.2 = 3) else decide (d.2 = 0 ∨ d.2 = 2)

theorem isCheckerboardColouring_knot821Colour :
    knot821.IsCheckerboardColouring knot821Colour := by decide +kernel

/-- The darts of the half-edges `1, …, 16` of the source's figure. -/
def knot821Half : Fin 16 → Fin 8 × ZMod 4 :=
  ![(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2), (5, 0), (5, 2), (6, 1), (6, 3), (7, 1), (7, 3)]

/-- The cycle data printed in the source for `8_21`: the half-edges `1, …, 16` are all the
half-edges, `σ₁` pairs `2 k + 1` with `2 k + 2` and `σ₀` has the cycles
`(2 6 12 10 14 16 8 4 15 13)`, `(1 3 5)` and `(7 9 11)`, written here from zero.  With every cyclic
order reversed the last part fails. -/
theorem knot821_cycles :
    let G := knot821.allARibbonGraph _ isCheckerboardColouring_knot821Colour
    (∀ d : knot821.Dart, knot821Colour d = false ↔ ∃ k, knot821Half k = d) ∧
      Function.Injective knot821Half ∧
      (∀ h k, h.1 = knot821Half k → (G.flip h).1 =
        knot821Half (![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14] k)) ∧
      ∀ h k, h.1 = knot821Half k → (G.next h).1 = knot821Half (![2, 5, 4, 14, 0, 11, 8, 3, 10, 13, 6, 9, 1, 15, 12, 7] k) := by
  intro G
  refine ⟨(by decide +kernel : ∀ d : Fin 8 × ZMod 4, knot821Colour d = false ↔
      ∃ k, knot821Half k = d), (by decide +kernel), ?_, ?_⟩
  · rintro ⟨d, hd⟩ k (rfl : d = _)
    show knot821.opp (knot821Half k) = _
    clear hd
    revert k
    show ∀ k : Fin 16, ((knot821Half k).1, (knot821Half k).2 + 2) = _
    decide +kernel
  · rintro ⟨d, hd⟩ k (rfl : d = _)
    show knot821.smooth (fun _ => false) (knot821.edge (knot821Half k)) = _
    clear hd
    revert k
    decide +kernel

/-- The exterior region of `8_21` is white in every colouring in which half-edge `10` is one, and
there is only one such colouring. -/
theorem knot821_colour_unique :
    ∀ χ : knot821.Dart → Bool, knot821.IsCheckerboardColouring χ →
      χ (knot821Half 9) = false → χ = knot821Colour := by
  intro χ hc h0
  have hg : ∀ d : knot821.Dart, χ d =
      (if d.2 = 0 ∨ d.2 = 2 then χ (d.1, 0) else !χ (d.1, 0)) := by
    have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = !f i) →
        ∀ i, f i = if i = 0 ∨ i = 2 then f 0 else !f 0 := by decide
    exact fun d => key (fun i => χ (d.1, i)) (hc.apply_add_one d.1) d.2
  have main : ∀ g : Fin 8 → Bool,
      (∀ d : Fin 8 × ZMod 4,
        (if (knot821Edge d).2 = 0 ∨ (knot821Edge d).2 = 2 then g (knot821Edge d).1
          else !g (knot821Edge d).1) =
          !(if d.2 = 0 ∨ d.2 = 2 then g d.1 else !g d.1)) →
      (if (knot821Half 9).2 = 0 ∨ (knot821Half 9).2 = 2 then g (knot821Half 9).1
          else !g (knot821Half 9).1) = false →
      ∀ d : Fin 8 × ZMod 4,
        (if d.2 = 0 ∨ d.2 = 2 then g d.1 else !g d.1) = knot821Colour d := by
    decide +kernel
  funext d
  rw [hg d]
  refine main (fun c => χ (c, 0)) (fun e => ?_) ?_ d
  · exact ((hg _).symm.trans (hc.2 e)).trans (congrArg not (hg e))
  · exact (hg _).symm.trans h0

/-- The counts printed in the source: three vertices, eight edges, five faces, genus one, the
Turaev genus of the diagram. -/
theorem knot821_values :
    ∀ (χ : knot821.Dart → Bool) (hc : knot821.IsCheckerboardColouring χ),
      Nat.card (knot821.Circle fun _ => false) = 3 ∧
        Nat.card (knot821.allARibbonGraph χ hc).Edge = 8 ∧
        (knot821.allARibbonGraph χ hc).numBoundary Set.univ = 5 ∧
        (knot821.allARibbonGraph χ hc).genus = 1 ∧ knot821.turaevGenus = 1 := by
  intro χ hc
  have ht : knot821.turaevGenus = 1 := by decide +kernel
  refine ⟨by rw [card_vertices]; decide +kernel, card_edge _ _ hc, ?_, ?_, ht⟩
  · rw [numBoundary_univ_eq_numCircles]; decide +kernel
  · exact_mod_cast (genus_eq_turaevGenus _ _ hc).trans ht

end Diagram.PD.AllARibbonGraphSanity
