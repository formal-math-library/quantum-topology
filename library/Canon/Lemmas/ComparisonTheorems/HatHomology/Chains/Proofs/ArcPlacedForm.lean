/-
Lemmas only: a property kept by moves and raised by finger models spreads over the diagrams of a
knot in a closed three-manifold.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.AdmissibleChain
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.FingerStep
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerChartExists
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ReducesPairs
import Canon.Lemmas.Links2.Proofs.ArcPlaced.KnotDiagram

/-!
# Properties of the diagrams of a knot with several pairs of basepoints

Let a property `Form P n` of marked diagrams pass between filtered admissible diagrams along one
move, and go up by one from a nice diagram to a finger model over it.  If an admissible doubly
pointed diagram of a knot in a connected closed oriented three-manifold is filtered by its second
basepoint and has the property with exponent zero, then every admissible diagram of the knot with
`n + 1` pairs of basepoints has the property with exponent `n`.

## Main definitions

* `ComparisonTheorems.HatHomology.IsPlacedAlong`: the marked diagram is a diagram of the knot.

## Main results

* `ComparisonTheorems.HatHomology.isPlacedAlong_of_isKnotDiagramOf`: the diagrams of the knot.
* `ComparisonTheorems.HatHomology.IsPlacedAlong.form`: the property spreads over them.
-/

open Set Function Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}
  {Form : MarkedDiagram → ℕ → Prop}

/-- The marked diagram is placed along the arcs of the knot. -/
def IsPlacedAlong (L : Knot.Link (𝓡 3) M.carrier 1) (P : MarkedDiagram) : Prop :=
  ∃ U e, IsArcPlaced P.1 (P.2 : Set P.1.Surface) (L.toCircle 0) U e

/-- The diagrams of a knot are placed along its arcs. -/
theorem isPlacedAlong_of_isKnotDiagramOf [ConnectedSpace M.carrier] {D : PointedDiagram}
    {z : Fin D.k → D.Surface}
    (h : D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z L) :
    IsPlacedAlong L ⟨D, (finite_range z).toFinset⟩ := by
  simpa only [IsPlacedAlong, Finite.coe_toFinset] using diagramsArcPlaced M L D z h

/-- A diagram of a knot has as many further points as basepoints. -/
theorem IsPlacedAlong.card_eq {P : MarkedDiagram} (h : IsPlacedAlong L P) :
    P.2.card = P.1.k := by
  obtain ⟨U, e, h⟩ := h
  obtain ⟨z, hz, hP⟩ := Published2.Links.ArcPlaced.exists_isPlacedFor_of_isArcPlaced h
  rw [← Set.ncard_coe_finset, ← hz, ← image_univ, ncard_image_of_injective _ hP.z_injective,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A diagram of a knot is isotopic, off its marked points, to an admissible one. -/
theorem IsPlacedAlong.exists_isAdmissible {P : MarkedDiagram} (h : IsPlacedAlong L P) :
    ∃ Q : MarkedDiagram, Q.1.k = P.1.k ∧ Q.1.IsAdmissible ∧
      MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩ ∧
      IsPlacedAlong L Q := by
  have hK := (L.isSmoothEmbedding_toCircle 0).isEmbedding
  obtain ⟨k, N, -, rfl⟩ := exists_marked_eq P h.card_eq
  obtain ⟨U, e, h⟩ := h
  have hoff := (h.isFurtherPoints hK.injective (marked N).2.finite_toSet).disjoint
  rw [coe_marked] at hoff
  have hl : ∀ i, N.z i ∉ Manifold3.circleSet N.D.lower := fun i hi =>
    disjoint_left.1 hoff (mem_range_self i) (Or.inl (Or.inl hi))
  have hu : ∀ i, N.z i ∉ Manifold3.circleSet N.D.upper := fun i hi =>
    disjoint_left.1 hoff (mem_range_self i) (Or.inl (Or.inr hi))
  obtain ⟨b, hb, hx, hadm, hiso⟩ := N.exists_isAdmissible_withFamilies finite_empty
    (empty_disjoint _) hu
  rw [union_empty] at hiso
  have hi := N.isIsotopic_withFamilies (INV.isPointedFamily_lower N.D) hb hx
    (LinkPointed.isSmoothCircleIsotopy_still (INV.isPointedFamily_lower N.D) hl) hiso
  have hs := moveStep_marked (.inr (.inl hi))
  refine ⟨marked (N.withFamilies (INV.isPointedFamily_lower N.D) hb hx), rfl, hadm, hs, U, ?_⟩
  obtain ⟨e, hm, hl, hu⟩ := hi
  rw [coe_marked] at h ⊢
  exact h.of_isIsotopic hK.continuous ⟨e, hm.image_range_w, hm.image_range_z, hl, hu⟩

/-- **One pair of basepoints splits off.**  A diagram of a knot with several basepoints is joined by
moves to a free stabilisation of a smaller diagram of the knot. -/
theorem IsPlacedAlong.exists_stabilised [ConnectedSpace M.carrier] {P : MarkedDiagram}
    (h : IsPlacedAlong L P) (hk : 2 ≤ P.1.k) :
    ∃ (E : MarkedDiagram) (q : E.1.Surface) (χ : ℂ → E.1.Surface) (O : Set ℂ)
      (g : IsFreeDisc E.1 (E.2 : Set E.1.Surface) q χ O),
      q ∈ E.2 ∧ IsFurtherPoints E.1 (E.2 : Set E.1.Surface) ∧ IsPlacedAlong L E ∧
        E.1.k + 1 = P.1.k ∧ ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩
          ⟨g.stabilised, newPoints χ (E.2 : Set E.1.Surface) q⟩ := by
  obtain ⟨D, z⟩ := P
  obtain ⟨U, e, h⟩ := h
  have hK := (L.isSmoothEmbedding_toCircle 0).isEmbedding
  have hz : (z : Set D.Surface).Finite := z.finite_toSet
  obtain ⟨m, u, v, hu, hv, huv, hum, hvm⟩ := h.exists_two_partners hK hz hk
  obtain ⟨D₁, Z₁, hst, E, Z', q, χ, O, hf, hq, hE, hkE, hchain⟩ :=
    exists_stabilisation_splitsPair D z (h.isFurtherPoints hK.injective hz)
      (h.hasPointEach_lower hK hz) (h.hasPointEach_upper hK hz) hk m hu hv huv hum hvm
  obtain ⟨y, rfl⟩ : ∃ y : Finset E.Surface, (y : Set E.Surface) = Z' :=
    ⟨hE.finite.toFinset, hE.finite.coe_toFinset⟩
  obtain ⟨V, e₁, h₁⟩ := h.of_isStabilisation hK.continuous hz hst
  obtain ⟨e₂, h₂⟩ := h₁.of_plainSteps (P := ⟨D₁, Z₁⟩) hK.continuous hchain
  exact ⟨⟨E, y⟩, q, χ, O, hf, hq, hE, hf.exists_isArcPlaced_of_stabilised
    (fun h hz _ _ hχ hO _ _ hlt ht ht' hin hG =>
      exists_fingerChart h hz hχ hO hlt ht ht' hin hG) hq h₂, hkE,
    .head (Or.inr (Or.inr (Or.inr (Or.inl hst))))
      (ReflTransGen.mono (fun _ _ hs => PlainStep.moveStep hs) _ _ hchain)⟩

/-- Admissible doubly pointed diagrams of a knot are joined by moves. -/
theorem IsPlacedAlong.moveSteps [ConnectedSpace M.carrier] {P Q : MarkedDiagram}
    (hP : IsPlacedAlong L P) (hQ : IsPlacedAlong L Q) (hkP : P.1.k = 1) (hkQ : Q.1.k = 1)
    (haP : P.1.IsAdmissible) (haQ : Q.1.IsAdmissible) :
    ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩ := by
  obtain ⟨U, e, hP⟩ := hP
  obtain ⟨U', e', hQ⟩ := hQ
  obtain ⟨V, f, hV, hf⟩ := arcPlacedKnotSides M L P.1 _ U e hP hkP
  obtain ⟨V', f', hV', hf'⟩ := arcPlacedKnotSides M L Q.1 _ U' e' hQ hkQ
  exact moves_of_areJoined (MOV.areJoined_of_isKnotPlaced_sides L hV hf hV' hf' haP haQ)

/-- A property kept by moves is kept by chains of moves through filtered diagrams. -/
theorem IsKeptByMoves.iff_of_filteredSteps (hmove : IsKeptByMoves Form) {P Q : MarkedDiagram}
    (hc : P.2.card = P.1.k) (hP : IsFiltered P) (h : ReflTransGen FilteredStep P Q) (n : ℕ) :
    Form P n ↔ Form Q n := by
  suffices Q.2.card = Q.1.k ∧ IsFiltered Q ∧ (Form P n ↔ Form Q n) from this.2.2
  induction h with
  | refl => exact ⟨hc, hP, Iff.rfl⟩
  | tail _ hstep ih =>
    exact ⟨card_eq_of_moveSteps ih.1 (.single hstep.1), hstep.2,
      ih.2.2.trans (hmove _ _ ih.1 ih.2.1 hstep.2 hstep.1 n)⟩

/-- Moves join the diagram to a nice filtered one with at least two circles in each family and
with the property at `n`. -/
def ReachesForm (Form : MarkedDiagram → ℕ → Prop) (P : MarkedDiagram) (n : ℕ) : Prop :=
  ∃ G : MarkedDiagram,
    ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨G.1, (G.2 : Set G.1.Surface)⟩ ∧
      2 ≤ G.1.d ∧ IsNiceForW G.1 ∧ G.1.VanishesOnPeriodic G.2 ∧ Form G n

/-- **One pair of basepoints**: moves lead to a nice diagram with the property. -/
theorem IsPlacedAlong.reachesForm_zero [ConnectedSpace M.carrier] (hmove : IsKeptByMoves Form)
    {P₀ : MarkedDiagram} (h₀ : IsPlacedAlong L P₀) (hk₀ : P₀.1.k = 1) (hF₀ : IsFiltered P₀)
    (hform : Form P₀ 0) {P : MarkedDiagram} (h : IsPlacedAlong L P) (hk : P.1.k = 1) :
    ReachesForm Form P 0 := by
  obtain ⟨G, y, hkG, hgG, hKG, haG, -, hnG⟩ :=
    exists_niceKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) L
  have hG := isPlacedAlong_of_isKnotDiagramOf hKG
  obtain ⟨hFG, hsteps⟩ := filteredSteps_of_moveSteps hF₀ h₀.card_eq haG
    (h₀.moveSteps hG hk₀ hkG hF₀.1 haG)
  obtain ⟨Q, hkQ, haQ, hmQ, hQ⟩ := h.exists_isAdmissible
  exact ⟨_, .head hmQ (hQ.moveSteps hG (hkQ.trans hk) hkG haQ haG),
    by have := G.d_add_one; change 2 ≤ G.d; omega, hnG, hFG.2,
    (hmove.iff_of_filteredSteps h₀.card_eq hF₀ hsteps 0).1 hform⟩

/-- **The induction on the pairs of basepoints.** -/
theorem IsPlacedAlong.reachesForm [ConnectedSpace M.carrier] (hmove : IsKeptByMoves Form)
    (hdouble : IsDoubledByFingers Form) {P₀ : MarkedDiagram} (h₀ : IsPlacedAlong L P₀)
    (hk₀ : P₀.1.k = 1) (hF₀ : IsFiltered P₀) (hform : Form P₀ 0) {n : ℕ} {P : MarkedDiagram}
    (h : IsPlacedAlong L P) (hk : P.1.k = n + 1) : ReachesForm Form P n := by
  induction n generalizing P with
  | zero => exact h₀.reachesForm_zero hmove hk₀ hF₀ hform h hk
  | succ n ih =>
    obtain ⟨E, q, χ, O, g, hq, hE, hpE, hkE, hchain⟩ := h.exists_stabilised (by omega)
    obtain ⟨G, hG, hdG, hnG, hvG, hfG⟩ := ih hpE (by omega)
    obtain ⟨hfur, q', hq', hjoin⟩ := exists_stabilisationsJoined_of_moves hE hG hq
    obtain ⟨χ', O', hχ', -⟩ := hfur.exists_disc hq' Filter.univ_mem
    obtain ⟨F, hF, hrest⟩ := exists_finger_of_nice hdouble G (card_eq_of_moveSteps hpE.card_eq hG)
      hvG hdG hnG hfG hq' hχ'
    exact ⟨F, hchain.trans ((hjoin g hχ').trans hF), hrest⟩

/-- **Every diagram of the knot.**  From one doubly pointed diagram with exponent zero the property
passes to every admissible diagram of the knot with `n + 1` pairs of basepoints, with exponent
`n`. -/
theorem IsPlacedAlong.form [ConnectedSpace M.carrier] (hmove : IsKeptByMoves Form)
    (hdouble : IsDoubledByFingers Form) {P₀ : MarkedDiagram} (h₀ : IsPlacedAlong L P₀)
    (hk₀ : P₀.1.k = 1) (hF₀ : IsFiltered P₀) (hform : Form P₀ 0) {n : ℕ} {P : MarkedDiagram}
    (h : IsPlacedAlong L P) (hP : P.1.IsAdmissible) (hk : P.1.k = n + 1) : Form P n := by
  obtain ⟨G, hG, -, hnG, hvG, hfG⟩ := h₀.reachesForm hmove hdouble hk₀ hF₀ hform h hk
  have hF : IsFiltered P :=
    ⟨hP, vanishesOnPeriodic_of_moveSteps (reflTransGen_moveStep_symm hG) hvG⟩
  exact (hmove.iff_of_filteredSteps h.card_eq hF (filteredSteps_of_moveSteps hF h.card_eq
    (isAdmissible_of_isNiceForW hnG) hG).2 n).2 hfG

end ComparisonTheorems.HatHomology

end
