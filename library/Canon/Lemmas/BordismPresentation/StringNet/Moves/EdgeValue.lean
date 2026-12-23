import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgePlaces
import Canon.Lemmas.BordismPresentation.StringNet.Moves.HalfStar
import Canon.Lemmas.BordismPresentation.StringNet.Moves.TwoStars
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Contract
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# The value of a dual graph in the square across an erased edge

In the square across an edge the straight dual graph is two vertices joined by the path across
the edge, and its value there, on the other sides of the two polygons in order, is the vertex of
the graph with the edge erased.

## Main result

* `BordismPresentation.StringNets.IsEdgePlaces.exists_hasValue`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set BordismPresentation.StringNet
open scoped Manifold

universe s v u t

/-- Points and colours in two lists of one length are the legs of a list. -/
theorem exists_legs {C : Type u} : ∀ (q : List ℂ) (l : List (C × Bool)), q.length = l.length →
    ∃ L : List (Leg C), L.map Leg.point = q ∧ L.map Leg.colour = l
  | [], [], _ => ⟨[], rfl, rfl⟩
  | z :: q, a :: l, h => by
    obtain ⟨L, h1, h2⟩ := exists_legs q l (by simpa using h)
    exact ⟨⟨z, a⟩ :: L, by simp [h1], by simp [h2]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : F' → D'}

omit [T2Space S] [PivotalCategoryB C] in
/-- The colours of the half-edges of a straight dual graph at a face. -/
theorem DualPlaces.ends_dualGraph (P : DualPlaces M) (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) (f : F) :
    (P.dualGraph Δ o X ψ).ends (faceNumber M f) =
        (_root_.StringNet.walk M (base.1 f)).map (fun y => (X (M.edge y), o.1 y)) ∧
      HEq ((P.dualGraph Δ o X ψ).vertexColour (faceNumber M f)) (ψ f) := by
  constructor
  · show ((_root_.StringNet.walk M (base.1 ((faceNumber M).symm (faceNumber M f)))).map
      (dualHalfEdge o)).map (fun a => (X ((edgeNumber M).symm a.1), a.2)) = _
    rw [Equiv.symm_apply_apply, List.map_map]
    refine List.map_congr_left fun y _ => ?_
    simp
  · show HEq (ψ ((faceNumber M).symm (faceNumber M f)) ≫ eqToHom _) _
    exact (comp_eqToHom_heq _ _).trans (congr_arg_heq ψ ((faceNumber M).symm_apply_apply f))

omit [T2Space S] [PivotalCategoryB C] in
/-- Legs in a star of a straight dual graph lie on the paths across their darts. -/
theorem DualPlaces.forall₂_of_isStar (P : DualPlaces M) (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) {f : F} {h : ℂ → S}
    {Q : Set ℂ} {m c : ℂ} {L : List (Leg C)} {l : List D}
    (hw : _root_.StringNet.walk M (base.1 f) = base.1 f :: l)
    (hL : L.map Leg.colour = l.map fun y => (X (M.edge y), o.1 y))
    (hs : (P.dualGraph Δ o X ψ).toGraphData.IsStar h Q (faceNumber M f) m
      (c :: L.map Leg.point)) :
    List.Forall₂ (fun y x => x.colour = (X (M.edge y), o.1 y) ∧
      ∃ r ∈ Icc (0 : ℝ) 1, h x.point = P.crossPath Δ y r) l L := by
  refine List.forall₂_iff_get.2
    ⟨by simpa using (congrArg List.length hL).symm, fun i hi hi' => ⟨?_, ?_⟩⟩
  · have := congrArg (fun t => t[i]?) hL
    simpa [List.getElem?_map, hi, hi'] using this
  · obtain ⟨-, -, -, -, hleg, -, -⟩ := hs
    have hG : (P.dualGraph Δ o X ψ).halfEdges (faceNumber M f) =
        (base.1 f :: l).map (dualHalfEdge o) := by
      show ((_root_.StringNet.walk M (base.1 ((faceNumber M).symm (faceNumber M f)))).map _) = _
      rw [Equiv.symm_apply_apply, hw]
    obtain ⟨φ, -, -, -, hφI, hφ⟩ := hleg (i + 1) (dualHalfEdge o l[i]) L[i].point
      (by rw [hG]; exact (List.getElem?_map).trans (by simp [hi]; rfl)) (by simp [hi'])
    have h1 := hφ 1 (right_mem_Icc.2 zero_le_one)
    refine ⟨φ 1, hφI (right_mem_Icc.2 zero_le_one), ?_⟩
    rw [show (P.dualGraph Δ o X ψ).germ (dualHalfEdge o l[i]) (φ 1) = P.crossPath Δ l[i] (φ 1) from
      P.germ_dualHalfEdge Δ o X ψ _ _] at h1
    simpa using h1.symm

variable {ι : D' → D} {d : D} {o : _root_.StringNet.Orientation M}
  {o' : _root_.StringNet.Orientation M'}

/-- **The value in the square**: on the sides of the merged polygon it is the merged vertex. -/
theorem IsEdgePlaces.exists_hasValue {Δ : CellDecomposition σ M base} {P : DualPlaces M}
    {h : ℂ → S} {Lp Lm : ℂ →ᵃ[ℝ] ℂ} (H : IsEdgePlaces Δ d P h Lp Lm)
    (hM : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base' f))) = ι (base' f))
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) {f : F'}
    (hx : ι (base' f) = (M.rot⁻¹ * M.flip) d) :
    ∃ (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L),
      List.Forall₂ (fun y x => x.colour = (X (M.edge y), o.1 y) ∧
          ∃ r ∈ Icc (0 : ℝ) 1, h x.point = P.crossPath Δ y r)
        ((_root_.StringNet.walk M d).tail ++ (_root_.StringNet.walk M (M.flip d)).tail) L ∧
      HasValue (P.dualGraph Δ o X ψ).toGraphData h unitSquare L c ∧
      HEq c (_root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ f) := by
  obtain ⟨hpu, hpl, hmu, hml, hcu, hcl⟩ := isPiece_halves
  have hrimL : ∀ w ∈ upperHalf, Lp w ∉ openUnitSquare → w.im = 1 / 2 := fun w hw hn =>
    le_antisymm (le_of_not_gt fun hlt => hn ((H.left w hw.1 hw.2).2.1 hlt)) hw.2
  have hrimR : ∀ w ∈ lowerHalf, Lm w ∉ openUnitSquare → w.im = 1 / 2 := fun w hw hn =>
    le_antisymm hw.2 (le_of_not_gt fun hlt => hn ((H.right w hw.1 hw.2).2.1 hlt))
  have hcross : ∀ (g : F) (L : ℂ →ᵃ[ℝ] ℂ) (w : ℂ) (y : D), w ∈ unitSquare →
      h w = Δ.cell g (L w) → M.face y = g → L w = P.sidePoint base y →
      P.halfPath Δ y 1 ∈ h '' unitSquare := fun g L w y hw he hy hLy =>
    ⟨w, hw, by rw [he, P.halfPath_of_face Δ hy, hLy]; simp⟩
  obtain ⟨qL, hqL, hsL⟩ := P.exists_isStar_piece Δ o X ψ hpu H.injective_left
    (fun w hw => ⟨(H.left w hw.1 hw.2).1, (H.left w hw.1 hw.2).2.2⟩) hmu H.apex_left hcu
    (by rw [hd]; exact H.crossing_left) (fun w hw y hy hLy => by
      rw [hd]
      refine (H.eq_of_crossing_mem
          (hcross _ _ w y hw.1 (H.left w hw.1 hw.2).2.2 hy hLy)).resolve_right
        fun e => H.face_ne ?_
      exact hy.symm.trans (congrArg M.face e))
  obtain ⟨qR, hqR, hsR⟩ := P.exists_isStar_piece Δ o X ψ hpl H.injective_right
    (fun w hw => ⟨(H.right w hw.1 hw.2).1, (H.right w hw.1 hw.2).2.2⟩) hml H.apex_right hcl
    (by rw [hd']; exact H.crossing_right) (fun w hw y hy hLy => by
      rw [hd']
      refine (H.eq_of_crossing_mem
          (hcross _ _ w y hw.1 (H.right w hw.1 hw.2).2.2 hy hLy)).resolve_left
        fun e => H.face_ne ?_
      exact (congrArg M.face e).symm.trans hy)
  have hwalk : ∀ y : D, _root_.StringNet.walk M y = y :: (_root_.StringNet.walk M y).tail :=
    fun y => CombinatorialMapB.iterate_eq_cons_tail _ _
      (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts y))
  obtain ⟨heL', hψL⟩ := P.ends_dualGraph Δ o X ψ (M.face d)
  obtain ⟨heR', hψR⟩ := P.ends_dualGraph Δ o X ψ (M.face (M.flip d))
  rw [hd, hwalk d, List.map_cons] at heL'
  rw [hd', hwalk (M.flip d), List.map_cons] at heR'
  set W₀ := (_root_.StringNet.walk M d).tail.map fun y => (X (M.edge y), o.1 y) with hW₀
  set V₀ := (_root_.StringNet.walk M (M.flip d)).tail.map fun y => (X (M.edge y), o.1 y) with hV₀
  obtain ⟨W, hWp, hWc⟩ := exists_legs qL W₀ (by
    have := hsL.2.2.1
    have hlen := congrArg List.length heL'
    simp only [GraphData.ends, List.length_map, List.length_cons] at hlen this ⊢
    omega)
  obtain ⟨V, hVp, hVc⟩ := exists_legs qR V₀ (by
    have := hsR.2.2.1
    have hlen := congrArg List.length heR'
    simp only [GraphData.ends, List.length_map, List.length_cons] at hlen this ⊢
    omega)
  subst hWp hVp
  set a : C × Bool := (X (M.edge (M.flip d)), o.1 (M.flip d)) with ha
  have hopp : opposite a = (X (M.edge d), o.1 d) := by
    rw [ha, opposite, o.2, M.edge_flip_eq, Bool.not_not]
  have heR : (P.dualGraph Δ o X ψ).ends (faceNumber M (M.face (M.flip d))) =
      a :: V.map Leg.colour := heR'.trans (by rw [hVc])
  have heL : (P.dualGraph Δ o X ψ).ends (faceNumber M (M.face d)) =
      opposite a :: W.map Leg.colour := heL'.trans (by rw [hWc, hopp])
  have hoff : ∀ x ∈ V ++ W, x.point.im ≠ 1 / 2 := by
    intro x hx him
    have hmem : ∀ (Q : Set ℂ), Q ⊆ unitSquare → IsPiece Q → x.point ∈ frontier Q →
        (∃ t ∈ Ioo (0 : ℝ) 1, h x.point = Δ.arc d t) := fun Q hQ hp hxf => by
      rw [show x.point = ⟨x.point.re, 1 / 2⟩ from Complex.ext rfl him]
      exact H.middle _ (hQ (hp.frontier_subset hxf)).1
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨hxf, hxo⟩ := hqR _ (List.mem_map_of_mem hx)
      obtain ⟨t, ht, he⟩ := hmem _ inter_subset_left hpl hxf
      have hxQ := hpl.frontier_subset hxf
      refine Δ.cell_notMem (M.face (M.flip d)) _ hxo ?_
      rw [(H.right _ hxQ.1 hxQ.2).2.2.symm.trans he]
      exact .inr (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, rfl⟩)
    · obtain ⟨hxf, hxo⟩ := hqL _ (List.mem_map_of_mem hx)
      obtain ⟨t, ht, he⟩ := hmem _ inter_subset_left hpu hxf
      have hxQ := hpu.frontier_subset hxf
      refine Δ.cell_notMem (M.face d) _ hxo ?_
      rw [(H.left _ hxQ.1 hxQ.2).2.2.symm.trans he]
      exact .inr (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, rfl⟩)
  have hv := hasValue_two_stars (P.dualGraph Δ o X ψ) H.disc heR heL hsR hsL hoff
  have hv' := hasValue_rot V W hv
  refine ⟨W ++ V, _, List.rel_append
    (P.forall₂_of_isStar Δ o X ψ (by rw [hd]; exact hwalk d) hWc (by simpa using hsL))
    (P.forall₂_of_isStar Δ o X ψ (by rw [hd']; exact hwalk (M.flip d)) hVc (by simpa using hsR)),
    hv', ?_⟩
  refine HEq.trans ?_ (heq_eraseEdgeVertex hM ho hd hd' hb X ψ hx ha (V₀ := V.map Leg.colour)
    (W₀ := W.map Leg.colour) hVc hWc
    ((P.dualGraph Δ o X ψ).vertexColour (faceNumber M (M.face (M.flip d))) ≫ castLine heR)
    ((P.dualGraph Δ o X ψ).vertexColour (faceNumber M (M.face d)) ≫ castLine heL)
    ((comp_eqToHom_heq _ _).trans hψR) ((comp_eqToHom_heq _ _).trans hψL))
  show HEq (lineCalculus.cast _ (rotateBy _ _ (lineCalculus.cast _ _))) _
  simp only [lineCalculus_cast]
  refine (comp_eqToHom_heq _ _).trans (heq_of_eq ?_)
  congr 1
  simp

end BordismPresentation.StringNets
