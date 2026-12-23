import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeCrossing
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeValue
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# A dual graph of a decomposition read for the one without an edge

When an edge is erased, a straight dual graph of the finer decomposition differs by one null
combination from a dual graph of the coarser one, coloured by the graph with the edge erased.

## Main results

* `BordismPresentation.StringNets.exists_isDualGraph_eraseEdge`: the two dual graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

/-- A list carried onto another entry by entry. -/
theorem map_eq_of_getElem? {α β : Type*} (η : α → β) {l : List α} {l' : List β}
    (hlen : l.length = l'.length)
    (h : ∀ (i : ℕ) b, l'[i]? = some b → ∃ a, l[i]? = some a ∧ η a = b) : l.map η = l' := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  by_cases hi : i < l'.length
  · obtain ⟨a, ha, hab⟩ := h i _ (List.getElem?_eq_getElem hi)
    rw [ha, List.getElem?_eq_getElem hi, Option.map_some, hab]
  · rw [List.getElem?_eq_none (not_lt.1 hi), List.getElem?_eq_none (hlen ▸ not_lt.1 hi),
      Option.map_none]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

variable [T2Space S] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}

/-- **Erasing an edge moves a dual graph to a dual graph of the same class.** -/
theorem exists_isDualGraph_eraseEdge (hM : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (hE : Extends Δ' Δ ι) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) :
    ∃ (G : ColouredGraph C σ (range Δ.point)ᶜ) (G' : ColouredGraph C σ (range Δ'.point)ᶜ),
      IsDualGraph Δ o X ψ G ∧
      IsDualGraph Δ' o' (fun e => X (hM.edgeMap e))
        (_root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ) G' ∧
      netClass k σ (Finsupp.single (G.ofSubset (subset_univ _)) 1) = netClass k σ
          (Finsupp.single (G'.ofSubset (subset_univ _)) 1) := by
  classical
  obtain ⟨P, h, Lp, Lm, H⟩ := exists_edgePlaces Δ d hM.face_ne
  have hnext : M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
    ((M.face_eq_iff _ _).2 ⟨1, by simp⟩).symm
  -- the merged polygon and the others
  set m := hM.faceMap (M.face d)
  have hside : ∀ f, ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d →
      M.face (ι (base'.1 f)) ≠ M.face d ∧ M.face (ι (base'.1 f)) ≠ M.face (M.flip d) := fun f hf =>
          by
    have := (hb f).resolve_left hf
    refine ⟨fun e => hM.ne_left (base'.1 f) ?_, fun e => hM.ne_right (base'.1 f) ?_⟩
    · rw [← this, e, hd]
    · rw [← this, e, hd']
  have hmf : ∀ f, ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d → f ≠ m := by
    rintro _ hf rfl
    have h1 : hM.faceMap (M.face (ι (base'.1 m))) = hM.faceMap (M.face d) :=
      (hM.faceMap_face _).trans (base'.2 m)
    rcases (hM.faceMap_eq_iff _ _).1 h1 with h2 | ⟨h2 | h2, -⟩
    exacts [(hside m hf).1 h2, (hside m hf).1 h2, (hside m hf).2 h2]
  have hm : ι (base'.1 m) = (M.rot⁻¹ * M.flip) d := by
    by_contra hm
    exact hmf m hm rfl
  have hmerged : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d → f = m := fun f hf => by
    rw [← base'.2 f, ← base'.2 m, hM.injective (hf.trans hm.symm)]
  obtain ⟨L, c, hL, hv, hc⟩ := H.exists_hasValue hM ho hd hd' hb X ψ hm
  set G := P.dualGraph Δ o X ψ with hG
  have hP := hasLegs_of_hasValue G H.disc hv isPiece_unitSquare
  obtain ⟨G₂, v, E₀, hR, hagree, hstar⟩ := exists_replacement G H.disc isPiece_unitSquare hP
    squareCentre_mem_interior c
  have hv₂ : HasValue G₂.toGraphData h unitSquare L c := by
    obtain ⟨he, hce⟩ := hR.colour_new
    exact hce ▸ .vertex v squareCentre he hstar
  -- edges
  have hη : Function.Injective fun a : Fin G₂.numEdges × Bool => ((E₀ a.1).1, a.2) := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    refine Prod.ext (hR.injective ?_) rfl
    exact (hR.isOutside i).eq_of_lt (hR.isOutside j) e1
      (H.middle_mem_of_isOutside o X ψ (hR.isOutside i)).2
      (H.middle_mem_of_isOutside o X ψ (hR.isOutside j)).2
  have hex : ∀ e : E', ∃ j, (E₀ j).1 = edgeNumber M (hM.edgeMap e) := fun e => by
    have hne : hM.edgeMap e ≠ M.edge d := fun h' => by
      have := hM.range_edgeMap ▸ mem_range_self (f := hM.edgeMap) e
      exact this h'
    obtain ⟨p, ⟨hp, hp1⟩, -⟩ := H.existsUnique_isOutside o X ψ hP hne
    obtain ⟨j, rfl⟩ := hR.exists_edge p hp
    exact ⟨j, hp1⟩
  choose ve hve using hex
  have hvei : Function.Injective ve := fun a b e =>
    hM.edgeMap_injective ((edgeNumber M).injective
      ((hve a).symm.trans ((congrArg (fun j => (E₀ j).1) e).trans (hve b))))
  have hves : Function.Surjective ve := fun j => by
    obtain ⟨e, he⟩ : (edgeNumber M).symm (E₀ j).1 ∈ range hM.edgeMap := by
      rw [hM.range_edgeMap]
      exact (H.middle_mem_of_isOutside o X ψ (hR.isOutside j)).1
    have h1 : (E₀ (ve e)).1 = (E₀ j).1 :=
      (hve e).trans ((congrArg (edgeNumber M) he).trans ((edgeNumber M).apply_symm_apply _))
    exact ⟨e, congrArg Prod.fst (hη (a₁ := (ve e, true)) (a₂ := (j, true)) (Prod.ext h1 rfl))⟩
  have hcol : ∀ e, G₂.colour (ve e) = X (hM.edgeMap e) := fun e => by
    rw [hR.colour_edge, hve]
    show X ((edgeNumber M).symm (edgeNumber M (hM.edgeMap e))) = _
    rw [Equiv.symm_apply_apply]
  -- the half-edges carried to the finer decomposition
  have hdual : ∀ l : List D', (l.map fun x => (ve (M'.edge x), o'.1 x)).map
      (fun a => ((E₀ a.1).1, a.2)) = (l.map ι).map (dualHalfEdge o) := fun l => by
    simp only [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp [hve, hM.edgeMap_edge, ho]
    rfl
  have hhalf : ∀ f w, (G₂.halfEdges w).map (fun a => ((E₀ a.1).1, a.2)) =
      ((_root_.StringNet.walk M' (base'.1 f)).map ι).map (dualHalfEdge o) →
      G₂.halfEdges w =
        (_root_.StringNet.walk M' (base'.1 f)).map fun x => (ve (M'.edge x), o'.1 x) :=
    fun f w e => (List.map_injective_iff.2 hη) (e.trans (hdual _).symm)
  -- the other vertices
  have hvert : ∀ g, G.vertex (faceNumber M g) = Δ.cell g (P.apex g) := fun g => by
    show Δ.cell ((faceNumber M).symm (faceNumber M g))
      (P.apex ((faceNumber M).symm (faceNumber M g))) = _
    rw [Equiv.symm_apply_apply]
  have hout : ∀ g, g ≠ M.face d → g ≠ M.face (M.flip d) →
      G.vertex (faceNumber M g) ∉ h '' unitSquare := fun g h1 h2 ⟨z, hz, hze⟩ => by
    rw [hvert] at hze
    rcases lt_trichotomy z.im (1 / 2) with him | him | him
    · obtain ⟨-, hop, he⟩ := H.right z hz him.le
      exact Δ.cell_disjoint _ g h2.symm _ (hop him) _ (P.apex_mem g) (he.symm.trans hze)
    · refine Δ.cell_notMem g _ (P.apex_mem g) ?_
      rw [← hze, show z = ⟨z.re, 1 / 2⟩ from Complex.ext rfl him]
      obtain ⟨t, ht, hte⟩ := H.middle _ hz.1
      rw [hte]
      exact .inr (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, rfl⟩)
    · obtain ⟨-, hop, he⟩ := H.left z hz him.le
      exact Δ.cell_disjoint _ g h1.symm _ (hop him) _ (P.apex_mem g) (he.symm.trans hze)
  have hold : ∀ f, ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d → ∃ w, w ≠ v ∧
      G₂.vertex w = Δ.cell (M.face (ι (base'.1 f))) (P.apex (M.face (ι (base'.1 f)))) ∧
      G₂.halfEdges w =
        (_root_.StringNet.walk M' (base'.1 f)).map (fun x => (ve (M'.edge x), o'.1 x)) ∧
      HEq (G₂.vertexColour w) (_root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ f) := by
    intro f hf
    obtain ⟨h1, h2⟩ := hside f hf
    obtain ⟨w, hwv, hwe, he, hwc, hwh⟩ := hR.old _ (hout _ h1 h2)
    refine ⟨w, hwv, hwe.trans (hvert _), hhalf f w ?_, ?_⟩
    · rw [show (_root_.StringNet.walk M' (base'.1 f)).map ι =
        _root_.StringNet.walk M (ι (base'.1 f)) from hM.map_iterate_faceStep_of_ne _ h1 h2]
      have hGh : G.halfEdges (faceNumber M (M.face (ι (base'.1 f)))) =
          (_root_.StringNet.walk M (ι (base'.1 f))).map (dualHalfEdge o) := by
        show (_root_.StringNet.walk M (base.1 ((faceNumber M).symm
          (faceNumber M (M.face (ι (base'.1 f))))))).map _ = _
        rw [Equiv.symm_apply_apply, (hb f).resolve_left hf]
      refine (map_eq_of_getElem? _ ?_ fun i a ha => ?_).trans hGh
      · have := congrArg List.length he
        simpa [GraphData.ends] using this.symm
      · obtain ⟨j, hj, hj1, -⟩ := hwh i a ha
        exact ⟨_, hj, Prod.ext hj1 rfl⟩
    · refine ((heq_of_eq hwc.symm).trans (comp_eqToHom_heq _ _)).trans ?_
      refine (P.ends_dualGraph Δ o X ψ _).2.trans ?_
      rw [_root_.StringNet.eraseEdgeVertex, dif_neg hf]
      exact (comp_eqToHom_heq _ _).symm
  -- the new vertex
  have hnew : G₂.halfEdges v =
      (_root_.StringNet.walk M' (base'.1 m)).map fun x => (ve (M'.edge x), o'.1 x) := by
    refine hhalf m v ?_
    rw [show (_root_.StringNet.walk M' (base'.1 m)).map ι =
      (_root_.StringNet.walk M d).tail ++ (_root_.StringNet.walk M (M.flip d)).tail from
      hM.map_iterate_faceStep _ hm]
    have hlen : (G₂.halfEdges v).length = L.length := by
      obtain ⟨he, -⟩ := hR.colour_new
      simpa [GraphData.ends] using congrArg List.length he
    refine map_eq_of_getElem? _ (hlen.trans (hL.length_eq.symm.trans (List.length_map _).symm)) fun
        i a ha => ?_
    erw [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    have hi' : i < L.length := hL.length_eq ▸ hi
    obtain ⟨hcy, r, hr, hry⟩ := (List.forall₂_iff_get.1 hL).2 i hi hi'
    simp only [List.get_eq_getElem] at hcy hry
    obtain ⟨j, hj, hjt, hjp⟩ := hR.leg i hi'
    refine ⟨_, hj, Prod.ext ?_ (by rw [hcy])⟩
    have he : G.edge (E₀ j).1 (endTime (E₀ j) L[i].colour.2) =
        G.edge (dualHalfEdge o ((_root_.StringNet.walk M d).tail ++
          (_root_.StringNet.walk M (M.flip d)).tail)[i]).1
          (cond (o.1 ((_root_.StringNet.walk M d).tail ++
            (_root_.StringNet.walk M (M.flip d)).tail)[i]) r (1 - r)) := by
      rw [hjp, hry]
      exact (P.germ_dualHalfEdge Δ o X ψ _ _).symm
    exact (eq_of_edge_eq G hjt (by
      cases o.1 ((_root_.StringNet.walk M d).tail ++ (_root_.StringNet.walk M (M.flip d)).tail)[i]
      · exact ⟨by simp [hr.2], by simp [hr.1]⟩
      · exact hr) he).1.symm
  have hnewc : HEq (G₂.vertexColour v) (_root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ m) :=
      by
    obtain ⟨he, hce⟩ := hR.colour_new
    exact ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq hce)).trans hc
  choose wold hwv hwe hwh hwc using hold
  let vf : F' → Fin G₂.numVertices := fun f =>
    if hf : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d then v else wold f hf
  have hvfi : Function.Injective vf := fun a b e => by
    by_cases ha : ι (base'.1 a) = (M.rot⁻¹ * M.flip) d <;>
      by_cases hb' : ι (base'.1 b) = (M.rot⁻¹ * M.flip) d <;> simp only [vf, ha, hb', dite_true,
        dite_false] at e
    · rw [hmerged a ha, hmerged b hb']
    · exact absurd e.symm (hwv b hb')
    · exact absurd e (hwv a ha)
    · have h1 := congrArg G₂.vertex e
      rw [hwe, hwe] at h1
      have hg : M.face (ι (base'.1 a)) = M.face (ι (base'.1 b)) := by
        by_contra hg
        exact Δ.cell_disjoint _ _ hg _ (P.apex_mem _) _ (P.apex_mem _) h1
      rw [← base'.2 a, ← base'.2 b, ← hM.faceMap_face, ← hM.faceMap_face, hg]
  have hvfs : Function.Surjective vf := fun w => by
    by_cases hw : w = v
    · exact ⟨m, by simp only [vf, hm, dite_true, hw]⟩
    obtain ⟨w₀, hw₀, hwe₀⟩ := hR.vertex_cases w hw
    obtain ⟨g, rfl⟩ := (faceNumber M).surjective w₀
    have hg : g ≠ M.face d ∧ g ≠ M.face (M.flip d) := by
      obtain ⟨hpu, hpl, hmu, hml, -⟩ := isPiece_halves
      refine ⟨?_, ?_⟩ <;> rintro rfl
      · refine hw₀ ⟨_, (interior_subset hmu).1, ?_⟩
        rw [hvert, H.apex_left]
        exact (H.left _ (interior_subset hmu).1 (interior_subset hmu).2).2.2
      · refine hw₀ ⟨_, (interior_subset hml).1, ?_⟩
        rw [hvert, H.apex_right]
        exact (H.right _ (interior_subset hml).1 (interior_subset hml).2).2.2
    have hgm : hM.faceMap g ≠ m := fun e => by
      rcases (hM.faceMap_eq_iff _ _).1 e with h2 | ⟨h2 | h2, -⟩
      exacts [hg.1 h2, hg.1 h2, hg.2 h2]
    have hf : ι (base'.1 (hM.faceMap g)) ≠ (M.rot⁻¹ * M.flip) d := fun e => hgm (hmerged _ e)
    refine ⟨hM.faceMap g, G₂.vertex_injective ?_⟩
    simp only [vf, hf, dite_false]
    rw [hwe, hwe₀, hvert]
    have h1 : hM.faceMap (M.face (ι (base'.1 (hM.faceMap g)))) = hM.faceMap g :=
      (hM.faceMap_face _).trans (base'.2 _)
    rcases (hM.faceMap_eq_iff _ _).1 h1 with h2 | ⟨-, h2 | h2⟩
    exacts [by rw [h2], absurd h2 hg.1, absurd h2 hg.2]
  have hU : (range Δ.point)ᶜ ⊆ (range Δ'.point)ᶜ := by rw [range_point_of_edgeErasure hM hE]
  refine ⟨G, G₂.ofSubset hU, P.isDualGraph_dualGraph Δ o X ψ, ?_, ?_⟩
  · refine ⟨Equiv.ofBijective vf ⟨hvfi, hvfs⟩, Equiv.ofBijective ve ⟨hvei, hves⟩, fun f => ?_,
      hcol, fun x hx => ?_, fun f => ?_⟩
    · show G₂.vertex (vf f) ∈ _
      by_cases hf : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d
      · simp only [vf, hf, dite_true]
        rw [hR.vertex_new, ← base'.2 f]
        exact H.centre_mem_merged hM hE hf
      · simp only [vf, hf, dite_false]
        rw [hwe]
        obtain ⟨φ, hφ0, -, hφm, hφc, hφI, hφ⟩ := exists_param_of_edgeErasure hM hE (base'.1 f)
        have hmem := cell_image_subset (skeleton_subset_of_edgeErasure hM hE) hφ0 hφm hφc hφI hφ
          (mem_image_of_mem _ (P.apex_mem (M.face (ι (base'.1 f)))))
        rwa [base'.2 f] at hmem
    · obtain ⟨g, φ, χ, hgd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H.exists_crossing hM hE
        (interior_unitSquare ▸ squareCentre_mem_interior) hR (x := x) (by rw [← ho]; exact hx)
        (j := ve (M'.edge x)) (by rw [hve, hM.edgeMap_edge])
      exact ⟨g, φ, χ, hgd.mono hU, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · have key : ∀ w, G₂.halfEdges w =
          (_root_.StringNet.walk M' (base'.1 f)).map (fun x => (ve (M'.edge x), o'.1 x)) →
          HEq (G₂.vertexColour w) (_root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ f) →
          G₂.halfEdges w =
            (_root_.StringNet.walk M' (base'.1 f)).map (fun x => (ve (M'.edge x), o'.1 x)) ∧
          ∃ h : lineObj (G₂.ends w) =
              _root_.StringNet.boundaryWord M' o' base'.1 (fun e => X (hM.edgeMap e)) f,
            G₂.vertexColour w ≫ eqToHom h =
              _root_.StringNet.eraseEdgeVertex hM ho hd hd' hb X ψ f := fun w h1 h2 => by
        refine ⟨h1, listObj_eq_of_map_eq ?_, eq_of_heq ((comp_eqToHom_heq _ _).trans h2)⟩
        simp [GraphData.ends, h1, hcol, Function.comp_def]
      refine key (vf f) ?_ ?_ <;> by_cases hf : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d
      · obtain rfl := hmerged f hf
        rw [show vf m = v from dif_pos hf]
        exact hnew
      · rw [show vf f = wold f hf from dif_neg hf]
        exact hwh f hf
      · obtain rfl := hmerged f hf
        rw [show vf m = v from dif_pos hf]
        exact hnewc
      · rw [show vf f = wold f hf from dif_neg hf]
        exact hwc f hf
  · refine netClass_eq_of_hasValue (H.disc.mono (subset_univ _))
      (G := G.ofSubset (subset_univ _)) (G' := (G₂.ofSubset hU).ofSubset (subset_univ _))
      hv hv₂ hagree

end BordismPresentation.StringNets
