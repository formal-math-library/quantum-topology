import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseStrand
import Canon.Lemmas.BordismPresentation.StringNet.Moves.LongStretch
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Refine
import Canon.Lemmas.BordismPresentation.StringNet.Moves.UnbundleEnds

/-!
# A dual graph with a unit strand read for the decomposition without a vertex

A central dual graph of a decomposition, coloured by an unbundled graph of the decomposition with
a vertex erased, has the class of a dual graph of the latter: the unit strand is left out.

## Main result

* `BordismPresentation.StringNets.exists_isDualGraph_eraseVertex`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}

/-- **A dual graph whose colours are unbundled has the class of a dual graph of the decomposition
without the vertex.** -/
theorem exists_isDualGraph_eraseVertex (hM : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (hE : Extends Δ' Δ ι)
    (hU : (range Δ.point)ᶜ ⊆ (range Δ'.point)ᶜ) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ _root_.StringNet.boundaryWord M' o' base'.1 X f) :
    ∃ (G H : ColouredGraph C σ (range Δ.point)ᶜ),
      IsDualGraph Δ o (_root_.StringNet.unbundleColour hM o' X)
        (_root_.StringNet.unbundleVertex hM ho hb base'.2 X ψ) G ∧
      IsDualGraph Δ' o' X ψ (H.ofSubset hU) ∧ netClass k σ (Finsupp.single G 1) = netClass k σ
          (Finsupp.single H 1) := by
  classical
  set Xu := _root_.StringNet.unbundleColour hM o' X with hXu
  set ψu := _root_.StringNet.unbundleVertex hM ho hb base'.2 X ψ with hψu
  set e₂ : E := M.edge ((M.rot⁻¹ * M.flip)
    (ι (_root_.StringNet.posDart M' o' (hM.edgeMap (M.edge d))))) with he₂
  have hsec : ∀ a, _root_.StringNet.isSecondHalf hM o' a = true ↔ a = e₂ := fun a => by
    unfold _root_.StringNet.isSecondHalf
    exact decide_eq_true_iff
  have hXu₂ : Xu e₂ = 𝟙_ C := by
    rw [hXu, unbundleColour_eq, (hsec e₂).2 rfl]
    rfl
  have hXu₁ : ∀ a, a ≠ e₂ → Xu a = X (hM.edgeMap a) := fun a ha => by
    rw [hXu, unbundleColour_eq, if_neg fun h => ha ((hsec a).1 h)]
  set P := centralPlaces M
  set G := P.dualGraph Δ o Xu ψu with hG
  let e₀ : Fin (Nat.card E) := edgeNumber M e₂
  have hcol₀ : G.colour e₀ = 𝟙_ C := (congrArg Xu ((edgeNumber M).symm_apply_apply e₂)).trans hXu₂
  -- the closings of the unit strand
  let unitClose : ∀ (Z : C) (b : Bool), _root_.StringNet.signed b Z ⟶ 𝟙_ C := fun Z b =>
    if h : Z = 𝟙_ C then eqToHom (congrArg (_root_.StringNet.signed b) h) ≫
      (_root_.StringNet.signedUnitIso b).hom else 0
  have hclose : ∀ b, unitClose (𝟙_ C) b = (_root_.StringNet.signedUnitIso b).hom := fun b => by
    simp [unitClose]
  have hunit : ∀ Z : C, Z = 𝟙_ C → ∃ (κt : 𝟙_ C ⟶ lineObj [(Z, true)])
      (κf : 𝟙_ C ⟶ lineObj [(Z, false)]),
      glueLines [(Z, true)] [] [(Z, false)] κt κf = turnOn (Z, true) ∧
        (ρ_ _).hom ≫ unitClose Z true = dropLetter (Z, true) κf ∧
        (ρ_ _).hom ≫ unitClose Z false = dropLetter (Z, false) κt := by
    rintro _ rfl
    exact ⟨unitEnd true, unitEnd false, glueLines_unitLetter,
      (congrArg _ (hclose true)).trans (dropLetter_unitLetter true).symm,
      (congrArg _ (hclose false)).trans (dropLetter_unitLetter false).symm⟩
  obtain ⟨κt, κf, hκ, hδt, hδf⟩ := hunit _ hcol₀
  let gG : Fin G.numEdges × Bool → C × Bool := fun a => (G.colour a.1, a.2)
  let pG : Fin G.numEdges × Bool → Bool := fun a => decide (a.1 = e₀)
  let δ : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.signed a.2 (G.colour a.1) ⟶ 𝟙_ C :=
    fun a => unitClose (G.colour a.1) a.2
  have hkeep : ∀ v, keptLine gG pG (G.halfEdges v) = otherEnds G.toGraphData e₀ v := fun v => by
    rw [keptLine_eq]
    show _ = List.map gG _
    refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
    simp [pG]
  let c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₀ v) := fun v =>
    (G.vertexColour v ≫ dropEnds gG pG δ (G.halfEdges v)) ≫ castLine (hkeep v)
  refine ⟨G, eraseEdgeGraph G e₀ c, P.isDualGraph_dualGraph Δ o Xu ψu, ?_,
    netClass_eq_eraseStrand G e₀
      (fun a b ha hab hb' => exists_isStraightStretch_dualGraph P Δ o Xu ψu e₀ rfl ha hab hb')
      hκ δ hδt hδf c fun v => by
        show HEq (_ ≫ castLine (hkeep v)) _
        refine (comp_eqToHom_heq _ _).trans ?_
        have hp : pG = fun a => decide (a.1 = e₀) := funext fun a => decide_eq_decide.2 Iff.rfl
        rw [hp]
        rfl⟩
  -- the edges
  have hne : ∀ e, edgeNumber M (M.edge (ι (_root_.StringNet.posDart M' o' e))) ≠ e₀ := fun e h => by
    have h1 := (hsec _).2 ((edgeNumber M).injective h)
    rw [_root_.StringNet.isSecondHalf_edge_posDart] at h1
    exact Bool.false_ne_true h1
  let ve : E' → Fin (Fintype.card {e : Fin (Nat.card E) // e ≠ e₀}) :=
    fun e => Fintype.equivFin _ ⟨_, hne e⟩
  have hve : ∀ e, keptEdge e₀ (ve e) =
      edgeNumber M (M.edge (ι (_root_.StringNet.posDart M' o' e))) := fun e =>
    congrArg Subtype.val ((Fintype.equivFin {e : Fin (Nat.card E) // e ≠ e₀}).symm_apply_apply _)
  have hinj : ∀ a b, a ≠ e₂ → b ≠ e₂ → hM.edgeMap a = hM.edgeMap b → a = b := by
    intro a b ha hb' hab
    have h2 : hM.edgeMap e₂ = hM.edgeMap (M.edge d) :=
      (_root_.StringNet.edgeMap_edge_faceStep_of_isMerged hM
        (_root_.StringNet.isMerged_posDart_edgeMap hM o')).trans
        (_root_.StringNet.edge_posDart _ _ _)
    rcases (hM.edgeMap_eq_iff a b).1 hab with h | ⟨h3, h4⟩
    · exact h
    rcases (hM.edgeMap_eq_iff e₂ (M.edge d)).1 h2 with h | ⟨h5, -⟩
    · exact ((h3.resolve_left fun e => ha (e.symm.trans h.symm)).symm).trans
        (h4.resolve_left fun e => hb' (e.symm.trans h.symm))
    rcases h5 with h5 | h5
    · exact ((h3.resolve_left fun e => ha (e.symm.trans h5)).symm).trans
        (h4.resolve_left fun e => hb' (e.symm.trans h5))
    · exact ((h3.resolve_right fun e => ha (e.symm.trans h5)).symm).trans
        (h4.resolve_right fun e => hb' (e.symm.trans h5))
  have hkept : ∀ a, a ≠ e₂ →
      M.edge (ι (_root_.StringNet.posDart M' o' (hM.edgeMap a))) = a := fun a ha =>
    hinj _ _ (fun h => hne _ (congrArg (edgeNumber M) h)) ha
      (_root_.StringNet.edgeMap_edge_posDart hM o' _)
  have hvei : Function.Injective ve := fun a b h => by
    have h1 := (edgeNumber M).injective
      ((hve a).symm.trans ((congrArg (keptEdge e₀) h).trans (hve b)))
    rw [← _root_.StringNet.edgeMap_edge_posDart hM o' a, h1,
      _root_.StringNet.edgeMap_edge_posDart]
  have hves : Function.Surjective ve := fun j => by
    refine ⟨hM.edgeMap ((edgeNumber M).symm (keptEdge e₀ j)), keptEdge_injective (e₀ := e₀) ?_⟩
    rw [hve, hkept _ fun h => keptEdge_ne (e₀ := e₀) j
      (((edgeNumber M).apply_symm_apply _).symm.trans (congrArg (edgeNumber M) h)),
      Equiv.apply_symm_apply]
  have hcol : ∀ e, (eraseEdgeGraph G e₀ c).colour (ve e) = X e := fun e => by
    show Xu ((edgeNumber M).symm (keptEdge e₀ (ve e))) = X e
    rw [hve, Equiv.symm_apply_apply, hXu₁ _ (fun h => hne e (congrArg (edgeNumber M) h)),
      _root_.StringNet.edgeMap_edge_posDart]
  let vf : F' ≃ Fin (Nat.card F) :=
    (_root_.StringNet.firstSideFace hM base'.2).trans (faceNumber M)
  have hvf : ∀ f, (faceNumber M).symm (vf f) = M.face (ι (base'.1 f)) := fun f =>
    (faceNumber M).symm_apply_apply _
  -- the half-edges at a side
  have hside : ∀ x : D', ((_root_.StringNet.sides M (_root_.StringNet.isMerged M ι d x) (ι x)).map
      (dualHalfEdge o)).filterMap (keptHalf e₀) = [(ve (M'.edge x), o'.1 x)] := fun x => by
    have hsome : ∀ y, _root_.StringNet.isSecondHalf hM o' (M.edge y) = false →
        hM.edgeMap (M.edge y) = M'.edge x → o.1 y = o'.1 x →
          keptHalf e₀ (dualHalfEdge o y) = some (ve (M'.edge x), o'.1 x) := fun y h1 h2 h3 => by
      have hy : M.edge y ≠ e₂ := fun h => by simp [(hsec _).2 h] at h1
      have hy' : (dualHalfEdge o y).1 ≠ e₀ := fun h => hy ((edgeNumber M).injective h)
      show dite _ _ _ = _
      rw [dif_neg hy']
      refine congrArg some (Prod.ext (congrArg (Fintype.equivFin _) (Subtype.ext ?_)) h3)
      show edgeNumber M (M.edge y) = edgeNumber M (M.edge (ι (_root_.StringNet.posDart M' o'
        (M'.edge x))))
      rw [← h2, hkept _ hy]
    have hnone : ∀ y, _root_.StringNet.isSecondHalf hM o' (M.edge y) = true →
        keptHalf e₀ (dualHalfEdge o y) = none := fun y h1 => by
      exact dif_pos (congrArg (edgeNumber M) ((hsec _).1 h1))
    obtain ⟨hf, ht⟩ := isSecondHalf_sides (o' := o') hM x
    cases hx : _root_.StringNet.isMerged M ι d x with
    | false =>
      simp [_root_.StringNet.sides, hsome _ (hf hx) (hM.edgeMap_edge x) (ho x).symm]
    | true =>
      obtain ⟨h1, h2⟩ := ht hx
      have h3 := _root_.StringNet.apply_faceStep_of_isMerged hM ho hx
      have h4 := _root_.StringNet.edgeMap_edge_faceStep_of_isMerged hM hx
      cases hb' : o'.1 x <;> simp only [_root_.StringNet.sides, List.map_cons, List.map_nil]
      · rw [hb'] at h1 h2
        rw [List.filterMap_cons_none (hnone _ h1), List.filterMap_cons_some (hsome _ h2 h4 h3),
          hb', List.filterMap_nil]
      · rw [hb'] at h1 h2
        rw [List.filterMap_cons_some (hsome _ h1 (hM.edgeMap_edge x) (ho x).symm),
          List.filterMap_cons_none (hnone _ h2), hb', List.filterMap_nil]
  have hhalf : ∀ f, (eraseEdgeGraph G e₀ c).halfEdges (vf f) =
      (_root_.StringNet.walk M' (base'.1 f)).map fun x => (ve (M'.edge x), o'.1 x) := fun f => by
    show ((_root_.StringNet.walk M (base.1 ((faceNumber M).symm (vf f)))).map
      (dualHalfEdge o)).filterMap (keptHalf e₀) = _
    rw [hvf, hb, _root_.StringNet.walk_eq_flatMap_sides hM, List.map_flatMap,
      List.filterMap_flatMap, List.map_eq_flatMap]
    exact congrArg (List.flatMap · _) (funext hside)
  refine ⟨vf, Equiv.ofBijective ve ⟨hvei, hves⟩, fun f => ?_, hcol, fun x hx => ?_, fun f => ?_⟩
  · show Δ.cell ((faceNumber M).symm (vf f)) (P.apex ((faceNumber M).symm (vf f))) ∈ _
    rw [hvf]
    obtain ⟨φ, hφ0, hφm, hφc, hφI, hφ⟩ := hE (base'.1 f)
    have hmem := cell_image_subset (skeleton_subset_of_vertexErasure hM hE) hφ0 hφm hφc hφI hφ
      (mem_image_of_mem _ (P.apex_mem (M.face (ι (base'.1 f)))))
    rwa [base'.2 f] at hmem
  · obtain ⟨φ, hφ0, hφm, hφc, hφI, hφ⟩ := hE x
    obtain ⟨g, a, ha, ha4, hau, hau', hga, hh⟩ := P.exists_crossingDisc Δ (ι x)
    have hedge : ∀ t, (eraseEdgeGraph G e₀ c).edge (ve (M'.edge x)) t =
        P.crossPath Δ (ι x) t := fun t => by
      show P.crossPath Δ (positiveDart o ((edgeNumber M).symm (keptEdge e₀ (ve (M'.edge x))))) t = _
      rw [hve, Equiv.symm_apply_apply, _root_.StringNet.posDart_edge_of_pos M' o' hx,
        positiveDart_edge, if_pos ((ho x).symm.trans hx)]
    have hA : MapsTo (fun v => P.time (ι x) + a * (v - 1 / 2)) (Icc 0 1) (Icc 0 1) :=
      fun v hv => ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    refine ⟨g, φ ∘ fun v => P.time (ι x) + a * (v - 1 / 2), fun v => 1 / 2 + a * (v - 1 / 2),
      hga.mono hU, hφm.comp (fun u _ v _ huv => by nlinarith) hA, hφc.comp (by fun_prop) hA,
      hφI.comp hA, fun u _ v _ huv => by nlinarith, by fun_prop,
      fun v hv => ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩,
      fun v hv => ⟨(hφ _ (hA hv)).trans (hh v hv).1.symm, (hedge _).trans (hh v hv).2.symm⟩,
      fun t ht => ?_⟩
    have hmid : (1 / 2 : ℝ) + a * (1 / 2 - 1 / 2) = 1 / 2 := by ring
    refine (iff_of_eq (congrArg (· ∈ Δ'.skeleton) (hedge t))).trans ⟨fun h => ?_, fun h => ?_⟩
    · simpa [hmid] using (P.crossPath_mem_skeleton_iff Δ (ι x) ht).1
        (skeleton_subset_of_vertexErasure hM hE h)
    · have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨h1, h2⟩ := hh _ h12
      rw [h]
      show P.crossPath Δ (ι x) (1 / 2 + a * (1 / 2 - 1 / 2)) ∈ _
      rw [← h2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h1, ← hφ _ (hA h12)]
      exact .inr (mem_iUnion.2 ⟨x, mem_image_of_mem _ (hφI (hA h12))⟩)
  · refine ⟨hhalf f, listObj_eq_of_map_eq ?_, eq_of_heq ((comp_eqToHom_heq _ _).trans ?_)⟩
    · refine Eq.trans (congrArg (fun l : List (Fin (eraseEdgeGraph G e₀ c).numEdges × Bool) =>
        (l.map fun a => ((eraseEdgeGraph G e₀ c).colour a.1, a.2)).map fun a =>
          _root_.StringNet.signed a.2 a.1) (hhalf f)) ?_
      erw [List.map_map, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show _root_.StringNet.signed (o'.1 y) ((eraseEdgeGraph G e₀ c).colour (ve (M'.edge y))) = _
      rw [hcol]
    let gD : D → C × Bool := fun y => (Xu (M.edge y), o.1 y)
    let pD : D → Bool := fun y => _root_.StringNet.isSecondHalf hM o' (M.edge y)
    let δD : ∀ y, _root_.StringNet.signed (o.1 y) (Xu (M.edge y)) ⟶ 𝟙_ C :=
      fun y => unitClose (Xu (M.edge y)) (o.1 y)
    have key := unbundleVertex_comp_closeEnds hM ho hb base'.2 X ψ δD (fun y hy => by
      have e1 : Xu (M.edge y) = 𝟙_ C := ((hsec _).1 hy).symm ▸ hXu₂
      exact (congr_arg_heq (fun Z => unitClose Z (o.1 y)) e1).trans (heq_of_eq (hclose _))) f
    refine HEq.trans ?_ key
    refine (comp_eqToHom_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
    show HEq ((ψu ((faceNumber M).symm (vf f)) ≫ eqToHom (dualWord_eq o Xu _).symm) ≫
        dropEnds gG pG δ ((_root_.StringNet.walk M (base.1 ((faceNumber M).symm (vf f)))).map
          (dualHalfEdge o))) _
    have gen : ∀ (g₀ g₁ : F), g₁ = g₀ →
        HEq ((ψu g₁ ≫ eqToHom (dualWord_eq o Xu g₁).symm) ≫
            dropEnds gG pG δ ((_root_.StringNet.walk M (base.1 g₁)).map (dualHalfEdge o)))
          (ψu g₀ ≫ closeEnds gD pD δD (_root_.StringNet.walk M (base.1 g₀))) := by
      intro g₀ g₁ hg
      subst hg
      have hmap : ∀ y, gG (dualHalfEdge o y) = gD y ∧ pG (dualHalfEdge o y) = pD y := fun y => by
        refine ⟨Prod.ext (congrArg Xu ((edgeNumber M).symm_apply_apply _)) rfl, ?_⟩
        rw [Bool.eq_iff_iff]
        simp only [pG, pD, e₀, dualHalfEdge, decide_eq_true_iff, hsec]
        exact (edgeNumber M).injective.eq_iff
      have hl := List.filter_congr (l := _root_.StringNet.walk M (base.1 g₁))
        (p := fun y => !pG (dualHalfEdge o y)) (q := fun y => !pD y) fun y _ => by rw [(hmap y).2]
      refine comp_heq_comp rfl (dualWord_eq o Xu g₁) ?_ (comp_eqToHom_heq _ _) ?_
      · refine congrArg lineObj ?_
        rw [keptLine_eq, keptLine_eq]
        erw [List.filter_map, List.map_map]
        exact (List.map_congr_left fun y _ => (hmap y).1).trans (congrArg (List.map gD) hl)
      · exact (dropEnds_map_heq gG pG δ (dualHalfEdge o) gD pD δD _ fun y _ => ⟨(hmap y).1,
          (hmap y).2, fun _ => congr_arg_heq (fun Z => unitClose Z (o.1 y))
            (congrArg Prod.fst (hmap y).1)⟩).trans (closeEnds_heq gD pD δD _).symm
    exact gen _ _ (hvf f)

end BordismPresentation.StringNets
