import Canon.CobordismGeneral.Values.Proofs.Hom.CounitPins
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitClassMap
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Counit classes along levelwise weak equivalences

A levelwise weak equivalence of bisimplicial Segal spaces is full and faithful on classes of arrows
and, for marks in its image, on the homotopy bicategories, so it reflects a counit class between
two such marks.  Every mark is joined to one in the image by a path, and a class moves along paths
by the evaluations of the space of paths.

## Main results

* `CobordismProgram.Noncompact.IsCounitClassBetween.of_map`
* `CobordismProgram.Noncompact.isCounitClass_map_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

section Arrows

variable {Z Z' : SimplicialObject SSet.{0}} (hZ : IsSegalSpace Z) (hZ' : IsSegalSpace Z')
  (φ : Z ⟶ Z') (hφ : ∀ m : ℕ, HigherCat.IsWeakEquivalence (φ.app (op ⦋m⦌)))

include hφ in
/-- A levelwise weak equivalence is bijective on classes of arrows between two points. -/
theorem bijective_hoPoint_map (p q : HoPoint hZ) :
    Function.Bijective ((HoPoint.map (hZ' := hZ') φ).map : (p ⟶ q) → _) :=
  (isWeakEquivalence_mapSpace_map_of_levelwise φ hZ.1 hZ'.1 hφ p.point q.point).bijective_mapπ₀

include hZ hZ' hφ in
/-- Arrows with the same ends and image are equal. -/
theorem hoArrow_eq_of_map {u v : HoArrow Z} (hs : u.src = v.src) (ht : u.tgt = v.tgt)
    (h : u.map φ = v.map φ) : u = v := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨f, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hZ) u (p := ⟨x⟩) (q := ⟨y⟩) hs ht
  obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hZ) (⟨x, y, c⟩ : HoArrow Z) (p := ⟨x⟩)
    (q := ⟨y⟩) rfl rfl
  rw [← hg] at h ⊢
  exact congrArg HoPoint.arrow
    ((bijective_hoPoint_map hZ hZ' φ hφ _ _).1 (HoPoint.arrow_injective h))

include hZ hZ' hφ in
/-- Invertible arrows between images of points lift to invertible arrows. -/
theorem exists_isIso_hoArrow_lift {u : HoArrow Z'} (hu : u.IsIso) {x y : (Z _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ w : HoArrow Z, w.IsIso ∧ w.src = x ∧ w.tgt = y ∧ w.map φ = u := by
  let F := HoPoint.map (hZ := hZ) (hZ' := hZ') φ
  obtain ⟨f, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hZ') u (p := F.obj ⟨x⟩) (q := F.obj ⟨y⟩) hs ht
  have := (HoPoint.isIso_iff f).2 hu
  obtain ⟨g, hg⟩ := (bijective_hoPoint_map hZ hZ' φ hφ _ _).2 f
  obtain ⟨g', hg'⟩ := (bijective_hoPoint_map hZ hZ' φ hφ _ _).2 (inv f)
  have : IsIso g := ⟨g', (bijective_hoPoint_map hZ hZ' φ hφ _ _).1 (by simp [F, hg, hg']),
    (bijective_hoPoint_map hZ hZ' φ hφ _ _).1 (by simp [F, hg, hg'])⟩
  exact ⟨HoPoint.arrow g, (HoPoint.isIso_iff g).1 ‹_›, rfl, rfl, congrArg HoPoint.arrow hg⟩

end Arrows

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {L L' : levelPoint W 2}
  {a b : MarkedBicat h} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- **Triangles over isomorphic pairs** are joined by an invertible cell which carries 2-morphisms
out of the composite to corresponding ones. -/
theorem exists_triangle_cell (i : h.isPinned.Cell (edgeOf W L 0 1) g.edge)
    (j : h.isPinned.Cell (edgeOf W L 1 2) f.edge)
    (i' : h.isPinned.Cell (edgeOf W L' 0 1) g'.edge)
    (j' : h.isPinned.Cell (edgeOf W L' 1 2) f'.edge) [IsIso i] [IsIso j] [IsIso i'] [IsIso j']
    (u : f.point ≅ f'.point) (v : g.point ≅ g'.point) {ε : g ≫ f ⟶ 𝟙 b} {ε' : g' ≫ f' ⟶ 𝟙 b}
    (e : horCell v.hom u.hom ≫ ε' = ε) :
    ∃ P : h.isPinned.Cell (triangleOf W L 0 1 2) (triangleOf W L' 0 1 2), IsIso P ∧
      h.isPinned.face _ (IsPinned.levelMap_δ_one L (by decide) (by decide))
          (IsPinned.levelMap_δ_one L' (by decide) (by decide)) P ≫
        bracket (i := 0) (j := 1) (k := 2) (f := g') (g := f') (by decide) (by decide) i' j' ≫ ε' =
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i j ≫ ε := by
  let c₀₁ := i ≫ v.hom ≫ inv i'
  let c₁₂ := j ≫ u.hom ≫ inv j'
  obtain ⟨P, ⟨hP₂, hP₀⟩, -⟩ := h.isPinned.existsUnique_two (IsPinned.levelMap_δ_two L 0 1 2)
    (IsPinned.levelMap_δ_zero L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_two L' 0 1 2)
    (IsPinned.levelMap_δ_zero L' (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    c₀₁ c₁₂
  refine ⟨P, IsPinned.isIso_of_isIso_sides h.isPinned _ _ _ _ P
    (by rw [hP₂]; infer_instance) (by rw [hP₀]; infer_instance), ?_⟩
  rw [← paste_eq_face h.isPinned (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
      (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2))
      (hij' := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
      (hjk' := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) P hP₂ hP₀,
    ← Category.assoc, paste_bracket, ← e]
  have k : bracket (i := 0) (j := 1) (k := 2) (f := g') (g := f') (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (c₀₁ ≫ i') (c₁₂ ≫ j') =
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) i j ≫ horCell v.hom u.hom := by
    rw [bracket_horCell]
    simp [c₀₁, c₁₂]
  rw [k, Category.assoc]

end Marked

variable {Y M : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hrows' : ∀ a, IsSegalSpace (M.obj a)}
  {hcols' : ∀ b, IsSegalSpace (M ⋙ (evaluation _ _).obj b)}
  {ψ : Y ⟶ M} (hψ : ∀ a b, HigherCat.IsWeakEquivalence ((ψ.app a).app b))

include hψ in
/-- **A counit class between marks in the image is reflected.** -/
theorem IsCounitClassBetween.of_map {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    {t : levelPoint Y 2} {e : HoArrow (Y _⦋1⦌)}
    (he : e.src = ((Y.δ (1 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (h : IsCounitClassBetween hrows' hcols' ((pinnedMarkMap ψ hrows hcols hrows' hcols').obj a)
      ((pinnedMarkMap ψ hrows hcols hrows' hcols').obj b) (mapPoint ψ t)
      (e.map (ψ.app (op ⦋1⦌)))) :
    IsCounitClassBetween hrows hcols a b t e := by
  obtain ⟨L, f, g, i, j, adj, W, v, q, hi, hj, hW, hWs, hWt, hv, hq, hε⟩ := h
  let h₀ := isMarked_pinned hrows hcols
  let h₁ := isMarked_pinned hrows' hcols'
  let F : MarkMap h₀ h₁ := pinnedMarkMap ψ hrows hcols hrows' hcols'
  have := (full_faithful_pinnedMarkMap (hrows' := hrows) (hcols' := hcols)
    (hrows := hrows') (hcols := hcols') hψ a a).1
  have := (full_faithful_pinnedMarkMap (hrows' := hrows) (hcols' := hcols)
    (hrows := hrows') (hcols := hcols') hψ b b).1
  have := (full_faithful_pinnedMarkMap (hrows' := hrows) (hcols' := hcols)
    (hrows := hrows') (hcols := hcols') hψ a b).2
  have := (full_faithful_pinnedMarkMap (hrows' := hrows) (hcols' := hcols)
    (hrows := hrows') (hcols := hcols') hψ b a).2
  obtain ⟨f₀, ⟨u⟩⟩ := exists_arr_iso hrows' hcols' hrows hcols hψ (b := a) (c := b) f
  obtain ⟨g₀, ⟨w⟩⟩ := exists_arr_iso hrows' hcols' hrows hcols hψ (b := b) (c := a) g
  let A := (adj.ofIsoLeft (isoOfCell u).symm).ofIsoRight (isoOfCell w).symm
  obtain ⟨adj₀, -, hA⟩ := exists_adjunction_of_map F.pseudofunctor (f := f₀) (g := g₀) A
  have hA' : (F.pseudofunctor.mapAdjunction adj₀).counit = A.counit := by
    simp [Pseudofunctor.mapAdjunction, hA]
  -- the class of the adjunction on the chosen triangle
  let L₀ := filler (h := h₀) g₀ f₀
  let x₀ : h₀.isPinned.Cell (edgeOf (pinned Y) L₀ 0 2) (idArr b).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g₀) (g := f₀) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (fillerFirst g₀ f₀).hom (fillerSecond g₀ f₀).hom ≫ adj₀.counit
  have := F.isIso_toArr (fillerFirst g₀ f₀).hom
  have := F.isIso_toArr (fillerSecond g₀ f₀).hom
  have hw : horCell w.hom u.hom ≫ adj.counit = A.counit := by
    change _ = horCell w.hom (𝟙 (F.arr f₀).point) ≫
      horCell (𝟙 g.point) u.hom ≫ adj.counit
    rw [← Category.assoc (horCell w.hom _), horCell_comp, Category.comp_id, Category.id_comp]
  obtain ⟨P, hP, hPε⟩ := exists_triangle_cell (L := mapPoint F.space L₀)
    (F.toArr (fillerFirst g₀ f₀).hom) (F.toArr (fillerSecond g₀ f₀).hom) i j u w hw
  rw [← hA'] at hPε
  replace hPε := hPε.trans (bracket_comp_counit_map F _ _ adj₀)
  -- the arrows in the target
  have hs := hrows' (op ⦋1⦌)
  let P₁ := h₁.isPinned.face _
    (IsPinned.levelMap_δ_one (mapPoint F.space L₀) (by decide : (0 : Fin 3) ≤ 1) (by decide))
    (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide)) P
  have hP₁ : pinnedImage P₁ = (pinnedImage P).map (M.δ 1) :=
    pinnedImage_face hrows' hcols' _ _ _ P
  have hL : mapPoint (pinnedι M) (mapPoint F.space L₀) = mapPoint ψ (mapPoint (pinnedι Y) L₀) :=
    mapPoint_pinnedMap ψ L₀
  have hPt : (pinnedImage P).tgt = W.src :=
    (HoArrow.tgt_map _ _).trans ((congrArg _ (triangleOf_self L)).trans hWs.symm)
  have hPs : (pinnedImage P).src = mapPoint ψ (mapPoint (pinnedι Y) L₀) :=
    (HoArrow.src_map _ _).trans ((congrArg _ (triangleOf_self _)).trans hL)
  obtain ⟨W', hW'⟩ := (hrows' (op ⦋2⦌)).exists_composite hPt
  have h₂ := hW'.map (M.δ 1)
  rw [← hP₁] at h₂
  obtain ⟨v', hv'⟩ := hs.exists_composite (f := pinnedImage P₁) (g := v)
    (h₂.endpoints.1.trans hv.endpoints.2.1.symm)
  have hWe := (isComposite_assoc hs h₂ hv).2 hv'
  have hεx := isComposite_pinnedImage P₁
    (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i j ≫
      adj.counit)
  rw [hPε] at hεx
  have hxq := (isComposite_assoc hs hεx hε).2 hv'
  obtain ⟨q', hq'⟩ := hs.exists_composite (f := pinnedImage (F.idCell b)) (g := q)
    ((tgt_map_arrow _ (F.idCell b) (F.toArr x₀ ≫ F.idCell b)).trans hxq.endpoints.1)
  have hxq' := (isComposite_assoc hs (isComposite_pinnedImage (F.toArr x₀) (F.idCell b)) hq').1 hxq
  have hx : pinnedImage (F.toArr x₀) = (pinnedImage x₀).map (ψ.app (op ⦋1⦌)) := by
    refine (congrArg (HoArrow.map ((pinnedι M).app (op ⦋1⦌)))
      (h₀.isPinned.arrow_mapCell h₁.isPinned F.space x₀)).trans ?_
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg (fun k ↦ HoArrow.map (k.app (op ⦋1⦌)) (HoPoint.arrow x₀))
      (pinnedMap_comp_pinnedι ψ)
  rw [hx] at hxq'
  -- lift them
  have hψ' : ∀ (n m : ℕ), HigherCat.IsWeakEquivalence ((ψ.app (op ⦋n⦌)).app (op ⦋m⦌)) :=
    fun n m ↦ hψ _ _
  obtain ⟨W₀, hW₀, hW₀s, hW₀t, hW₀m⟩ := exists_isIso_hoArrow_lift (hrows (op ⦋2⦌))
    (hrows' (op ⦋2⦌)) (ψ.app (op ⦋2⦌)) (hψ' 2)
    (isIso_of_isComposite (hrows' (op ⦋2⦌)) hW' (((HoPoint.isIso_iff P).1 hP).map _) hW)
    (hW'.endpoints.2.1.trans hPs) (hW'.endpoints.2.2.trans hWt)
  have hq'' : q'.IsIso :=
    isIso_of_isComposite hs hq' (((HoPoint.isIso_iff (F.idCell b)).1 inferInstance).map _) hq
  obtain ⟨q₀, hq₀, hq₀s, hq₀t, hq₀m⟩ := exists_isIso_hoArrow_lift (hrows (op ⦋1⦌))
    (hrows' (op ⦋1⦌)) (ψ.app (op ⦋1⦌)) (hψ' 1) hq''
    (x := (pinnedImage x₀).tgt) (y := e.tgt)
    (hxq'.endpoints.1.symm.trans (HoArrow.tgt_map _ _))
    (hxq'.endpoints.2.2.symm.trans (hWe.endpoints.2.2.trans (HoArrow.tgt_map _ _)))
  obtain ⟨v₀, hv₀⟩ := (hrows (op ⦋1⦌)).exists_composite (f := W₀.map (Y.δ 1)) (g := e)
    (by rw [HoArrow.tgt_map, hW₀t, he])
  obtain ⟨v₁, hv₁⟩ := (hrows (op ⦋1⦌)).exists_composite (f := pinnedImage x₀) (g := q₀) hq₀s.symm
  have e₀ : v₀.map (ψ.app (op ⦋1⦌)) = v' := by
    have e₁ := hv₀.map (ψ.app (op ⦋1⦌))
    have k : (W₀.map (ψ.app (op ⦋2⦌))).map (M.δ 1) = (W₀.map (Y.δ 1)).map (ψ.app (op ⦋1⦌)) :=
      HoArrow.map_map_op ψ (SimplexCategory.δ (1 : Fin 3)) W₀
    rw [← k, hW₀m] at e₁
    exact HoArrow.IsComposite.unique hs e₁ hWe
  have e₁ : v₁.map (ψ.app (op ⦋1⦌)) = v' := by
    have e₂ := hv₁.map (ψ.app (op ⦋1⦌))
    rw [hq₀m] at e₂
    exact HoArrow.IsComposite.unique hs e₂ hxq'
  have e₂ : v₀ = v₁ := by
    refine hoArrow_eq_of_map (hrows (op ⦋1⦌)) hs (ψ.app (op ⦋1⦌)) (hψ' 1) ?_ ?_ (e₀.trans e₁.symm)
    · rw [hv₀.endpoints.2.1, hv₁.endpoints.2.1, HoArrow.src_map, hW₀s, HoArrow.src_map]
      refine (levelMap_mapPoint (pinnedι Y) (SimplexCategory.δ (1 : Fin 3)) L₀).trans
        (congrArg (mapPoint (pinnedι Y)) ?_)
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ L₀) (by decide)
    · rw [hv₀.endpoints.2.2, hv₁.endpoints.2.2, hq₀t]
  exact ⟨L₀, f₀, g₀, (fillerFirst g₀ f₀).hom, (fillerSecond g₀ f₀).hom, adj₀, W₀, v₀, q₀,
    inferInstance, inferInstance, hW₀, hW₀s, hW₀t, hv₀, hq₀, e₂ ▸ hv₁⟩

include hψ in
/-- **Counit classes along levelwise weak equivalences.** -/
theorem isCounitClass_map_iff {t : levelPoint Y 2} {e : HoArrow (Y _⦋1⦌)}
    (he : e.src = ((Y.δ (1 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) t) :
    IsCounitClass hrows' hcols' (mapPoint ψ t) (e.map (ψ.app (op ⦋1⦌))) ↔
      IsCounitClass hrows hcols t e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map ψ hrows' hcols'⟩
  obtain ⟨⟨a⟩, ⟨b⟩, h⟩ := isCounitClass_iff_exists_between.1 h
  have : SSet.KanComplex ((M _⦋0⦌) _⦋0⦌) := (hrows' (op ⦋0⦌)).1 0
  -- marks in the image, joined by paths
  have join : ∀ x : levelPoint M 0, ∃ (y : levelPoint Y 0) (γ : levelPoint (pathCells M) 0),
      mapPoint (pathCellsEv M 0) γ = x ∧ mapPoint (pathCellsEv M 1) γ = mapPoint ψ y := by
    intro x
    obtain ⟨c, hc⟩ := (hψ (op ⦋0⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := c.mk_surjective
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc.symm
    refine ⟨y, SSet.yonedaEquiv (pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge)), ?_, ?_⟩
    · refine (SSet.yonedaEquiv_comp _ (pathSpace.ev _ 0)).symm.trans ?_
      rw [pathSpace.ofHom_ev]
      rw [intervalVertex_zero_comp_edge, SSet.yonedaEquiv_const]
    · refine (SSet.yonedaEquiv_comp _ (pathSpace.ev _ 1)).symm.trans ?_
      rw [pathSpace.ofHom_ev]
      rw [intervalVertex_one_comp_edge, SSet.yonedaEquiv_const]
  obtain ⟨ya, γa, rfl, ha⟩ := join a
  obtain ⟨yb, γb, rfl, hb⟩ := join b
  -- up to the space of paths and down
  let hr := isSegalSpace_pathCells_row hrows'
  let hc := isSegalSpace_pathCells_column hcols'
  have hid : ∀ i, pathCellsConst M ≫ pathCellsEv M i = 𝟙 M := pathCellsConst_ev M
  have ev : ∀ i, mapPoint (pathCellsEv M i) (mapPoint (pathCellsConst M) (mapPoint ψ t)) =
        mapPoint ψ t ∧
      ((e.map (ψ.app (op ⦋1⦌))).map ((pathCellsConst M).app (op ⦋1⦌))).map
        ((pathCellsEv M i).app (op ⦋1⦌)) = e.map (ψ.app (op ⦋1⦌)) := fun i ↦ by
    refine ⟨congrArg (fun k ↦ mapPoint k (mapPoint ψ t)) (hid i), ?_⟩
    rw [HoArrow.map_map, ← NatTrans.comp_app, hid i]
    exact HoPoint.map_id_arrow_eq _
  have h' : IsCounitClassBetween hr hc ⟨γa⟩ ⟨γb⟩ (mapPoint (pathCellsConst M) (mapPoint ψ t))
      ((e.map (ψ.app (op ⦋1⦌))).map ((pathCellsConst M).app (op ⦋1⦌))) := by
    refine IsCounitClassBetween.of_map (hrows' := hrows') (hcols' := hcols')
      (fun p q ↦ isWeakEquivalence_pathCellsEv 0 p q) ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, he]
      exact (congrArg (mapPoint (pathCellsConst M))
        (levelMap_mapPoint ψ (SimplexCategory.δ (1 : Fin 3)) t).symm).trans
          (levelMap_mapPoint (pathCellsConst M) (SimplexCategory.δ (1 : Fin 3)) _).symm
    · rw [(ev 0).1, (ev 0).2]
      exact h
  have h'' := h'.map (pathCellsEv M 1) hrows' hcols'
  rw [(ev 1).1, (ev 1).2] at h''
  have hm : ∀ {γ : levelPoint (pathCells M) 0} {y : levelPoint Y 0},
      mapPoint (pathCellsEv M 1) γ = mapPoint ψ y →
      (pinnedMarkMap (pathCellsEv M 1) hr hc hrows' hcols').obj ⟨γ⟩ =
        (pinnedMarkMap ψ hrows hcols hrows' hcols').obj ⟨y⟩ := fun h ↦ congrArg MarkedBicat.mk h
  rw [hm ha, hm hb] at h''
  exact isCounitClass_iff_exists_between.2 ⟨_, _, h''.of_map hψ he⟩

end CobordismProgram.Noncompact

end
