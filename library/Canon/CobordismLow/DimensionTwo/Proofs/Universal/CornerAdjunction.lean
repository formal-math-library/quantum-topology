import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares

/-!
# The 2-morphism of a corner

A square onto the long edge of a triangle, in the component of the image of a pinned square
between two loops, the first an identity, lifts strictly to the pinned space with the pins of that
square.  It then carries a unit as soon as the 2-morphism of the pinned square, read from the
identity to the composite of the two short edges, is the unit of an adjunction between them.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_pinned_corner`, with `edgeTarget_cornerBox`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Pins of a triangle over given pins of its long edge and of its middle vertex. -/
theorem exists_pinned_triangle (z : levelPoint Y 2) {T : levelPoint (pinned Y) 1}
    (hT : mapPoint (pinnedι Y) T = edgeOf Y z 0 2) {y : levelPoint (pinned Y) 0}
    (hy : mapPoint (pinnedι Y) y = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z) :
    ∃ L : levelPoint (pinned Y) 2, mapPoint (pinnedι Y) L = z ∧
      edgeOf (pinned Y) L 0 2 = T ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)) L =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) T ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) L = y ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)) L =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) T := by
  obtain ⟨L, rfl, hL⟩ := exists_pinned_point z
    ![levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) T, y,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) T] fun i => by
    fin_cases i
    exacts [(levelMap_mapPoint (pinnedι Y) _ T).symm.trans ((congrArg (levelMap _) hT).trans
        (IsPinned.levelMap_levelMap (by decide) z)), hy,
      (levelMap_mapPoint (pinnedι Y) _ T).symm.trans ((congrArg (levelMap _) hT).trans
        (IsPinned.levelMap_levelMap (by decide) z))]
  refine ⟨L, rfl, (pinned_point_ext (hT.trans
    (IsPinned.mapPoint_edgeOf (pinnedι Y) L 0 2).symm) fun i => ?_).symm, hL 0, hL 1, hL 2⟩
  fin_cases i
  exacts [((IsPinned.levelMap_levelMap (by decide) L).trans (hL 0)).symm,
    ((IsPinned.levelMap_levelMap (by decide) L).trans (hL 2)).symm]

/-- The mark of a vertex pinned at an end of an edge in the component of a loop is that of its
base. -/
theorem markAt_eq_of_loop {a : MarkedBicat (isMarked_pinned hrows hcols)} (f : a ⟶ a)
    {T : levelPoint (pinned Y) 1} (hT : SSet.π₀.mk T = SSet.π₀.mk f.edge) {n : ℕ}
    {L : levelPoint (pinned Y) n} {i : Fin (n + 1)} {e : Fin 2}
    (hL : levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) L =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) T) :
    markAt (pinnedMark Y) L i = a.mark := by
  refine (congrArg (markOf _) hL).trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hT)).trans ?_)
  fin_cases e
  · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) =
        SimplexCategory.δ (1 : Fin 2))).trans f.start_eq
  · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) =
        SimplexCategory.δ (0 : Fin 2))).trans f.end_eq

/-- **The 2-morphism of a corner.** A pinned square between loops at `a` in the component of a
square onto the long edge of a triangle gives pinned short edges of that triangle, through any
pin in the component of its middle vertex, and a 2-morphism from the identity to their composite
which makes the square carry a unit when it is the unit of an adjunction between them. -/
theorem exists_pinned_corner {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : edgeTarget (Y _⦋1⦌) U = edgeOf Y z 0 2)
    {a m : MarkedBicat (isMarked_pinned hrows hcols)} {x : levelPoint (pinned Y) 0}
    (hx : markOf (pinnedMark Y) x = m.mark)
    (hm : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z) =
      SSet.π₀.mk (mapPoint (pinnedι Y) x))
    (k₀ : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) {f₀ f₁ : a ⟶ a}
    (hs : edgeSource (pinned Y _⦋1⦌) k₀ = f₀.edge) (ht : edgeTarget (pinned Y _⦋1⦌) k₀ = f₁.edge)
    (i₀ : f₀.point ≅ (idArr a).point)
    (hk : SSet.π₀.mk ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₀) =
      SSet.π₀.mk U) :
    ∃ (f : a ⟶ m) (g : m ⟶ a) (u : 𝟙 a ⟶ f ≫ g) (i : (idArr a).point ≅ f₀.point)
      (j : f₁.point ≅ (compArr f g).point),
      u = i.hom ≫ HoPoint.edgeHom (p := f₀.point) (q := f₁.point) k₀ hs ht ≫ j.hom ∧
        SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk (edgeOf Y z 0 1) ∧
        SSet.π₀.mk (mapPoint (pinnedι Y) g.edge) = SSet.π₀.mk (edgeOf Y z 1 2) ∧
        ∀ adj : Bicategory.Adjunction f g, adj.unit = u → IsUnitSquare hrows hcols U z := by
  let h := isMarked_pinned hrows hcols
  -- the square moved along a path of squares
  let p := ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)
  have : Fibration p := fibration_pinnedι_app hrows (op ⦋1⦌) (op ⦋1⦌)
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋1⦌)
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋1⦌) _⦋1⦌)) := isSegalSpace_const _
  obtain ⟨γ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨p.app _ k₀⟩) (q := ⟨U⟩) hk
  obtain ⟨e, -, he, hek⟩ := exists_constSpace_arrow_lift p (HoPoint.arrow γ.hom) k₀ rfl
  let k := e.tgt
  have hkU : p.app (op ⦋0⦌) k = U := congrArg HoArrow.tgt he
  obtain ⟨α, β, hαβ⟩ := HoPoint.exists_iso_comp_edgeHom (hZ := h.isPinned.segal 1) hek
    (p := ⟨edgeSource (pinned Y _⦋1⦌) k⟩) (q := ⟨edgeTarget (pinned Y _⦋1⦌) k⟩)
    (p' := f₀.point) (q' := f₁.point) rfl rfl hs ht
  let P := edgeSource (pinned Y _⦋1⦌) k
  let T := edgeTarget (pinned Y _⦋1⦌) k
  have hT : mapPoint (pinnedι Y) T = edgeOf Y z 0 2 :=
    ((edgeTarget_map ((pinnedι Y).app (op ⦋1⦌)) k).symm.trans
      (congrArg (edgeTarget (Y _⦋1⦌)) hkU)).trans hU
  -- the pin of the middle vertex moved along
  have := (hrows (op ⦋0⦌)).1 0
  let hK₀ : IsSegalSpace (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨δ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK₀) (p := ⟨mapPoint (pinnedι Y) x⟩)
    (q := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z⟩) hm.symm
  obtain ⟨y₁, -, -, -, hy₁, hy₁x⟩ :=
    exists_pinned_transport hrows hcols x (HoPoint.arrow δ.hom) rfl
  obtain ⟨L, rfl, eT', hL₀, hL₁, hL₂⟩ := exists_pinned_triangle z hT hy₁
  have eT : T = edgeOf (pinned Y) L 0 2 := eT'.symm
  -- the marks and the short edges
  have hTf : SSet.π₀.mk T = SSet.π₀.mk f₁.edge :=
    (π₀_mk_app_eq ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) hek).trans
        (congrArg SSet.π₀.mk ht)
  have m₀ : markAt (pinnedMark Y) L 0 = a.mark := markAt_eq_of_loop hrows hcols f₁ hTf hL₀
  have m₂ : markAt (pinnedMark Y) L 2 = a.mark := markAt_eq_of_loop hrows hcols f₁ hTf hL₂
  have m₁ : markAt (pinnedMark Y) L 1 = m.mark :=
    (congrArg (markOf _) hL₁).trans ((IsMarked.mark_eq_of_π₀_eq _ hy₁x).trans hx)
  let f : a ⟶ m := ⟨edgeOf (pinned Y) L 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₀,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₁⟩
  let g : m ⟶ a := ⟨edgeOf (pinned Y) L 1 2,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₁,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  let c : h.isPinned.Cell (edgeOf (pinned Y) L 0 2) (compArr f g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) (𝟙 _) (𝟙 _)
  have : IsIso c := isIso_bracket _ _
  let i : (idArr a).point ≅ f₀.point := i₀.symm
  let j : f₁.point ≅ (compArr f g).point :=
    β.symm ≪≫ eqToIso (congrArg HoPoint.mk eT) ≪≫ asIso c
  let u₀ : h.isPinned.Cell (idArr a).edge (compArr f g).edge :=
    i.hom ≫ HoPoint.edgeHom (p := f₀.point) (q := f₁.point) k₀ hs ht ≫ j.hom
  refine ⟨f, g, u₀, i, j, rfl,
    congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (pinnedι Y) L 0 1),
    congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (pinnedι Y) L 1 2), fun adj hadj => ?_⟩
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge k)
    (p := ⟨edgeOf (pinned Y) P 0 1⟩) (q := ⟨edgeOf (pinned Y) L 0 2⟩) (edgeOf_self P).symm eT
  let ψ : h.isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (edgeOf_self P)) ≫ α.hom ≫ i₀.hom
  refine ⟨L, P, k, w, a, m, f, g, 𝟙 _, 𝟙 _, ψ, adj, rfl, hkU, hw, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [hadj]
  have hwk : w = eqToHom (congrArg HoPoint.mk (edgeOf_self P)) ≫
      HoPoint.edgeHom (p := ⟨P⟩) (q := ⟨T⟩) k rfl rfl ≫ eqToHom (congrArg HoPoint.mk eT) :=
    HoPoint.arrow_injective (by
      rw [hw, HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom])
  show w ≫ c = ψ ≫ i.hom ≫ HoPoint.edgeHom k₀ hs ht ≫ j.hom
  simp only [ψ, i, j, hwk, Category.assoc, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, asIso_hom,
    Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hαβ, Iso.hom_inv_id_assoc]

/-- The square of a corner ends on the long edge of its triangle. -/
theorem edgeTarget_cornerBox {Z : Local.Diagram 2}
    (o : (Canon.mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌) :
    edgeTarget ((diagramCells Z) _⦋1⦌) (cornerBox o) =
      edgeOf (diagramCells Z) (cornerTop o) 0 2 := by
  refine (map_snd_cellValue o (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))).trans
    (Eq.trans ?_ (map_fst_cellValue o (a := 2) (a' := 1) (b := 0) _
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).symm)
  exact cellValue_congr o (by decide) (by decide)

end CobordismLow.DimensionTwo.DualPart
