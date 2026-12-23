/-
Homotopies between composite diagrams, between the smoothings composed from the pieces.
-/
import Canon.Lemmas.BarNatan.MovieChainMap

/-!
# Homotopies between composite diagrams

The bracket of a composite diagram is identified with the complex that the planar arc diagram
composes from the brackets of the pieces.  A homotopy between composite diagrams becomes a family of
morphisms between the smoothings composed from the smoothings of the pieces.
-/

open CategoryTheory

namespace BarNatan

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)
  {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] (G : Cob3l ([] : List Bool).length ⥤ 𝒟) [G.Additive]

/-- The smoothing composed from smoothings of the pieces. -/
noncomputable abbrev pieceObj (L : OrientedTangleDiagram s₀) (u : ∀ j, (pieces L T j).State) :
    Cob3l ([] : List Bool).length :=
  Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing)

/-- The morphism composed from the maps of the cubes of the pieces, with the sign of the edge of
the composite diagram, and zero where there is no edge. -/
noncomputable def pieceEdge (L : OrientedTangleDiagram s₀) (u t : ∀ j, (pieces L T j).State) :
    pieceObj D T L u ⟶ pieceObj D T L t :=
  if IsCubeEdge (cubeJoin u) (cubeJoin t) then
    cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) •
      D.coblMap hD fun j => (pieces L T j).cubeEdgeMap (u j) (t j)
  else 0

/-- The morphism composed from the maps of the cubes of the pieces along an edge. -/
theorem pieceEdge_eq {L : OrientedTangleDiagram s₀} {u t : ∀ j, (pieces L T j).State}
    (h : IsCubeEdge (cubeJoin u) (cubeJoin t)) :
    pieceEdge D hD T L u t = cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) •
      D.coblMap hD fun j => (pieces L T j).cubeEdgeMap (u j) (t j) :=
  if_pos h

/-- The morphism composed from the maps of the cubes of the pieces vanishes where there is no
edge. -/
theorem pieceEdge_eq_zero {L : OrientedTangleDiagram s₀} {u t : ∀ j, (pieces L T j).State}
    (h : ¬IsCubeEdge (cubeJoin u) (cubeJoin t)) : pieceEdge D hD T L u t = 0 :=
  if_neg h

/-- The signed map of the cube of the composite diagram is the one composed from the pieces. -/
theorem cubeEdge_comp_sameCurveIso_hom (a b : (D.wireAct hD (pieces L T)).State) :
    cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
        (D.sameCurveIso hD (pieces L T) ν b).hom =
      (D.sameCurveIso hD (pieces L T) ν a).hom ≫
        pieceEdge D hD T L (D.pieceState (pieces L T) a) (D.pieceState (pieces L T) b) := by
  by_cases h : IsCubeEdge a b
  · rw [cubeEdge_eq _ _ h,
      pieceEdge_eq D hD T ((D.isCubeEdge_iff_pieceState hD (pieces L T) a b).1 h),
      D.cubeSign_eq_pieceState hD (pieces L T) a b, Preadditive.zsmul_comp,
      D.cubeEdgeMap_comp_sameCurveIso_hom, Preadditive.comp_zsmul]
  · rw [cubeEdge_eq_zero _ _ h,
      pieceEdge_eq_zero D hD T
        (fun h' => h ((D.isCubeEdge_iff_pieceState hD (pieces L T) a b).2 h')),
      Limits.comp_zero, Limits.zero_comp]

/-- A homotopy between the composite diagrams, between the smoothings composed from the smoothings
of the pieces. -/
theorem exists_pieces_homotopy
    (K : ∀ (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State),
      G.obj (Cob3l.of ((D.wireAct hD (pieces L T)).smoothing a)) ⟶
        G.obj (Cob3l.of ((D.wireAct hD (pieces L' T)).smoothing a'))) :
    ∃ h : ∀ (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State),
      G.obj (pieceObj D T L u) ⟶ G.obj (pieceObj D T L' u'),
    ∀ (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State),
      G.map (wireActEntry D hD m T ν ν' a a') =
        ∑ b, G.map (cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b) ≫ K b a' +
          ∑ b', K a b' ≫
            G.map (cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a') →
      entrySign T (L.numNegative + L'.numNegative) (D.pieceState (pieces L T) a) •
          G.map (D.coblMap hD (actFamily m T (D.pieceState (pieces L T) a)
            (D.pieceState (pieces L' T) a'))) =
        ∑ t, G.map (pieceEdge D hD T L (D.pieceState (pieces L T) a) t) ≫
            h t (D.pieceState (pieces L' T) a') +
          ∑ t', h (D.pieceState (pieces L T) a) t' ≫
            G.map (pieceEdge D hD T L' t' (D.pieceState (pieces L' T) a')) := by
  let e := (D.pieceStateEquiv hD (pieces L T)).prodCongr (D.pieceStateEquiv hD (pieces L' T))
  let h := Equiv.piCongrLeft (fun p : (∀ j, (pieces L T j).State) × ∀ j, (pieces L' T j).State =>
    G.obj (pieceObj D T L p.1) ⟶ G.obj (pieceObj D T L' p.2)) e fun p =>
      G.map (D.sameCurveIso hD (pieces L T) ν p.1).inv ≫ K p.1 p.2 ≫
        G.map (D.sameCurveIso hD (pieces L' T) ν' p.2).hom
  have hh : ∀ a a', h (D.pieceState (pieces L T) a, D.pieceState (pieces L' T) a') =
      G.map (D.sameCurveIso hD (pieces L T) ν a).inv ≫ K a a' ≫
        G.map (D.sameCurveIso hD (pieces L' T) ν' a').hom := fun a a' =>
    Equiv.piCongrLeft_apply_apply _ e _ (a, a')
  refine ⟨fun u u' => h (u, u'), fun a a' haa' => ?_⟩
  have h1 : entrySign T (L.numNegative + L'.numNegative) (D.pieceState (pieces L T) a) •
      G.map (D.coblMap hD (actFamily m T (D.pieceState (pieces L T) a)
        (D.pieceState (pieces L' T) a'))) =
      G.map (D.sameCurveIso hD (pieces L T) ν a).inv ≫ G.map (wireActEntry D hD m T ν ν' a a') ≫
        G.map (D.sameCurveIso hD (pieces L' T) ν' a').hom := by
    rw [wireActEntry_eq D hD m T, G.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      ← G.map_comp, ← G.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h2 : ∀ b, G.map (D.sameCurveIso hD (pieces L T) ν a).inv ≫
      G.map (cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b) =
      G.map (pieceEdge D hD T L (D.pieceState (pieces L T) a) (D.pieceState (pieces L T) b)) ≫
        G.map (D.sameCurveIso hD (pieces L T) ν b).inv := fun b => by
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map ?_
    rw [Iso.inv_comp_eq, ← Category.assoc, ← cubeEdge_comp_sameCurveIso_hom D hD T ν,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : ∀ b', G.map (cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a') ≫
      G.map (D.sameCurveIso hD (pieces L' T) ν' a').hom =
      G.map (D.sameCurveIso hD (pieces L' T) ν' b').hom ≫
        G.map (pieceEdge D hD T L' (D.pieceState (pieces L' T) b')
          (D.pieceState (pieces L' T) a')) := fun b' => by
    rw [← G.map_comp, ← G.map_comp, cubeEdge_comp_sameCurveIso_hom D hD T ν']
  rw [h1, haa', ← D.sum_pieceState hD (pieces L T), ← D.sum_pieceState hD (pieces L' T)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
    hh, Category.assoc, h3]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) rfl
  rw [← Category.assoc, h2, Category.assoc]

end Act
end BarNatan
