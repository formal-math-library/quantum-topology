/-
Comparisons with the formal complex: all entries, and the colours read at chosen points.
-/
import Canon.Export.LinkHom.FormalComparison

/-!
# Lemmas on comparisons

## Main results

* `Export.FormalComparison.comm_all`: a comparison carries the whole cube, also where there is no
  edge and both entries vanish.
* `Export.FormalComparison.IsColouredBy.exists_surfaces`: the surfaces of a coloured comparison,
  with the colour and the circle read at one chosen point of each cell.
* `Export.FormalComparison.isColouredBy_of_surfaces`: the converse, when the colour and the circle
  through a point are the same at all points of a cell.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}

/-- The chosen point of a cell is one of its points. -/
theorem isPointOf_cellPointOf (s : X.State)
    (a : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
      (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool) :
    IsPointOf X s (cellPointOf X s a) a := by
  rcases a with C | ⟨m, b⟩
  · exact Diagram.PD.liesOn_pieceRep (D := X.toCode.1) (o := X.toCode.2) (s := s) (inl C)
  · rfl

/-- The disoriented complex has no entry between states that no edge of the cube joins. -/
theorem edgeMap_eq_zero_of_not_isCubeEdge (D : Diagram.PD) (o : D.Orientation) (R : Type)
    [CommRing R] (ω : Rˣ) {s t : D.State} (h : ¬ IsCubeEdge s t) : D.edgeMap o R ω s t = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg fun hc => h (by rw [hc.2]; exact isCubeEdge_update hc.1)

namespace FormalComparison

/-- A comparison carries the entry between any two states: edges go to edges, and elsewhere both
entries vanish. -/
theorem comm_all (κ : FormalComparison R ω X) (s t : X.State) :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        ((Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (κ.iso t).hom =
      (κ.iso s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t := by
  by_cases h : IsCubeEdge s t
  · exact κ.comm s t h
  · have h₁ : (Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t) = 0 := by
      rw [cubeEdge, if_neg h]
      exact Functor.map_zero _ _ _
    have h₂ : X.toCode.1.edgeMap X.toCode.2 R ω s t = 0 :=
      edgeMap_eq_zero_of_not_isCubeEdge _ _ _ _ h
    have h₃ := (LinkHom.seamlessCob R ω).map_zero (Cob3l.of (X.smoothing s))
      (Cob3l.of (X.smoothing t))
    exact ((congrArg (fun z => (LinkHom.seamlessCob R ω).map z ≫ _) h₁).trans
      ((congrArg (· ≫ _) h₃).trans Limits.zero_comp)).trans
      ((congrArg (_ ≫ ·) h₂).trans Limits.comp_zero).symm

/-- The surfaces of a coloured comparison, read at the chosen point of each cell. -/
theorem IsColouredBy.exists_surfaces {κ : FormalComparison R ω X}
    {k : CodePoint X.toCode → Bool} (hκ : κ.IsColouredBy k) (s : X.State) :
    let colour := X.toCode.1.endColour X.toCode.2 s k
    let circle := fun a => loopThrough X s (cellPointOf X s a)
    (∃ (u : Rˣ) (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
        (X.toCode.1.disorientedSmoothing X.toCode.2 s)),
      (κ.iso s).hom = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
        Y.IsColouredBy (fun _ => false) colour ∧
        Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
        ∀ a, Y.compOf (Y.regionOf (targetPiece Y a)) = Y.compOf (Y.regionOf (inl (circle a)))) ∧
    ∃ (u : Rˣ) (Y : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 s)
        (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)),
      (κ.iso s).inv = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
        Y.IsColouredBy colour (fun _ => false) ∧
        Function.Bijective (fun l => Y.compOf (Y.regionOf (inr (inl l)))) ∧
        ∀ a, Y.compOf (Y.regionOf (sourcePiece Y a)) =
          Y.compOf (Y.regionOf (inr (inl (circle a)))) := by
  obtain ⟨colour, hc, ⟨u, Y, h1, h2, h3, h4, h5, h6⟩, u', Y', g1, g2, g3, g4, g5, g6⟩ := hκ s
  have he : colour = X.toCode.1.endColour X.toCode.2 s k := funext fun a => by
    refine (hc a _ (isPointOf_cellPointOf s a)).trans ?_
    rcases a with C | ⟨m, b⟩ <;> rfl
  subst he
  exact ⟨⟨u, Y, h1, h2, h3, h4, h5, fun a => h6 a _ (isPointOf_cellPointOf s a)⟩,
    u', Y', g1, g2, g3, g4, g5, fun a => g6 a _ (isPointOf_cellPointOf s a)⟩

/-- Surfaces read at chosen points make a comparison coloured, provided that at each state all
points of a circle without marks have the colour and the circle of the chosen one. -/
theorem isColouredBy_of_surfaces {κ : FormalComparison R ω X} {k : CodePoint X.toCode → Bool}
    (hpt : ∀ (s : X.State) C p, X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C) →
      k (cellPointOf X s (inl C)) = k p ∧
        loopThrough X s (cellPointOf X s (inl C)) = loopThrough X s p)
    (h : ∀ s : X.State,
      let colour := X.toCode.1.endColour X.toCode.2 s k
      let circle := fun a => loopThrough X s (cellPointOf X s a)
      (∃ (u : Rˣ) (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
          (X.toCode.1.disorientedSmoothing X.toCode.2 s)),
        (κ.iso s).hom = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
          Y.IsColouredBy (fun _ => false) colour ∧
          Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
          ∀ a, Y.compOf (Y.regionOf (targetPiece Y a)) = Y.compOf (Y.regionOf (inl (circle a)))) ∧
      ∃ (u : Rˣ) (Y : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 s)
          (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)),
        (κ.iso s).inv = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
          Y.IsColouredBy colour (fun _ => false) ∧
          Function.Bijective (fun l => Y.compOf (Y.regionOf (inr (inl l)))) ∧
          ∀ a, Y.compOf (Y.regionOf (sourcePiece Y a)) =
            Y.compOf (Y.regionOf (inr (inl (circle a))))) :
    κ.IsColouredBy k := fun s => by
  obtain ⟨⟨u, Y, h1, h2, h3, h4, h5, h6⟩, u', Y', g1, g2, g3, g4, g5, g6⟩ := h s
  have hp : ∀ a p, IsPointOf X s p a →
      k (cellPointOf X s a) = k p ∧ loopThrough X s (cellPointOf X s a) = loopThrough X s p := by
    rintro (C | ⟨m, b⟩) p hp
    · exact hpt s C p hp
    · cases hp
      exact ⟨rfl, rfl⟩
  refine ⟨_, fun a p hap => ?_, ⟨u, Y, h1, h2, h3, h4, h5, fun a p hap => ?_⟩,
    u', Y', g1, g2, g3, g4, g5, fun a p hap => ?_⟩
  · refine Eq.trans ?_ (hp a p hap).1
    rcases a with C | ⟨m, b⟩ <;> rfl
  · exact (h6 a).trans (congrArg (fun l => Y.compOf (Y.regionOf (inl l))) (hp a p hap).2)
  · exact (g6 a).trans (congrArg (fun l => Y'.compOf (Y'.regionOf (inr (inl l)))) (hp a p hap).2)

end FormalComparison

end Export
