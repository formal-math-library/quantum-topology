import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# Edges without labels are idle

The levels over no label are connected, so the value at an edge of a map out of a part of the
configuration which factors there through no label lies in the component of a degenerate edge.

## Main results

* `CobordismLow.DimensionTwo.DualPart.π₀_mk_cellValue_eq_degenerate`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- An edge factoring through no label is joined to a degenerate one. -/
theorem π₀_mk_cellValue_eq_degenerate (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {G : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (a : (Local.part s).toDiagram ⟶ G) (x : (mapSpace G Z) _⦋0⦌)
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌}
    {h : Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace α β) ∈ s}
    (g₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (hw : ∃ w, (a.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) ⟨pairFace α β, h⟩ =
      (G.map ((g₀, 𝟙 _) : Local.Index.mk 0 (cellIndex 1 0) ⟶
        Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) w) :
    ∃ p : levelPoint (diagramCells Z) 0,
      SSet.π₀.mk (cellValue ((mapSpace.precomp a Z).app (op ⦋0⦌) x) α β h) =
        SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p) := by
  obtain ⟨w, hw⟩ := hw
  let e : Local.Index.mk 0 (cellIndex 1 0) ⟶ Local.Index.mk 0 (cellIndex 0 0) :=
    Local.vertexIndex 0 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (0 : Fin 2), 𝟙 _) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))
  let e' : Local.Index.mk 0 (cellIndex 0 0) ⟶ Local.Index.mk 0 (cellIndex 1 0) :=
    Local.vertexIndex 0 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 _) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))
  let f : Local.Index.mk 0 (cellIndex 1 0) ⟶ Local.Index.mk 1 (cellIndex 1 0) := (g₀, 𝟙 _)
  let g : Local.Index.mk 0 (cellIndex 0 0) ⟶ Local.Index.mk 1 (cellIndex 0 0) := (g₀, 𝟙 _)
  let z : ((G ⋙ MonoidalCategory.tensorRight (Δ[0] : SSet.{0})).obj
      (Local.Index.mk 0 (cellIndex 1 0))) _⦋0⦌ := (w, mapSpace.idSimplex (op ⦋0⦌))
  let v := (x.app (Local.Index.mk 0 (cellIndex 1 0))).app (op ⦋0⦌) z
  refine ⟨(Z.map g).app (op ⦋0⦌) ((Z.map e).app (op ⦋0⦌) v), ?_⟩
  have h₁ : cellValue ((mapSpace.precomp a Z).app (op ⦋0⦌) x) α β h =
      (Z.map f).app (op ⦋0⦌) v :=
    (congrArg (fun t => (x.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
        (t, mapSpace.idSimplex (op ⦋0⦌))) hw).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (x.naturality f) (op ⦋0⦌)) z)
  have := subsingleton_π₀_gammaZero hZ (op (cellIndex 1 0))
  rw [h₁]
  refine ((SSet.mapπ₀_mk (Z.map f) v).symm.trans ((congrArg (SSet.mapπ₀ (Z.map f))
    (Subsingleton.elim (α := SSet.π₀ (((Functor.curry.obj Z).obj (0 : ℕ)).obj
      (op (cellIndex 1 0)))) (SSet.π₀.mk v)
      (SSet.π₀.mk ((Z.map e').app (op ⦋0⦌) ((Z.map e).app (op ⦋0⦌) v))))).trans
        (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk ?_)
  have c : e' ≫ f = g ≫ (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 _) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))) :=
    Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp e' f) (op ⦋0⦌)) _).symm.trans
    ((congrArg (fun k => (Z.map k).app (op ⦋0⦌) ((Z.map e).app (op ⦋0⦌) v)) c).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp g _) (op ⦋0⦌)) _))

end CobordismLow.DimensionTwo.DualPart
