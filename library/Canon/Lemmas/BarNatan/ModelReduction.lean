import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.MatReduction
import Canon.Lemmas.BarNatan.ReductionCheck
import Canon.Lemmas.BarNatan.SmoothingModel

/-!
# Reductions of cubes of models give reductions of cubes of diagrams

The matrices behind the chain maps of the Reidemeister moves, the differential of the cube, the
homotopy of a circle and the identification of the smoothings that are not contracted, commute
with the isomorphisms from the smoothings of a tangle diagram to models of these smoothings
(`BarNatan.TangleDiagram.IsModel.cubeDiff_comp` and the following).  So a reduction between
two cubes of models is a reduction between the cubes of the two diagrams
(`BarNatan.TangleDiagram.IsModel.isMatReduction`).
-/

open CategoryTheory

namespace BarNatan

namespace TangleDiagram.IsModel

variable {k : ℕ} {T T' : TangleDiagram k} {V : T.State → Smoothing k}
  {V' : T'.State → Smoothing k} (hV : T.IsModel V) (hV' : T'.IsModel V')

/-- The isomorphisms to the models commute with the entries of the differentials of the cube
of the diagram and of a cube of models whose cobordisms are those between the models. -/
theorem cubeDiff_comp
    (cob : ∀ s s' : T.State, Cobordism (V (T.overState s)) (V (T.overState s')))
    (hcob : ∀ s s', IsCubeEdge s s' → hV.cob (T.overState s) (T.overState s') = cob s s')
    (s t : T.State) :
    cubeDiff T.cubeEdgeMap inferInstance s t ≫ (hV.vertexIso t).hom =
      (hV.vertexIso s).hom ≫
        cubeDiff (X := fun s => V (T.overState s)) (fun s s' => Cob3l.homMk (cob s s'))
          inferInstance s t := by
  unfold cubeDiff cubeEdge
  by_cases h : IsCubeEdge s t
  · rw [if_pos h, if_pos h, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      hV.vertexIso_naturality, hcob s t h]
  · rw [if_neg h, if_neg h, Limits.zero_comp, Limits.comp_zero]

/-- The isomorphisms to the models commute with the entries of the homotopies of a circle. -/
theorem circleHomotopy_comp (bot circ top s t : T.State) :
    circleHomotopy T.smoothing inferInstance bot circ top s t ≫ (hV.vertexIso t).hom =
      (hV.vertexIso s).hom ≫
        circleHomotopy (fun s => V (T.overState s)) inferInstance bot circ top s t := by
  unfold circleHomotopy
  split_ifs
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, hV.vertexIso_disks hV]
  · rw [Limits.zero_comp, Limits.comp_zero]

/-- The isomorphisms to the models commute with the entries of the identifications of the
smoothings that are not contracted. -/
theorem circleIdent_comp (bot circ top : T.State) (τ : T.State → T'.State) (ε : T.State → ℤ)
    (s : T.State) (t : T'.State) :
    circleIdent T.smoothing T'.smoothing bot circ top τ ε s t ≫ (hV'.vertexIso t).hom =
      (hV.vertexIso s).hom ≫
        circleIdent (fun s => V (T.overState s)) (fun t => V' (T'.overState t)) bot circ top τ ε
          s t := by
  unfold circleIdent
  split_ifs
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, hV.vertexIso_disks hV']
  · rw [Limits.zero_comp, Limits.comp_zero]

/-- The isomorphisms to the models commute with the entries of the identifications of the
smoothings that are not contracted, read backwards. -/
theorem circleIdentInv_comp (bot circ top : T.State) (τ : T.State → T'.State)
    (ε : T.State → ℤ) (t : T'.State) (s : T.State) :
    circleIdentInv T.smoothing T'.smoothing bot circ top τ ε t s ≫ (hV.vertexIso s).hom =
      (hV'.vertexIso t).hom ≫
        circleIdentInv (fun s => V (T.overState s)) (fun t => V' (T'.overState t)) bot circ top
          τ ε t s := by
  unfold circleIdentInv
  split_ifs
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, hV'.vertexIso_disks hV]
  · rw [Limits.zero_comp, Limits.comp_zero]

/-- The differential of a cube of models squares to zero, as that of the diagram does. -/
theorem cubeDiff_comp_cubeDiff
    (cob : ∀ s s' : T.State, Cobordism (V (T.overState s)) (V (T.overState s')))
    (hcob : ∀ s s', IsCubeEdge s s' → hV.cob (T.overState s) (T.overState s') = cob s s') :
    cubeDiff (X := fun s => V (T.overState s)) (fun s s' => Cob3l.homMk (cob s s'))
        inferInstance ≫
      cubeDiff (X := fun s => V (T.overState s)) (fun s s' => Cob3l.homMk (cob s s'))
        inferInstance = 0 := by
  let u := Mat_.diagIso (C := Cob3l k) fun s => hV.vertexIso s
  have e := Mat_.comp_diag_eq_diag_comp (C := Cob3l k) (fun s => (hV.vertexIso s).hom)
    (fun s => (hV.vertexIso s).hom) (cubeDiff T.cubeEdgeMap inferInstance)
    (cubeDiff (X := fun s => V (T.overState s)) (fun s s' => Cob3l.homMk (cob s s'))
      inferInstance) (hV.cubeDiff_comp cob hcob)
  have e' : cubeDiff T.cubeEdgeMap inferInstance ≫ u.hom = u.hom ≫
      cubeDiff (X := fun s => V (T.overState s)) (fun s s' => Cob3l.homMk (cob s s'))
        inferInstance := e
  rw [← cancel_epi u.hom, ← Category.assoc, ← e', Category.assoc, ← e', ← Category.assoc,
    BarNatan.cubeDiff_comp_cubeDiff (isCommCube_cubeEdgeMap_of_isDrawable T).1, Limits.zero_comp,
    Limits.comp_zero]

end TangleDiagram.IsModel

end BarNatan
