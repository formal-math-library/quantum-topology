/-
The chain map of the third Reidemeister move backwards, by the cones of the two triangles.
-/
import Canon.Lemmas.BarNatan.TriangleConeIdent

/-!
# The cones of the third Reidemeister move, backwards

The chain map `BarNatan.triangleEntryInv` is written in states.  Here it is read off the pictures,
as `BarNatan.triangleEntry` is: it is the composite of the morphisms of Figure 8 of the source with
the two triangles exchanged.

## Main results

* `BarNatan.coneIdent_triangle'`: the identification of the cones, from the second triangle to the
  first one, in states.
* `BarNatan.triangleEntryInv_eq`: the chain map backwards is the composite of Figure 8.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The models, with the odd strands over at the crossings `c` with `o c = true`, have the isotopic
pairs and the signs of the two cones, seen from the second triangle, as written in states. -/
def ConeTableInv (o : Fin 3 → Bool) : Prop :=
  let X := (triCubeL o).X
  let Y := (triCubeR o).X
  let c := triangleApex o
  let b := triangleEdge o false
  let m := triangleCircle o
  let t := triangleEdge o true
  ∀ u a, (IsConeVertex Y c u ∧ IsConeVertex X c a ∧ Fintype.card (Y u).Loop = 0 ∧
      Fintype.card (X a).Loop = 0 ∧ (X a).pair = (Y u).pair ↔
      ¬ (a = b ∨ a = m ∨ a = t) ∧ u = triangleIdent o a) ∧
    (¬ (a = b ∨ a = m ∨ a = t) → u = triangleIdent o a →
      coneSign c u * coneSign c a * figureNineSign Y c u = triangleSign o a)

set_option synthInstance.maxSize 4096 in
instance (o : Fin 3 → Bool) : Decidable (ConeTableInv o) := by
  unfold ConeTableInv
  dsimp only
  infer_instance

set_option maxRecDepth 100000 in
/-- The table holds whenever one strand is over or under both others. -/
theorem coneTableInv : ∀ o : Fin 3 → Bool, o 0 = o 1 ∨ o 1 = o 2 → ConeTableInv o := by
  decide +kernel

variable {X X' Y Y' : (Fin 3 → Bool) → Smoothing 6}

/-- The identification of two cones backwards, from the table of their vertices, isotopic pairs and
signs. -/
theorem coneIdent_eq_inv
    (hX : ∀ s, (X s).pair = (X' s).pair ∧ Fintype.card (X s).Loop = Fintype.card (X' s).Loop)
    (hY : ∀ s, (Y s).pair = (Y' s).pair ∧ Fintype.card (Y s).Loop = Fintype.card (Y' s).Loop)
    (c : Fin 3) {b m t : Fin 3 → Bool} {τ : (Fin 3 → Bool) → Fin 3 → Bool}
    {ε : (Fin 3 → Bool) → ℤ}
    (hT : ∀ u a, (IsConeVertex Y' c u ∧ IsConeVertex X' c a ∧ Fintype.card (Y' u).Loop = 0 ∧
        Fintype.card (X' a).Loop = 0 ∧ (X' a).pair = (Y' u).pair ↔
        ¬ (a = b ∨ a = m ∨ a = t) ∧ u = τ a) ∧
      (¬ (a = b ∨ a = m ∨ a = t) → u = τ a →
        coneSign c u * coneSign c a * figureNineSign Y' c u = ε a)) :
    coneIdent Y X c = circleIdentInv X Y b m t τ ε := by
  refine funext fun u => funext fun a => ?_
  obtain ⟨h1, h2⟩ := hT u a
  rw [← (hX a).1, ← (hY u).1, ← (hX a).2, ← (hY u).2, ← isConeVertex_congr hX,
    ← isConeVertex_congr hY] at h1
  unfold coneIdent circleIdentInv
  by_cases hk : ¬ (a = b ∨ a = m ∨ a = t) ∧ u = τ a
  · rw [dif_pos (h1.2 hk), if_pos hk, figureNineSign_congr hY, h2 hk.1 hk.2, curtains_eq_disks]
  · rw [dif_neg fun k => hk (h1.1 k), if_neg hk]

variable (h : Equiv.Perm (Fin 3))

/-- **The identification of the cones backwards, in states**: `triangleIdent a` goes to `a` with the
sign `triangleSign a`. -/
theorem coneIdent_triangle' :
    coneIdent (triangle' h).smoothing (triangle h).smoothing (triangleCut h) =
      circleIdentInv (triangle h).smoothing (triangle' h).smoothing
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
        (triangleSign (triangle h).oddOver) := by
  rw [triangleCut_eq]
  exact coneIdent_eq_inv (X' := (triCubeL (triangle h).oddOver).X)
    (Y' := (triCubeR (triangle h).oddOver).X) (triangle_isModel h).smoothing_shape
    (triangle'_isModel h).smoothing_shape _ (coneTableInv _ (triangle_oddOver_valid h))

/-- **The chain map of the third Reidemeister move, backwards**, is the composite of Figure 8 with
the two triangles exchanged: `G̃₀` on the second triangle, the identification of the cones, and
`F̃₀` on the first. -/
theorem triangleEntryInv_eq (t : (triangle' h).State) (s : (triangle h).State) :
    triangleEntryInv h t s =
      (coneRetract (triangle' h).smoothing (triangleCut h)
          (cubeDiff (triangle' h).cubeEdgeMap inferInstance) ≫
        coneIdent (triangle' h).smoothing (triangle h).smoothing (triangleCut h) ≫
        coneInclusion (triangle h).smoothing (triangleCut h)
          (cubeDiff (triangle h).cubeEdgeMap inferInstance)) t s := by
  refine congrFun (congrFun (Eq.symm ?_) t) s
  refine ((congrArg (coneRetract _ _ _ ≫ ·) (coneIdent_comp_coneInclusion _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coneRetract_comp_coneIdent _ _ _ _)).trans (Category.assoc _ _ _)))).trans ?_
  rw [layerHomotopy_triangle, layerHomotopy_triangle', coneIdent_triangle']
  rfl

end BarNatan
