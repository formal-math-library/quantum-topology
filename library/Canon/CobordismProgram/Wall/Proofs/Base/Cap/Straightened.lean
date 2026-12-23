import Canon.CobordismGeneral.Values.Proofs.CapBoundary.StraightenedCollar
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Edges
import Canon.CobordismProgram.Wall.Proofs.Base.Products

/-!
# Straightening regular walls at the index of the collar

A bordism with regular walls and without critical points which avoids the ends straightens, among
such bordisms, into the product of its slice with the interval. So the maps out of the boundary of
the corner given by the two give homotopic restrictions.

## Main results

* `CobordismProgram.Walls.isHomotopic_precomp_wallProduct_slice`: the homotopy.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Diagram Local.Index)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Slices (straighten straightTime_castSucc straightGrid_castSucc
  straighten_reindex straighten_eq_self suspFamily_slice isUpperTimeChange_straight)
open CobordismGeneral.Values (collarIndex collarLen AvoidsEnds)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {K : ℝ → (Fin (n + 1 + 1) → ℝ) → Prop}

section Straight

variable {d : Local.Index (n + 1 + 1)} {L : SimplexCategoryᵒᵖ}

/-- A bordism with regular walls and without critical points at a stage of straightening. -/
def straightWall (z : ((regularWallSubOn K).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) :
    ((regularWallSubOn K).toDiagram.obj d).obj L :=
  ⟨straighten (z.1 : StructuredFamily (framingStructure (n + 1 + 1)) _
      (fun i ↦ (d.2.unop i).len) L.unop) z.2.1.regular u,
    isWallFamily_straighten _ z.2.1 u, hasTimeCondition_straighten _ z.2.1.regular z.2.2 u⟩

/-- Straightening commutes with maps of parameters. -/
theorem map_straightWall {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : ((regularWallSubOn K).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) :
    ((regularWallSubOn K).toDiagram.obj d).map f (straightWall z u) =
      straightWall (((regularWallSubOn K).toDiagram.obj d).map f z)
        (u.comp (Canon.TopologicalSimplex.map f.unop)) :=
  Subtype.ext (straighten_reindex (z.1 : StructuredFamily (framingStructure (n + 1 + 1)) _
    (fun i ↦ (d.2.unop i).len) L.unop) z.2.1.regular u f.unop)

/-- At the first stage nothing changes. -/
theorem straightWall_eq_self (z : ((regularWallSubOn K).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) (hu : ∀ s, (u s : ℝ) = 0) :
    straightWall z u = z :=
  Subtype.ext (straighten_eq_self _ z.2.1.regular u hu)

/-- At the last stage it is the product of the slice. -/
theorem straightWall_one (z : ((regularWallSubOn K).toDiagram.obj d).obj L) :
    straightWall z (ContinuousMap.const _ 1) =
      ((toRegularWallOn K).app d).app L ((ofRegularWall d).app L z) :=
  Subtype.ext (suspFamily_slice (z.1 : StructuredFamily (framingStructure (n + 1 + 1)) _
    (fun i ↦ (d.2.unop i).len) L.unop) z.2.1.regular).symm

end Straight

variable {m : ℕ}

/-- **Straightened bordisms avoid the ends as the bordisms do.** -/
theorem avoidsEnds_straightWall
    {z : ((regularWallSubOn K).toDiagram.obj (collarIndex n)) _⦋m⦌}
    (h : AvoidsEnds ((((toRegularClass K).app _).app _ z).1 :
      StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) ⦋m⦌))
    (u : C(Canon.TopologicalSimplex m, I)) :
    AvoidsEnds ((((toRegularClass K).app _).app _ (straightWall z u)).1 :
      StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) ⦋m⦌) :=
    by
  intro p hp i j hj hX
  let y : StructuredFamily (framingStructure (n + 1 + 1)) 1 (collarLen n) ⦋m⦌ := z.1
  have hu := isUpperTimeChange_straight y z.2.1.regular u
  obtain ⟨-, hq⟩ := (StructuredFamily.total_upperPullback hu).le hp
  refine h _ hq i j hj ?_
  rw [show (timePoint (CobordismGeneral.Slices.straightTime y.family.intervals u) p).1.2
    i.castSucc = p.1.2 i.castSucc from straightTime_castSucc y.family.intervals u (p.1.2, p.2) i]
  change p.1.2 i.castSucc ∈ Ioo
    ((CobordismGeneral.Slices.straightGrid y.family.intervals u i.castSucc).lo j p.2)
    ((CobordismGeneral.Slices.straightGrid y.family.intervals u i.castSucc).hi j p.2) at hX
  rwa [straightGrid_castSucc] at hX

variable (z : ((regularWallSubOn K).toDiagram.obj (collarIndex n)) _⦋0⦌)
  (hz : AvoidsEnds ((((toRegularClass K).app _).app _ z).1 :
    StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) ⦋0⦌))

include hz in
/-- The product of the slice avoids the ends. -/
theorem avoidsEnds_wallProduct_slice :
    AvoidsEnds ((((wallProduct K).app _).app _ ((ofRegularWall _).app _ z)).1 :
      StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n)
        ⦋0⦌) := by
  have h := avoidsEnds_straightWall hz (ContinuousMap.const _ 1)
  rw [straightWall_one] at h
  exact h

/-- The ends of the straightening edge. -/
theorem δ_straightWall_share (i : Fin 2) :
    ((regularWallSubOn K).toDiagram.obj (collarIndex n)).δ i
        (straightWall (((regularWallSubOn K).toDiagram.obj (collarIndex n)).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) share) =
      straightWall z (share.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) := by
  refine (map_straightWall _ _ _).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.δ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **A bordism with regular walls avoiding the ends and the product of its slice give homotopic
restrictions.** -/
theorem isHomotopic_precomp_wallProduct_slice (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (classSides (τ := ((toRegularClass K).app _).app _ z) hz) G)
      (Canon.mapSpace.precomp (classSides
        (τ := ((wallProduct K).app (collarIndex n)).app _ ((ofRegularWall _).app _ z))
          (avoidsEnds_wallProduct_slice z hz)) G) := by
  let z₁ := ((regularWallSubOn K).toDiagram.obj (collarIndex n)).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
  have hz₁ : AvoidsEnds ((((toRegularClass K).app _).app _ z₁).1 :
      StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n)
        ⦋1⦌) := by
    intro p hp i j hj hX
    obtain ⟨β, -, γ, -, hq⟩ := mem_iUnion.1 hp
    exact hz _ (BordismFamily.mem_total_of_mem_part _ hq) i j hj hX
  refine isHomotopic_precomp_classSides hz (avoidsEnds_wallProduct_slice z hz)
    (((toRegularClass K).app _).app _ (straightWall z₁ share)) (avoidsEnds_straightWall hz₁ _)
    ?_ ?_ G
  · refine CobordismGeneral.Values.δ_app_eq ((toRegularClass K).app _) 1 ?_
    refine (δ_straightWall_share z 1).trans ?_
    rw [share_comp_map_zero]
    exact straightWall_eq_self z _ fun _ ↦ rfl
  · refine CobordismGeneral.Values.δ_app_eq ((toRegularClass K).app _) 0 ?_
    refine (δ_straightWall_share z 0).trans ?_
    rw [share_comp_map_one]
    exact straightWall_one z

end CobordismProgram.Walls
