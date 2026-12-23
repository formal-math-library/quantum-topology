import Canon.CobordismGeneral.Slices.Proofs.RegularMap
import Canon.CobordismGeneral.Slices.Proofs.Straighten
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.EndsStages

/-!
# The last collar, straightened

Straightening the bordisms without critical points of the last time changes only that time, so
keeps them away from the ends.  The last collar straightens into the product of the cut sphere
with the interval, so the maps out of the boundary of the corner given by the two are homotopic.

## Main definitions

* `CobordismGeneral.Values.straightened`: a bordism at a stage of straightening.

## Main results

* `CobordismGeneral.Values.straightened_one`: the last stage is the product of the slice.
* `CobordismGeneral.Values.isHomotopic_precomp_collarZero_one`: the homotopy.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (Local.Index Local.Diagram)
open CobordismLow.Local (part)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (regularSub)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Generation (filtration filtration_zero_eq cubeCornerBoundary)
open CobordismGeneral.Slices (forgetLast slicedType forgetRegular zeroRegular regularMap
  regularSlice straighten isRegular_straighten straighten_reindex straighten_eq_self
  suspFamily_slice)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}

/-- A bordism without critical points with its labels forgotten. -/
abbrev regularPart (z : ((filtration n 0).toDiagram.obj d).obj L) :
    ((regularSub (framingStructure (n + 1))).toDiagram.obj d).obj L :=
  ((forgetRegular n).app d).app L
    (((CobordismLow.Local.Sub.homOfLE filtration_zero_eq.le).app d).app L z)

/-- **A bordism without critical points straightened**, with labels zero. -/
def straightened (z : ((filtration n 0).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) : ((filtration n 0).toDiagram.obj d).obj L :=
  ((CobordismLow.Local.Sub.homOfLE filtration_zero_eq.ge).app d).app L
    (((zeroRegular n).app d).app L
      ⟨straighten ((regularPart z).1 : StructuredFamily (framingStructure (n + 1)) _
        (fun i ↦ (d.2.unop i).len) L.unop) (regularPart z).2 u,
        isRegular_straighten _ (regularPart z).2 u⟩)

/-- Straightening commutes with maps of parameters. -/
theorem map_straightened {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : ((filtration n 0).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) :
    ((filtration n 0).toDiagram.obj d).map f (straightened z u) =
      straightened (((filtration n 0).toDiagram.obj d).map f z)
        (u.comp (Canon.TopologicalSimplex.map f.unop)) := by
  have hz : regularPart (((filtration n 0).toDiagram.obj d).map f z) =
      ((regularSub (framingStructure (n + 1))).toDiagram.obj d).map f (regularPart z) :=
    Subtype.ext ((congrArg (fun y ↦ ((Assembly.framesIso (n + 1)).inv.app d).app L' y)
      (NatTrans.naturality_apply ((forgetLabels (n + 1)).app d) f
        (z.1 : ((fieldBord (labelType (n + 1))).obj d).obj L))).trans
      (NatTrans.naturality_apply ((Assembly.framesIso (n + 1)).inv.app d) f _))
  refine (NatTrans.naturality_apply
    ((CobordismLow.Local.Sub.homOfLE filtration_zero_eq.ge).app d) f _).symm
    |>.trans (congrArg _ ((NatTrans.naturality_apply ((zeroRegular n).app d) f _).symm.trans
      (congrArg _ (Subtype.ext ((straighten_reindex
        ((regularPart z).1 : StructuredFamily (framingStructure (n + 1)) _
          (fun i ↦ (d.2.unop i).len) L.unop) (regularPart z).2 u f.unop).trans ?_)))))
  have key : ∀ (x y : ((regularSub (framingStructure (n + 1))).toDiagram.obj d).obj L') (_ : x = y),
      straighten (x.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len)
          L'.unop) x.2 (u.comp (Canon.TopologicalSimplex.map f.unop)) =
        straighten (y.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len)
          L'.unop) y.2 (u.comp (Canon.TopologicalSimplex.map f.unop)) := by
    rintro x _ rfl
    rfl
  exact key _ _ hz.symm

/-- At the first stage only the labels are forgotten. -/
theorem straightened_zero (z : ((filtration n 0).toDiagram.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) (hu : ∀ s, (u s : ℝ) = 0) :
    (straightened z u).1 =
      ((Slices.zeroLabels (n + 1)).app d).app L (((forgetLabels (n + 1)).app d).app L z.1) := by
  refine congrArg (fun y ↦ ((Slices.zeroLabels (n + 1)).app d).app L
    (((Assembly.framesIso (n + 1)).hom.app d).app L y))
    (straighten_eq_self _ (regularPart z).2 u hu) |>.trans ?_
  exact congrArg (((Slices.zeroLabels (n + 1)).app d).app L)
    (congrArg (fun t : fieldBord (frameType (n + 1) (n + 1)) ⟶
        fieldBord (frameType (n + 1) (n + 1)) ↦
      (t.app d).app L (((forgetLabels (n + 1)).app d).app L z.1))
      (Assembly.framesIso (n + 1)).inv_hom_id)

/-- **At the last stage it is the product of the slice with the interval.** -/
theorem straightened_one (z : ((filtration n 0).toDiagram.obj d).obj L) :
    straightened z (ContinuousMap.const _ 1) =
      ((regularMap n).app d).app L ((regularSlice d).app L z) :=
  congrArg (fun y ↦ ((CobordismLow.Local.Sub.homOfLE filtration_zero_eq.ge).app d).app L
    (((zeroRegular n).app d).app L y)) (Subtype.ext (suspFamily_slice
      ((regularPart z).1 : StructuredFamily (framingStructure (n + 1)) _
        (fun i ↦ (d.2.unop i).len) L.unop) (regularPart z).2).symm)

/-- Forgetting the labels keeps the family. -/
theorem family_regularPart (z : ((filtration n 0).toDiagram.obj d).obj L) :
    ((regularPart z).1 : StructuredFamily (framingStructure (n + 1)) _
      (fun i ↦ (d.2.unop i).len) L.unop).family =
    (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop).family :=
  Slices.fst_framesIso_inv (((forgetLabels (n + 1)).app d).app L z.1)

/-- The family of a straightened bordism is pulled back along changes of the last time. -/
theorem mem_total_straightened {z : ((filtration n 0).toDiagram.obj d).obj L}
    {u : C(Canon.TopologicalSimplex L.unop.len, I)} {p : Point (n + 1) L.unop.len}
    (hp : p ∈ ((straightened z u).1 : StructuredFamily (fieldStructure (labelType (n + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop).family.total) :
    ∃ q ∈ (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop).family.total,
      q.2 = p.2 ∧ ∀ j : Fin n, q.1.2 j.castSucc = p.1.2 j.castSucc := by
  have hu := Slices.isUpperTimeChange_straight ((regularPart z).1 :
    StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) L.unop)
    (regularPart z).2 u
  obtain ⟨-, hq⟩ := (StructuredFamily.total_upperPullback hu).le hp
  rw [family_regularPart z] at hq
  exact ⟨_, hq, rfl, fun j ↦ Slices.straightTime_castSucc _ u _ j⟩

variable {m : ℕ}

/-- **Straightened bordisms avoid the ends as the bordisms do.** -/
theorem AvoidsEnds.straightened
    {z : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋m⦌}
    (h : AvoidsEnds (z.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋m⦌))
    (u : C(Canon.TopologicalSimplex m, I)) :
    AvoidsEnds ((Values.straightened z u).1 : StructuredFamily
      (fieldStructure (labelType (n + 1 + 1))) 1 (collarLen n) ⦋m⦌) := by
  intro p hp i j hj hX
  obtain ⟨q, hq, hs, ht⟩ := mem_total_straightened hp
  refine h q hq i j hj ?_
  rw [ht i, hs]
  change p.1.2 i.castSucc ∈ Ioo
    ((Slices.straightGrid ((regularPart z).1 : StructuredFamily (framingStructure (n + 1 + 1)) 1
      (collarLen n) ⦋m⦌).family.intervals u i.castSucc).lo j p.2)
    ((Slices.straightGrid ((regularPart z).1 : StructuredFamily (framingStructure (n + 1 + 1)) 1
      (collarLen n) ⦋m⦌).family.intervals u i.castSucc).hi j p.2) at hX
  rw [Slices.straightGrid_castSucc] at hX
  exact family_regularPart z ▸ hX

/-- Framings as fields undo the reading of a field as a framing. -/
theorem framesIso_inv_frameField {k : Local.Index (n + 1)}
    (y : ((fieldBord (frameType (n + 1) (n + 1))).obj k).obj L) :
    (((Assembly.framesIso (n + 1)).inv.app k).app L y :
      StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (k.2.unop i).len) L.unop) =
      frameFraming (y : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _
        (fun i ↦ (k.2.unop i).len) L.unop) := by
  set x := frameFraming (y : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _
    (fun i ↦ (k.2.unop i).len) L.unop) with hx
  have e : ((Assembly.framesIso (n + 1)).hom.app k).app L x = y :=
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  rw [← e]
  exact congrArg (fun t : Functor.uncurry.obj (CobordismLow.continuousBord (n + 1)) ⟶
    Functor.uncurry.obj (CobordismLow.continuousBord (n + 1)) ↦ (t.app k).app L x)
    (Assembly.framesIso (n + 1)).hom_inv_id

/-- The collar straightened from is the collar. -/
theorem regularPart_collarZero (g : C(Canon.TopologicalSimplex m, I)) :
    ((regularPart (levelVertex (isPlaced_collar n) (tag := zeroTag _) (fun _ ↦ continuousOn_const)
        (L := op ⦋m⦌) g)).1 : StructuredFamily (framingStructure (n + 1 + 1)) 1 (collarLen n) ⦋m⦌) =
      collarMember g := by
  change (((Assembly.framesIso (n + 1 + 1)).inv.app (collarIndex n)).app (op ⦋m⦌)
    (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app (op ⦋m⦌) (collarZero g))) = _
  rw [collarZero_eq]
  exact (congrArg (fun y ↦ ((Assembly.framesIso (n + 1 + 1)).inv.app (collarIndex n)).app
    (op ⦋m⦌) y) (congrArg (fun t : fieldBord (frameType (n + 1 + 1) (n + 1 + 1)) ⟶
      fieldBord (frameType (n + 1 + 1) (n + 1 + 1)) ↦
        (t.app (collarIndex n)).app (op ⦋m⦌) (collarField g))
      (Slices.zeroLabels_forgetLabels (n := n + 1 + 1)))).trans
    (framesIso_inv_frameField _)

/-- **The slice of the last collar is the cut sphere.** -/
theorem regularSlice_collarZero_one :
    (regularSlice (collarIndex n)).app (op ⦋0⦌) (levelVertex (isPlaced_collar n) (tag := zeroTag _)
      (fun _ ↦ continuousOn_const) (L := op ⦋0⦌) (ContinuousMap.const _ 1)) = sphereEdge n := by
  change Slices.slice _ _ = Slices.slice _ _
  congr 1
  exact regularPart_collarZero _

/-- The collar at a stage, as a bordism without critical points. -/
abbrev collarStage (g : C(Canon.TopologicalSimplex m, I)) :
    ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋m⦌ :=
  levelVertex (isPlaced_collar n) (tag := zeroTag _) (fun _ ↦ continuousOn_const) (L := op ⦋m⦌) g

/-- Maps out of the boundary given by equal vertices are equal. -/
theorem cubeSidesAt_congr {F : Local.Diagram (n + 2)}
    {x x' : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _))
    (hx' : IsEmptyAtEnds (SSet.const x' : (Δ[0] : SSet.{0}) ⟶ _)) (e : x = x') :
    cubeSidesAt hx = cubeSidesAt hx' := by
  subst e
  rfl

/-- The cut sphere is the slice of the last collar, read at its index. -/
theorem map_cutBack_sphereEdge :
    ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map (cutBack n)).app _ (sphereEdge n) =
      cutSphere n := by
  refine (CobordismLow.Opens.fieldBord_map_apply ((forgetLast (n + 1)).map (cutBack n)) _).trans ?_
  rfl

/-- A natural map of simplicial sets on a reindexed vertex. -/
theorem map_app_apply_of_eq {C : Type*} [Category C] {F F' : C ⥤ SSet.{0}} (η : F ⟶ F') {a b : C}
    (g : a ⟶ b) {x : (F.obj a) _⦋0⦌} {y : (F.obj b) _⦋0⦌} (h : (F.map g).app _ x = y) :
    (F'.map g).app _ ((η.app a).app _ x) = (η.app b).app _ y := by
  subst h
  rw [← NatTrans.comp_app_apply, ← η.naturality, NatTrans.comp_app_apply]

/-- The product of the cut sphere avoids the ends. -/
theorem avoidsEnds_regularMap_sphereEdge :
    AvoidsEnds ((((regularMap (n + 1)).app (collarIndex n)).app (op ⦋0⦌) (sphereEdge n)).1 :
      StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1 (collarLen n) ⦋0⦌) := by
  have h : AvoidsEnds ((straightened (collarStage (n := n) (m := 0) (ContinuousMap.const _ 1))
      (ContinuousMap.const _ 1)).1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
        (collarLen n) ⦋0⦌) :=
    AvoidsEnds.straightened (avoidsEnds_collarZero _) _
  rw [straightened_one, regularSlice_collarZero_one] at h
  exact h

/-- The straightening edge starts at the collar. -/
theorem straightened_collarStage_zero (u : C(Canon.TopologicalSimplex m, I))
    (hu : ∀ s, (u s : ℝ) = 0) (g : C(Canon.TopologicalSimplex m, I)) :
    straightened (collarStage (n := n) g) u = collarStage g := by
  refine Subtype.ext ((straightened_zero _ _ hu).trans ?_)
  change ((Slices.zeroLabels (n + 1 + 1)).app (collarIndex n)).app (op ⦋m⦌)
    (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app (op ⦋m⦌) (collarZero g)) = collarZero g
  rw [collarZero_eq]
  exact congrArg (fun y ↦ ((Slices.zeroLabels (n + 1 + 1)).app (collarIndex n)).app (op ⦋m⦌) y)
    (congrArg (fun t : fieldBord (frameType (n + 1 + 1) (n + 1 + 1)) ⟶
      fieldBord (frameType (n + 1 + 1) (n + 1 + 1)) ↦
        (t.app (collarIndex n)).app (op ⦋m⦌) (collarField g))
      (Slices.zeroLabels_forgetLabels (n := n + 1 + 1)))

/-- The ends of the straightening edge. -/
theorem δ_straightened_collar (i : Fin 2) :
    ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).δ i
        (straightened (collarStage (n := n) (m := 1) (ContinuousMap.const _ (1 : I))) share) =
      straightened (collarStage (n := n) (m := 0) (ContinuousMap.const _ 1))
        (share.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) :=
  (map_straightened _ _ _).trans (congrArg (straightened · _)
    ((map_levelVertex _ _ i _).trans (congrArg collarStage (ContinuousMap.ext fun _ ↦ rfl))))

/-- **The last collar gives, up to homotopy, the map given by the cut sphere.** -/
theorem isHomotopic_precomp_collarZero_one (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (boundarySides (τ := collarStage (n := n) (ContinuousMap.const _ 1))
        (avoidsEnds_collarZero _)) G)
      (Canon.mapSpace.precomp (cubeSidesAt (isEmptyAtEnds_cutSphere (n := n)) ≫
        regularMap (n + 1)) G) := by
  have h₁ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).δ 1
      (straightened (collarStage (n := n) (m := 1) (ContinuousMap.const _ (1 : I))) share) =
      collarStage (ContinuousMap.const _ 1) := by
    rw [δ_straightened_collar, share_comp_map_zero]
    exact straightened_collarStage_zero _ (fun _ ↦ rfl) _
  have h₀ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).δ 0
      (straightened (collarStage (n := n) (m := 1) (ContinuousMap.const _ (1 : I))) share) =
      ((regularMap (n + 1)).app (collarIndex n)).app (op ⦋0⦌) (sphereEdge n) := by
    rw [δ_straightened_collar, share_comp_map_one]
    exact (straightened_one _).trans (congrArg _ regularSlice_collarZero_one)
  refine (isHomotopic_precomp_boundarySides _ avoidsEnds_regularMap_sphereEdge _
    (AvoidsEnds.straightened (avoidsEnds_collarZero _) _) h₁ h₀ G).trans ?_
  rw [cubeSidesAt_comp]
  exact cubeSidesAt_congr _ _
    (map_app_apply_of_eq (regularMap (n + 1)) (cutBack n) map_cutBack_sphereEdge) ▸ .refl _

end CobordismGeneral.Values
