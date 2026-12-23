import Canon.CobordismProgram.Wall.Proofs.Base.Cap.CollarEnd
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Sides
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Triangle

/-!
# The boundary of the cap among the regular walls is the turned sheared sides

Among the bordisms with regular walls the boundary of the cap restricts as the last collar across
the wall does, so as the product of the turned cut sphere with the interval, and the turned cut
sphere moves through turned sheared spheres to the turned sides of the sheared cap.

## Main definitions

* `CobordismProgram.Walls.turnableCut n`: the cut sphere among the bordisms which turn.

## Main results

* `CobordismProgram.Walls.isHomotopic_precomp_capBoundaryBase_cutSphere`: on the boundary.
* `CobordismProgram.Walls.isHomotopic_precomp_turnedSides`: on the sides.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.Local (part part_mono pairCorner cornerSides cornerSides_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (cubeWith_mono cubeCornerBoundary)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {n j : ℕ}

/-- In a class of sliced bordisms a family is empty at the ends when it is among all of them. -/
theorem isEmptyAtEnds_of_comp_ι {S : Local.Sub (fieldBord (slicedType (n + 1)))} {K : SSet.{0}}
    {φ : K ⟶ (forgetLast (n + 1) ⋙ S.toDiagram).obj (Local.Index.mk 1 (cubeCutIndex n))}
    (h : IsEmptyAtEnds (F := forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1)))
      (φ ≫ (Functor.whiskerLeft (forgetLast (n + 1)) S.ι).app _)) :
    IsEmptyAtEnds φ := fun d z hz ↦
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (h d z hz) L) y)

/-- So is a vertex. -/
theorem isEmptyAtEnds_const_of_val {S : Local.Sub (fieldBord (slicedType (n + 1)))}
    {x : ((forgetLast (n + 1) ⋙ S.toDiagram).obj (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    {y : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hy : IsEmptyAtEnds (SSet.const y : (Δ[0] : SSet.{0}) ⟶ _)) (e : x.1 = y) :
    IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _) := by
  subst e
  exact isEmptyAtEnds_of_comp_ι (by rw [SSet.const_comp]; exact hy)

variable (n) in
/-- The slice of the last collar among the bordisms which turn. -/
def turnableEdge :
    ((forgetLast (n + 1) ⋙ (turnableSub n).toDiagram).obj (collarIndex n)) _⦋0⦌ :=
  ⟨sphereEdge n, trivial, turnPlace_sphereEdge⟩

variable (n) in
/-- **The cut sphere among the bordisms which turn.** -/
def turnableCut :
    ((forgetLast (n + 1) ⋙ (turnableSub n).toDiagram).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌ :=
  ⟨cutSphere n, trivial, fun p ↦
    turnPlace_sphereEdge (Opens.basePoint (sphereEdge n) some
      (fun r ↦ cutCast n r.castSucc) (𝟙 _) p)⟩

/-- It is empty at the ends. -/
theorem isEmptyAtEnds_turnableCut :
    IsEmptyAtEnds (SSet.const (turnableCut n) : (Δ[0] : SSet.{0}) ⟶ _) :=
  isEmptyAtEnds_const_of_val isEmptyAtEnds_cutSphere rfl

/-- Maps out of the boundary in a class, read in a wider one. -/
theorem classSides_comp_homOfLE {D : FieldType (n + 1 + 1)} {Q Q' : Local.Sub (fieldBord D)}
    (h : Q ≤ Q') {τ : (Q.toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋0⦌))
    {τ' : (Q'.toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ' : AvoidsEnds (τ'.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋0⦌))
    (e : τ'.1 = τ.1) :
    classSides hτ ≫ Local.Sub.homOfLE h = classSides hτ' := by
  rw [cubeSidesAt_comp]
  exact cubeSidesAt_congr _ _
    (map_app_apply_of_eq (Local.Sub.homOfLE h) (cutBack n) rfl |>.symm.trans
      (congrArg ((Q'.toDiagram.map (cutBack n)).app _) (Subtype.ext e.symm)))

/-- **The boundary of the cap is the product of the turned cut sphere, up to homotopy.** -/
theorem isHomotopic_precomp_capBoundaryBase_cutSphere (n : ℕ) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (mapSpace.precomp (capBoundaryBase n) G)
      (mapSpace.precomp (cubeSidesAt (isEmptyAtEnds_turnableCut (n := n)) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (turnWall n) ≫ wallProductBase (n + 1)) G) := by
  let K : ℝ → (Fin (n + 1 + 1) → ℝ) → Prop := fun _ _ ↦ True
  let z := wallCollarFraming n
  have hz : AvoidsEnds ((((toRegularClass K).app (collarIndex n)).app (op ⦋0⦌) z).1 :
      StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n)
        ⦋0⦌) := by
    rw [toRegularClass_wallCollarFraming]
    exact avoidsEnds_wallCollarField _
  have h₁ := classSides_comp_homOfLE (regularClass_le_baseSub K) hz
    (τ' := wallCollarVertex (n := n) (L := op ⦋0⦌) (ContinuousMap.const _ 1))
    (avoidsEnds_wallCollarField _) toRegularClass_wallCollarFraming.symm
  have h := (isHomotopic_precomp_wallProduct_slice z hz G).precomp
    (mapSpace.precomp (Local.Sub.homOfLE (regularClass_le_baseSub K)) G)
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, h₁] at h
  refine ((isHomotopic_precomp_capBoundaryBase_collar G).trans h).trans ?_
  let η := Functor.whiskerLeft (forgetLast (n + 1)) (turnWall n) ≫ wallProduct K
  have hη : (η.app (collarIndex n)).app (op ⦋0⦌) (turnableEdge n) =
      ((wallProduct K).app (collarIndex n)).app (op ⦋0⦌)
        ((ofRegularWall (collarIndex n)).app (op ⦋0⦌) z) :=
    congrArg (((wallProduct K).app (collarIndex n)).app (op ⦋0⦌))
      (Subtype.ext turnSliced_sphereEdge)
  have hcut : ((forgetLast (n + 1) ⋙ (turnableSub n).toDiagram).map (cutBack n)).app (op ⦋0⦌)
      (turnableEdge n) = turnableCut n :=
    Subtype.ext map_cutBack_sphereEdge
  rw [show classSides (τ := ((wallProduct K).app (collarIndex n)).app (op ⦋0⦌)
      ((ofRegularWall (collarIndex n)).app (op ⦋0⦌) z)) (avoidsEnds_wallProduct_slice z hz) =
        cubeSidesAt (isEmptyAtEnds_turnableCut (n := n)) ≫ η from ?_, Category.assoc]
  · exact .refl _
  rw [cubeSidesAt_comp]
  refine cubeSidesAt_congr _ _ ?_
  rw [← hη]
  exact map_app_apply_of_eq η (cutBack n) hcut

variable (j) in
/-- The sheared cut sphere among the bordisms which turn. -/
def turnableSheared :
    ((forgetLast (j + 1 + 1) ⋙ (turnableSub (j + 1)).toDiagram).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))) _⦋0⦌ :=
  ⟨shearedVertex j, mem_turnableSub_shearedVertex j⟩

/-- It is empty at the ends. -/
theorem isEmptyAtEnds_turnableSheared :
    IsEmptyAtEnds (SSet.const (turnableSheared j) : (Δ[0] : SSet.{0}) ⟶ _) :=
  isEmptyAtEnds_const_of_val isEmptyAtEnds_shearedVertex rfl

/-- The edge of sheared cut spheres turns. -/
theorem mem_turnableSub_shearedCutPath : (turnableSub (j + 1)).Mem (shearedCutPath j) := by
  let ρ := sphereOver j ⦋1⦌
  have hρ : ∀ q : ρ.family.total, TurnPlace (j + 1) (atPlace ρ q) := fun q ↦
    turnPlace_sphereEdge (Opens.basePoint (sphereEdge (j + 1)) _ _ _ q)
  have hS : ∀ q : (shearedSphere halfShearPath abs_halfShearPath_lt).family.total,
      TurnPlace (j + 1) (atPlace (shearedSphere halfShearPath abs_halfShearPath_lt) q) :=
    turnPlace_liftStructured (Nat.succ_ne_zero j) (isLiftable_sphereOver abs_halfShearPath_lt) hρ
  exact ⟨trivial, fun p ↦ hS (Opens.basePoint (shearedSphere halfShearPath abs_halfShearPath_lt)
    some (fun r ↦ cutCast (j + 1) r.castSucc) (𝟙 _) p)⟩

/-- **Theories restrict to the turned sides as to the boundary of the cap.** -/
theorem isHomotopic_precomp_turnedSides (j : ℕ) (G : Local.Diagram (j + 1 + 1 + 1)) :
    Canon.IsHomotopic
      (mapSpace.precomp (Local.Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        capBoundaryBase (j + 1)) G)
      (mapSpace.precomp (turnedSides j) G) := by
  let η := Functor.whiskerLeft (forgetLast (j + 1 + 1)) (turnWall (j + 1)) ≫
    wallProductBase (j + 1 + 1)
  let i := Local.Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerSides_le) :
    part (CobordismGeneral.Generation.cubeWith (j + 1) pairCorner cornerSides) ≤
      part (cubeCornerBoundary (j + 1)))
  let σ : ((forgetLast (j + 1 + 1) ⋙ (turnableSub (j + 1)).toDiagram).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))) _⦋1⦌ :=
    ⟨shearedCutPath j, mem_turnableSub_shearedCutPath⟩
  have hσ : IsEmptyAtEnds (F := forgetLast (j + 1 + 1) ⋙ (turnableSub (j + 1)).toDiagram)
      (SSet.yonedaEquiv.symm σ) := by
    refine isEmptyAtEnds_of_comp_ι ?_
    rw [SSet.yonedaEquiv_symm_comp]
    exact isEmptyAtEnds_shearedCut abs_halfShearPath_lt
  have h := isHomotopic_precomp_cubeSidesAt _ hσ isEmptyAtEnds_turnableCut
    isEmptyAtEnds_turnableSheared (Subtype.ext δ_one_shearedCutPath)
    (Subtype.ext δ_zero_shearedCutPath) G
  have hlift : i ≫ cubeSidesAt isEmptyAtEnds_turnableSheared =
      liftForget (shearedSides j) (turnableSub (j + 1)) mem_turnableSub_shearedSides := by
    have : Mono (Functor.whiskerLeft (forgetLast (j + 1 + 1)) (turnableSub (j + 1)).ι) :=
      Canon.mono_whiskerLeft (F := forgetLast (j + 1 + 1)) (turnableSub (j + 1)).ι inferInstance
    refine (cancel_mono (Functor.whiskerLeft (forgetLast (j + 1 + 1)) (turnableSub (j + 1)).ι)).1 ?_
    rw [Category.assoc, cubeSidesAt_comp, liftForget_ι]
    rfl
  have h₂ := h.precomp (mapSpace.precomp η G)
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp] at h₂
  have h' := ((isHomotopic_precomp_capBoundaryBase_cutSphere (j + 1) G).trans h₂).postcomp
    (mapSpace.precomp i G)
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Category.assoc i _ η, hlift] at h'
  exact h'

end CobordismProgram.Walls
