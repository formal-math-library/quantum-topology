/-
The boxes of the two births at the sides of one saddle passing a cusp.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.PairCap
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MaximumClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangeEnds
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumValue

/-!
# From the boxes of the births to the saddles

Among the bordisms with births of indices zero and one the upper left box of the straight birth of
indices zero and one is joined to the saddle of sign one, and the corner of the birth of indices
one and two at the positive signs to the saddle of sign minus one, with one frame.

## Main definitions

* `FusionFieldTheory.Extension.saddleFrame`: the frame of the saddle of the exchange.
* `FusionFieldTheory.Extension.upperLeftMember`, `cornerMember`: the boxes as members.
* `FusionFieldTheory.Extension.saddleSide`: the saddle of a sign with that frame.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_upperLeftMember`, `π₀_mk_cornerMember`: the paths.
* `FusionFieldTheory.Extension.cellValue_upperLeftMember`, `cornerBox_cornerMember`: the boxes of
  the births have the values at the members.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le
  vertexApp)
open CobordismLow.DimensionTwo.Framed (framedSub labelType IsKernelDetermined
  isKernelDetermined_isMinimum isKernelDetermined_isSaddle isKernelDetermined_isBirthZeroOne)
open CobordismLow.Local (part pairRegion pairOld insertParam unitIndex)
open CobordismLow.Sites (birthZeroOnePair birthOneTwoPair birthOneTwoOld rotatedFrames signFrames
  stdReading)
open Canon (mapSpace)
open CobordismGeneral.Values (planeVertex)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The frame of the saddle passing a cusp between the two births. -/
def saddleFrame : Fin 2 → Fin 2 → ℝ :=
  Sites.BirthPath.exchangeFrame (-1) (-1) ![![1, 0], ![0, 1]]

/-- It is independent. -/
theorem linearIndependent_saddleFrame : LinearIndependent ℝ saddleFrame :=
  Sites.BirthPath.linearIndependent_exchangeFrame (by norm_num)
    (Sites.linearIndependent_of_frameDet (by simp [Sites.frameDet]))

/-- The upper left box of the straight birth of indices zero and one. -/
abbrev upperLeftMember :
    (birthSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  ((Local.Sub.homOfLE saddleSub_le).app _).app (op ⦋0⦌)
    ((birthZeroOnePair.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)), pairFace_mem (by decide) (by decide)⟩, planeVertex))

/-- The corner of the birth of indices one and two at the positive signs. -/
abbrev cornerMember :
    (birthSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  (birthOneTwoOld.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
    (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)),
      show Local.face (d := Local.Index.mk 1 (cellIndex 1 1))
          (pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
            (SimplexCategory.δ (2 : Fin 3))) ∈ pairOld from
        pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
          (by decide)⟩, positiveSigns)

/-- The saddle of a sign with that frame. -/
abbrev saddleSide (j : Fin 2) :
    (birthSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  ((Local.Sub.homOfLE saddleSub_le).app _).app (op ⦋0⦌)
    (saddleMember linearIndependent_saddleFrame j)

/-- A map carries the image of a simplex to the image of its value in a subdiagram. -/
private theorem app_eq_val_map {A B : Local.Diagram 2} (c : A ⟶ B) (Q : Local.Sub B)
    {d d' : Local.Index 2} (f : d ⟶ d') {x : (A.obj d) _⦋0⦌} {y : (A.obj d') _⦋0⦌}
    (hy : (A.map f).app (op ⦋0⦌) x = y) (m : (Q.toDiagram.obj d) _⦋0⦌)
    (hm : (c.app d).app (op ⦋0⦌) x = m.1) :
    (c.app d').app (op ⦋0⦌) y = ((Q.toDiagram.map f).app (op ⦋0⦌) m).1 := by
  subst hy
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality f) (op ⦋0⦌)) x).trans ?_
  exact congrArg ((B.map f).app (op ⦋0⦌)) hm

/-- **The upper left box is joined to the saddle of sign one.** -/
theorem π₀_mk_upperLeftMember : SSet.π₀.mk upperLeftMember = SSet.π₀.mk (saddleSide 0) := by
  have hQ : IsKernelDetermined fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne :=
    isKernelDetermined_isMinimum.or
      (isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne)
  obtain ⟨hx, hy, h⟩ := rotatedFrames.mk_upperLeft_eq_sideMember_diagonal
    (stdReading Slices.Directions) hQ (fun J hJ ↦ Or.inr (Or.inl hJ)) (a := 1) (b := 1)
    (e := -1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) planeVertex (p := Slices.straight)
    (fun _ ↦ rfl) (by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [rotatedFrames, Slices.straight])
    linearIndependent_saddleFrame
  have e := congrArg (SSet.mapπ₀ (birthSub.toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)))) h
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) (e.trans (congrArg SSet.π₀.mk
    (Local.map_squareFace_sideMember linearIndependent_saddleFrame 0)))
  have hu : pairFace (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) =
        Local.faceHom Local.upperLeftVertices (Function.Embedding.refl (Fin 1)) ≫
          squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) :=
    Local.pairFace_eq_faceHom_comp (fun q ↦ by fin_cases q <;> rfl)
      (fun q ↦ by fin_cases q <;> rfl)
  let q₀ : ((part pairRegion).toDiagram.obj (Local.Index.mk 1 unitIndex)) _⦋0⦌ :=
    ⟨_, Sites.face_upperLeftVertices_mem⟩
  have hq : (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.δ (0 : Fin 3)), pairFace_mem (by decide) (by decide)⟩ :
        ((part pairRegion).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) =
      ((part pairRegion).toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌) q₀ :=
    Subtype.ext hu
  refine app_eq_val_map (rotatedFrames.pairMap (stdReading Slices.Directions)) birthSub
    (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) (x := ((q₀, planeVertex) :)) (congrArg (·, planeVertex) hq.symm)
        ⟨_, hx⟩ rfl

/-- **The corner is joined to the saddle of sign minus one.** -/
theorem π₀_mk_cornerMember : SSet.π₀.mk cornerMember = SSet.π₀.mk (saddleSide 1) := by
  have hQ : IsKernelDetermined fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne :=
    isKernelDetermined_isMinimum.or
      (isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne)
  have hf : signFrames.frame (true, true) = ![![1, 0], ![0, 1]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [signFrames, Sites.signValue]
  obtain ⟨hx, hy, h⟩ := signFrames.mk_lowerRight_eq_mk_sideMember (stdReading (Bool × Bool)) hQ
    (fun J hJ ↦ Or.inr (Or.inl hJ)) (e := -1) (Or.inr rfl) Local.face_cornerVertices_mem
    positiveSigns (p := (true, true)) (fun _ ↦ rfl) (by rw [hf]; norm_num)
    (by rw [hf]; norm_num [signFrames, Sites.signValue])
    (by rw [hf]; exact linearIndependent_saddleFrame)
  have e := congrArg (SSet.mapπ₀ (birthSub.toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)))) h
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) (e.trans ?_)
  · have hc : pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.δ (2 : Fin 3)) =
          Local.faceHom Local.cornerVertices (Function.Embedding.refl (Fin 1)) ≫
            squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) :=
      Local.pairFace_eq_faceHom_comp (fun q ↦ by fin_cases q <;> rfl)
        (fun q ↦ by fin_cases q <;> rfl)
    let q₀ : ((part pairRegion).toDiagram.obj (Local.Index.mk 1 unitIndex)) _⦋0⦌ :=
      ⟨_, Local.face_cornerVertices_mem⟩
    have hq : (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.δ (2 : Fin 3)), pairFace_mem (by decide) (by decide)⟩ :
          ((part pairRegion).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) =
        ((part pairRegion).toDiagram.map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌) q₀ :=
      Subtype.ext hc
    refine app_eq_val_map (signFrames.pairMap (stdReading (Bool × Bool))) birthSub
      (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) (x := ((q₀, positiveSigns) :))
          (congrArg (·, positiveSigns) hq.symm) ⟨_, hx⟩ rfl
  · have key : ∀ (v : Fin 2 → Fin 2 → ℝ) (hv : LinearIndependent ℝ v), v = saddleFrame →
        saddleMember hv 1 = saddleMember linearIndependent_saddleFrame 1 := by
      rintro v hv rfl
      rfl
    have hv : LinearIndependent ℝ
        (Sites.BirthPath.exchangeFrame (-1) (-1) (signFrames.frame (true, true))) := by
      rw [hf]
      exact linearIndependent_saddleFrame
    refine Eq.trans ?_ (congrArg
      (fun m ↦ SSet.π₀.mk (((Local.Sub.homOfLE saddleSub_le).app _).app (op ⦋0⦌) m))
      (key _ hv (by rw [hf]; rfl)))
    exact congrArg SSet.π₀.mk (Local.map_squareFace_sideMember hv 1)

section Lift

variable {Z : Local.Diagram 2}

variable (z : (mapSpace framedSub.toDiagram Z) _⦋0⦌)

/-- The values of a map out of the framed bordisms at squares with births of indices zero and
one. -/
abbrev birthValues :
    birthSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1)) ⟶
      (diagramCells Z _⦋1⦌) _⦋1⦌ :=
  vertexApp ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) Z).app
    (op ⦋0⦌) z) (Local.Index.mk 1 (cellIndex 1 1))

/-- The upper left box of a birth of indices zero and one has the value at its member. -/
theorem cellValue_upperLeftMember :
    cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram planeVertex ≫
        birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌)
          ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) Z).app
            (op ⦋0⦌) z))
        (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide)) =
      (birthValues z).app (op ⦋0⦌) upperLeftMember :=
  cellValue_member (birthZeroOnePair ≫ Local.Sub.homOfLE saddleSub_le) planeVertex _ _

/-- The corner of a birth of indices one and two has the value at its member. -/
theorem cornerBox_cornerMember :
    cornerBox (oldCorner (oldPart ((mapSpace.precomp (insertParam (part pairRegion).toDiagram
        positiveSigns ≫ birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le) Z).app (op ⦋0⦌) z))) =
      (birthValues z).app (op ⦋0⦌) cornerMember :=
  (cellValue_member (birthOneTwoPair ≫ Local.Sub.homOfLE maximumSub_le) positiveSigns z
    (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (β := SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide))).trans rfl

end Lift

end FusionFieldTheory.Extension
