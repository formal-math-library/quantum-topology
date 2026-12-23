/-
Forgetting colours on bordisms with fields of classes of coloured frames.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice

/-!
# Forgetting colours of classes of frames

A frame of the bundle of colours is a frame of the bundle with a colour.  Forgetting the colour is
equivariant, so it gives a map of bordisms with fields of classes, and this is forgetting the
colours of structured bordisms.  On the products of coloured curves along the frames over one
frame it leaves the products of the curves without colours at that frame.

## Main definitions

* `FusionFieldTheory.forgetFrame`: the frame under a coloured frame.
* `FusionFieldTheory.CircleValue.forgetClasses`: forgetting colours on fields of classes.
* `FusionFieldTheory.CircleValue.curveProducts`: products of curves at one frame.

## Main results

* `FusionFieldTheory.CircleValue.strToFieldBord_forgetClasses`: **forgetting the colours of
  structured bordisms.**
* `FusionFieldTheory.CircleValue.structuredSuspension_forgetClasses`: **products at one frame.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism Bundle
open CobordismLow (strToFieldBord mapPoint isAdmissible_mapPoint classAt IsRepAt
  classAt_eq_of_isRepAt exists_isRepAt)
open CobordismLow.Slices (forgetLast colouredFrameType Directions structuredSuspension)
open CobordismLow.Opens (fieldBord fieldBordMap)

noncomputable section

namespace FusionFieldTheory

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The frame under a coloured frame. -/
def forgetFrame : C(OrthonormalFrameB n (colourBundle B E), OrthonormalFrameB n E) where
  toFun p := ⟨ColourBase.fst p.proj, p.basis⟩
  continuous_toFun := by
    refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      ((ColourBase.fst.continuous.comp OrthonormalFrameB.continuous_proj).prodMk
        (continuous_pi fun i ↦ ?_))
    exact (Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E
      (ColourBase.fst : C(ColourBase X B, X))).comp (OrthonormalFrameB.continuous_basis_apply i)

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- Forgetting the colour is equivariant. -/
theorem forgetFrame_smul (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n (colourBundle B E)) : forgetFrame (g • p) = g • forgetFrame p :=
  rfl

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- The frame under the frames over a frame is that frame. -/
theorem forgetFrame_colourSection [CompactlyGeneratedSpace B] (e : OrthonormalFrameB n E) (b : B) :
    forgetFrame (colourSection e b) = e :=
  rfl

/-- The bordisms under a coloured tuple are those under it without colours. -/
theorem forget_forgetColour {m l : ℕ} {k : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) (colourBundle B E) n n m k l) :
    p.forgetColour.forget = p.forget :=
  Subtype.ext (Prod.ext rfl (funext fun _ ↦ GraphInf.support_image_forgetColour _))

namespace CircleValue

variable {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

variable (B E) in
/-- Forgetting colours on bordisms with fields of classes of coloured frames. -/
def forgetClasses : fieldBord (structureClassType 2 (OrthonormalFrameB 2 (colourBundle B E))) ⟶
    fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) :=
  fieldBordMap (mapPoint forgetFrame forgetFrame_smul) (isAdmissible_mapPoint _ _)

/-- **Forgetting the colours of structured bordisms**, on fields of classes. -/
theorem strToFieldBord_forgetClasses :
    strToFieldBord (n := 2) (colourBundle B E) ≫ forgetClasses B E =
      Functor.uncurry.map (planarForget E B) ≫ strToFieldBord E := by
  ext d L p
  refine StructuredFamily.eq_of_value_eq ?_ fun q hq hq' ↦ ?_
  · exact congrArg (fun G : StablePBordTuple 2 2 _ _ L.unop.len ↦ CobordismLow.toBordismFamily
      (G.toFamily.pull (stdIncl L.unop.len))) (forget_forgetColour p).symm
  · obtain ⟨⟨u, v⟩, hx⟩ := exists_isRepAt (n := 2) (E := colourBundle B E) p
      (FramedParamFamily.mem_total_of_mem_pull
        (g := stdIncl L.unop.len) hq)
    obtain ⟨β, hβ⟩ := hx
    exact (congrArg (mapPoint forgetFrame forgetFrame_smul) (classAt_eq_of_isRepAt _
      (x := (u, v)) ⟨β, hβ⟩)).trans (classAt_eq_of_isRepAt (p := p.forgetColour)
        ⟨(q.1, stdToExt q.2), FramedParamFamily.mem_total_of_mem_pull
          (g := stdIncl L.unop.len) hq'⟩
        (x := (forgetFrame u, v)) ⟨β, fun c ↦ ⟨_, hβ c, rfl⟩⟩).symm

/-- The products of curves with the interval at one frame, in one direction. -/
def curveProducts (e : OrthonormalFrameB 2 E) (b : Directions) :
    forgetLast ⋙ fieldBord (frameType 1 1) ⟶
      fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) :=
  Functor.whiskerLeft forgetLast (fieldBordMap (D := frameType 1 1)
      (E := colouredFrameType PUnit.{1}) ⟨fun v ↦ (v, PUnit.unit), by fun_prop⟩
      fun _ _ h ↦ ⟨h, trivial⟩) ≫
    structuredSuspension (ContinuousMap.const PUnit.{1} e) b

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- **Products at one frame.** The products along the frames over a frame, without colours, are
those of the curves without colours. -/
theorem structuredSuspension_forgetClasses [CompactlyGeneratedSpace B]
    (e : OrthonormalFrameB 2 E) (b : Directions) :
    structuredSuspension (colourSection (B := B) e) b ≫ forgetClasses B E =
      Functor.whiskerLeft forgetLast (Extension.forgetColour B) ≫ curveProducts e b := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

end CircleValue

end FusionFieldTheory
