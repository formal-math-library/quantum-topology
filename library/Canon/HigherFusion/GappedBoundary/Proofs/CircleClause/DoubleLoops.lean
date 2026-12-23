/-
The value at the bounding circle as the category of double loops at the value at the point.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.Multifusion
import Canon.HigherFusion.GappedBoundary.Proofs.Pants.PartTheories
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.LoopBase
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.FurtherTheory.ImageTheory
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPush

/-!
# The value at the bounding circle and double loops

The value of a framed theory at the bounding circle is the braided category of double loops at any
object of the fully dualizable part over the value at the point. So it exists and is multifusion.

## Main results

* `HigherFusion.FusEmbedding.isCircleValue_of_isLoopCategory`: a category of double loops is the
  value.
* `HigherFusion.FusEmbedding.IsCircleValue.isLoopCategory`: the value is the category of double
  loops.
* `HigherFusion.FusEmbedding.exists_isCircleValue`: there is a value.
* `HigherFusion.FusEmbedding.IsCircleValue.isMultifusion`: the value is multifusion.
-/

universe v w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **A category of double loops at an object over `F(+)` is the value of `F` at the bounding
circle.** -/
theorem isCircleValue_of_isLoopCategory {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hl : E.IsLoopCategory B x) : E.IsCircleValue F B := by
  obtain ⟨T, rfl⟩ := E.exists_imageTheory_eq F
  rw [evalPoint_imageTheory] at hx
  exact AdditionalLemmas.CircleCore.isCircleValue_imageTheory E (E.isEquivalentObj_of_objMap hx) hl

/-- **Every framed theory has a value at the bounding circle**, the category of double loops at any
object over `F(+)`. -/
theorem exists_isCircleValue_and_isLoopCategory (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B), HasBinaryProducts B ∧
        E.IsCircleValue F B ∧ E.IsLoopCategory B x := by
  obtain ⟨B, _, _, _, _, _, _, _, h⟩ := E.exists_isLoopCategory F hx
  let := IsLocallyFinite.toAbelian ℂ B
  exact ⟨B, _, _, _, _, _, inferInstance, E.isCircleValue_of_isLoopCategory F hx h, h⟩

/-- **Every framed theory has a value at the bounding circle.** -/
theorem exists_isCircleValue (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B := by
  obtain ⟨x, hx⟩ := E.exists_isObjLift_evalPoint F
  obtain ⟨B, _, _, _, _, _, -, h, -⟩ := E.exists_isCircleValue_and_isLoopCategory F hx
  exact ⟨B, _, _, _, _, _, h⟩

variable {E} {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}

/-- **The value at the bounding circle is the category of double loops** of every object over
`F(+)`. -/
theorem IsCircleValue.isLoopCategory {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (h : E.IsCircleValue F B)
    {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    E.IsLoopCategory B x := by
  obtain ⟨B₀, _, _, _, _, _, _, h₀, c, hc⟩ := E.exists_isCircleValue_and_isLoopCategory F hx
  obtain ⟨H, _, ⟨_, _, -⟩, _⟩ := AdditionalLemmas.CircleCore.isBraidedEquivalent_of_isCircleValue h₀ h
  exact ⟨c.push H, fun z g h η θ hθ =>
    (congrArg H.map (hc z η θ hθ)).trans (H.map_smul _ _)⟩

/-- **Values at the bounding circle are multifusion.** -/
theorem IsCircleValue.isMultifusion {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (h : E.IsCircleValue F B) : IsMultifusion ℂ B := by
  obtain ⟨x, hx⟩ := E.exists_isObjLift_evalPoint F
  exact IsLoopCategory.isMultifusion E hx (h.isLoopCategory hx)

end HigherFusion.FusEmbedding

end
