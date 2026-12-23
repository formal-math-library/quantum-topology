import Canon.CobordismProgram.Host.Proofs.Basic
import Canon.CobordismGeneral.Generation.Proofs.Models.Parameters
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents

/-!
# Framings of a hyperplane among those of the space

Vectors of the hyperplane of the last coordinate are vectors of the space without last component.
The framings which they give are the parameters of the level models, and making the last vector
orthogonal to the others keeps them level.

## Main definitions

* `CobordismProgram.appendZero`: a framing of the hyperplane as one of the space.
* `CobordismProgram.levelSimplices`: the map of parameters which it gives.

## Main results

* `CobordismProgram.IsLevelFraming.orthLast`: orthogonalisation keeps level framings.
-/

open CategoryTheory Simplicial Opposite Matrix Canon CobordismGeneral.Generation
open CobordismGeneral.Values (coordinateFraming coordinateTuple)

noncomputable section

namespace CobordismProgram

variable {k n : ℕ}

/-- A framing of the hyperplane, read in the space. -/
def appendZero : C(FramingSpace k n, FramingSpace k (n + 1)) where
  toFun B := ⟨fun i ↦ Fin.snoc (B.1 i) 0,
    LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ Fin.castSucc)
      (by convert B.2 using 1; funext i a; simp [LinearMap.funLeft])⟩
  continuous_toFun := (continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).finSnoc continuous_const).subtype_mk _

/-- The vectors of the hyperplane have no last component. -/
theorem appendZero_apply_last (B : FramingSpace k n) (i : Fin k) :
    (appendZero B).1 i (Fin.last n) = 0 :=
  by simp [appendZero]

/-- The parameters of the hyperplane among those of the space. -/
def levelSimplices (k n : ℕ) : framingSimplices k n ⟶ framingSimplices k (n + 1) :=
  TopCat.toSSet.map (TopCat.ofHom appendZero)

/-- The coordinate framing of the hyperplane is that of the space. -/
theorem levelSimplices_coordinateFraming (h : k ≤ n) :
    (levelSimplices k n).app (op ⦋0⦌) (coordinateFraming h) =
      coordinateFraming (h.trans n.le_succ) := by
  refine TopCat.toSSetObj₀Equiv.injective (Subtype.ext (funext fun i ↦ funext fun a ↦ ?_))
  change (appendZero ⟨coordinateTuple h, CobordismGeneral.Values.coordinateTuple_mem h⟩).1 i a =
    coordinateTuple (h.trans n.le_succ) i a
  induction a using Fin.lastCases with
  | last => simp [appendZero, coordinateTuple, Fin.ext_iff, (i.2.trans_le h).ne']
  | cast a => simp [appendZero, coordinateTuple, Fin.ext_iff, Pi.single_apply]

/-- Orthogonalising the last vector keeps level framings. -/
theorem IsLevelFraming.orthLast {P : Type} [TopologicalSpace P]
    {B : C(P, FramingSpace (k + 1) (n + 1))} (hB : IsLevelFraming B) :
    IsLevelFraming ((CobordismGeneral.Generation.orthLast).comp B) := fun p i ↦ by
  induction i using Fin.lastCases with
  | cast i => simpa using hB p i.castSucc
  | last =>
    have hP : ∀ u, frameProjection (initVectors (B p)) u (Fin.last n) = 0 := fun u ↦ by
      simp only [frameProjection, projectionMatrix, mulVecLin_apply, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, initVectors, Fin.init, hB p]
    simp [orthLast_last, hB p, hP]

end CobordismProgram
