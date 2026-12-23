import Canon.Bridge.Proofs.ShadowStateSum.RowEvaluation
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Caps
import Canon.Lemmas.TensorCat.Shadow.Blocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# The value of a theta

Nested minima between a bundle and the bundle turned half round, closed by a functional on the
first and the mirror of a vector on the second, give the functional at the vector. This holds for
bundles of any length.

## Main results

* `Canon.ShadowRow.mirrorFunctional_eq_vectorRight`
* `Canon.ShadowRow.eval_cupsWord_closeEnds`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open ChainMail (closeEnds)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The twist of a ribbon category is a twist. -/
theorem isTwist_twistIso : TensorCat.IsTwist (twistIso : 𝟭 C ≅ 𝟭 C) :=
  RibbonCategory.twist_tensor

/-- The cap of nested maxima on a line and its dual. -/
def lineCap (s : List (TangleEnd κ)) :
    endsObject F s ⊗ endsObject F (dualEnds s) ⟶ 𝟙_ C :=
  (tensorListAppendIso (endObject F) s (dualEnds s)).inv ≫
    (nestedCaps (Coupon := NoCoupon κ) s).eval F (noCouponMap F)

/-- The mirror of a vector is its functional at the left end of the nested maxima. -/
theorem mirrorFunctional_eq_vectorLeft {s : List (TangleEnd κ)}
    (f : 𝟙_ C ⟶ endsObject F s) :
    mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f = vectorLeft (lineCap F s) f :=
  rfl

/-- The mirror of a vector is its functional at the right end of the maxima that close the
dual of the line with the line. -/
theorem mirrorFunctional_eq_vectorRight {s : List (TangleEnd κ)}
    (f : 𝟙_ C ⟶ endsObject F s) :
    mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      vectorRight (lineEvaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ))) f := by
  have h : lineCap F s = turnCap twistIso
      (lineEvaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ))) :=
    lineEvaluation_twisted F ⟨s⟩
  rw [mirrorFunctional_eq_vectorLeft, vectorLeft_eq_vectorRight isTwist_twistIso, h,
    turnCap_turnCap isTwist_twistIso]

/-- **The value of a theta**: nested minima closed by a functional and the mirror of a vector. -/
theorem eval_cupsWord_closeEnds {s : List (TangleEnd κ)}
    (d : SlicedTangle κ (NoCoupon κ) [] (s ++ dualEnds s)) (hd : d.slices = cupsWord s)
    (φ : endsObject F s ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ endsObject F s) :
    d.eval F (noCouponMap F) ≫
        closeEnds F φ (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) = f ≫ φ := by
  obtain rfl : d = ⟨cupsWord s, isPath_cupsWord s⟩ := SlicedTangle.ext hd
  have h : lineCoevaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) ▷ endsObject F s ⊗≫
      endsObject F s ◁ lineEvaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) =
      𝟙 _ ⊗≫ 𝟙 (endsObject F s) ⊗≫ 𝟙 _ := by
    have z := line_zigzag F (⟨s⟩ : DiagramCategory κ (NoCoupon κ))
    calc
      _ = lineCoevaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) ▷ endsObject F s ≫
          (α_ _ _ _).hom ≫
          endsObject F s ◁ lineEvaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) := by monoidal
      _ = _ := by rw [z]; monoidal
  rw [mirrorFunctional_eq_vectorRight]
  calc
    _ = (lineCoevaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) ≫ endsObject F s ◁
          vectorRight (lineEvaluation F (⟨s⟩ : DiagramCategory κ (NoCoupon κ))) f ≫
            (ρ_ (endsObject F s)).hom) ≫ φ := by
      simp only [closeEnds, lineCoevaluation, tensorHom_def', Category.assoc]
      rw [unitors_equal, rightUnitor_naturality]
      exact (Category.assoc _ _ _).symm
    _ = _ := by rw [cup_comp_vectorRight _ _ h]

end Canon.ShadowRow
