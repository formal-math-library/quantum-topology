/-
Strict models that are constant on sheets and do not see lines.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.StrictModel
import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.CircleCore.Labels.StandardSheet
import Canon.Lemmas.CircleCore.States.ConstantClusters
import Canon.Lemmas.CircleCore.States.ConstantSheets
import Canon.Lemmas.CircleCore.States.SheetValue
import Canon.Lemmas.CircleCore.Scalars.ModelScalars
import Canon.Lemmas.FurtherTheory.ImageTheory

/-!
# Constant strict models

Every theory in the fully dualizable part has a strict model whose values at sheets are constant and
that does not see the lines beside bordisms. Its value at sheets has the same double loops as the
value of the theory at the point.

## Main results

* `AdditionalLemmas.CircleCore.IsStrictModel.isEquivalentObj_point`: the value at the point.
* `AdditionalLemmas.CircleCore.exists_constant_model`: the model.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj} {j : E.part ⟶ R} {f : PBordFrGamma 3 3 ⟶ R}

namespace IsStrictModel

/-- The target of a strict model is a target of strict functors. -/
theorem isStrictTarget (h : IsStrictModel T j f) : IsStrictTarget R where
  fibrant := h.fibrant
  monoidal := (isSymmetricMonoidalComplete_model E j h.kanComplex h.weakEquivalence).1
  segal m := ((isSymmetricMonoidalComplete_model E j h.kanComplex h.weakEquivalence).2 m).1.1
  point K L := (h.point K L).some.instSubsingleton

/-- A strict model sends the point to the value of the theory at the point, up to equivalence. -/
theorem isEquivalentObj_point (h : IsStrictModel T j f) : IsEquivalentObj (R.obj (1 : ℕ))
    (objMap (j.app (1 : ℕ)) ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T))
    (objMap (f.app (1 : ℕ)) (PBordFrGamma.point 3)) := by
  have hR := isSymmetricMonoidalComplete_model E j h.kanComplex h.weakEquivalence
  have h₁ : (PBordFrGamma.evalPoint 3 R).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans f) =
      objMap (f.app (1 : ℕ)) (PBordFrGamma.point 3) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans f))
      (symmMonoidalFun.evalObj_eq R (PBordFrGamma.point 3))).trans
        (symmMonoidalFun.evalAt_ofNatTrans f _ _)
  rw [FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    (hR.2 (1 : ℕ)), ← h₁, ← evalPoint_imageTheory]
  exact (SSet.mapπ₀_mk (PBordFrGamma.evalPoint 3 R) _).symm.trans
    ((congrArg (SSet.mapπ₀ _) h.component).trans (SSet.mapπ₀_mk _ _))

end IsStrictModel

/-- **A strict model that is constant on sheets and does not see lines**, with the double loops of
its value at sheets. -/
theorem exists_constant_model (m : ℕ) {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {y : (E.part.obj (1 : ℕ)).Obj}
    (hy : IsEquivalentObj (E.part.obj (1 : ℕ)) y
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T)) (hB : E.IsLoopCategory B y) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (j : E.part ⟶ R) (f : PBordFrGamma 3 3 ⟶ R)
      (x : (R.obj (1 : ℕ)).Obj), IsStrictModel T j f ∧ IsConstantOnSheets f x ∧
        IsConstantOnClusters f (m + 1) ∧ ∃ l : LoopComparisons (R.obj (1 : ℕ)) x B,
          IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ) l.realize := by
  obtain ⟨R, j, f₀, h₀⟩ := exists_isStrictModel E.isPart.2.1.2.1.1 T
  obtain ⟨f₁, h₁, hf₁⟩ := exists_constant_sheets h₀.fibrant h₀.kanComplex f₀
  obtain ⟨f, h₂, h₃, hc⟩ := exists_constant_clusters h₀.fibrant h₀.kanComplex
    (fun K L => (h₀.point K L).some.instSubsingleton) f₁ m
  have h : IsStrictModel T j f :=
    ⟨h₀.fibrant, h₀.point, h₀.weakEquivalence, h₀.component.trans (h₁.trans h₂)⟩
  have hf : IsConstantOnSheets f _ := fun K => (h₃ K).trans (hf₁ K)
  have hR := isSymmetricMonoidalComplete_model E j h.kanComplex h.weakEquivalence
  have ht {a b c} :=
    FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_trans_of_isCompleteNFoldSegal
      (hR.2 (1 : ℕ)) (x := a) (y := b) (z := c)
  exact ⟨R, j, f, _, h, hf, hc, exists_linear_loopComparisons_model E j h.kanComplex
    h.weakEquivalence hB (ht (isEquivalentObj_objMap (j.app (1 : ℕ)) hy)
      (ht (h.isEquivalentObj_point E) (isEquivalentObj_symm
        (hf.isEquivalentObj_point (hR.2 (1 : ℕ))))))⟩

end AdditionalLemmas.CircleCore

end
