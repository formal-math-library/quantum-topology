import Canon.HigherFusion.Condensation.Proofs.Fibration.Levels
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential

/-!
# Exponentials of right fibrations

Composition with a right fibration is a right fibration of exponentials: relative restriction
along the last vertices, read in the first index and multiplied by any diagram, is trivial.

## Main results

* `HigherFusion.Condensation.RestrictsTrivially.ihom_map`
* `HigherFusion.Condensation.IsRightFibration.ihom_map`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift toUnit)

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

section Diagram

variable {J : Type} [SmallCategory J] {E B V V' : J ⥤ SSet.{u}} {p : E ⟶ B}

/-- Relative restriction of exponentials along a monomorphism is trivial when it is trivial along
the product with the exponent. -/
theorem RestrictsTrivially.ihom_map (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B)
    {W : J ⥤ SSet.{u}} {c : V ⟶ V'} [Mono c] (h : RestrictsTrivially p (W ◁ c)) :
    RestrictsTrivially ((ihom W).map p) c := by
  refine .of_isWeakEquivalence (isInjectiveFibration_ihom_map p hp W)
    (isInjectivelyFibrant_diagramExp W hB) ?_
  let φ : pullback (mapSpace.precomp c (diagramExp W B)) (mapSpace.postcomp V ((ihom W).map p)) ⟶
      pullback (mapSpace.precomp (W ◁ c) B) (mapSpace.postcomp (W ⊗ V) p) :=
    pullback.map _ _ _ _ (mapSpace.diagramExpIso W V' B).hom (mapSpace.diagramExpIso W V E).hom
      (mapSpace.diagramExpIso W V B).hom (mapSpace.diagramExpIso_precomp c W B)
      (diagramExpIso_map p W V)
  have : IsIso φ := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : relativeRestriction ((ihom W).map p) c ≫ φ =
      (mapSpace.diagramExpIso W V' E).hom ≫ relativeRestriction p (W ◁ c) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [φ, pullback.map, Category.assoc, pullback.lift_fst, relativeRestriction_fst,
        relativeRestriction_fst_assoc]
      exact diagramExpIso_map p W V'
    · simp only [φ, pullback.map, Category.assoc, pullback.lift_snd, relativeRestriction_snd,
        relativeRestriction_snd_assoc]
      exact mapSpace.diagramExpIso_precomp c W E
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso φ)).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp (.of_rlp h)

end Diagram

variable {n : ℕ} {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}

/-- Composition with a right fibration is a right fibration of exponentials. -/
theorem IsRightFibration.ihom_map (hp : IsRightFibration p) (hB : IsInjectivelyFibrant B)
    (W : MultiSimplicialSpace.{u} (n + 1)) : IsRightFibration ((ihom W).map p) := by
  refine ⟨isInjectiveFibration_ihom_map p hp.isInjectiveFibration W, fun l a => ?_⟩
  have := mono_rowShape_map l (Condensation.lastVertex.{u} a)
  let v : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj a := Condensation.lastVertex a
  let P : SSet.{u} := SSet.stdSimplex.obj (l 0)
  let x₀ : ∀ X : SSet.{u}, X ⟶ P ⊗ X := fun X =>
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin ((l 0).len + 1)))) (𝟙 X)
  let h : RetractArrow v (P ◁ v) :=
    { i := Arrow.homMk (x₀ _) (x₀ _) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [x₀]) (by simp [x₀]))
      r := Arrow.homMk (snd P _) (snd P _) (by simp)
      retract := Arrow.hom_ext _ _ (CartesianMonoidalCategory.lift_snd _ _)
        (CartesianMonoidalCategory.lift_snd _ _) }
  have hv : SSet.rightAnodyne v := by
    let e : Arrow.mk ((𝟙_ SSet.{u}) ◁ v) ≅ Arrow.mk v :=
      Arrow.isoMk (λ_ _) (λ_ _) (leftUnitor_naturality v).symm
    exact (SSet.rightAnodyne.arrow_mk_iso_iff e).1 (rightAnodyne_whiskerLeft_lastVertex _ _)
  refine RestrictsTrivially.ihom_map hp.isInjectiveFibration hB
    (RestrictsTrivially.of_retract (h.map (rowShape l ⋙ tensorLeft W)) ?_)
  have hK := isIso_alongCorep.{u} (0 : Fin (n + 1)) l (Δ[0] : SSet.{u})
  have hL := isIso_alongCorep.{u} (0 : Fin (n + 1)) l (SSet.stdSimplex.{u}.obj a)
  let R := rowShape.{u} (fun _ : Fin (n + 1) => ⦋0⦌)
  let d : Arrow.mk (R.map v ▷ mapSpace.uliftCorep (op l)) ≅
      Arrow.mk ((rowShape l).map (P ◁ v)) :=
    Arrow.isoMk (@asIso _ _ _ _ (alongCorep 0 l _) hK) (@asIso _ _ _ _ (alongCorep 0 l _) hL)
      (NatTrans.ext (funext fun b => SSet.hom_ext fun m => by ext x; rfl))
  let c : Arrow.mk (R.map v ▷ (mapSpace.uliftCorep (op l) ⊗ W)) ≅
      Arrow.mk (W ◁ (R.map v ▷ mapSpace.uliftCorep (op l))) :=
    Arrow.isoMk ((α_ _ _ _).symm ≪≫ β_ _ _) ((α_ _ _ _).symm ≪≫ β_ _ _)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  refine (restrictsTrivially_iff p _).2 fun _ _ i hi => ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (c ≪≫ (tensorLeft W).mapArrow.mapIso d) _).1
      ((restrictsTrivially_iff p _).1 (hp.restrictsTrivially_product hB hv _) i hi)

end HigherFusion.Condensation
