/-
The values of a boundary theory at curves times the half-interval, when its value at the point
has only the identity as endomorphism.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.HalfIntervalSheet
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArcValues
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerCurve

/-!
# Values at curves

If the value at the point of a boundary theory is a 1-morphism out of a unit of the fully
dualizable part with only the identity as endomorphism, its values at closed curves times the
half-interval are zero.

## Main results

* `HigherFusion.FusEmbedding.not_isNonzeroTwoMorphism_curve`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open FusionFieldTheory.ZeroUniverse (isCompleteNFoldSegal_curry_obj)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
  {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj}
  {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (hf : E.IsPartBoundaryValue Zb f)
include ha hf

/-- **The values at closed curves times the half-interval are zero**, when the value at the point
has only the identity as endomorphism. -/
theorem not_isNonzeroTwoMorphism_curve
    [Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))]
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}
    (hq : IsClosedCell 1 q)
    (hp : IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ¬ IsNonzeroTwoMorphism (C.obj (1 : ℕ))
      ((symmMonoidalFun.evalAt C (op (loopIndex 2 (zeroIndex 1))) p).app (op ⦋0⦌) Zb) := by
  rintro ⟨x, y, f₁, g₁, θ, hθ, η, hη⟩
  obtain ⟨u, hu⟩ := exists_app_eq_evalAt_timesHalfInterval E Zb hq hp
  obtain ⟨a₀, b₀, k, l, θ₀, hθ₀, hzero⟩ :=
    E.exists_isZeroCell_bordValue ha Zb hf (isArcComposite_of_curve hq hp) u
      (congrArg SSet.π₀.mk hu).symm
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := E.isPart.1.2 (1 : ℕ)
  obtain ⟨a', b', ha', hb', k', l', hk, hl, θ₁, rfl, hθ₁⟩ := E.exists_twoHom_lift θ u
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_curry_obj hX ⦋1⦌) ⦋1⦌) _ _).1 hθ).trans
      (congrArg SSet.π₀.mk hu).symm)
  have hzero₁ := hzero.twoHom_congr (E.part_complete.2 (1 : ℕ)) (hθ₀.trans hθ₁.symm)
  have := E.full_twoHomMap hk hl
  let χ := HigherFusion.twoHomMap (E.partι.app (1 : ℕ)) ha' hb' hk hl
  obtain ⟨s, hs⟩ := (hoCat.map χ).map_surjective (X := hoCat.mk θ₁) (Y := hoCat.mk θ₁)
    (hoCat.homMk η)
  refine hη ((FusionFieldTheory.homMk_eq_iff
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x y) f₁ g₁)).1 ?_)
  exact hs.symm.trans ((congrArg (hoCat.map χ).map (hzero₁.eq_of_src s (𝟙 _))).trans
    (((hoCat.map χ).map_id _).trans (hoCat.homMk_idHom _).symm))

end HigherFusion.FusEmbedding

end
