/-
Morphisms of families over the circle at constant 1-morphisms in both directions.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.FusionFieldTheory.Proofs.Powers.CircleHom
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms
import Canon.FusionFieldTheory.Proofs.Powers.CircleSymmetry
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.FusionFieldTheory.Powers.FixedReverse
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# Different morphisms of families over the circle go both ways

Let the homotopy category of a complete Segal space be a linear category over a field of
characteristic zero with finite-dimensional spaces of regular morphisms, and let morphisms of
families over the circle be detected at the base point. Their values are the morphisms commuting
with the monodromies, so two different ones one way give two different ones back.

## Main results

* `FusionFieldTheory.Powers.isIso_of_arrow_circleLoop`: monodromies are invertible.
* `FusionFieldTheory.Powers.nontrivial_circle_hom_symm`: **the symmetry.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (zeroFunctor exists_bimodule_regular finite_hom)
open CobordismLow.DimensionTwo.DualPart
open TensorCat
open CobordismLow.DimensionOne (evalPower)

noncomputable section

namespace FusionFieldTheory.Powers

universe w v u

variable {W : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  (hW : IsCompleteNFoldSegal W)

include hW in
/-- A monodromy is invertible. -/
theorem isIso_of_arrow_circleLoop {a : (powerSpace circle W).Obj}
    {μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) a)}
    (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice)) : IsIso μ :=
  have : IsIso ((zeroFunctor hW).map μ) := HoPoint.IsPath.isIso
    ⟨_, (constMap_app_zero_apply W.zeroSlice _).symm.trans (congrArg HoArrow.src hμ.symm),
      (constMap_app_zero_apply W.zeroSlice _).symm.trans (congrArg HoArrow.tgt hμ.symm), hμ.symm⟩
  isIso_of_reflects_iso μ (zeroFunctor hW)

variable {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [∀ a b : C, Module.Finite k (a ⟶ b)]

include hW k in
/-- **The symmetry.** Two different morphisms of families over the circle one way give two
different ones back. -/
theorem nontrivial_circle_hom_symm (hWc : IsCompleteNFoldSegal (powerSpace circle W))
    [(hoCat.map (evalPower W circleBase)).Faithful] (T : C ⥤ hoCat W) [T.IsEquivalence]
    (hreg : ∀ {x y : C} (θ : x ⟶ y), ∃ η : y ⟶ x, θ ≫ η ≫ θ = θ)
    (P Q : hoCat (powerSpace circle W)) (h : Nontrivial (P ⟶ Q)) : Nontrivial (Q ⟶ P) := by
  obtain ⟨a, rfl⟩ : ∃ a, P = hoCat.mk a := ⟨P.as, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, Q = hoCat.mk b := ⟨Q.as, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_monodromy hW a
  obtain ⟨ν, hν⟩ := exists_monodromy hW b
  have := isIso_of_arrow_circleLoop hW hμ
  have := isIso_of_arrow_circleLoop hW hν
  obtain ⟨f, g, hne⟩ := h
  obtain ⟨η, η', hne', e, e'⟩ := exists_two_commuting_symm (k := k) T hreg (asIso μ) (asIso ν)
    ⟨_, _, fun c => hne ((hoCat.map (evalPower W circleBase)).map_injective c),
      (exists_map_eq_iff hWc hμ hν _).1 ⟨f, rfl⟩, (exists_map_eq_iff hWc hμ hν _).1 ⟨g, rfl⟩⟩
  obtain ⟨t, rfl⟩ := (exists_map_eq_iff hWc hν hμ η).2 e
  obtain ⟨t', rfl⟩ := (exists_map_eq_iff hWc hν hμ η').2 e'
  exact nontrivial_of_ne t t' fun c => hne' (congrArg _ c)

end FusionFieldTheory.Powers
