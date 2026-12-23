import Canon.HigherFusion.Condensation.Proofs.Existence.FamilyStep
import Canon.HigherFusion.Condensation.Proofs.Existence.UnderlyingRestriction
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerConstant
import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibre
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentCondensation

/-!
# The family of replacements of the parts of slices

Over a complete, locally condensation complete base the slices are local fibrations, and the
underlying morphisms into a local fibration out of an inner constant source are complete and
condensation complete. The parts of the slices of a space over a set of its components, pushed
along a map to the base, have local replacements into which composition before is an equivalence
of underlying morphisms.

## Main results

* `HigherFusion.Condensation.isLocalFibration_sliceProj`,
  `HigherFusion.Condensation.isLocalFibration_withSlices`
* `HigherFusion.Condensation.IsLocalFibration.isCompleteNFoldSegal_underlyingMaps`,
  `HigherFusion.Condensation.IsLocalFibration.isCondensationComplete_underlyingMaps`
* `HigherFusion.Condensation.exists_replacementFamily`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}

section Local

variable (hB : IsCompleteNFoldSegal (n := n + 1) B) (fB : IsInjectivelyFibrant B)

include hB fB

/-- The slices of a complete, locally condensation complete space are local fibrations. -/
theorem isLocalFibration_sliceProj (hBl : IsLocallyCondensationComplete (n := n) B)
    (y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) : IsLocalFibration (sliceProj B y) :=
  ⟨isRightFibration_sliceProj B y fB hB.1.1, fun _ => isCompleteNFoldSegal_sliceFibre fB hB,
    fun _ => isCondensationComplete_sliceFibre fB hB hBl⟩

/-- The slices and a family of local fibrations are local fibrations. -/
theorem isLocalFibration_withSlices (hBl : IsLocallyCondensationComplete (n := n) B) {J : Type u}
    {Q : J → Over B} (hQ : ∀ j, IsLocalFibration (Q j).hom) :
    ∀ i, IsLocalFibration (withSlices B Q i).hom :=
  Sum.rec (fun y => isLocalFibration_sliceProj hB fB hBl y) hQ

namespace IsLocalFibration

variable {x y : Over B}

/-- A local fibration over a complete base has an uple Segal space as its source. -/
theorem isNUpleSegal (hy : IsLocalFibration y.hom) : IsNUpleSegal (n := n + 1) y.left :=
  hy.isRightFibration.isNUpleSegal_source fB (Bridge.canon_isCompleteNFoldSegalSpace hB)
    fun z => Bridge.canon_isCompleteNFoldSegalSpace (hy.isCompleteNFoldSegal_fibre z)

/-- A local fibration over a complete base has an inner constant source. -/
theorem isInnerConstant (hy : IsLocalFibration y.hom) : IsInnerConstant y.left :=
  hy.isRightFibration.isInnerConstant_source fB (Bridge.canon_isCompleteNFoldSegalSpace hB)
    fun z => Bridge.canon_isCompleteNFoldSegalSpace (hy.isCompleteNFoldSegal_fibre z)

/-- The underlying morphisms into a local fibration are complete. -/
theorem isCompleteNFoldSegal_underlyingMaps (hy : IsLocalFibration y.hom) :
    IsCompleteNFoldSegal ((underlyingSegal n).obj (mapsAlongLevels x y)) :=
  isCompleteNFoldSegal_underlyingSegal_mapsAlongLevels fB hB hy.isRightFibration
    hy.isCompleteNFoldSegal_fibre

/-- The underlying morphisms out of an inner constant source into a local fibration are
condensation complete, given the restriction equivalences below `n`. -/
theorem isCondensationComplete_underlyingMaps
    (hU : ∀ m, m < n → RestrictionEquivalence.{u} m) (hx : IsInnerConstant x.left)
    (hy : IsLocalFibration y.hom) :
    IsCondensationComplete ((underlyingSegal n).obj (mapsAlongLevels x y)) :=
  isCondensationComplete_underlyingSegal_mapsAlongLevels fB hB hy.isRightFibration hx
    hy.isCompleteNFoldSegal_fibre hy.isCondensationComplete_fibre
    fun _ hf => isInvertedByComplete_of_isSuspendedMonadInclusion hf hU

end IsLocalFibration

end Local

/-- An inner constant source over a complete base maps by a monomorphism to a local fibration so
that composition before with it is an equivalence of underlying morphisms into every local
fibration. -/
theorem exists_replacementOver (hU : ∀ m, m < n → RestrictionEquivalence.{u} m)
    (hB : IsCompleteNFoldSegal (n := n + 1) B) (fB : IsInjectivelyFibrant B) (x : Over B)
    (hx : IsInnerConstant x.left) :
    ∃ (Q : Over B) (η : x ⟶ Q), IsLocalFibration Q.hom ∧ Mono η.left ∧
      ∀ y : Over B, IsLocalFibration y.hom → ∀ k, HigherCat.IsWeakEquivalence
        (((underlyingSegal n).map (mapsAlongLevels.precomp η y)).app k) := by
  obtain ⟨Z, η, q, w, hm, hq, hr⟩ := exists_replacement hU fB x.hom
  have hz : IsInnerConstant (Over.mk q).left :=
    IsLocalFibration.isInnerConstant (y := Over.mk q) hB fB hq
  obtain ⟨e, he⟩ : ∃ e : x ⟶ Over.mk q, e.left = η := ⟨Over.homMk η w, rfl⟩
  subst he
  exact ⟨Over.mk q, e, hq, hm, fun y hy k =>
    isWeakEquivalence_underlyingSegal_precomp hU fB hB e hx hz (fun p hp => hr p hp) y hy k⟩

/-- **The family of replacements.** The parts of the slices over a set of components, pushed
along a map to the base, map by monomorphisms to local fibrations so that composition before with
these maps is an equivalence of underlying morphisms into every local fibration. -/
theorem exists_replacementFamily (hU : ∀ m, m < n → RestrictionEquivalence.{u} m)
    {T : NUpleSimplicialSpace.{u} (n + 1)} (hT : IsCompleteNFoldSegal T)
    (fT : IsInjectivelyFibrant T) {B : NUpleSimplicialSpace.{u} (n + 1)}
    (hB : IsCompleteNFoldSegal B) (fB : IsInjectivelyFibrant B)
    (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))) (F : fullSub T S ⟶ B) :
    ∃ (Q : T.Obj → Over (B : MultiSimplicialSpace.{u} (n + 1)))
      (η : ∀ t, (Over.map F).obj (part S (sliceOver T t)) ⟶ Q t),
      (∀ t, IsLocalFibration (Q t).hom) ∧ (∀ t, Mono (η t).left) ∧
        ∀ t (y : Over (B : MultiSimplicialSpace.{u} (n + 1))), IsLocalFibration y.hom → ∀ k,
          HigherCat.IsWeakEquivalence
            (((underlyingSegal n).map (mapsAlongLevels.precomp (η t) y)).app k) := by
  choose Q η hQ hm hw using fun t => exists_replacementOver hU hB fB
    ((Over.map F).obj (part S (sliceOver T t))) (isInnerConstant_part_slice fT hT.1 S t)
  exact ⟨Q, η, hQ, hm, hw⟩

end HigherFusion.Condensation
