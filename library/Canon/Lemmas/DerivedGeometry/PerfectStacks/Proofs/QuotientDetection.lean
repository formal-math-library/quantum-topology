import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientCovering
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredVanishing

/-!
# Pullback to the atlas of a quotient stack detects zero sheaves

Every point of a quotient stack `X/G` comes from `X` over an étale covering of its algebra.  So a
sheaf on `X/G` is zero when its pullback to `X` is.

## Main results

* `DerivedGeometry.IsQuotientStack.isZero_hoObj_of_isZero_pullback`,
  `DerivedGeometry.IsQuotientStack.isZero_of_isZero_pullback`: detection.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {X Z : Prestack k} {q : X ⟶ Z}

/-- **A sheaf on a quotient stack is zero if its pullback to the atlas is.** -/
theorem IsQuotientStack.isZero_hoObj_of_isZero_pullback (hq : IsQuotientStack k H q)
    (F : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (hF : IsZero (hoObj ((Prestack.underlyingPullback q).app _ F))) : IsZero (hoObj F) := by
  have hT := isEquivalence_toAnimated (k := k)
  have hdet := fun Y : Prestack k => (Prestack.qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Y).2.2
  have hvan := (Prestack.isZero_hoObj_iff_forall_homologyVanishes
    (Prestack.isStableCategory_qcoh X) (hdet X) _).1 hF
  exact (Prestack.isZero_hoObj_iff_forall_homologyVanishes
    (Prestack.isStableCategory_qcoh Z) (hdet Z) F).2 fun y n =>
      Prestack.forall_homologyVanishes_of_covered hT q
        (fun z => let ⟨c, e, he⟩ := hq.exists_covering_point hT z; ⟨c, e, he.2⟩) F
        (fun x a => hvan x n a) y

/-- **Pullback to the atlas of a quotient stack detects zero objects** of the monoidal homotopy
category. -/
theorem IsQuotientStack.isZero_of_isZero_pullback (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hq : IsQuotientStack k H q)
    (M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
    (hM : IsZero ((Prestack.pullbackColourMap hm q).obj M)) : IsZero M := by
  let hQ := Prestack.isSymMonFunctor_pullback hm q
  let LX := underlyingToColours (Prestack.qcohMonoidal hm X)
  let LZ := underlyingToColours (Prestack.qcohMonoidal hm Z)
  have := isEquivalence_underlyingToColours (Prestack.qcohMonoidal hm X)
  have := isEquivalence_underlyingToColours (Prestack.qcohMonoidal hm Z)
  let i := LZ.objObjPreimageIso M
  obtain ⟨F, hF⟩ := Truncated.HomotopyCategory.mk_surjective (LZ.objPreimage M)
  have h : IsZero (LX.obj ((HoCat.functor (underlyingFunctor (C := Prestack.qcohMonoidal hm Z)
      (D := Prestack.qcohMonoidal hm X) hQ)).obj (LZ.objPreimage M))) :=
    (hM.of_iso ((Prestack.pullbackColourMap hm q).mapIso i)).of_iso
      ((underlyingToColoursIso (C := Prestack.qcohMonoidal hm Z)
        (D := Prestack.qcohMonoidal hm X) hQ).app _).symm
  have hP : IsZero (LZ.objPreimage M) := by
    rw [← hF] at h ⊢
    exact hq.isZero_hoObj_of_isZero_pullback F (IsZero.of_full_of_faithful_of_isZero LX _ h)
  exact (IsZero.of_full_of_faithful_of_isZero LZ.inv _
    (hP.of_iso (LZ.asEquivalence.unitIso.app _).symm)).of_iso i.symm

end DerivedGeometry
