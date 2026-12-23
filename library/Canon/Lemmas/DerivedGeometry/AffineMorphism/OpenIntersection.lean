import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Intersections of affine opens

If the slices under the vertices are affine over an infinity-category, as for a prestack with
affine diagonal, then a sieve with a strongly initial vertex is affine over it, and the
intersection of two such sieves has a strongly initial vertex again.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `DerivedGeometry.isAffineMorphism_fullSubcomplex_ι`: affine opens are affine over the prestack.
* `DerivedGeometry.exists_isStronglyInitial_inter`: intersections of affine opens are affine.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {Y : SSet.{u}}

/-- The intersection of two full subsets is their fibre product. -/
theorem isPullback_fullSubcomplex_inter (P Q : Set (Y _⦋0⦌)) :
    IsPullback (Subcomplex.homOfLE (show InfinityCat.fullSubcomplex Y (P ∩ Q) ≤
        InfinityCat.fullSubcomplex Y Q from fun _ _ hx w => (hx w).2))
      (Subcomplex.homOfLE (show InfinityCat.fullSubcomplex Y (P ∩ Q) ≤
        InfinityCat.fullSubcomplex Y P from fun _ _ hx w => (hx w).1))
      (InfinityCat.fullSubcomplex Y Q).ι (InfinityCat.fullSubcomplex Y P).ι :=
  IsPullback.of_forall_isPullback_app fun d => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ h => Subtype.ext (congrArg Subtype.val h.1 :),
      fun x y h => ⟨⟨x.1, fun w => ⟨by
        have := y.2 w
        rwa [show y.1 = x.1 from h.symm] at this, x.2 w⟩⟩, rfl, Subtype.ext h⟩⟩

variable [Quasicategory Y]
  (hforget : ∀ y : Y _⦋0⦌, IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)))
  {P : Set (Y _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
  {c : (InfinityCat.fullSubcomplex Y P : SSet.{u}) _⦋0⦌} (hc : IsStronglyInitial c)

include hforget hP hc

/-- A sieve with a strongly initial vertex is affine over an infinity-category with affine
slices. -/
theorem isAffineMorphism_fullSubcomplex_ι :
    IsAffineMorphism (InfinityCat.fullSubcomplex Y P).ι := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs]
  refine (exists_isStronglyInitial_iff_of_iso (pullbackSymmetry _ _)).2
    ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι P hP) hc _).2 ?_)
  exact isAffineMorphism_iff_forall_underObjects.1 (hforget y) _

/-- **Intersections of affine opens are affine.** -/
theorem exists_isStronglyInitial_inter {Q : Set (Y _⦋0⦌)}
    (hQ : ∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q)
    {d : (InfinityCat.fullSubcomplex Y Q : SSet.{u}) _⦋0⦌} (hd : IsStronglyInitial d) :
    ∃ e : (InfinityCat.fullSubcomplex Y (P ∩ Q) : SSet.{u}) _⦋0⦌, IsStronglyInitial e :=
  (exists_isStronglyInitial_iff_of_iso (isPullback_fullSubcomplex_inter P Q).isoPullback).2
    ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι Q hQ) hd _).2
      (isAffineMorphism_iff_forall_underObjects.1
        (isAffineMorphism_fullSubcomplex_ι hforget hP hc) _))

end DerivedGeometry

end
