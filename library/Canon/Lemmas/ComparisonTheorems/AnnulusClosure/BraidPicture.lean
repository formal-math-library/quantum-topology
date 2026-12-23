/-
The closure of a braid in the skein of the annulus is the closure of its picture.
-/
import Canon.Homfly.AnnulusClosureMap
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Braids
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Closure

/-!
# The closure of a braid is the closure of its picture

The picture of a braid is drawn over a rectangle by the strands of a word in the generators. It is
closed by parallel strands that run once around the annulus from its lower to its upper side. The
class of the resulting link in the skein of the annulus is the closure of the braid.

## Main results

* `Homfly.Annulus.eq_braidClosure_iff`: the closure of a braid by its pictures.
* `Homfly.Annulus.eq_closure_iff`: the closure map of the Hecke algebra by the pictures.
-/

namespace Homfly.Annulus

open Braid ComparisonTheorems.AnnulusClosure

/-- **The closure of a braid is the closure of its picture.** Draw a word of the braid `β` over the
rectangle, move the picture to any isotopic tangle `T`, and join the lower ends of `T` to its upper
ends by parallel strands around the annulus: the class of this link `L` in the skein is the closure
of `β`, whatever word, tangle and link are taken. -/
theorem eq_braidClosure_iff {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ} (β : BraidGroup n)
    (c : ClosedSkein region x v z) : c = braidClosure x v z β ↔
      ∃ (w : List (Fin (n - 1) × Bool)) (T : NTangle n) (L : ClosedLink region),
        BraidGroup.mk n (FreeGroup.mk w) = β ∧
          Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ (restingBraid w) ∧
          IsClosure T L ∧ c = ClosedSkein.mk x v z L := by
  constructor
  · rintro rfl
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    exact ⟨w, restingBraid w, restingLink w, rfl, rfl, isClosure_restingBraid w,
      (mk_restingLink w x v z).symm⟩
  · rintro ⟨w, T, L, rfl, hT, hL, rfl⟩
    rw [← mk_restingLink w x v z]
    exact congrArg (fun q => ClosedSkein.proj region x v z (Finsupp.single q 1))
      (hL.mk_eq hT (isClosure_restingBraid w))

/-- **The closure map joins the lower ends of a tangle to its upper ends around the annulus.** It is
the only linear map on the Hecke algebra that takes the class of a braid, drawn as a tangle `T` of
the rectangle, to the class of every link `L` that closes `T`. -/
theorem eq_closure_iff {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}
    (f : SkeinAlgebra R (↑x⁻¹ : R) z n →ₗ[R] ClosedSkein region x v z) : f = closure x v z n ↔
      ∀ (w : List (Fin (n - 1) × Bool)) (T : NTangle n) (L : ClosedLink region),
        Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ (restingBraid w) → IsClosure T L →
          f (SkeinAlgebra.ofBraid _ z (BraidGroup.mk n (FreeGroup.mk w))) =
            ClosedSkein.mk x v z L := by
  constructor
  · rintro rfl w T L hT hL
    rw [closure_ofBraid]
    exact ((eq_braidClosure_iff x v z _ _).2 ⟨w, T, L, rfl, hT, hL, rfl⟩).symm
  · intro h
    refine (LinearMap.cancel_right
      (g := (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap)
      (RingQuot.mkAlgHom_surjective R _)).1 ?_
    refine MonoidAlgebra.lhom_ext' fun β => LinearMap.ext_ring ?_
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    exact (h w _ _ rfl (isClosure_restingBraid w)).trans
      ((mk_restingLink w x v z).trans (closure_ofBraid x v z _ _).symm)

end Homfly.Annulus
