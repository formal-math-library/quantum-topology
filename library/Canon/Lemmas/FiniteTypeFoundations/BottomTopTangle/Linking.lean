/-
The linking matrices of the unknotted bottom tangles.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.LinkingClasses

/-!
# The linking matrices of the unknotted bottom tangles

In the exterior of the unknotted bottom component with framing `n` the longitude is `n` times the
meridian, whose class has infinite order.

## Main results

* `FiniteTypeFoundations.twistedBottomTangle_longitude`: the longitude is `n` meridians.
* `FiniteTypeFoundations.twistedBottomTangle_smul_meridian`: the meridian has infinite order.
* `FiniteTypeFoundations.twistedBottomTangle_isLinkingMatrix_iff`: the linking matrix is `n`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable (n : ℤ)

/-- In the exterior of the unknotted component with framing `n` the longitude is `n` meridians. -/
theorem twistedBottomTangle_longitude :
    (twistedBottomTangle n).exteriorClass ((twistedBottomTangle n).longitude theArc) =
      n • (twistedBottomTangle n).exteriorClass ((twistedBottomTangle n).meridian theArc) :=
  twistedBottomTangle_longitude_class n

/-- The meridian of the unknotted component has infinite order. -/
theorem twistedBottomTangle_smul_meridian {j : ℤ}
    (hj : j • (twistedBottomTangle n).exteriorClass
      ((twistedBottomTangle n).meridian theArc) = 0) : j = 0 :=
  twistedBottomTangle_smul_meridian_class n hj

/-- The unknotted component with framing `n` has the linking matrix `n` only. -/
theorem twistedBottomTangle_isLinkingMatrix_iff
    (L : Matrix (ArcIndex 0 1) (ArcIndex 0 1) ℤ) :
    (twistedBottomTangle n).IsLinkingMatrix L ↔ L theArc theArc = n := by
  have hsum : ∑ a, L a theArc • (twistedBottomTangle n).exteriorClass
      ((twistedBottomTangle n).meridian a) =
      L theArc theArc • (twistedBottomTangle n).exteriorClass
        ((twistedBottomTangle n).meridian theArc) :=
    Finset.sum_eq_single_of_mem theArc (Finset.mem_univ _)
      fun a _ h => absurd (eq_theArc a) h
  constructor
  · intro h
    have h' := (h theArc).symm
    rw [hsum, twistedBottomTangle_longitude, ← sub_eq_zero] at h'
    exact sub_eq_zero.1 (twistedBottomTangle_smul_meridian n
      (((sub_zsmul _ _ _).trans (sub_eq_add_neg _ _).symm).trans h'))
  · intro h b
    obtain rfl := eq_theArc b
    rw [hsum, h, twistedBottomTangle_longitude]

end FiniteTypeFoundations
