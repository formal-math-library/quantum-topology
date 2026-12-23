/-
The comparison of foam homology with Khovanov homology is natural.
-/
import Canon.Bridge.Proofs.KhRTwo.CircleSteps
import Canon.Bridge.Proofs.KhRTwo.ReidemeisterSteps
import Canon.Bridge.Proofs.KhRTwo.SaddleSteps

/-!
# Naturality of the comparison

Along every cobordism between drawn links there is a map of movies that agrees with the value of the
mirror image of the cobordism in Bar-Natan's theory: this passes along isotopies and stacks, and
holds of the elementary pieces.

## Main results

* `KhRTwo.hasAgreeingMap`: **the comparison is natural**.
-/

noncomputable section

open FloerLinks.MovieExist FoamCat

namespace KhRTwo

/-- **The comparison is natural.**  Along every cobordism between drawn links there is a map of
movies that agrees. -/
theorem hasAgreeingMap {X Y : DrawnLink} (S : Knot.LinkCobordism X.link Y.link) :
    HasAgreeingMap S := by
  refine isStackClosed_hasAgreeingMap.holds FloerLinks.Picture.hasDrawnSlices
    holdsOnProducts_hasAgreeingMap (fun K => ?_) S
  cases K
  exacts [hasAgreeingSteps_isotopy, hasAgreeingSteps_reidemeister, hasAgreeingSteps_birth,
    hasAgreeingSteps_death, hasAgreeingSteps_saddle]

end KhRTwo

end
