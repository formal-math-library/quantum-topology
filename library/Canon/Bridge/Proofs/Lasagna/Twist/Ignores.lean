/-
Khovanov–Rozansky algebras ignore the framings of cylinders.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.LinkedOvals
import Canon.Bridge.Proofs.Lasagna.Twist.MergeForward
import Canon.Bridge.Proofs.Lasagna.Twist.Reduction
import Canon.Bridge.Proofs.Lasagna.Twist.Signs
import Canon.Bridge.Proofs.Lasagna.Twist.SplitUnion
import Canon.Bridge.Proofs.Lasagna.Twist.UnlinkBase
import Canon.Lemmas.Lasagna.Twist.Winding.Step
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# Twists act by the identity

In a lasagna algebra of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero
cylinders over framed links act by signs, and these signs go forward along diagrams with nonzero
values: to split unions, along segments of fields and along merges, so along crossing changes.
These lead from any link to a trivial one, whose cylinders are turned back by rotations of the
shell.  So every cylinder acts by the identity, whatever its framing.

## Main results

* `Lasagna.Theory.IsKhRTwo.ignoresFraming`: all framings of all cylinders are invisible.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **Twists act by the identity.**  Every cylinder over a framed link of the sphere acts by the
identity on `gl₂` Khovanov–Rozansky homology, whatever its framing. -/
theorem IsKhRTwo.ignoresFraming (hA : A.IsKhRTwo) (K : SphereLink) : A.IgnoresFraming K := by
  have hhalves : ∀ {K H U : SphereLink},
      (∀ x ∈ K.carrier, (x : EuclideanSpace ℝ (Fin 4)) 0 < 0) →
      (∀ x ∈ H.carrier, 0 < (x : EuclideanSpace ℝ (Fin 4)) 0) →
      U.tangents = K.tangents ∪ H.tangents → U.framing = K.framing ∪ H.framing →
      A.IgnoresFraming K → A.IgnoresFraming H → A.IgnoresFraming U :=
    hA.hasUnlinkValues.ignoresFraming_of_hemispheres
  refine A.ignoresFraming_of_crossingChanges hA.actsBySigns hA.exists_space_ne_zero
    (fun _ _ E hT hM => IgnoresFraming.of_evaluate_ne_zero E hT fun _ => hM)
    (fun h hq hK hK' hI => hI.of_isCrossingChange
      (IgnoresFraming.of_isMergeMove hA) hhalves
      A.ignoresFraming_of_isLinkedOvals h hq hK hK')
    (fun _ hK => A.ignoresFraming_of_isFramedBy_unlink ?_ hK) K
  exact fun hq hinj himm hr hH hd ht hf hPK hPH => SphereLink.of_split_union
    (fun hi hm hI => hI.of_isMappedTo hi hm) hhalves hq hinj himm hr hH hd ht hf hPK hPH

end Lasagna.Theory

end
