/-
Lens space surgeries for the pairs of the Berge list.
-/
import Canon.Knot.DoublyPrimitive.Proofs.Recognition
import Canon.Lemmas.FloerLinks.Greene.Fibre.Family
import Canon.Lemmas.FloerLinks.Greene.ListCases
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Family
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Family

/-!
# The list is realised by doubly primitive knots

A knot on a surface of genus two with the facts of `IsSurfaceKnot` has a lens space surgery, and
the braids, the two fibres of genus one and the two sporadic families give such knots.  So for
every pair `(p, k)` of the Berge list some doubly primitive knot has a `p`-surgery which is a lens
space in which the dual knot has a class agreeing with `± k^{± 1}`.

## Main results

* `FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter`: the list.
-/

open Metric Set
open scoped Manifold ContDiff

namespace FloerLinks.Greene

open SolidTorusBraid Fibre Manifold3.TunnelOne

open Knot.SphereTunnel (S3)

variable {p : ℕ} {k : ℤ}

/-- **The list is realised** by doubly primitive knots. -/
theorem exists_isLensRealised_of_isBergeParameter
    (hp : 2 ≤ p) (h : _root_.Greene.IsBergeParameter p k) :
    ∃ k' : ℤ, IsLensRealised p k' ∧ ((p : ℤ) ∣ k' - k ∨ (p : ℤ) ∣ k' + k ∨
      (p : ℤ) ∣ k' * k - 1 ∨ (p : ℤ) ∣ k' * k + 1) := by
  obtain ⟨w, ⟨H₁, H₂, c, w', hw', hc⟩, hw⟩ := exists_class_of_isBergeParameter
    (R := fun p w => ∃ (H₁ H₂ : Set S3) (c : Knot.Link (𝓡 3) S3 1) (w' : ℤ),
      w'.natAbs = w.natAbs ∧ IsSurfaceKnot H₁ H₂ c p w')
    (fun w a n p hd _ hs => by
      obtain ⟨c, hc⟩ := exists_isSurfaceKnot_of_isBraidData hd hs
      exact ⟨sideOne, sideTwo, c, w, by simp, hc⟩)
    (fun e he => by
      obtain ⟨A, B, C, D, h1, h2, h3⟩ := exists_fibre_family e he
      refine ⟨A, B, C, D, h1, h2, fun v w p hvw _ hp => ?_⟩
      obtain ⟨c, hc⟩ := h3 v w p hvw hp
      exact ⟨_, _, c, _, rfl, hc⟩)
    (fun j p _ hp => by
      obtain ⟨c, hc⟩ := Sporadic.exists_isSurfaceKnot_sporadicIX j hp
      exact ⟨_, _, c, _, Int.natAbs_neg _, hc⟩)
    (fun j p _ hp => by
      obtain ⟨c, hc⟩ := Sporadic.exists_isSurfaceKnot_sporadicX j hp
      exact ⟨_, _, c, _, Int.natAbs_neg _, hc⟩) hp h
  obtain ⟨k', hk', hr⟩ := hc.exists_isLensRealised hp
  refine ⟨k', hr, dvd_class_of_inverse ?_ hw⟩
  rcases Int.natAbs_eq_natAbs_iff.1 hw' with rfl | rfl
  · exact hk'
  · rw [← dvd_neg, or_comm, ← dvd_neg]
    rwa [show -(k' * w + 1) = k' * -w - 1 by ring, show -(k' * w - 1) = k' * -w + 1 by ring]

end FloerLinks.Greene
