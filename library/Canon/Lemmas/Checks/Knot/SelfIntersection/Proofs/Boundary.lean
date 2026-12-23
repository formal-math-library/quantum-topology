/-
The boundary Euler number of a spanning surface as the self-intersection number of a closed surface.
-/
import Canon.Knot.GordonLitherland.Proofs.EulerNumber
import Canon.Lemmas.Checks.Knot.SelfIntersection.ClosedSurface
import Canon.Lemmas.GordonLitherland.SignatureGlue

/-!
# Boundary Euler numbers as self-intersection numbers

Push the interior of a spanning surface of an oriented link into the 4-ball and cap it off with a
Seifert surface of the link.  The algebraic self-intersection number of this closed surface is minus
the linking number of the link with its push-off into the spanning surface.

## Main results

* `Checks.SelfIntersection.isEulerNumber_iff_isBoundaryEulerNumber`: the Euler number in the 4-ball
  is the one read off on the boundary.
* `Checks.SelfIntersection.isBoundaryEulerNumber_iff_selfIntersectionNumber`: it is the
  self-intersection number of the closed surface.
-/

open Filter Knot Set
open scoped ContDiff Manifold Topology

namespace Checks.SelfIntersection

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F S : Set (EuclideanSpace ℝ (Fin 3))} {F' : Set (EuclideanSpace ℝ (Fin 4))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The Euler number of a pushed-in spanning surface is the one read off on the boundary. -/
theorem isEulerNumber_iff_isBoundaryEulerNumber (hn : 0 < n) (hF : L.IsSpanningSurface F)
    (hF' : L.IsPushedIn F F') (e : ℤ) : L.IsEulerNumber F' e ↔ L.IsBoundaryEulerNumber F e := by
  obtain ⟨m, hm, -, -, h⟩ :=
    eulerNumber_eq_neg_half_linkingNumber_doublePushOff_proved hn L F hF
  obtain ⟨⟨a, ha⟩, h⟩ := h F' hF'
  obtain ⟨b, hb, hu⟩ := GordonLitherland.exists_isBoundaryEulerNumber hF
  have hb2 := GordonLitherland.two_mul_boundaryEulerNumber hF hm hb
  have hab : a = b := by linarith [h a ha]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rwa [show e = b by linarith [h e he]]
  · rwa [hu e he, ← hab]

/-- The oriented Euler number of a spanning surface, read off on the boundary, equals the
self-intersection number, counted algebraically, of the closed surface inside the 4-ball that
consists of the pushed-in surface and a Seifert surface of the link. -/
theorem isBoundaryEulerNumber_iff_selfIntersectionNumber (hn : 0 < n) (hF : L.IsSpanningSurface F)
    (hF' : L.IsPushedIn F F') (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hC : C = F' ∪ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' S) (e : ℤ) :
    L.IsBoundaryEulerNumber F e ↔
      ∃ (w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (Z : Finset (EuclideanSpace ℝ (Fin 4))) (k : EuclideanSpace ℝ (Fin 4) → ℤ),
        ContDiff ℝ ∞ w ∧ (∀ p ∈ C, w p ∈ Submodule.span ℝ (tangentConeAt ℝ C p) → p ∈ Z) ∧
          (∀ p ∈ Z, w p = 0) ∧
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), C ∩ (fun q => q + ε • w q) '' C = Z ∧
            ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex C (fun q => q + ε • w q) p (k p)) ∧
          e = ∑ p ∈ Z, k p :=
  (isEulerNumber_iff_isBoundaryEulerNumber hn hF hF' e).symm.trans
    (isEulerNumber_iff_selfIntersectionNumber hF hF' hS hC e)

end Checks.SelfIntersection
