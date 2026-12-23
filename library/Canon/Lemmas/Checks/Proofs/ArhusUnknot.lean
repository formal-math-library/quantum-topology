/-
The prenormalised Århus integral of a framed link, and its value on the framed unknots.
-/
import Canon.Aarhus.Proofs.Assembly.Invariance
import Canon.Aarhus.Proofs.ReducedClosure

/-!
# The prenormalised Århus integral of links

All Morse string links that close to a framed link with invertible linking matrix have the same
prenormalised integral, which is therefore one of the link. On the unknots with a framing that is
not zero it is the series used in the normalisation.
-/

open scoped Manifold

namespace Checks.ArhusUnknot

open Aarhus Jacobi

/-- **The prenormalised integral belongs to the link.** Two Morse string links that close to one
framed link with invertible linking matrix have the same prenormalised integral. -/
theorem preIntegral_eq_of_closesTo {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T T' : TangleB m 0}
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) (hT' : T'.IsMorse) (hTL' : T'.ClosesTo L.toLink) :
    preIntegral T L = preIntegral T' L :=
  (((isUnit_unknotIntegral 1).ringInverse.pow _).mul
    ((isUnit_unknotIntegral (-1)).ringInverse.pow _)).mul_left_cancel
      (integral_eq_of_closesTo isReducedClosure_of_closesTo hdet hT hTL hT' hTL')

/-- The linking matrix of a framed knot has its framing as the only entry. -/
theorem matrixOf_knot (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    matrixOf L = Matrix.of fun _ _ => (L.framing 0 : ℂ) := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [matrixOf, Knot.IntFramedLink.toSphere]

/-- **The value on the framed unknots.** Every Morse string link that closes to an unknot whose
framing is not zero has the prenormalised integral `Aarhus.unknotIntegral` of this framing. -/
theorem preIntegral_eq_unknotIntegral {T : TangleB 1 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsotopicB Knot.unknot) (h0 : L.framing 0 ≠ 0) (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) : preIntegral T L = unknotIntegral (L.framing 0) := by
  have hf : L.framing = fun _ => L.framing 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have h := preIntegral_eq_of_closesTo (L := LMO.omega.unknot (L.framing 0)) (T := T)
    (T' := straightStrand) (by simpa [Knot.IntFramedLink.toSphere, LMO.omega.unknot] using h0) hT
    (closesTo_of_isotopicB hTL (hL.trans Kontsevich.Invariance.unknot_isotopic_hump))
    straightStrand_isMorse straightStrand_closesTo
  rw [preIntegral, matrixOf_knot] at h ⊢
  rw [hf]
  exact h.trans (by rw [preIntegral, matrixOf_knot]; rfl)

end Checks.ArhusUnknot
