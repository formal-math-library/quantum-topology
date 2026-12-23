/-
Knots of genus one have no cosmetic pair of opposite slopes.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.Pair
import Canon.Knot.SeifertGenus
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.KnotFloer.HatCone.GenusOne
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.DehnSurgery.HookGenus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.DehnSurgery.LSpaceTrivial

/-!
# Wang's theorem for opposite slopes

For a knot of genus one every hook but that of zero is a line, and that of zero is not, as the
second moment of the Euler characteristic vanishes and the knot is not the unknot.  So the graded
cones of opposite slopes cannot correspond.

## Main results

* `FarFloer.Cosmetic.false_of_seifertGenus_eq_one_of_opposite`
-/

noncomputable section

open KnotFloer
open Metric (sphere)
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery

namespace FarFloer.Cosmetic

/-- A knot of Seifert genus one is not isotopic to the unknot. -/
theorem not_isotopicB_unknot_of_seifertGenus_eq_one
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.seifertGenus K = 1) : ¬ K.IsotopicB Knot.unknot.toSphere := fun h => by
  have h' : Knot.genus K = 1 := hK
  rw [Knot.genus_eq_of_isotopic_sphere h, Knot.OpenBook.genus_unknot_toSphere] at h'
  omega

/-- **Wang's theorem for opposite slopes.**  The surgeries of slopes `P / q` and `-P / q` on a
knot of genus one are not related by an orientation-preserving homeomorphism.

Route: the cones of both slopes (`FarFloer.Cosmetic.exists_oppositeComplex`), the hooks
beyond the genus (`DehnSurgery.finrank_hatSpace_eq_one_of_genus_le`), the case of lines only
(`DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one`) and the graded comparison
(`KnotFloer.HatCone.false_of_opposite_equiv`). -/
theorem false_of_seifertGenus_eq_one_of_opposite
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}
    (hK : Knot.seifertGenus K = 1) (hT : T.IsZeroFramed) {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : False := by
  obtain ⟨G, C, hC, hcol, hmodel, h0, h1, h2, -, -, π, hequiv⟩ :=
    exists_oppositeComplex hT hP hq hq hM hM' he
  have := C.finite_generator
  have hline : ∀ t : ℤ, t ≠ 0 → Module.finrank (ZMod 2) (HatCone.hatSpace C t) = 1 := fun t ht =>
    DehnSurgery.finrank_hatSpace_eq_one_of_genus_le hmodel hcol hC <| by
      rw [show (Knot.genus K : ℤ) = 1 from congrArg Nat.cast (hK : Knot.genus K = 1)]
      exact Int.one_le_abs ht
  refine HatCone.false_of_opposite_equiv hcol hC h0 h1 h2 hline ?_ hP hq π hequiv
  refine lt_of_le_of_ne (HatCone.one_le_finrank hcol 0) fun h => ?_
  refine not_isotopicB_unknot_of_seifertGenus_eq_one hK
    (DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one hmodel h2 fun t => ?_)
  rcases eq_or_ne t 0 with rfl | ht
  exacts [h.symm, hline t ht]

end FarFloer.Cosmetic

end
