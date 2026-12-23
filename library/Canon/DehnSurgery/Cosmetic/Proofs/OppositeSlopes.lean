/-
Purely cosmetic slopes with one numerator have opposite denominators.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.FiniteSlopes
import Canon.DehnSurgery.Cosmetic.Proofs.LineTrivial
import Canon.DehnSurgery.Cosmetic.Proofs.Mirror
import Canon.DehnSurgery.Cosmetic.Proofs.Pair
import Canon.Lemmas.KnotFloer.HatCone.HatRank
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surgery.UnknotCharacterisation.Proofs.Mirror

/-!
# Opposite slopes

Equal ranks of the hat groups and `Δ''(1) = 0` exclude an infinite slope and two slopes of one
sign on a non-trivial knot, and make two slopes of opposite signs opposite.

## Main results

* `FarFloer.Cosmetic.exists_same_numerator`
* `FarFloer.Cosmetic.eq_neg_of_homeomorphPreserves`
-/

noncomputable section

open KnotFloer
open scoped Manifold ContDiff
open Metric (sphere)
open FurtherProofs.RationalSurgery

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **One numerator.**  Two different slopes on a non-trivial knot whose surgeries are related by
an orientation-preserving homeomorphism are finite and non-zero, and the second can be written
with the numerator of the first; the denominators then differ. -/
theorem exists_same_numerator (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hT : T.IsZeroFramed)
    {p q p' q' : ℤ} (hne : p * q' ≠ p' * q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    p ≠ 0 ∧ q ≠ 0 ∧ q' ≠ 0 ∧ ∃ r : ℤ, r ≠ 0 ∧ r ≠ q ∧ (p' : ℚ) / q' = (p : ℚ) / r ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
        (fun _ => r) oM' := by
  refine (same_numerator_or_lineComplex hT hne hM hM' he).resolve_right ?_
  rintro ⟨G, C, hC | hC, h2, hline⟩
  · exact hK (isotopicB_unknot_of_finrank_hatSpace_eq_one hC h2 hline)
  · exact hK (Knot.isotopicB_unknot_mapDiffeo_reflect_iff.1
      (isotopicB_unknot_of_finrank_hatSpace_eq_one hC h2 hline))

/-- **Two positive slopes with one numerator** give no orientation-preserving homeomorphism on a
non-trivial knot. -/
theorem false_of_positive_slopes (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hT : T.IsZeroFramed)
    {p q r : ℤ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : False := by
  obtain ⟨G, C, hC, hmodel, hcol, -, -, h2, π, hπ⟩ :=
    exists_pairComplex hT hp.ne' hp.ne' hq hr hM hM' he
  exact hK (isotopicB_unknot_of_finrank_hatSpace_eq_one hmodel
    (h2 fun h => hne (mul_left_cancel₀ hp.ne' h).symm)
    (HatCone.finrank_hatSpace_eq_one_of_same_numerator hcol hC hp hq hr hne π hπ))

/-- **The denominators have opposite signs.** -/
theorem mul_neg_of_homeomorphPreserves (hK : ¬ K.IsotopicB Knot.unknot.toSphere)
    (hT : T.IsZeroFramed) {p q r : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hne : q ≠ r)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : q * r < 0 := by
  wlog hqpos : 0 < q generalizing p q r
  · rw [← neg_mul_neg]
    exact this (p := -p) (q := -q) (r := -r) (by omega) (by omega) (by omega) (by omega)
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩)
      (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega)
  rcases lt_or_gt_of_ne hr with hr' | hr'
  · exact mul_neg_of_pos_of_neg hqpos hr'
  exfalso
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · obtain ⟨Φ, hΦ, hK', hT'⟩ := exists_mirror hK hT
    exact false_of_positive_slopes hK' hT' (neg_pos.2 hp') hqpos hr' hne (hM.mapDiffeo_conj hΦ)
      (hM'.mapDiffeo_conj hΦ) he.neg_neg
  · exact false_of_positive_slopes hK hT hp' hqpos hr' hne hM hM' he

/-- **Slopes `P / a` and `-P / b`** with an orientation-preserving homeomorphism on a non-trivial
knot have `a = b`. -/
theorem eq_of_opposite_slopes (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hT : T.IsZeroFramed)
    {P a b : ℕ} (hP : 1 ≤ P) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (a : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (b : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : a = b := by
  obtain ⟨G, C, hC, hcol, hmodel, -, -, h2, hV, h0, π, hπ⟩ :=
    exists_oppositeComplex hT hP ha hb hM hM' he
  rcases HatCone.eq_or_finrank_hatSpace_eq_one_of_opposite hcol hC hV h0
      (P := (P : ℤ)) (q := (a : ℤ)) (q' := (b : ℤ)) (by omega) (by omega) (by omega)
      ((finCongr (by simp)).trans (π.trans (finCongr (by simp))))
      (fun i => hπ (finCongr (by simp) i)) with h | h
  · exact_mod_cast h
  · exact absurd (isotopicB_unknot_of_finrank_hatSpace_eq_one hmodel h2 h) hK

/-- **The denominators are opposite.**  Two different slopes `p / q`, `p / r` on a non-trivial
knot whose surgeries are related by an orientation-preserving homeomorphism have `r = -q`. -/
theorem eq_neg_of_homeomorphPreserves (hK : ¬ K.IsotopicB Knot.unknot.toSphere)
    (hT : T.IsZeroFramed) {p q r : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hne : q ≠ r)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : r = -q := by
  have hqr := mul_neg_of_homeomorphPreserves hK hT hp hq hr hne hM hM' he
  wlog hpos : 0 < p generalizing p q r
  · have := this (p := -p) (q := -q) (r := -r) (by omega) (by omega) (by omega) (by omega)
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩)
      (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by rwa [neg_mul_neg]) (by omega)
    omega
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = P := ⟨p.toNat, by omega⟩
  rcases mul_neg_iff.1 hqr with ⟨hq', hr'⟩ | ⟨hq', hr'⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = a := ⟨q.toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, r = -(b : ℤ) := ⟨(-r).toNat, by omega⟩
    have := eq_of_opposite_slopes hK hT (P := P) (a := a) (b := b) (by omega) (by omega) (by omega)
      hM (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩) he
    omega
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = -(a : ℤ) := ⟨(-q).toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, r = b := ⟨r.toNat, by omega⟩
    have := eq_of_opposite_slopes hK hT (P := P) (a := b) (b := a) (by omega) (by omega) (by omega)
      hM' (hM.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩)
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)
    omega

end FarFloer.Cosmetic

end
