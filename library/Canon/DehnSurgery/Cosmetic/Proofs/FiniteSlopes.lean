/-
The slopes of a purely cosmetic pair are finite, with one numerator, or the knot has trivial hooks.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.SphereSlope
import Canon.Lemmas.DehnSurgery.SameOrder
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.ClaspCurve
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# Finite slopes

If one of two surgeries related by an orientation-preserving homeomorphism is that of slope `∞`,
the other is the oriented sphere, so on the knot or its mirror every hook is a line and
`Δ''(1) = 0`.  Otherwise the first homology makes the two slopes finite and non-zero, with one
numerator up to sign.  Detection of the genus is not used.

## Main results

* `FarFloer.Cosmetic.exists_lineComplex_of_infinite_slope`
* `FarFloer.Cosmetic.same_numerator_or_lineComplex`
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

/-- If the surgeries of slope `∞` and `1 / n`, `n > 0`, are related by an orientation-preserving
homeomorphism, every hook of the knot is a line and its second moment vanishes. -/
theorem exists_lineComplex_of_infinite_slope_pos (hT : T.IsZeroFramed) {n : ℤ} (hn : 0 < n)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => 0) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => n) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∃ (G : Type) (C : KnotComplex G),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      PlusCone.eulerMoment C 2 = 0 ∧
      ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1 := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hM'.2.1
    (p := fun _ => 1) (q := fun _ => n) fun _ => isCoprime_one_left
  obtain ⟨φ, hφ⟩ := hN.exists_diffeomorph hM'
  obtain ⟨g, hg⟩ := Knot.diffeomorphic_of_surgery_homeomorphPreserves hM' hM
    (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)
  obtain ⟨ψ, hψ⟩ := hM.exists_diffeomorph
    (Manifold3.isOrientedDehnSurgery_one_zero _ T hM.2.1)
  obtain ⟨G, C, hmodel, -, h2, hline⟩ := exists_lineComplex_of_sphere_slope hT hn hN
    ⟨(φ.trans g).trans ψ, (hφ.diffeomorph_trans hg).diffeomorph_trans hψ⟩
  exact ⟨G, C, hmodel, h2, hline⟩

/-- If a surgery of slope `∞` and one of finite slope are related by an orientation-preserving
homeomorphism, every hook of the knot or of its mirror is a line, and the second moment
vanishes. -/
theorem exists_lineComplex_of_infinite_slope (hT : T.IsZeroFramed) {p p' n : ℤ} (hn : n ≠ 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => 0) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => n) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∃ (G : Type) (C : KnotComplex G),
      (GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∨
        GridConcordance.IsHatKnotComplex (K.mapDiffeo Braid.reflectDiffeomorph)
          (SurgeryFormula.knotColumn C)) ∧
      PlusCone.eulerMoment C 2 = 0 ∧
      ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1 := by
  have hp : p = 1 ∨ p = -1 := by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := id hM
    refine Int.isUnit_iff.1 (isCoprime_zero_right.1 ?_)
    exact ⟨s 0, -r 0, by linear_combination hdet 0⟩
  have hp' : p' = 1 ∨ p' = -1 := by
    have := hM.natAbs_eq_of_homeomorph hM' hT e
    omega
  have h1 : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => 0) oM := by
    rcases hp with rfl | rfl
    exacts [hM, hM.neg_coefficients fun _ => Or.inr ⟨rfl, neg_zero.symm⟩]
  obtain ⟨m, hm, h1'⟩ : ∃ m : ℤ, m ≠ 0 ∧ Manifold3.IsOrientedDehnSurgery
      (Manifold.sphereOrientation 3) T (fun _ => 1) (fun _ => m) oM' := by
    rcases hp' with rfl | rfl
    exacts [⟨n, hn, hM'⟩,
      ⟨-n, neg_ne_zero.2 hn, hM'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩⟩]
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨G, C, hC, h2⟩ := exists_lineComplex_of_infinite_slope_pos
      (K := K.mapDiffeo Braid.reflectDiffeomorph)
      ((Knot.Tube.isZeroFramed_conj_iff _).2 ((T.isZeroFramed_mapDiffeo_iff _).2 hT))
      (n := -m) (by omega)
      ((h1.mapDiffeo_conj Braid.reflectDiffeomorph_reverses).neg_coefficients fun _ =>
        Or.inr ⟨(neg_neg _).symm, neg_zero.symm⟩)
      ((h1'.mapDiffeo_conj Braid.reflectDiffeomorph_reverses).neg_coefficients fun _ =>
        Or.inr ⟨(neg_neg _).symm, rfl⟩) he.neg_neg
    exact ⟨G, C, Or.inr hC, h2⟩
  · obtain ⟨G, C, hC, h2⟩ := exists_lineComplex_of_infinite_slope_pos hT hpos h1 h1' he
    exact ⟨G, C, Or.inl hC, h2⟩

/-- For two different slopes whose surgeries are related by an orientation-preserving
homeomorphism, either every hook of the knot or of its mirror is a line and the second moment
vanishes, or both slopes are finite and non-zero and the second can be written with the
numerator of the first; the denominators then differ. -/
theorem same_numerator_or_lineComplex (hT : T.IsZeroFramed)
    {p q p' q' : ℤ} (hne : p * q' ≠ p' * q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    (p ≠ 0 ∧ q ≠ 0 ∧ q' ≠ 0 ∧ ∃ r : ℤ, r ≠ 0 ∧ r ≠ q ∧ (p' : ℚ) / q' = (p : ℚ) / r ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
        (fun _ => r) oM') ∨
    ∃ (G : Type) (C : KnotComplex G),
      (GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∨
        GridConcordance.IsHatKnotComplex (K.mapDiffeo Braid.reflectDiffeomorph)
          (SurgeryFormula.knotColumn C)) ∧
      PlusCone.eulerMoment C 2 = 0 ∧
      ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1 := by
  by_cases hq : q = 0
  · subst hq
    exact Or.inr (exists_lineComplex_of_infinite_slope hT (fun h => hne (by simp [h])) hM hM' he)
  by_cases hq' : q' = 0
  · subst hq'
    exact Or.inr (exists_lineComplex_of_infinite_slope hT hq hM' hM
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint))
  left
  have habs : p.natAbs = p'.natAbs := hM.natAbs_eq_of_homeomorph hM' hT e
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne (by simp [Int.natAbs_eq_zero.1 (habs.symm.trans Int.natAbs_zero)])
  refine ⟨hp, hq, hq', ?_⟩
  rcases Int.natAbs_eq_natAbs_iff.1 habs.symm with rfl | rfl
  · exact ⟨q', hq', fun h => hne (h ▸ rfl), rfl, hM'⟩
  · exact ⟨-q', neg_ne_zero.2 hq', fun h => hne (by rw [← h]; ring),
      by push_cast; rw [neg_div, div_neg],
      hM'.neg_coefficients fun _ => Or.inr ⟨(neg_neg p).symm, rfl⟩⟩

end FarFloer.Cosmetic

end
