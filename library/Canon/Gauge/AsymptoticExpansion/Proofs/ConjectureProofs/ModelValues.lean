/-
The quantum SU(2) values of the lens space with linking chain 13, 2 and of the product of the
circle and the sphere.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.LensKernel
import Canon.Bridge.Proofs.QuantumLie.LevelScalar
import Canon.Bridge.Proofs.WRT.StarSurgery.WittenModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ModelSum
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereEulerStructures
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans

/-!
# A lens space whose quantum invariant has no term at the phase `1`

The model link of the chain `0, 13, 2` on a centre of framing `0` presents the lens space of order
`25`.  At the levels its invariant over that of the product of the circle and the sphere is a
level power times the kernel of `(25, 2)`.

## Main results

* `ConjectureProofs.AsymptoticExpansion.exists_lens_quotient`
-/

noncomputable section

open Finset Canon Canon.CartanDatum WRT Metric
open scoped Manifold ContDiff Real

namespace ConjectureProofs.AsymptoticExpansion

variable {k : ℕ}

/-- The Hopf value with the trivial weight is the dimension. -/
theorem suHopfValue_two_zero (a : Fin 1 → ℕ) :
    suHopfValue 2 k a (fun _ => 0) = suQuantumDimension 2 k a := by
  refine mul_right_cancel₀ (levelKernel_one_ne_zero k) ?_
  rw [suHopfValue_two_mul, suQuantumDimension_two_mul]
  simp

/-- The model with one chain is the chain with the centre put before it. -/
theorem suModelValue_singleton (cs : List ℤ) :
    suModelValue 2 k [cs] 0 = suChainValue 2 k (0 :: cs) fun _ => 0 := by
  simp only [suModelValue, suChainValue, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_zero, one_mul, mul_zero, pow_zero, suHopfValue_two_zero]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (suQuantumDimension 2 k b) 0 with h | h
  · simp [h]
  · field_simp

/-- The value of a curl in the colour of the level. -/
def curlSum (k : ℕ) (ε : ℤˣ) : ℂ :=
  ∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (ε : ℤ) * suQuantumDimension 2 k a ^ 2

theorem curlSum_eq (k : ℕ) (ε : ℤˣ) :
    curlSum k ε = WRT.chainFactor (k + 2) [(ε : ℤ)] * expPiI (-((ε : ℤ) : ℚ) / 2 / (k + 2 : ℕ)) /
      levelKernel 1 0 (k + 2) 1 := by
  have hS := levelKernel_one_ne_zero k
  have ht : ∀ t, t <:+ [(ε : ℤ)] → chainMatrix t 0 0 ≠ 0 := by
    intro t ht
    rcases List.suffix_cons_iff.1 ht with rfl | h
    · simp [chainMatrix]
    · rw [List.suffix_nil.1 h]
      simp [chainMatrix]
  have h := suChainValue_two_mul (k := k) [(ε : ℤ)] ht fun _ => 0
  have hc : suChainValue 2 k [(ε : ℤ)] (fun _ => 0) = curlSum k ε := by
    simp only [suChainValue, suHopfValue_two_zero, curlSum]
    exact sum_congr rfl fun a _ => by ring
  have hk : levelKernel (chainMatrix [(ε : ℤ)] 0 0).natAbs
      ((chainMatrix [(ε : ℤ)] 0 0).sign * chainMatrix [(ε : ℤ)] 1 0) (k + 2)
        (((0 : ℕ) : ℤ) + 1) =
      expPiI (-((ε : ℤ) : ℚ) / 2 / (k + 2 : ℕ)) * levelKernel 1 0 (k + 2) 1 := by
    have h00 : chainMatrix [(ε : ℤ)] 0 0 = (ε : ℤ) := by simp [chainMatrix]
    have h10 : chainMatrix [(ε : ℤ)] 1 0 = 1 := by simp [chainMatrix]
    have hsign : (ε : ℤ).sign = (ε : ℤ) := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
    rw [h00, h10, Int.units_natAbs, hsign, levelKernel_one_zero]
    simp only [levelKernel, range_one, sum_singleton]
    push_cast
    simp only [mul_zero, add_zero, mul_one, one_pow, one_mul]
    congr 2
    all_goals (field_simp; try ring)
  rw [hc, hk, List.length_singleton] at h
  rw [eq_div_iff hS]
  refine mul_right_cancel₀ hS ?_
  linear_combination h

theorem curlSum_ne_zero (k : ℕ) (ε : ℤˣ) : curlSum k ε ≠ 0 := by
  have hr : (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [curlSum_eq]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (levelKernel_one_ne_zero k)
  · rw [WRT.chainFactor]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hr))
      (div_ne_zero ?_ ?_)) (Complex.exp_ne_zero _)) ?_
    · simp [chainMatrix]
    · simp [chainMatrix]
    · rw [expPiI_apply]
      exact Complex.exp_ne_zero _
  · rw [expPiI_apply]
    exact Complex.exp_ne_zero _

theorem isLevelPower_curlSum (ε : ℤˣ) : IsLevelPower fun k => curlSum k ε :=
  (((IsLevelPower.chainFactor [(ε : ℤ)] (by simp [chainMatrix])).mul
    (IsLevelPower.expPiI (-((ε : ℤ) : ℚ) / 2))).div IsLevelPower.kernel).congr fun k =>
      (curlSum_eq k ε).symm

/-- The Witten value of a manifold presented by a link whose value in the level colour is known. -/
theorem eq_of_presented {M : ClosedOrientedManifold 3} {L : SpatialFramedLink}
    (hL : M.IsPresentedBy L) {y z : ℂ}
    (hy : (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L (fun _ => levelColour 2 k) y)
    (hz : M.IsWittenSUInvariant 2 k z) :
    z = L.wittenSUFactor 2 k * (y / (curlSum k 1 ^ L.sigmaPos * curlSum k (-1) ^ L.sigmaNeg)) :=
  hz.2 L _ hL ⟨y, curlSum k, hy, fun ε => ⟨curlSum_ne_zero k ε,
    isColourValue_curl_levelColour (m := 1) (k := k) ε⟩, rfl⟩

/-- The value of the lens model. -/
theorem suModelValue_lens (k : ℕ) :
    suModelValue 2 k [[0, 13, 2]] 0 =
      WRT.chainFactor (k + 2) [0, 0, 13, 2] / levelKernel 1 0 (k + 2) 1 ^ 5 *
        levelKernel 25 2 (k + 2) 1 := by
  rw [suModelValue_singleton, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ (levelKernel_one_ne_zero k))]
  have ht : ∀ t, t <:+ [(0 : ℤ), 0, 13, 2] → chainMatrix t 0 0 ≠ 0 := by
    intro t ht
    simp only [List.suffix_cons_iff, List.suffix_nil] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [chainMatrix]
  have h := suChainValue_two_mul (k := k) [0, 0, 13, 2] ht fun _ => 0
  have h00 : chainMatrix [(0 : ℤ), 0, 13, 2] 0 0 = -25 := by simp [chainMatrix]
  have h10 : chainMatrix [(0 : ℤ), 0, 13, 2] 1 0 = -2 := by simp [chainMatrix]
  rw [h00, h10] at h
  exact h

/-- The product of the circle and the sphere is presented by one unknot of framing `0`. -/
theorem exists_presentation_circleTimesSphere :
    ∃ L : SpatialFramedLink, CircleSurgery.circleTimesSphereManifold.IsPresentedBy L ∧
      ∀ k, (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L (fun _ => levelColour 2 k)
        (suModelValue 2 k [] 0) := by
  obtain ⟨e, he, heb, -⟩ := exists_bijective_standardSurface (ManifoldOrientation.sphere 2)
    isSurfaceOfType_sphere (Homeomorph.refl _)
  let c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ (StandardCollar.surface 0).carrier :=
    (Equiv.ofBijective e heb).toHomeomorphOfContinuousOpen he.contMDiff.continuous he.isOpenMap
  obtain ⟨L, l, hl, hL⟩ :=
    StandardCollar.exists_seifertModel_isPresentedBy_of_homeomorph
      (M := CircleSurgery.circleTimesSphereManifold)
      ⟨(Homeomorph.prodComm Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).trans
        (c.prodCongr (Homeomorph.refl Circle))⟩
  exact ⟨L, hL, fun k => isLinkColourValue_suModelValue le_rfl hl⟩

/-- A lens space whose invariant over that of the product of the circle and the sphere has only
phases different from `1`. -/
theorem exists_lens_quotient :
    ∃ T : ClosedOrientedManifold 3, ConnectedSpace T.carrier ∧
      ∀ x x₀ : ℕ → ℂ,
        (∀ k, T.IsLieWRTInvariant (typeA 1) (suLevelRoot 2 k) (x k)) →
        (∀ k, CircleSurgery.circleTimesSphereManifold.IsLieWRTInvariant (typeA 1)
          (suLevelRoot 2 k) (x₀ k)) →
        (∀ k, x₀ k ≠ 0) →
        ∃ (s : ℝ) (φ : ℕ → ℂ → ℂ), (∀ j, AnalyticAt ℂ (φ j) 0) ∧
          ∀ k : ℕ, x k / x₀ k = ∑ j ∈ lensClasses,
            lensPhase j ^ k * (((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ j (invLevel k)) := by
  obtain ⟨_, _, -, L, l, hl, -⟩ := exists_isSeifertModel_pieces [[0, 13, 2]] 0
  obtain ⟨T, hT⟩ := L.exists_isSurgeryPresentation
  have hTL : T.IsPresentedBy L := ⟨T, hT, AreOrientedHomeomorphic.refl _⟩
  have hTc : ConnectedSpace T.carrier := hT.connectedSpace
  refine ⟨T, hTc, fun x x₀ hx hx₀ hne => ?_⟩
  obtain ⟨L₀, hL₀, hy₀⟩ := exists_presentation_circleTimesSphere
  have : ConnectedSpace CircleSurgery.circleTimesSphereManifold.carrier :=
    CircleSurgery.connectedSpace_circleTimesSphere
  obtain ⟨K, ν, hK⟩ := T.exists_lieWRTInvariant_eq_wittenSUInvariant (n := 2) le_rfl
  obtain ⟨K₀, ν₀, hK₀⟩ :=
    CircleSurgery.circleTimesSphereManifold.exists_lieWRTInvariant_eq_wittenSUInvariant
      (n := 2) le_rfl
  choose z hz using fun k => (T.existsUnique_isWittenSUInvariant (n := 2) le_rfl k).exists
  choose z₀ hz₀ using fun k =>
    (CircleSurgery.circleTimesSphereManifold.existsUnique_isWittenSUInvariant (n := 2)
      le_rfl k).exists
  have hK₀0 : K₀ ≠ 0 := fun h =>
    hne 0 (by rw [hK₀ 0 _ _ (hx₀ 0) (hz₀ 0), h, zero_mul, zero_mul])
  have hscale : ∀ n : ℕ, IsLevelPower fun k =>
      ((Canon.CartanDatum.levelScale 2 k : ℝ) : ℂ) ^ n := fun n => IsLevelPower.levelScale.pow n
  have hcurl : ∀ a b : ℕ, IsLevelPower fun k => curlSum k 1 ^ a * curlSum k (-1) ^ b :=
    fun a b => ((isLevelPower_curlSum 1).pow a).mul ((isLevelPower_curlSum (-1)).pow b)
  -- the invariant of the product is a level power
  have hden : IsLevelPower x₀ := by
    refine (((IsLevelPower.const hK₀0).mul ((IsLevelPower.levelScale.inv).pow (1 + ν₀))).mul
      ((hscale (1 + (L₀.numComponents - (L₀.sigmaPos + L₀.sigmaNeg)))).mul
        (((IsLevelPower.levelScale.inv).pow 2).div (hcurl L₀.sigmaPos L₀.sigmaNeg)))).congr
          fun k => ?_
    rw [hK₀ k _ _ (hx₀ k) (hz₀ k), eq_of_presented hL₀ (hy₀ k) (hz₀ k),
      SpatialFramedLink.wittenSUFactor, ← sum_suQuantumDimension_sq (m := 1) (k := k)]
    simp [suModelValue]
  -- the invariant of the lens space over the kernel
  have hF : IsLevelPower fun k => WRT.chainFactor (k + 2) [0, 0, 13, 2] /
      levelKernel 1 0 (k + 2) 1 ^ 5 :=
    (IsLevelPower.chainFactor _ (by simp [chainMatrix])).div (IsLevelPower.kernel.pow 5)
  have hnum := ((IsLevelPower.levelScale.inv).pow (1 + ν)).mul
    (((hscale (1 + (L.numComponents - (L.sigmaPos + L.sigmaNeg)))).mul hF).div
      (hcurl L.sigmaPos L.sigmaNeg))
  obtain ⟨s, φ, hφ, -, hq⟩ := hnum.div hden
  refine ⟨s, fun j w => K * φ w * lensAmplitude j w,
    fun j => (analyticAt_const.mul hφ).mul (analyticAt_lensAmplitude j), fun k => ?_⟩
  calc x k / x₀ k = K * ((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ (invLevel k) *
        levelKernel 25 2 (k + 2) 1 := by
        rw [mul_assoc K, ← hq k, hK k _ _ (hx k) (hz k),
          eq_of_presented hTL (isLinkColourValue_suModelValue le_rfl hl) (hz k),
          SpatialFramedLink.wittenSUFactor, suModelValue_lens]
        ring
    _ = _ := by
        rw [levelKernel_lens, mul_sum]
        exact sum_congr rfl fun j _ => by ring

end ConjectureProofs.AsymptoticExpansion

end
