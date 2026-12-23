/-
The weight system of `sl_2` on the value of a rational surgery on a star.
-/
import Canon.Aarhus.Proofs.RationalSurgery.KeyChainStar
import Canon.Aarhus.Proofs.RationalSurgery.StarValue
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Aarhus.Proofs.RationalSurgery.WheeledHopf
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingDraws
import Canon.Lemmas.LieSuper.SlTwoPairing.SignedWheels

/-!
# The `sl_2` value of a surgery on the key chain

For a key chain with the effective framing `E = b - ∑ q_i / p_i ≠ 0` the weight system of `sl_2` takes
the value to `(ℏ/2) / sinh (ℏ/2)` times an exponential with Dedekind sums and the moments, for
the coupling `1/E`, of `(sinh √z / √z) ^ (2 - n) ∏ sinh (√z/p_i) / (√z/p_i)`.

## Main results

* `Aarhus.slWeightSeries_two_starPairing`: the weight of the pairing.
* `Aarhus.slWeightSeries_two_keyChain`: the weight of the values of surgeries.
* `Aarhus.isIntegralHomologySphere_keyChain`: the homology spheres among them.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Finset

/-- The weight of the pairing of a star. -/
theorem slWeightSeries_two_starPairing {n m : ℕ} {leaf : Fin n → Colour (m + 1)}
    (hinj : Function.Injective leaf) (hne : ∀ i, leaf i ≠ 0) (G : ℂ)
    (w : Colour (m + 1) → ℂ) (D : Matrix (Colour (m + 1)) (Colour (m + 1)) ℂ)
    (h0 : ∀ c, D 0 c = 0) (h0' : ∀ c, D c 0 = 0)
    (hoff : ∀ i j, i ≠ j → D (leaf i) (leaf j) = 0) :
    slWeightSeries ℂ 2 (pairingSeries (G • Matrix.vecMulVec w w + D)
        (signedWheels (0 :: 0 :: List.ofFn leaf) (List.replicate n 0))) =
      PowerSeries.rescale (-(∑ i, D (leaf i) (leaf i)) / 4) (PowerSeries.exp ℂ) *
        radialMoments G (PowerSeries.rescale (w 0 ^ 2) (sinhSqrtSeries ^ 2 * sinhSqrtSeries⁻¹ ^ n) *
          ∏ i, PowerSeries.rescale (w (leaf i) ^ 2) sinhSqrtSeries) := by
  classical
  set pos := 0 :: 0 :: List.ofFn leaf with hpos
  set neg := List.replicate n (0 : Colour (m + 1)) with hneg
  set T : Finset (Colour (m + 1)) := insert 0 (univ.image leaf) with hTdef
  have h0T : (0 : Colour (m + 1)) ∉ univ.image leaf := by simpa using hne
  have hleaf : ∀ i, pos.count (leaf i) = 1 ∧ neg.count (leaf i) = 0 := fun i => by
    simp only [hpos, hneg, List.count_cons, List.count_replicate, beq_iff_eq,
      if_neg (Ne.symm (hne i)), add_zero]
    exact ⟨List.count_eq_one_of_mem (List.nodup_ofFn.2 hinj) (List.mem_ofFn.2 ⟨i, rfl⟩), trivial⟩
  have hroot : pos.count 0 = 2 ∧ neg.count 0 = n := by
    have : (0 : Colour (m + 1)) ∉ List.ofFn leaf := fun h => by
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      exact hne i hi
    simp [hpos, hneg, List.count_eq_zero_of_not_mem this]
  have hT : ∀ c ∉ T, pos.count c = neg.count c := fun c hc => by
    simp only [hTdef, mem_insert, mem_image, mem_univ, true_and, not_or] at hc
    have : c ∉ List.ofFn leaf := fun h => hc.2 (List.mem_ofFn.1 h)
    simp [hpos, hneg, List.count_replicate, Ne.symm hc.1,
      List.count_eq_zero_of_not_mem this]
  have hlF : ∀ i, signedSinhPower pos neg (leaf i) = sinhSqrtSeries := fun i => by
    rw [signedSinhPower, (hleaf i).1, (hleaf i).2, pow_one, pow_zero, mul_one]
  rw [slWeightSeries_two_pairingSeries_rankOne (isStrutFreeSeries_signedWheels _ _)
    (slTwoPolynomialSeries_signedWheels pos neg hT) G w ?_ ?_,
    hTdef, sum_insert h0T, prod_insert h0T, sum_image hinj.injOn, prod_image hinj.injOn, h0,
    zero_add, signedSinhPower, hroot.1, hroot.2]
  · simp only [hlF]
  · intro x hx y hy hxy
    simp only [hTdef, mem_insert, mem_image, mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨i, rfl⟩
    · exact h0 y
    rcases hy with rfl | ⟨j, rfl⟩
    · exact h0' _
    exact hoff i j fun h => hxy (congrArg leaf h)
  · intro c hc hD
    simp only [hTdef, mem_insert, mem_image, mem_univ, true_and] at hc
    rcases hc with rfl | ⟨i, rfl⟩
    · exact absurd (h0 0) hD
    · exact hlF i

variable {n : ℕ} (b : ℤ) (p q : Fin n → ℤ) (hp : ∀ i, p i ≠ 0)
  (hpq : ∀ i, IsCoprime (p i) (q i)) (T : Knot.Tube (Knot.keyChain n).toSphere)
  (hT : T.IsZeroFramed) {M : BordismB.ClosedOrientedManifold 3}
  (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cases b p)
    (Fin.cases 1 q) M.orientation)

include hp hpq hT hM in
/-- **The weight system of `sl_2` on the values of surgeries on the key chain.** -/
theorem slWeightSeries_two_keyChain (hE : (b : ℚ) - ∑ i, (q i : ℚ) / p i ≠ 0)
    {z : Space.Completed ℂ} (hz : IsValue M z) :
    slWeightSeries ℂ 2 z =
      (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf)⁻¹ *
        PowerSeries.rescale ((3 * ((Real.sign ((b : ℝ) - ∑ i, (q i : ℝ) / p i) : ℝ) : ℂ) -
            ((b : ℂ) - ∑ i, (q i : ℂ) / p i) -
            12 * ∑ i, (dedekindSum (Int.sign (p i) * q i) (p i).natAbs : ℂ)) / 4)
          (PowerSeries.exp ℂ) *
        radialMoments ((b : ℂ) - ∑ i, (q i : ℂ) / p i)⁻¹
          (sinhSqrtSeries ^ 2 * sinhSqrtSeries⁻¹ ^ n *
            ∏ i, PowerSeries.rescale ((p i : ℂ) ^ 2)⁻¹ sinhSqrtSeries) := by
  obtain ⟨L₀₀, hH, hI⟩ :=
    exists_hopf_insertion fun {_ _ _ _ _ _} h {_} hi {_} hT => h.exists_draws hi hT
  obtain ⟨m, leaf, w, D, hinj, hne, hw0, hw, h0, h0', hoff, rfl⟩ :=
    exists_eq_starValue (fun d => wheeledHopf_connectedSum_mem_closurePairs hH d) hI b p q hp
      hpq hE (isTreeLink_keyChain _ hI n) T hT hM hz
  rw [slWeightSeries_mul two_ne_zero, slWeightSeries_mul two_ne_zero,
    slWeightSeries_two_inverse_wheelsPairing_one, slWeightSeries_two_thetaExp,
    slWeightSeries_two_starPairing hinj hne _ _ _ h0 h0' hoff, hw0, one_pow,
    PowerSeries.rescale_one, RingHom.id_apply, mul_assoc, mul_assoc,
    ← mul_assoc (PowerSeries.rescale _ _), PowerSeries.exp_mul_exp_eq_exp_add, ← mul_assoc]
  simp only [hw]
  congr 2
  · refine congrArg (fun c => PowerSeries.rescale c (PowerSeries.exp ℂ)) ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · ring

include hp hpq hT hM in
/-- **The homology spheres among the surgeries on the key chain**: those with `|E ∏ p_i| = 1`. -/
theorem isIntegralHomologySphere_keyChain
    (h : |(b : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, |(p i : ℚ)| = 1) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧ ∃ z, IsValue M z := by
  obtain ⟨L₀₀, -, hI⟩ :=
    exists_hopf_insertion fun {_ _ _ _ _ _} h {_} hi {_} hT => h.exists_draws hi hT
  have hE : (b : ℚ) - ∑ i, (q i : ℚ) / p i ≠ 0 := fun h0 => by simp [h0] at h
  obtain ⟨hR, hcard⟩ :=
    firstHomologyOrder_star hI b p q hp hpq hE (isTreeLink_keyChain _ hI n) T hT hM
  rw [h, Nat.cast_eq_one] at hcard
  refine ⟨?_, (integral_eq_lmo_of isReducedClosure_of_closesTo M hR).1⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  exact ⟨h1, h2, h3, h4, h5, (Nat.card_eq_one_iff_unique.1 hcard).1⟩

end Aarhus

end
