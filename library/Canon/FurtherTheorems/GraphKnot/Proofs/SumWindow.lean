/-
Knots of the 3-sphere that cross a great sphere twice.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.FlatSides
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.Knot.SumPrinciple.ReparamCrossings
import Canon.FurtherTheorems.GraphKnot.Proofs.Hemisphere
import Canon.FurtherTheorems.GraphKnot.Proofs.IntegralSlopesComplement

/-!
# Knots cut by a great sphere

A knot of the 3-sphere that crosses a great sphere twice, along a great circle, is a connected sum
of two knots, whose complements are the complements of the knot in the two half spheres.  So its
slopes are under control when those of the two knots are.

## Main results

* `FurtherTheorems.GraphKnot.exists_isSumPosition_of_window`: the knot is brought into sum position.
* `FurtherTheorems.GraphKnot.hasIntegralJonesSlopes_of_window`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphKnot

/-- A knot of `ℝ³` that is the unit circle near the plane `x = 0` has a parametrisation that crosses
the plane at the parameters with `cos t = 0` and lies on the side of `(cos t, sin t, 0)` at the
others. -/
theorem exists_crossings (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p, |p 0| < δ → (p ∈ L.carrier ↔ ‖p‖ = 1 ∧ p 2 = 0)) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.carrier = L.carrier ∧
      (∀ t, Real.cos t < 0 → (K 0 t) 0 < 0) ∧ (∀ t, 0 < Real.cos t → 0 < (K 0 t) 0) ∧
      ∀ t, Real.cos t = 0 → deriv (fun s => (K 0 s) 0) t ≠ 0 := by
  have hmem : ∀ p, p ∈ L.carrier ↔ ∃ t, L 0 t = p := fun p => by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨t, Subsingleton.elim i 0 ▸ h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  -- the two crossings
  have hp : ∀ s : ℝ, s ^ 2 = 1 → ∃ t, L 0 t = !₂[0, s, 0] := fun s hs => by
    refine (hmem _).1 ((h _ (by simpa using hδ)).2 ⟨?_, by simp⟩)
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Knot.norm_sq_eq_sum_three]
    simpa using hs
  obtain ⟨a, ha⟩ := hp 1 (by norm_num)
  obtain ⟨b', hb'⟩ := hp (-1) (by norm_num)
  obtain ⟨b, ⟨hab, hba⟩, hb⟩ := (L.periodic 0).exists_mem_Ioc Real.two_pi_pos b' a
  rw [hb'] at hb
  replace hba : b < a + 2 * Real.pi := hba.lt_of_ne fun h0 => by
    rw [h0, L.periodic 0, ha] at hb
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hb
    norm_num at h1
  obtain ⟨φ, hφ, hpos, hper, hφa, hφb⟩ := Knot.exists_reparam_crossings hab hba
  obtain ⟨K, hK, hKc⟩ : ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = L 0 (φ t)) ∧ K.carrier = L.carrier :=
    ⟨L.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hpos) (fun _ => hper), fun _ => rfl,
      L.carrier_reparam _ _ _ _⟩
  have hKa : K 0 (Real.pi / 2) = !₂[0, 1, 0] := by rw [hK, hφa, ha]
  have hKb : K 0 (3 * Real.pi / 2) = !₂[0, -1, 0] := by rw [hK, hφb, hb]
  have hcirc : ∀ t, |(K 0 t) 0| < δ → (K 0 t) 0 ^ 2 + (K 0 t) 1 ^ 2 = 1 ∧ (K 0 t) 2 = 0 :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := (h _ ht).1 (hKc ▸ Knot.Link.apply_mem_carrier K 0 t)
      have h3 := Knot.norm_sq_eq_sum_three (K 0 t)
      rw [h1, h2] at h3
      exact ⟨by linarith, h2⟩
  have hzero : ∀ t, (K 0 t) 0 = 0 ↔ Real.cos t = 0 := fun t => by
    constructor
    · intro ht
      obtain ⟨h1, h2⟩ := hcirc t (by rwa [ht, abs_zero])
      rw [ht, zero_pow two_ne_zero, zero_add, sq, mul_self_eq_one_iff] at h1
      have h3 : K 0 t = K 0 (Real.pi / 2) ∨ K 0 t = K 0 (3 * Real.pi / 2) := by
        rw [hKa, hKb]
        refine h1.imp (fun h1 => ?_) fun h1 => ?_ <;> ext i <;> fin_cases i <;> simp [ht, h1, h2]
      obtain ⟨s, hs, hts⟩ : ∃ s, Real.cos s = 0 ∧ K 0 t = K 0 s := h3.elim
        (fun h3 => ⟨_, Real.cos_pi_div_two, h3⟩)
        fun h3 => ⟨_, Real.cos_eq_zero_iff.2 ⟨1, by norm_num⟩, h3⟩
      obtain ⟨-, k, hk⟩ := K.injective hts
      rw [← hs, show t = s + k * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi]
    · intro ht
      obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 ht
      obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
      · rw [show (2 * ((2 * j : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + j * (2 * Real.pi) by
          push_cast; ring, (K.periodic 0).int_mul, hKa]
        rfl
      · rw [show (2 * ((2 * j + 1 : ℤ) : ℝ) + 1) * Real.pi / 2 =
          3 * Real.pi / 2 + j * (2 * Real.pi) by push_cast; ring, (K.periodic 0).int_mul, hKb]
        rfl
  have htr : ∀ t, Real.cos t = 0 → deriv (fun s => (K 0 s) 0) t ≠ 0 := fun t ht hd => by
    have hγ := ((K.contDiff 0).differentiable (by simp) t).hasDerivAt
    have hi : ∀ i : Fin 3, HasDerivAt (fun s => (K 0 s) i) ((deriv (K 0) t) i) t := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
    have hx := (hzero t).2 ht
    have hev : ∀ᶠ s in 𝓝 t, |(K 0 s) 0| < δ :=
      (hi 0).continuousAt.abs.eventually_lt continuousAt_const (by rwa [hx, abs_zero])
    have h0 : (deriv (K 0) t) 0 = 0 := (hi 0).deriv.symm.trans hd
    have h2 : (deriv (K 0) t) 2 = 0 := (hi 2).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => (hcirc s hs).2))
    have h1 : (deriv (K 0) t) 1 = 0 := by
      have h3 := (((hi 0).pow 2).add ((hi 1).pow 2)).unique
        ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => (hcirc s hs).1))
      have h4 := (hcirc t (by rwa [hx, abs_zero])).1
      rw [hx] at h4
      have h5 : (K 0 t) 1 ≠ 0 := fun h5 => by rw [h5] at h4; norm_num at h4
      simpa [h0, h5] using h3
    exact K.deriv_ne_zero 0 t (by ext i; fin_cases i <;> simp [h0, h1, h2])
  have hc := (Knot.contDiff_apply_zero K).continuous
  rcases (htr _ Real.cos_pi_div_two).lt_or_gt with hd | hd
  · obtain ⟨h1, h2⟩ := Knot.forall_neg_pos_of_deriv_neg hc (Knot.periodic_apply_zero K) hzero hd
    exact ⟨K, hKc, h1, h2, htr⟩
  · obtain ⟨h1, h2⟩ := Knot.forall_pos_neg_of_deriv_pos hc (Knot.periodic_apply_zero K) hzero hd
    refine ⟨K.reparam (fun _ t => t + Real.pi) (fun _ => by fun_prop) (fun _ t => by simp)
      (fun _ t => by ring), (K.carrier_reparam _ _ _ _).trans hKc, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · exact h2 _ (by rw [Real.cos_add_pi]; linarith)
    · exact h1 _ (by rw [Real.cos_add_pi]; linarith)
    · show deriv (fun s => (K 0 (s + Real.pi)) 0) t ≠ 0
      rw [deriv_comp_add_const (f := fun s => (K 0 s) 0)]
      exact htr _ (by rw [Real.cos_add_pi, ht, neg_zero])

/-- **Sum position.**  A knot of the 3-sphere that is the great circle `x₂ = x₃ = 0` near the great
sphere `x₀ = 0` is carried to a knot in sum position by a homeomorphism that keeps the sides of the
great sphere. -/
theorem exists_isSumPosition_of_window
    {J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {ε : ℝ} (hε : 0 < ε)
    (hJ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |x.1 0| < ε → (x ∈ J.carrier ↔ x.1 2 = 0 ∧ x.1 3 = 0)) :
    ∃ (k₁ k₂ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Knot.IsSumPosition (k₁ 0) (k₂ 0) (k 0) ∧ Φ '' J.carrier = k.toSphere.carrier ∧
        (∀ x, (Φ x).1 0 < 0 ↔ x.1 0 < 0) ∧ ∀ x, 0 < (Φ x).1 0 ↔ 0 < x.1 0 := by
  -- the knot comes from `ℝ³`
  obtain ⟨L, rfl, -⟩ := Knot.Link.exists_toSphere_eq J fun i t ht => by
    have h := ((hJ _ (by rw [ht]; simpa [Knot.spherePole] using hε)).1 (J.apply_mem_carrier i t)).2
    rw [ht] at h
    simp [Knot.spherePole] at h
  have h0 : ∀ p : EuclideanSpace ℝ (Fin 3), (Knot.stereoInv p).1 0 = 2 * p 0 / (‖p‖ ^ 2 + 1) :=
    fun p => by
      rw [Knot.stereoInv_apply]
      simp
  have hsgn : ∀ p : EuclideanSpace ℝ (Fin 3), ((Knot.stereoInv p).1 0 < 0 ↔ p 0 < 0) ∧
      (0 < (Knot.stereoInv p).1 0 ↔ 0 < p 0) := fun p => by
    have h1 : 0 < ‖p‖ ^ 2 + 1 := by positivity
    rw [h0, div_lt_iff₀ h1, lt_div_iff₀ h1, zero_mul]
    constructor <;> constructor <;> intro h <;> linarith
  obtain ⟨K, hK, hneg, hpos, htr⟩ := exists_crossings L (half_pos hε) fun p hp => by
    have h1 : 0 < ‖p‖ ^ 2 + 1 := by positivity
    have h2 : |(Knot.stereoInv p).1 0| < ε := by
      rw [h0, abs_div, abs_mul, abs_two, abs_of_pos h1, div_lt_iff₀ h1]
      nlinarith [sq_nonneg ‖p‖]
    have h3 := hJ _ h2
    rw [Knot.Link.carrier_toSphere, Knot.stereoInv_injective.mem_set_image] at h3
    have h4 : (Knot.stereoInv p).1 2 = 2 * p 2 / (‖p‖ ^ 2 + 1) ∧
        (Knot.stereoInv p).1 3 = (‖p‖ ^ 2 - 1) / (‖p‖ ^ 2 + 1) := by
      rw [Knot.stereoInv_apply]
      simp
    rw [h3, h4.1, h4.2, div_eq_zero_iff, div_eq_zero_iff, or_iff_left h1.ne', or_iff_left h1.ne',
      and_comm, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      mul_eq_zero, or_iff_right two_ne_zero]
  have hne : K 0 (Real.pi / 2) ≠ K 0 (-(Real.pi / 2)) := fun h => by
    obtain ⟨-, n, hn⟩ := K.injective h
    have h2 : Real.pi * 1 = Real.pi * (2 * n) := by linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h2
    omega
  obtain ⟨Λ, Λ', η, hη, hΛ, hΛ', hl, hr, hdet, hΛ0, hΛp, heq⟩ :=
    Knot.exists_germ_normalisation (K.contDiff 0) (K.periodic 0) hneg hpos hne
      (htr _ Real.cos_pi_div_two) (htr _ (by rw [Real.cos_neg, Real.cos_pi_div_two]))
  obtain ⟨k, hk, -⟩ := Knot.Link.exists_comp_isotopic_of_det_pos hΛ hl.injective hdet K
  have hΛn : ∀ x, (Λ x) 0 < 0 ↔ x 0 < 0 := Knot.apply_zero_neg_of_forall_iff hΛp hΛ0
  obtain ⟨k₁, k₂, -, -, hsum⟩ := Knot.exists_isSumPosition_of_circle_germ k hη
    (fun t ht => (hk 0 t).trans (heq t ht.le)) (fun t ht => by rw [hk, hΛn]; exact hneg t ht)
    fun t ht => by rw [hk, hΛp]; exact hpos t ht
  obtain ⟨Φ, hΦ, hΦp⟩ := Knot.exists_homeomorph_sphere_stereoInv
    ⟨⟨Λ, Λ', hl, hr⟩, hΛ.continuous, hΛ'.continuous⟩
  have key : ∀ x, ((Φ x).1 0 < 0 ↔ x.1 0 < 0) ∧ (0 < (Φ x).1 0 ↔ 0 < x.1 0) := fun x => by
    rcases eq_or_ne x Knot.spherePole with rfl | hx
    · rw [hΦp]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hx, hΦ]
      exact ⟨(hsgn _).1.trans ((hΛn _).trans (hsgn _).1.symm),
        (hsgn _).2.trans ((hΛp _).trans (hsgn _).2.symm)⟩
  refine ⟨k₁, k₂, k, Φ, hsum, ?_, fun x => (key x).1, fun x => (key x).2⟩
  rw [Knot.Link.carrier_toSphere, Knot.Link.carrier_toSphere, ← hK,
    ← Knot.Link.image_carrier_eq_of_forall (f := Λ) fun i t => (hk i t).symm, image_image,
    image_image]
  exact image_congr fun p _ => hΦ p

/-- **Knots cut by a great sphere.**  Let the knot `J` of the 3-sphere be the great circle
`x₂ = x₃ = 0` near the great sphere `x₀ = 0`.  If the knots whose complements are those of `J` in
the two half spheres have integral Jones slopes, then so has `J`. -/
theorem hasIntegralJonesSlopes_of_window
    {J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {ε : ℝ} (hε : 0 < ε)
    (hJ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |x.1 0| < ε → (x ∈ J.carrier ↔ x.1 2 = 0 ∧ x.1 3 = 0))
    (h₁ : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (↥K.carrierᶜ ≃ₜ
        ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 < 0} \ J.carrier)) →
          HasIntegralJonesSlopes K)
    (h₂ : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (↥K.carrierᶜ ≃ₜ
        ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < x.1 0} \ J.carrier)) →
          HasIntegralJonesSlopes K) : HasIntegralJonesSlopes J := by
  obtain ⟨k₁, k₂, k, Φ, hsum, hΦ, hneg, hpos⟩ := exists_isSumPosition_of_window hε hJ
  have hmem : ∀ x, Φ x ∈ k.toSphere.carrier ↔ x ∈ J.carrier := fun x => by
    rw [← hΦ, Φ.injective.mem_set_image]
  obtain ⟨hr, hl, h6, h5⟩ := id hsum
  obtain ⟨e₁⟩ := nonempty_homeomorph_of_isRightCapped hr h5 fun t ht => by
    rw [h6 t ht.le]
    exact hl.apply_zero_pos ht
  obtain ⟨e₂⟩ := nonempty_homeomorph_of_isLeftCapped hl h6 fun t ht => by
    rw [h5 t ht.le]
    exact hr.apply_zero_neg ht
  have H₁ := h₁ _ ⟨e₁.trans (Φ.subtype fun x => and_congr (hneg x).symm
    (not_congr (hmem x).symm)).symm⟩
  have H₂ := h₂ _ ⟨e₂.trans (Φ.subtype fun x => and_congr (hpos x).symm
    (not_congr (hmem x).symm)).symm⟩
  exact (H₁.connectedSum H₂ ⟨k₁, k₂, k, .refl _, .refl _, .refl _,
    Knot.IsConnectedSum.of_isSumPosition hsum⟩).of_homeomorph_compl
      (Φ.subtype fun x => not_congr (hmem x).symm).symm

end FurtherTheorems.GraphKnot
