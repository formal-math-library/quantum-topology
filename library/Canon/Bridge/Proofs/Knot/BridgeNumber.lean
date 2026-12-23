import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Knot.BridgeNumberValues

/-!
# The bridge number of knots of period `2π` and of period one

After the change of parameter `t ↦ 2πt` the Morse knots and their numbers of maxima correspond, so
the two bridge numbers agree: `Knot.Link.bridgeNumber_toPeriodOneKnot`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Knot

namespace Link

variable {n : ℕ}

/-- The height of the link of period one is the height of the link of period `2π` at the rescaled
parameter. -/
theorem height_comp_toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Canon.Kontsevich.height ∘ L.toPeriodOne.curve i = fun s => L.height i (2 * π * s) := rfl

/-- The Morse condition does not depend on the period. -/
theorem isMorse_toPeriodOne_iff (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsMorse ↔ L.IsMorse := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  have key : ∀ (i : Fin n) (s : ℝ),
      deriv (fun s => L.height i (2 * π * s)) s = 2 * π * deriv (L.height i) (2 * π * s) ∧
      deriv (deriv fun s => L.height i (2 * π * s)) s =
        (2 * π) ^ 2 * deriv (deriv (L.height i)) (2 * π * s) := fun i s => by
    have h₁ : deriv (fun s => L.height i (2 * π * s)) =
        fun s => 2 * π * deriv (L.height i) (2 * π * s) :=
      funext fun u => deriv_curve_comp_const_mul (L.height i) _ u
    refine ⟨congrFun h₁ s, ?_⟩
    rw [h₁, deriv_const_mul_field, deriv_curve_comp_const_mul]
    simp only [smul_eq_mul]
    ring
  constructor
  · intro h i t h₁ h₂
    refine h i (t / (2 * π)) ?_ ?_
    · rw [height_comp_toPeriodOne, (key i _).1, mul_div_cancel₀ t hc, h₁, mul_zero]
    · rw [height_comp_toPeriodOne, (key i _).2, mul_div_cancel₀ t hc, h₂, mul_zero]
  · intro h (i : Fin n) s h₁ h₂
    rw [height_comp_toPeriodOne, (key i _).1] at h₁
    rw [height_comp_toPeriodOne, (key i _).2] at h₂
    exact h i _ ((mul_eq_zero.1 h₁).resolve_left hc)
      ((mul_eq_zero.1 h₂).resolve_left (pow_ne_zero _ hc))

/-- The maxima of the height of a knot are counted by the parameters in one turn of its form of
period one. -/
theorem encard_heightMaxima_eq (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (heightMaxima K).encard =
      {s ∈ Ico (0 : ℝ) 1 |
        IsLocalMax (Canon.Kontsevich.height ∘ K.toPeriodOneKnot.curve) s}.encard := by
  have hc : (0 : ℝ) < 2 * π := by positivity
  have hcurve : K.toPeriodOneKnot.curve = fun s => K 0 (2 * π * s) :=
    funext K.toPeriodOneKnot_curve
  have hmax : ∀ s, IsLocalMax (Canon.Kontsevich.height ∘ K.toPeriodOneKnot.curve) s ↔
      IsLocalMax (K.height 0) (2 * π * s) := fun s => by
    have e : Canon.Kontsevich.height ∘ K.toPeriodOneKnot.curve =
        fun u => K.height 0 (2 * π * u) := by
      rw [hcurve]; rfl
    rw [e]
    constructor
    · intro h
      rw [← mul_div_cancel_left₀ s hc.ne'] at h
      have h' := h.comp_continuous (g := fun u : ℝ => u / (2 * π))
        (continuous_id.div_const _).continuousAt
      convert h' using 1
      funext u
      simp only [Function.comp, mul_div_cancel₀ u hc.ne']
    · exact fun h => h.comp_continuous (g := fun u : ℝ => 2 * π * u)
        (continuous_const.mul continuous_id).continuousAt
  have himage : heightMaxima K = (fun s => K 0 (2 * π * s)) ''
      {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (Canon.Kontsevich.height ∘ K.toPeriodOneKnot.curve) s} := by
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      obtain ⟨u, hu, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul 0 t
      have hu' : 2 * π * (u / (2 * π)) = u := mul_div_cancel₀ u hc.ne'
      refine ⟨u / (2 * π),
        ⟨⟨div_nonneg hu.1 hc.le, by rw [div_lt_one hc]; linarith [hu.2]⟩, ?_⟩, ?_⟩
      · rw [hmax, hu']
        exact isLocalMax_height_of_add_int_mul K k ht
      · simp only [hu']
        exact (((K.periodic 0).int_mul k) u).symm
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      exact ⟨2 * π * s, rfl, (hmax s).1 hs⟩
  rw [himage]
  refine InjOn.encard_image fun s hs t ht h => ?_
  obtain ⟨-, k, hk⟩ := K.injective h
  have hst : s - t = k := mul_left_cancel₀ hc.ne' (by linear_combination hk)
  have hk0 : k = 0 := by
    have h₁ : (-1 : ℝ) < k := by linarith [hs.1.1, ht.1.2]
    have h₂ : (k : ℝ) < 1 := by linarith [hs.1.2, ht.1.1]
    norm_cast at h₁ h₂
    omega
  rw [hk0, Int.cast_zero] at hst
  linarith

/-- The height of a Morse knot has as many maxima as its form of period one counts. -/
theorem IsMorse.encard_heightMaxima {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    (heightMaxima K).encard = K.toPeriodOneKnot.numMaxima := by
  have hfin := finite_heightMaxima K hK
  rw [← hfin.cast_ncard_eq, Set.ncard_def, encard_heightMaxima_eq]
  rfl

/-- The bridge number of a knot is the bridge number of its form of period one. -/
theorem bridgeNumber_toPeriodOneKnot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.bridgeNumber = Knot.bridgeNumber K := by
  change sInf _ = sInf _
  congr 1
  ext m
  constructor
  · rintro ⟨L, hiso, hM, rfl⟩
    obtain ⟨e, he⟩ := exists_isotopicB_ofPeriodOne hiso
    have hcurve : ∀ i, (ofPeriodOne L.1 e).toPeriodOne.curve i = L.curve := fun (i : Fin 1) => by
      funext s
      simp only [toPeriodOne_curve, ofPeriodOne_apply, L.curve_apply,
        inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]
    have hM' : (ofPeriodOne L.1 e).IsMorse := by
      rw [← isMorse_toPeriodOne_iff]
      intro i
      rw [hcurve i, ← L.curve_apply ⟨0, Nat.one_pos.trans_eq L.2.symm⟩]
      exact hM _
    refine ⟨_, he, hM', ?_⟩
    rw [hM'.encard_heightMaxima, Canon.Knot.numMaxima, Canon.Knot.numMaxima,
      show (ofPeriodOne L.1 e).toPeriodOneKnot.curve = L.curve from hcurve (0 : Fin 1)]
  · rintro ⟨K', hiso, hM, hcard⟩
    rw [hM.encard_heightMaxima, Nat.cast_inj] at hcard
    exact ⟨K'.toPeriodOneKnot, isIsotopic_toPeriodOne hiso, (isMorse_toPeriodOne_iff K').2 hM,
      hcard⟩

end Link

end Knot
