/-
Bounds of forms on the blown-up two-point space.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bounds of forms on the blown-up two-point space

A smooth form on the two-point configuration space is bounded, near the diagonal of one chart, on
velocities of two points `a`, `b` which respect the scales given by the height of `a` and the
separation of `a` and `b`: these are exactly the velocities with bounded lifts to the coordinates
of nearby pairs.

* `BVBFV.IsPairTame`: these velocities.
* `BVBFV.exists_nearbyPair_bound`: the bound.
-/

open scoped Manifold ContDiff
open Set Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The largest coordinate of a vector, in absolute value. -/
def coordinateNorm (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ v‖

theorem abs_apply_le_coordinateNorm (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    |v i| ≤ coordinateNorm v := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (EuclideanSpace.equiv (Fin (n + 1)) ℝ v) i

theorem coordinateNorm_pos {v : EuclideanSpace ℝ (Fin (n + 1))} (h : v ≠ 0) :
    0 < coordinateNorm v := by
  refine norm_pos_iff.2 fun h0 => h ?_
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective (h0.trans (map_zero _).symm)

theorem coordinateNorm_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    coordinateNorm (c • v) = |c| * coordinateNorm v := by
  rw [coordinateNorm, map_smul, norm_smul, Real.norm_eq_abs, coordinateNorm]

theorem continuous_coordinateNorm : Continuous (coordinateNorm (n := n)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.norm

/-- The Euclidean norm is bounded by a multiple of the largest coordinate. -/
theorem exists_norm_le_coordinateNorm :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ‖v‖ ≤ C * coordinateNorm v := by
  refine ⟨max 1 ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm :
      (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖, le_max_left _ _, fun v => ?_⟩
  have h := ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm :
      (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).le_opNorm
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ v)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable (n) in
/-- The horizontal part of a vector of the half space, as a linear map. -/
def horizontalProj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)

variable (n) in
/-- The inclusion of the boundary hyperplane, as a linear map. -/
def horizontalLift : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm :
      (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp
    (ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => EuclideanSpace.proj j) i)

theorem horizontalLift_apply_zero (h : EuclideanSpace ℝ (Fin n)) : horizontalLift n h 0 = 0 :=
  rfl

theorem horizontalLift_apply_succ (h : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    horizontalLift n h j.succ = h j :=
  rfl

theorem horizontalProj_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    horizontalProj n v j = v j.succ :=
  rfl

theorem horizontalLift_add_vertical (v : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalLift n (horizontalProj n v) + v 0 • EuclideanSpace.single 0 1 = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [horizontalLift_apply_zero]
  · simp [horizontalLift_apply_succ, horizontalProj_apply]

/-- The points of a nearby pair, through linear maps. -/
theorem nearbyPairMap_eq (c : NearbyPair n) : nearbyPairMap c =
    (horizontalLift n c.1 + c.2.1 • c.2.2.1,
      horizontalLift n c.1 + c.2.1 • (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2)) := by
  have h : (WithLp.toLp 2 (Fin.cons 0 fun i => c.1 i) : EuclideanSpace ℝ (Fin (n + 1))) =
      horizontalLift n c.1 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [nearbyPairMap, h]

theorem continuous_nearbyPairMap : Continuous (nearbyPairMap (n := n)) := by
  rw [funext nearbyPairMap_eq]
  fun_prop

/-- The derivative of the map of nearby pairs. -/
theorem fderiv_nearbyPairMap (c u : NearbyPair n) : fderiv ℝ nearbyPairMap c u =
    (horizontalLift n u.1 + (u.2.1 • c.2.2.1 + c.2.1 • u.2.2.1),
      horizontalLift n u.1 + (u.2.1 • (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) +
        c.2.1 • (u.2.2.1 + (u.2.2.2.1 • c.2.2.2.2 + c.2.2.2.1 • u.2.2.2.2)))) := by
  have hid : HasFDerivAt (fun x : NearbyPair n => x)
      (ContinuousLinearMap.id ℝ (NearbyPair n)) c := hasFDerivAt_id c
  have e1 := hid.fst
  have e2 := hid.snd.fst
  have e3 := hid.snd.snd.fst
  have e4 := hid.snd.snd.snd.fst
  have e5 := hid.snd.snd.snd.snd
  have hL := (horizontalLift n).hasFDerivAt.comp c e1
  have h := (hL.add (e2.smul e3)).prodMk (hL.add (e2.smul (e3.add (e4.smul e5))))
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => nearbyPairMap_eq x)
  rw [h'.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
  refine Prod.ext ?_ ?_ <;> simp only [smul_add, Pi.add_apply, Pi.smul_apply'] <;> abel

/-- The velocity `v` of two points `a`, `b` respects, with constant `C`, the scales given by the
height of `a` and the separation of the points. -/
def IsPairTame (C : ℝ) (a b : EuclideanSpace ℝ (Fin (n + 1)))
    (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ‖v.1‖ ≤ C ∧ ∃ σ lam : ℝ, 0 ≤ lam ∧ lam * σ ≤ C ∧
    (a 0 ≤ σ → v.1 0 = lam * a 0) ∧ (σ < a 0 → |v.1 0| ≤ C * a 0 ∧ lam * σ ≤ C * a 0) ∧
    (coordinateNorm (b - a) ≤ σ → v.2 - v.1 = lam • (b - a)) ∧
    (σ < coordinateNorm (b - a) → coordinateNorm (v.2 - v.1) ≤ C * coordinateNorm (b - a) ∧
      lam * σ ≤ C * coordinateNorm (b - a))

/-- The coordinates of the pair `(a, b)` with the larger of the height of `a` and the separation
as the scale. -/
def pairCoordinates (a b : EuclideanSpace ℝ (Fin (n + 1))) : NearbyPair n :=
  (horizontalProj n a, max (a 0) (coordinateNorm (b - a)),
    (a 0 / max (a 0) (coordinateNorm (b - a))) • EuclideanSpace.single 0 1,
    coordinateNorm (b - a) / max (a 0) (coordinateNorm (b - a)),
    (coordinateNorm (b - a))⁻¹ • (b - a))

theorem nearbyPairMap_pairCoordinates {a b : EuclideanSpace ℝ (Fin (n + 1))} (hab : a ≠ b) :
    nearbyPairMap (pairCoordinates a b) = (a, b) := by
  have hD : 0 < coordinateNorm (b - a) := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hT : 0 < max (a 0) (coordinateNorm (b - a)) := lt_max_of_lt_right hD
  rw [nearbyPairMap_eq]
  simp only [pairCoordinates, smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hT.ne', ← add_assoc, horizontalLift_add_vertical,
    ← mul_assoc, mul_div_cancel₀ _ hT.ne', mul_inv_cancel₀ hD.ne', one_smul, add_sub_cancel]

/-- A velocity respecting the scales has a bounded lift to the coordinates of nearby pairs. -/
theorem exists_lift_of_isPairTame (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ a b : EuclideanSpace ℝ (Fin (n + 1)), a ≠ b → 0 ≤ a 0 → ∀ v, IsPairTame C a b v →
      ∃ u : NearbyPair n, ‖u‖ ≤ C' ∧ fderiv ℝ nearbyPairMap (pairCoordinates a b) u = v := by
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  refine ⟨max (|C| * K) (|C| * ‖horizontalProj n‖) + |C|, by positivity, ?_⟩
  intro a b hab ha0 v hv
  obtain ⟨hv1, σ, lam, hlam, hlamσ, haσ, haσ', hDσ, hDσ'⟩ := hv
  have hC : 0 ≤ C := (norm_nonneg _).trans hv1
  rw [abs_of_nonneg hC]
  set D := coordinateNorm (b - a) with hDdef
  set T := max (a 0) D with hTdef
  have hD : 0 < D := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hT : 0 < T := lt_max_of_lt_right hD
  set C' := max (C * K) (C * ‖horizontalProj n‖) + C
  have hCK : C * K ≤ C' := le_add_of_le_of_nonneg (le_max_left _ _) hC
  have hCH : C * ‖horizontalProj n‖ ≤ C' := le_add_of_le_of_nonneg (le_max_right _ _) hC
  have hCC : C ≤ C' := le_add_of_nonneg_left (le_max_of_le_left (by positivity))
  have hC' : 0 ≤ C' := hC.trans hCC
  have hmap : (pairCoordinates a b).2.1 = T ∧
      (pairCoordinates a b).2.2.1 = (a 0 / T) • EuclideanSpace.single 0 1 ∧
      (pairCoordinates a b).2.2.2.1 = D / T ∧
      (pairCoordinates a b).2.2.2.2 = D⁻¹ • (b - a) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hc2, hc3, hc4, hc5⟩ := hmap
  have hhor : ‖horizontalProj n v.1‖ ≤ C' :=
    (((horizontalProj n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))).trans ((mul_comm _ _).le.trans hCH)
  have hsingle : ∀ s : ℝ, |s| ≤ C →
      ‖s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ C' := fun s hs => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact hs.trans hCC
  by_cases hTσ : T ≤ σ
  · -- both scales move with the scaling
    refine ⟨(horizontalProj n v.1, lam * T, 0, 0, 0), ?_, ?_⟩
    · simp only [Prod.norm_def, norm_zero, max_le_iff]
      exact ⟨hhor, by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact ((mul_le_mul_of_nonneg_left hTσ hlam).trans hlamσ).trans hCC, hC', hC', hC'⟩
    · rw [fderiv_nearbyPairMap, hc2, hc3, hc4, hc5]
      have h1 := haσ ((le_max_left _ _).trans hTσ)
      have h2 := hDσ ((le_max_right _ _).trans hTσ)
      have e1 : horizontalLift n (horizontalProj n v.1) +
          (lam * T) • ((a 0 / T) • EuclideanSpace.single 0 (1 : ℝ)) = v.1 := by
        rw [smul_smul, mul_assoc, mul_div_cancel₀ _ hT.ne', ← h1, horizontalLift_add_vertical]
      refine Prod.ext ?_ ?_
      · simpa using e1
      · simp only [smul_zero, zero_smul, add_zero, smul_add]
        have hs : lam * T * (D / T) * D⁻¹ = lam := by field_simp
        rw [← add_assoc, e1, smul_smul, smul_smul, hs, ← h2, add_sub_cancel]
  · rw [not_le] at hTσ
    have hlamT : lam * σ ≤ C * T := by
      rcases max_choice (a 0) D with h | h
      · rw [hTdef, h] at hTσ ⊢; exact (haσ' hTσ).2
      · rw [hTdef, h] at hTσ ⊢; exact (hDσ' hTσ).2
    have hv0 : |v.1 0 / T| ≤ C := by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
      by_cases h : a 0 ≤ σ
      · rw [haσ h, abs_mul, abs_of_nonneg hlam, abs_of_nonneg ha0]
        exact (mul_le_mul_of_nonneg_left h hlam).trans hlamT
      · exact (haσ' (not_le.1 h)).1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
    have e1 : horizontalLift n (horizontalProj n v.1) +
        T • ((v.1 0 / T) • EuclideanSpace.single 0 (1 : ℝ)) = v.1 := by
      rw [smul_smul, mul_div_cancel₀ _ hT.ne', horizontalLift_add_vertical]
    by_cases hDle : D ≤ σ
    · -- only the separation moves with the scaling
      refine ⟨(horizontalProj n v.1, 0, (v.1 0 / T) • EuclideanSpace.single 0 1, lam * D / T, 0),
        ?_, ?_⟩
      · simp only [Prod.norm_def, norm_zero, max_le_iff]
        refine ⟨hhor, hC', hsingle _ hv0, ?_, hC'⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hT]
        exact ((mul_le_mul_of_nonneg_left hDle hlam).trans hlamT).trans
          (mul_le_mul_of_nonneg_right hCC hT.le)
      · rw [fderiv_nearbyPairMap, hc2, hc3, hc4, hc5]
        refine Prod.ext ?_ ?_
        · simpa using e1
        · simp only [smul_zero, zero_smul, add_zero, smul_add, zero_add]
          have hs : T * (lam * D / T) * D⁻¹ = lam := by field_simp
          rw [← add_assoc, e1, smul_smul, smul_smul, hs, ← hDσ hDle, add_sub_cancel]
    · rw [not_le] at hDle
      refine ⟨(horizontalProj n v.1, 0, (v.1 0 / T) • EuclideanSpace.single 0 1, 0,
        D⁻¹ • (v.2 - v.1)), ?_, ?_⟩
      · simp only [Prod.norm_def, norm_zero, max_le_iff]
        refine ⟨hhor, hC', hsingle _ hv0, hC', (hKle _).trans (le_trans ?_ hCK)⟩
        rw [mul_comm C K]
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK)
        rw [coordinateNorm_smul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD, mul_comm]
        exact (hDσ' hDle).1
      · rw [fderiv_nearbyPairMap, hc2, hc3, hc4, hc5]
        refine Prod.ext ?_ ?_
        · simpa using e1
        · simp only [zero_smul, add_zero, smul_add, zero_add]
          rw [← add_assoc, e1, smul_smul, smul_smul, mul_div_cancel₀ _ hT.ne',
            mul_inv_cancel₀ hD.ne', one_smul, add_sub_cancel]

variable {P : PolarisedManifold n}

/-- A smooth form on the two-point space is bounded, near the diagonal in one chart, on velocities
with bounded lifts to the coordinates of nearby pairs. -/
theorem exists_nearbyPair_lift_bound {q : ℕ} {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (x₀ : P.M) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡∂ (n + 1)) x₀).target) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, ∃ u : NearbyPair n, ‖u‖ ≤ C ∧
          fderiv ℝ nearbyPairMap (pairCoordinates a b) u = v i) →
        |Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η (a, b) v| ≤ R := by
  obtain ⟨F, hF, hFeq⟩ := hη.2 x₀
  obtain ⟨K₁, hK₁, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn (f := fun a => a) continuousOn_id
  have hhalf : ∀ a ∈ K, 0 ≤ a 0 := fun a ha => by
    have h := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x₀ (hKt ha)
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  let coordNormK : ℝ := ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))‖
  let R₁ : ℝ := max (max (‖horizontalProj n‖ * R₀) (max R₀ (coordNormK * (2 * R₀)))) (max 1 K₁)
  let Q : Set (NearbyPair n) := Metric.closedBall 0 R₁ ∩
    {c | 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.2.1 ∧ coordinateNorm c.2.2.2.2 = 1 ∧ 0 ≤ c.2.2.1 0 ∧
      0 ≤ (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 ∧ 1 ≤ c.2.2.1 0 + c.2.2.2.1 ∧
      nearbyPairMap c ∈ K ×ˢ K}
  have hQ : IsCompact Q := by
    refine (isCompact_closedBall (0 : NearbyPair n) R₁).inter_right ?_
    simp only [Set.ofPred_and]
    refine (isClosed_le continuous_const (by fun_prop)).inter <|
      (isClosed_le continuous_const (by fun_prop)).inter <|
      (isClosed_eq (continuous_coordinateNorm.comp (by fun_prop)) continuous_const).inter <|
      (isClosed_le continuous_const (by fun_prop)).inter <|
      (isClosed_le continuous_const (by fun_prop)).inter <|
      (isClosed_le continuous_const (by fun_prop)).inter ?_
    exact (hK.prod hK).isClosed.preimage continuous_nearbyPairMap
  have hQsub : Q ⊆ nearbyPairDomain P x₀ := by
    rintro c ⟨-, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, fun h0 => ?_, h4, h5, ?_, hKt h7.1, hKt h7.2⟩
    · rw [h0] at h3
      simp [coordinateNorm] at h3
    · by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2]
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn (hF.continuousOn.mono hQsub)
  refine ⟨max R 0 * |C| ^ q, by positivity, fun a ha b hb hab v hv => ?_⟩
  have ha0 := hhalf a ha
  have hb0 := hhalf b hb
  set D := coordinateNorm (b - a) with hDdef
  set T := max (a 0) D with hTdef
  have hD : 0 < D := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hT : 0 < T := lt_max_of_lt_right hD
  have hDR : D ≤ coordNormK * (2 * R₀) := by
    refine (((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ 2 * R₀ := by linarith [hR₀ a ha, hR₀ b hb]
  have ha0R : a 0 ≤ R₀ :=
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le a 0))).trans
      (hR₀ a ha)
  have hp0 : (pairCoordinates a b).2.2.1 0 = a 0 / T := by
    change ((a 0 / T) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = _
    simp
  have hmem : pairCoordinates a b ∈ Q := by
    refine ⟨?_, hT.le, (div_pos hD hT).le, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp only [pairCoordinates, Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (((horizontalProj n).le_opNorm a).trans (mul_le_mul_of_nonneg_left (hR₀ a ha)
          (norm_nonneg _))).trans (le_max_of_le_left (le_max_left _ _))
      · rw [← hDdef, ← hTdef, Real.norm_eq_abs, abs_of_pos hT]
        exact le_max_of_le_left (le_max_of_le_right (max_le_max ha0R hDR))
      · rw [← hDdef, ← hTdef, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact (div_le_one hT |>.2 (le_max_left _ _)).trans
          (le_max_of_le_right (le_max_left _ _))
      · rw [← hDdef, ← hTdef, Real.norm_eq_abs, abs_of_pos (div_pos hD hT)]
        exact (div_le_one hT |>.2 (le_max_right _ _)).trans
          (le_max_of_le_right (le_max_left _ _))
      · refine (hKle _).trans ?_
        rw [coordinateNorm_smul, ← hDdef, abs_of_pos (inv_pos.2 hD), inv_mul_cancel₀ hD.ne',
          mul_one]
        exact le_max_of_le_right (le_max_right _ _)
    · change coordinateNorm (D⁻¹ • (b - a)) = 1
      rw [coordinateNorm_smul, ← hDdef, abs_of_pos (inv_pos.2 hD), inv_mul_cancel₀ hD.ne']
    · rw [hp0]; positivity
    · have h : ((pairCoordinates a b).2.2.1 + (pairCoordinates a b).2.2.2.1 •
          (pairCoordinates a b).2.2.2.2) 0 = b 0 / T := by
        change ((a 0 / T) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
          (D / T) • (D⁻¹ • (b - a))) 0 = _
        simp
        field_simp
        ring
      rw [h]; positivity
    · rw [hp0]
      change 1 ≤ a 0 / T + D / T
      rw [← add_div, le_div_iff₀ hT, one_mul]
      exact max_le (le_add_of_nonneg_right hD.le) (le_add_of_nonneg_left ha0)
    · rw [nearbyPairMap_pairCoordinates hab]
      exact ⟨ha, hb⟩
  choose u hu huv using hv
  have hval : Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η (a, b) v =
      F (pairCoordinates a b) u := by
    rw [hFeq _ (hQsub hmem) hT (div_pos hD hT),
      ContinuousAlternatingMap.compContinuousLinearMap_apply, nearbyPairMap_pairCoordinates hab]
    exact congrArg _ (funext fun i => (huv i).symm)
  rw [hval, ← Real.norm_eq_abs]
  refine ((F _).le_opNorm u).trans (mul_le_mul ((hR _ hmem).trans (le_max_left _ _)) ?_
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _))
  calc ∏ i, ‖u i‖ ≤ ∏ _i : Fin q, |C| :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (hu i).trans (le_abs_self C)
    _ = |C| ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A smooth form on the two-point space is bounded, near the diagonal in one chart, on velocities
respecting the scales. -/
theorem exists_nearbyPair_bound {q : ℕ} {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (x₀ : P.M) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡∂ (n + 1)) x₀).target) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, IsPairTame C a b (v i)) →
        |Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η (a, b) v| ≤ R := by
  obtain ⟨C', -, hlift⟩ := exists_lift_of_isPairTame (n := n) C
  obtain ⟨R, hR0, hR⟩ := exists_nearbyPair_lift_bound hη x₀ hK hKt C'
  refine ⟨R, hR0, fun a ha b hb hab v hv => hR a ha b hb hab v fun i => hlift a b hab ?_ _ (hv i)⟩
  have h := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x₀ (hKt ha)
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  exact h

end BVBFV
