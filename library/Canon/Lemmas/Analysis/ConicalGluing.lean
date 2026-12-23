/-
Homogeneous maps near the identity are glued to homeomorphisms.
-/
import Canon.Lemmas.Analysis.ConicalPartition
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Gluing homogeneous maps near the identity

Open cones cover a finite-dimensional vector space away from the origin, and each has a homogeneous
map that differs from the identity by a map of small Lipschitz constant.  A partition of unity that
is constant along the rays glues them to a homeomorphism of the space.  It is a local diffeomorphism
where the given maps are smooth.

## Main result

* `ConicalPartition.exists_glued`
-/

open Manifold ContDiff Topology NNReal Set Filter

noncomputable section

namespace ConicalPartition

/-- A bounded factor that varies little along the spheres keeps small Lipschitz constants small. -/
theorem lipschitzWith_smul {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : E → ℝ} {f : E → F} {B C ε : ℝ≥0} (hB : ∀ x, |ρ x| ≤ B)
    (hC : ∀ x y, |ρ x - ρ y| * ‖y‖ ≤ C * ‖x - y‖) (hf : LipschitzWith ε f) (h0 : f 0 = 0) :
    LipschitzWith ((B + C) * ε) fun x => ρ x • f x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : ‖f x - f y‖ ≤ ε * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul x y
  have h2 : ‖f y‖ ≤ ε * ‖y‖ := by
    simpa only [dist_eq_norm, h0, sub_zero] using hf.dist_le_mul y 0
  rw [dist_eq_norm, dist_eq_norm,
    show ρ x • f x - ρ y • f y = ρ x • (f x - f y) + (ρ x - ρ y) • f y by module]
  calc ‖ρ x • (f x - f y) + (ρ x - ρ y) • f y‖
      ≤ |ρ x| * ‖f x - f y‖ + |ρ x - ρ y| * ‖f y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ B * (ε * ‖x - y‖) + |ρ x - ρ y| * (ε * ‖y‖) := by
        gcongr
        exact hB x
    _ = B * (ε * ‖x - y‖) + ε * (|ρ x - ρ y| * ‖y‖) := by ring
    _ ≤ B * (ε * ‖x - y‖) + ε * (C * ‖x - y‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hC x y) ε.coe_nonneg) _
    _ = ↑((B + C) * ε) * ‖x - y‖ := by
        push_cast
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {U : ι → Set E}

/-- **Gluing homogeneous maps near the identity.** -/
theorem exists_glued (hU : ∀ i, IsOpen (U i))
    (hr : ∀ i, ∀ r : ℝ, 0 < r → ∀ x ∈ U i, r • x ∈ U i) (hc : ∀ x ≠ 0, ∃ i, x ∈ U i) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ K : ι → E → E, (∀ i, LipschitzWith η fun x => K i x - x) →
      (∀ i, ∀ r : ℝ, 0 ≤ r → ∀ x, K i (r • x) = r • K i x) →
      ∃ G : E → E, Continuous G ∧ Function.Bijective G ∧
        (∀ r : ℝ, 0 ≤ r → ∀ x, G (r • x) = r • G x) ∧
        (∀ x ≠ 0, ∀ V : Set E, Convex ℝ V → (∀ i, x ∈ U i → K i x ∈ V) → G x ∈ V) ∧
        (∀ x ≠ 0, ∀ i, (∀ j, x ∈ U j → j = i) → G =ᶠ[𝓝 x] K i) ∧
        ∀ W : Set E, IsOpen W → (0 : E) ∉ W → (∀ x ∈ W, ∀ i, x ∈ U i → ContDiffAt ℝ ∞ (K i) x) →
          ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G x := by
  obtain ⟨ρ, C, h0, h1, hs, hd, hz, hC⟩ := exists_partition hU hr hc
  -- a bound for the factors, also at the origin
  set B : ℝ≥0 := 1 + ∑ i, ‖ρ i 0‖₊ with hB
  have hρB (i : ι) (x : E) : |ρ i x| ≤ B := by
    have h2 : 0 ≤ ∑ i, |ρ i 0| := Finset.sum_nonneg fun i _ => abs_nonneg _
    push_cast [hB]
    simp only [Real.norm_eq_abs]
    rcases eq_or_ne x 0 with rfl | hx
    · linarith [Finset.single_le_sum (fun j _ => abs_nonneg (ρ j 0)) (Finset.mem_univ i)]
    · rw [abs_of_nonneg (h0 i x)]
      linarith [Finset.single_le_sum (fun j _ => h0 j x) (Finset.mem_univ i), h1 x hx]
  set D : ℝ≥0 := Fintype.card ι * (B + C) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(2 * D)⁻¹, by positivity, fun K hK hKr => ?_⟩
  have hK0 (i : ι) : K i 0 = 0 := by simpa using hKr i 0 le_rfl 0
  set P : E → E := fun x => ∑ i, ρ i x • (K i x - x) with hP
  have hPL : LipschitzWith (2⁻¹ : ℝ≥0) P := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h2 (i : ι) : ‖ρ i x • (K i x - x) - ρ i y • (K i y - y)‖ ≤
        ((B + C) * (2 * D)⁻¹ : ℝ≥0) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using (lipschitzWith_smul (hρB i) (hC i) (hK i)
        (by rw [hK0, sub_zero])).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, hP, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun i _ => h2 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 : (Fintype.card ι * ((B + C) * (2 * D)⁻¹) : ℝ≥0) ≤ 2⁻¹ := by
      rw [mul_inv, mul_left_comm _ 2⁻¹, mul_left_comm _ 2⁻¹]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hD0, hD]
      exact le_self_add
    exact_mod_cast h3
  have hP1 : (2⁻¹ : ℝ≥0) < 1 := by norm_num
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hG {x : E} (hx : x ≠ 0) : x + P x = ∑ i, ρ i x • K i x := by
    simp only [hP, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1 x hx, one_smul,
      add_sub_cancel]
  refine ⟨fun x => x + P x, continuous_id.add hPL.continuous,
    (LipschitzPerturbation.homeomorph P hPL hP1).bijective, fun r hr x => ?_, fun x hx V hV h => ?_,
    fun x hx i hi => ?_, fun W hW hW0 hd' x hx => ?_⟩
  · rcases hr.eq_or_lt with rfl | hr0
    · simp [hP, hK0]
    · simp only [hP, hs _ _ hr0, hKr _ _ hr, ← smul_sub, smul_comm _ r, ← Finset.smul_sum, smul_add]
  · beta_reduce
    rw [hG hx, ← Finset.sum_filter_of_ne (p := fun i => ρ i x ≠ 0) fun i _ h h' => h (by simp [h'])]
    refine hV.sum_mem (fun i _ => h0 i x) ?_ fun i hi => h i ?_
    · rw [Finset.sum_filter_ne_zero, h1 x hx]
    · by_contra hxi
      exact (Finset.mem_filter.1 hi).2 (hz i x hx hxi).self_of_nhds
  · have h2 : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → ρ j y = 0 :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
        hz j x hx fun h => hj (hi j h)
    filter_upwards [h2, isOpen_ne.mem_nhds hx] with y h2 hy
    have h3 := h1 y hy
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ => h2 j] at h3
    rw [hG hy, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
      rw [h2 j hj, zero_smul], h3, one_smul]
  · have hPW (y : E) (hy : y ∈ W) : ContDiffAt ℝ ∞ P y := by
      have hy0 : y ≠ 0 := fun h => hW0 (h ▸ hy)
      refine ContDiffAt.sum fun i _ => ?_
      by_cases hi : y ∈ U i
      · exact (hd i y hy0).smul ((hd' y hy i hi).sub contDiffAt_id)
      · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
        filter_upwards [hz i y hy0 hi] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
    have hx' : ‖fderiv ℝ P x‖ < 1 := LipschitzPerturbation.norm_fderiv_lt_one hPL hP1 x
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (f' := (LipschitzPerturbation.oneAddEquiv _ hx' : E →L[ℝ] E)) ?_ ?_ ?_
    · filter_upwards [hW.mem_nhds hx] with y hy using contDiffAt_id.add (hPW y hy)
    · rw [LipschitzPerturbation.coe_oneAddEquiv]
      exact (hasFDerivAt_id x).add ((hPW x hx).differentiableAt (by simp)).hasFDerivAt
    · exact (LipschitzPerturbation.oneAddEquiv _ hx').bijective

end ConicalPartition
