/-
The times along the orbits of a band of saddles.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandOrbits
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandTimeModel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModel

/-!
# Times along a band

A time on the product of the line and the first slice of a band, off the half lines of non-negative
height over the cores, increasing in the height: the height far down, the height plus the exit time
and a constant far up, and over the tubes differing from the time of the middle of the box by a
function smooth on all of each handle.

## Main definitions and results

* `BordismPresentation.Signature.IsBandTime`: such a time.
* `BordismPresentation.Signature.IsFlowBand.exists_bandTime`: its existence.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Canon MonotoneInterpolation
open Canon.RokhlinTrace
open Canon.BorromeanTubes (squeeze)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier] [Nonempty Y'.carrier]

open IsFlowBand (cores)

/-- The crossing time in the radius. -/
theorem crossTime_eq {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    crossTime q = Real.log (1 + ‖q.2‖ ^ 2) / 2 - Real.log ‖q.2‖ := by
  rw [crossTime, squeeze_one, norm_smul, Real.norm_of_nonneg (squeezeScale_pos _).le,
    Real.log_mul (squeezeScale_pos _).ne' (norm_ne_zero_iff.2 hq), squeezeScale, Real.log_inv,
    Real.log_sqrt (by positivity)]
  ring

/-- The radius in the core is the first radius of the point of the handle. -/
theorem coreRadius_eq_norm {q : (Circle × ℂ) × ℝ} (hq : q ∈ handleTarget) :
    coreRadius q = ‖(handleUntube q).1‖ := by
  conv_lhs => rw [← handleTube_handleUntube hq]
  rw [coreRadius_handleTube]

/-- The heights and points at which the time of a band is defined. -/
def bandDomain (φ : ℝ → X → X) (κ : Y.carrier → X) (c : J → ℂ × ℂ → X) :
    Set (ℝ × Y.carrier) :=
  {p | p.1 < 0 ∨ p.2 ∉ cores φ κ c}

/-- A time for a band with exit offset `C`, switched out of the heights between `-M` and `M`,
differing from the time of the middle of the `j`-th box by `D j`. -/
structure IsBandTime (φ : ℝ → X → X) (κ : Y.carrier → X) (κ' : Y'.carrier → X)
    (c : J → ℂ × ℂ → X) (C M : ℝ) (S : ℝ × Y.carrier → ℝ) (D : J → ℂ × ℂ → ℝ) : Prop where
  two_le : 2 ≤ M
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ S (bandDomain φ κ c)
  deriv_pos : ∀ p ∈ bandDomain φ κ c,
    ∃ d, 0 < d ∧ HasDerivAt (fun T => S (T, p.2)) d p.1
  low : ∀ T y, T ≤ -M → S (T, y) = T
  high : ∀ T y, y ∉ cores φ κ c → M ≤ T → S (T, y) = T + (exitTime φ κ κ' y + C)
  contDiff : ∀ j, ContDiff ℝ ∞ (D j)
  handle_eq : ∀ j (p : ℂ × ℂ), p.1 ≠ 0 →
    S ((handleTube p).2, (sideCoord φ κ (c j) (handleTube p).1).2) =
      (sideCoord φ κ (c j) (handleTube p).1).1 - Real.log ‖p.1‖ + D j p
  eventually_zero : ∀ j, D j =ᶠ[𝓝 0] 0
  cocore_deriv : ∀ j (v : Circle) (r : ℝ), 0 < r →
    ∃ d, HasDerivAt (fun r : ℝ => D j (0, r • (v : ℂ))) d r ∧ 0 < 1 + r * d
  cocore_high : ∀ j (v : Circle) (r : ℝ), 0 < r → M ≤ r ^ 2 →
    D j (0, r • (v : ℂ)) = r ^ 2 + C + (cofootCoord φ κ' (c j) (v, 0)).1 - Real.log r

namespace IsFlowBand

variable (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
  (h : IsFlowBand φ A A' κ κ' c)

include hA hA' h in
/-- The exit time and map are smooth off the cores. -/
theorem contMDiffAt_exit {y : Y.carrier} (hy : y ∉ cores φ κ c) :
    ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun y => invFun (orbitPoint φ κ') (κ y)) y :=
  (contMDiffAt_invFun_orbitPoint hA'.isLocalDiffeomorph_orbitPoint hA'.injective
    ((h.mem_range_exit_iff hA hA' y).2 hy)).comp y (hA.slice.contMDiff y)

include hA hA' h in
/-- The feet of the other sides and their times are smooth. -/
theorem contMDiff_cofootCoord (j : J) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cofootCoord φ κ' (c j)) := by
  refine contMDiff_sideCoord (φ := fun t => φ (-t))
    (isLocalDiffeomorph_orbitPoint_reverse hA'.isLocalDiffeomorph_orbitPoint) ?_
    (h.isFlowBox j).swap fun q => range_orbitPoint_reverse.symm ▸ h.coside_mem_range hA hA' j q
  rintro ⟨t, y⟩ ⟨t', y'⟩ e
  simpa using hA'.injective (a₁ := (-t, y)) (a₂ := (-t', y')) e

omit [Nonempty Y'.carrier] in
include hA h in
/-- The cores are closed. -/
theorem isClosed_cores [Finite J] : IsClosed (cores φ κ c) :=
  isClosed_iUnion_of_finite fun j => (isCompact_range
    ((h.isOpenEmbedding_foot hA j).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

omit [Nonempty Y'.carrier] in
include hA h in
/-- The domain of the times is open. -/
theorem isOpen_bandDomain [Finite J] : IsOpen (bandDomain φ κ c) :=
  (isOpen_lt continuous_fst continuous_const).union
    ((h.isClosed_cores hA).isOpen_compl.preimage continuous_snd)

include hA hA' h in
/-- Bounds on the times: the times between the sides and the slices over discs of radius two, and
the exit time off thin tubes. -/
theorem exists_bound [Finite J] : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    (∀ j (q : Circle × ℂ), ‖q.2‖ ≤ 2 →
      |(sideCoord φ κ (c j) q).1| ≤ B ∧ |(cofootCoord φ κ' (c j) q).1| ≤ B) ∧
    ∀ y, (∀ j q, ‖q.2‖ < 1 → (sideCoord φ κ (c j) q).2 ≠ y) → 0 ≤ exitTime φ κ κ' y + C := by
  set S : Set (Circle × ℂ) := univ ×ˢ closedBall 0 2
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall 0 2)
  have hb : ∀ j, ∃ B, ∀ q ∈ S,
      |(sideCoord φ κ (c j) q).1| ≤ B ∧ |(cofootCoord φ κ' (c j) q).1| ≤ B := fun j => by
    obtain ⟨B₁, h₁⟩ := hS.exists_bound_of_continuousOn (continuous_fst.comp
      (contMDiff_sideCoord hA.isLocalDiffeomorph_orbitPoint hA.injective (h.isFlowBox j)
        (h.sidePoint_mem_range j)).continuous).continuousOn
    obtain ⟨B₂, h₂⟩ := hS.exists_bound_of_continuousOn
      (continuous_fst.comp (h.contMDiff_cofootCoord hA hA' j).continuous).continuousOn
    exact ⟨max B₁ B₂, fun q hq => ⟨(h₁ q hq).trans (le_max_left _ _),
      (h₂ q hq).trans (le_max_right _ _)⟩⟩
  choose B hB using hb
  obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
  set K₀ : Set Y.carrier :=
    (⋃ j, (fun q => (sideCoord φ κ (c j) q).2) '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ with hK₀
  have hK : IsCompact K₀ := (isOpen_iUnion fun j => (h.isOpenEmbedding_foot hA j).isOpenMap _
    (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
  have hcont : ContinuousOn (exitTime φ κ κ') K₀ := fun y hy => by
    refine (ContinuousAt.neg (continuousAt_fst.comp (h.contMDiffAt_exit hA hA' fun hc => hy ?_
      ).continuousAt)).continuousWithinAt
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨j, (z, 0), ⟨mem_univ _, by simp⟩, hz⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max B₀ 0, max C 0, le_max_right _ _, le_max_right _ _, fun j q hq => ?_, fun y hy => ?_⟩
  · have hmem : q ∈ S := ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩
    have hle : B j ≤ max B₀ 0 := (hB₀ (mem_range_self j)).trans (le_max_left _ _)
    exact ⟨((hB j q hmem).1).trans hle, ((hB j q hmem).2).trans hle⟩
  · have hmem : y ∈ K₀ := fun hm => by
      obtain ⟨j, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hm
      exact hy j q (mem_ball_zero_iff.1 hq) he
    linarith [(abs_le.1 (hC y hmem)).1, le_max_left C 0]

include hA hA' h in
/-- A band has a time. -/
theorem exists_bandTime [Finite J] :
    ∃ C M S D, IsBandTime φ κ κ' c C M S D := by
  obtain ⟨B, C, hB, hC0, hbd, hexit⟩ := h.exists_bound hA hA'
  set M : ℝ := 2 * B + 6 with hMdef
  have hM : 2 ≤ M := by linarith
  -- the pieces
  let ft : J × (Circle × ℂ) → Y.carrier := fun a => (sideCoord φ κ (c a.1) a.2).2
  have hft : Injective ft := fun a b e =>
    Prod.ext (h.foot_injective hA e).1 (h.foot_injective hA e).2
  let cut : Circle × ℂ → ℝ := fun q => 1 - switch 1 4 (‖q.2‖ ^ 2)
  have hcut0 : ∀ q : Circle × ℂ, 2 ≤ ‖q.2‖ → cut q = 0 := fun q hq => by
    simp only [cut]
    rw [switch_of_ge (by norm_num) (by nlinarith), sub_self]
  have hcut1 : ∀ q : Circle × ℂ, ‖q.2‖ ≤ 1 → cut q = 1 := fun q hq => by
    simp only [cut]
    rw [switch_of_le (by norm_num) (by nlinarith [norm_nonneg q.2]), sub_zero]
  let mid : J → Circle × ℂ → ℝ → ℝ := fun j q T =>
    (sideCoord φ κ (c j) q).1 + -Real.log (coreRadius (q, T))
  let mix : J → ℝ × (Circle × ℂ) → ℝ := fun j u =>
    (1 - cut u.2) * directTime M (exitTime φ κ κ' (ft (j, u.2)) + C) u.1 +
      cut u.2 * middledTime M (exitTime φ κ κ' (ft (j, u.2)) + C) (mid j u.2 u.1) u.1
  let S : ℝ × Y.carrier → ℝ := fun p => extend ft (fun a => mix a.1 (p.1, a.2))
    (fun y => directTime M (exitTime φ κ κ' y + C) p.1) p.2
  have hSft : ∀ T j q, S (T, (sideCoord φ κ (c j) q).2) = mix j (T, q) := fun T j q =>
    hft.extend_apply (fun a => mix a.1 (T, a.2)) _ (j, q)
  have hSout : ∀ T y, (∀ j q, ‖q.2‖ < 2 → (sideCoord φ κ (c j) q).2 ≠ y) →
      S (T, y) = directTime M (exitTime φ κ κ' y + C) T := fun T y hy => by
    by_cases hr : ∃ a, ft a = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      rw [hSft]
      simp only [mix, hcut0 q (not_lt.1 fun hlt => hy j q hlt rfl), sub_zero, one_mul, zero_mul,
        add_zero]
    · exact extend_apply' _ _ _ hr
  let Dax : J → ℂ × ℂ → ℝ := fun j p => switch (M - 1) M (handleTube p).2 *
    ((handleTube p).2 + C + (cofootCoord φ κ' (c j) (handleTube p.swap).1).1 - Real.log ‖p.2‖ +
      Real.log (1 + (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)) / 2)
  let U : Set (ℂ × ℂ) := {p | -1 < (handleTube p).2 ∧ ‖p.1‖ * ‖p.2‖ < 1}
  let D : J → ℂ × ℂ → ℝ := fun j p => open Classical in if p ∈ U then Dax j p else
    mix j ((handleTube p).2, (handleTube p).1) -
      ((sideCoord φ κ (c j) (handleTube p).1).1 - Real.log ‖p.1‖)
  -- the estimates in a handle
  have hnorm : ∀ {q : Circle × ℂ} {T : ℝ}, (q, T) ∈ handleTarget →
      ‖(handleUntube (q, T)).1‖ * ‖(handleUntube (q, T)).2‖ = ‖q.2‖ := fun {q T} hq => by
    conv_rhs => rw [← show (handleTube (handleUntube (q, T))).1 = q by
      rw [handleTube_handleUntube hq]]
    simp [handleTube]
  have hearly : ∀ j q T, (q, T) ∈ handleTarget → ‖q.2‖ ≤ 2 → T ∈ Icc (-M) (-M + 1) →
      0 ≤ mid j q T - T := fun j q T hq hn hT => by
    have h₁ := log_norm_fst_le (p := handleUntube (q, T)) ((hnorm hq).trans_le hn)
      (by rw [handleTube_handleUntube hq]; linarith [hT.2])
    rw [← coreRadius_eq_norm hq, handleTube_handleUntube hq] at h₁
    have := (abs_le.1 (hbd j q hn).1).1
    simp only [mid]
    linarith [hT.2]
  have hlate : ∀ j q T, q.2 ≠ 0 → ‖q.2‖ ≤ 2 → T ∈ Icc (M - 1) M →
      0 ≤ T + (exitTime φ κ κ' (ft (j, q)) + C) - mid j q T := fun j q T hq0 hn hT => by
    have hq : (q, T) ∈ handleTarget := .inl hq0
    have h₂ := log_norm_snd_le (p := handleUntube (q, T)) ((hnorm hq).trans_le hn)
      (by rw [handleTube_handleUntube hq]; linarith [hT.1])
    rw [handleTube_handleUntube hq] at h₂
    have hpos := coreRadius_pos hq
    have hy : ‖(handleUntube (q, T)).2‖ = ‖q.2‖ / coreRadius (q, T) := by
      rw [eq_div_iff hpos.ne', mul_comm, coreRadius_eq_norm hq, hnorm hq]
    rw [hy, Real.log_div (norm_ne_zero_iff.2 hq0) hpos.ne'] at h₂
    have he := (h.exitMap_tube hA hA' j hq0).2
    have := (abs_le.1 (hbd j (exchangeCircles q) ((norm_exchangeCircles_snd q).trans_le hn)).2).1
    have hm := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖q.2‖ ^ 2 by nlinarith [sq_nonneg ‖q.2‖])
    simp only [mid, ft]
    rw [he, crossTime_eq hq0]
    simp only at h₂
    linarith [hT.1]
  -- the derivative
  have hmixd : ∀ j T q, q.2 ≠ 0 ∨ T < 0 →
      ∃ d, 0 < d ∧ HasDerivAt (fun T => mix j (T, q)) d T := fun j T q hq => by
    have htar : (q, T) ∈ handleTarget := hq
    set e := exitTime φ κ κ' (ft (j, q)) + C with he
    have hcutle : cut q ≤ 1 := sub_le_self _ (switch_nonneg _ _ _)
    have hcutge : 0 ≤ cut q := sub_nonneg.2 (switch_le_one _ _ _)
    by_cases h1 : ‖q.2‖ ≤ 1
    · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_switched (e := e) (by linarith : 1 ≤ M)
        ((hasDerivAt_log_coreRadius htar).const_add (sideCoord φ κ (c j) q).1)
        (by have := (inner_sq_pos htar).1; simp only at this; positivity)
        (hearly j q T htar (h1.trans one_le_two)) fun hT => hlate j q T
          (hq.resolve_right fun h0 => by linarith [hT.1]) (h1.trans one_le_two) hT
      refine ⟨d, hd, hd'.congr_of_eventuallyEq (.of_forall fun T => ?_)⟩
      simp only [mix, hcut1 q h1, sub_self, zero_mul, zero_add, one_mul]
      rfl
    · have he0 : 0 ≤ e := hexit _ fun i q' hq' hh => by
        obtain ⟨-, rfl⟩ := h.foot_injective hA hh
        exact h1 hq'.le
      obtain ⟨d₁, hd₁, hd₁'⟩ := exists_hasDerivAt_direct (M := M) (e := e) (T := T) fun _ => he0
      by_cases h2 : 2 ≤ ‖q.2‖
      · refine ⟨d₁, hd₁, hd₁'.congr_of_eventuallyEq (.of_forall fun T => ?_)⟩
        simp only [mix, hcut0 q h2, sub_zero, one_mul, zero_mul, add_zero]
        rfl
      obtain ⟨d₂, hd₂, hd₂'⟩ := exists_hasDerivAt_switched (e := e) (by linarith : 1 ≤ M)
        ((hasDerivAt_log_coreRadius htar).const_add (sideCoord φ κ (c j) q).1)
        (by have := (inner_sq_pos htar).1; simp only at this; positivity)
        (hearly j q T htar (not_le.1 h2).le) fun hT => hlate j q T
          (fun h0 => h1 (by simp [h0])) (not_le.1 h2).le hT
      refine ⟨(1 - cut q) * d₁ + cut q * d₂, ?_,
        ((hd₁'.const_mul (1 - cut q)).add (hd₂'.const_mul (cut q))).congr_of_eventuallyEq
          (.of_forall fun _ => rfl)⟩
      rcases eq_or_lt_of_le hcutge with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith [mul_pos h0 hd₂, mul_nonneg (sub_nonneg.2 hcutle) hd₁.le]
  -- smoothness over the tubes
  have hcutsm : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ cut :=
    (contDiff_const.sub ((contDiff_switch 1 4).comp (contDiff_id.norm_sq ℝ))).contMDiff.comp
      contMDiff_snd
  have hsw : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
      fun u : ℝ × (Circle × ℂ) => switch a b u.1 := fun a b =>
    (contDiff_switch a b).contMDiff.comp contMDiff_fst
  have hmixsm : ∀ j (u : ℝ × (Circle × ℂ)), u.2.2 ≠ 0 ∨ u.1 < 0 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞ (mix j) u := fun j u hu => by
    have htar : (u.2, u.1) ∈ handleTarget := hu
    have hst : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun u : ℝ × (Circle × ℂ) => sideCoord φ κ (c j) u.2 :=
      (contMDiff_sideCoord hA.isLocalDiffeomorph_orbitPoint hA.injective (h.isFlowBox j)
        (h.sidePoint_mem_range j)).comp contMDiff_snd
    have hlog : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
        (fun u : ℝ × (Circle × ℂ) => -Real.log (coreRadius (u.2, u.1))) u := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun u : ℝ × (Circle × ℂ) => handleUntube (u.2, u.1)) u :=
        ContMDiffAt.comp u (g := handleUntube)
          (f := fun u : ℝ × (Circle × ℂ) => (u.2, u.1))
          (handleChart.contMDiffOn_invFun.contMDiffAt (handleChart.open_target.mem_nhds htar))
          (contMDiffAt_snd.prodMk contMDiffAt_fst)
      have hne : (handleUntube (u.2, u.1)).1 ≠ 0 := handleChart.map_target htar
      refine ((((contDiffAt_fst.norm ℝ hne).log (norm_ne_zero_iff.2 hne)).neg).contMDiffAt.comp u
        h1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_handleTarget.preimage
        (continuous_snd.prodMk continuous_fst)).mem_nhds htar] with w hw
      simp only [comp_apply]
      rw [coreRadius_eq_norm hw]
    have hmid : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
        (fun u : ℝ × (Circle × ℂ) => mid j u.2 u.1) u :=
      (contMDiff_fst.comp hst).contMDiffAt.add hlog
    have hearlyterm := ((hsw (-M) (-M + 1)) u).mul (hmid.sub contMDiffAt_fst)
    rcases ne_or_eq u.2.2 0 with h0 | h0
    · have he : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
          (fun u : ℝ × (Circle × ℂ) => exitTime φ κ κ' (ft (j, u.2)) + C) u :=
        (((contMDiffAt_fst.comp (ft (j, u.2)) (h.contMDiffAt_exit hA hA'
          fun hm => h0 ((h.foot_mem_cores_iff hA).1 hm))).neg).comp
            (f := fun u : ℝ × (Circle × ℂ) => ft (j, u.2)) u
            (contMDiff_snd.comp hst u)).add contMDiffAt_const
      exact ((contMDiffAt_const.sub ((hcutsm.comp contMDiff_snd) u)).mul
          (contMDiffAt_fst.add ((hsw (M - 1) M u).mul he))).add
        (((hcutsm.comp contMDiff_snd) u).mul ((contMDiffAt_fst.add hearlyterm).add
          ((hsw (M - 1) M u).mul ((contMDiffAt_fst.add he).sub hmid))))
    · -- near a core the exit time does not enter
      have hneg : u.1 < 0 := hu.resolve_left (not_not.2 h0)
      refine (contMDiffAt_fst.add hearlyterm).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hneg,
        (isOpen_lt (continuous_snd.snd.norm) continuous_const).mem_nhds
          (show ‖u.2.2‖ < (1 : ℝ) by simp [h0])] with w (hwT : w.1 < 0) (hwn : ‖w.2.2‖ < 1)
      simp only [mix, middledTime, directTime, hcut1 w.2 hwn.le,
        switch_of_le (sub_one_lt M) (show w.1 ≤ M - 1 by linarith), sub_self, zero_mul, zero_add,
        one_mul, add_zero]
      rfl
  -- the handle
  have hDeq : ∀ j (p : ℂ × ℂ), p.1 ≠ 0 → p ∈ U → mix j ((handleTube p).2, (handleTube p).1) -
      ((sideCoord φ κ (c j) (handleTube p).1).1 - Real.log ‖p.1‖) = Dax j p := by
    intro j p hp ⟨hT, hW⟩
    have hn : ‖(handleTube p).1.2‖ = ‖p.1‖ * ‖p.2‖ := by simp [handleTube]
    simp only [mix, hcut1 _ (hn.trans_le hW.le), sub_self, zero_mul, zero_add, one_mul, middledTime,
      switch_of_ge (lt_add_one (-M)) (show -M + 1 ≤ (handleTube p).2 by linarith), mid,
      Prod.mk.eta, coreRadius_handleTube, Dax]
    by_cases h2 : p.2 = 0
    · have : (handleTube p).2 ≤ M - 1 := by
        simp only [handleTube, h2, norm_zero]
        nlinarith [norm_nonneg p.1]
      rw [switch_of_le (sub_one_lt M) this]
      ring
    · have hq : (handleTube p).1.2 ≠ 0 := mul_ne_zero (by simpa using hp) h2
      rw [show ft (j, (handleTube p).1) = (sideCoord φ κ (c j) (handleTube p).1).2 from rfl,
        (h.exitMap_tube hA hA' j hq).2, exchangeCircles_handleTube hp h2, crossTime_eq hq, hn,
        show ((circleDir p.2, (‖p.2‖ : ℂ) * p.1) : Circle × ℂ) = (handleTube p.swap).1 from rfl,
        Real.log_mul (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 h2), mul_pow]
      ring
  have hUo : IsOpen U := (isOpen_lt continuous_const
    ((continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2))).inter
      (isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const)
  have hax : ∀ (v : Circle) (r : ℝ), 0 < r → ((0, r • (v : ℂ)) : ℂ × ℂ) ∈ U ∧
      ∀ j, Dax j (0, r • (v : ℂ)) =
        switch (M - 1) M (r ^ 2) * (r ^ 2 + C + (cofootCoord φ κ' (c j) (v, 0)).1 -
          Real.log r) := by
    intro v r hr
    have hn : ‖r • (v : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    have hT : (handleTube (0, r • (v : ℂ))).2 = r ^ 2 := by
      simp only [handleTube, hn, norm_zero]
      ring
    refine ⟨⟨by rw [hT]; nlinarith, by simp⟩, fun j => ?_⟩
    have hq : (handleTube ((0, r • (v : ℂ)) : ℂ × ℂ).swap).1 = (v, 0) := by
      simp only [handleTube, Prod.swap_prod_mk, mul_zero, Complex.real_smul]
      rw [circleDir_mul hr]
    simp only [Dax, hT, hq, hn]
    simp
  refine ⟨C, M, S, D, ⟨hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨T, y⟩ := p
    by_cases hr : ∃ a, ft a = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      have hloc := h.isLocalDiffeomorph_foot hA j q
      have hu : q.2 ≠ 0 ∨ T < 0 :=
        hp.elim .inr fun hc => .inl fun h0 => hc ((h.foot_mem_cores_iff hA).2 h0)
      have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
          (fun p : ℝ × Y.carrier => (p.1, hloc.localInverse p.2))
          (T, (sideCoord φ κ (c j) q).2) :=
        contMDiffAt_fst.prodMk (hloc.localInverse_contMDiffAt.comp (T, (sideCoord φ κ (c j) q).2)
          contMDiffAt_snd)
      have he : hloc.localInverse ((sideCoord φ κ (c j) q).2) = q :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      have hm := ContMDiffAt.comp (T, (sideCoord φ κ (c j) q).2)
        (g := mix j) (f := fun p : ℝ × Y.carrier => (p.1, hloc.localInverse p.2))
        (by simp only [he]; exact hmixsm j (T, q) hu) hi
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [(hloc.localInverse.open_source.preimage continuous_snd).mem_nhds
        (show (T, (sideCoord φ κ (c j) q).2).2 ∈ hloc.localInverse.source from
          hloc.localInverse_mem_source)] with w hw
      simp only [comp_apply]
      conv_lhs => rw [show w = (w.1, w.2) from rfl, ← hloc.localInverse_right_inv hw]
      exact hSft _ j _
    · push Not at hr
      have hyc : y ∉ cores φ κ c := fun hc => by
        obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
        exact hr (j, (z, 0)) hz
      have he : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × Y.carrier => directTime M (exitTime φ κ κ' p.2 + C) p.1) (T, y) :=
        contMDiffAt_fst.add (((contDiff_switch (M - 1) M).contMDiff.comp contMDiff_fst _).mul
          ((((contMDiffAt_fst.comp y (h.contMDiffAt_exit hA hA' hyc)).neg).comp (T, y)
            contMDiffAt_snd).add contMDiffAt_const))
      refine he.congr_of_eventuallyEq ?_
      have hcl : IsClosed (⋃ j, (fun q => (sideCoord φ κ (c j) q).2) ''
          (univ ×ˢ closedBall (0 : ℂ) 2)) :=
        isClosed_iUnion_of_finite fun j => ((isCompact_univ.prod (isCompact_closedBall 0 2)).image
          (h.isOpenEmbedding_foot hA j).continuous).isClosed
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (show y ∈ (⋃ j, (fun q => (sideCoord φ κ (c j) q).2) ''
            (univ ×ˢ closedBall (0 : ℂ) 2))ᶜ from fun hm => by
          obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hm
          exact hr (j, q) hq)] with w hw
      exact hSout _ _ fun j q hq he => hw (mem_iUnion.2 ⟨j, q,
        ⟨mem_univ _, mem_closedBall_zero_iff.2 hq.le⟩, he⟩)
  · rintro ⟨T, y⟩ hp
    by_cases hr : ∃ a, ft a = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      obtain ⟨d, hd, hd'⟩ := hmixd j T q
        (hp.elim .inr fun hc => .inl fun h0 => hc ((h.foot_mem_cores_iff hA).2 h0))
      exact ⟨d, hd, hd'.congr_of_eventuallyEq (.of_forall fun T => hSft T j q)⟩
    · have hout : ∀ T, S (T, y) = directTime M (exitTime φ κ κ' y + C) T := fun T =>
        hSout T y fun j q _ he => hr ⟨(j, q), he⟩
      obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_direct (M := M) (T := T)
        (e := exitTime φ κ κ' y + C) fun _ => hexit y fun j q _ he => hr ⟨(j, q), he⟩
      exact ⟨d, hd, hd'.congr_of_eventuallyEq (.of_forall hout)⟩
  · intro T y hT
    have h1 := switch_of_le (sub_one_lt M) (show T ≤ M - 1 by linarith)
    have h2 := switch_of_le (lt_add_one (-M)) hT
    by_cases hr : ∃ a, ft a = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      rw [hSft]
      simp only [mix, directTime, middledTime, h1, h2]
      ring
    · rw [hSout T y fun j q _ he => hr ⟨(j, q), he⟩, directTime, h1, zero_mul, add_zero]
  · intro T y hy hT
    have h1 := switch_of_ge (sub_one_lt M) hT
    have h2 := switch_of_ge (lt_add_one (-M)) (show -M + 1 ≤ T by linarith)
    by_cases hr : ∃ a, ft a = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      rw [hSft]
      simp only [mix, directTime, middledTime, h1, h2]
      ring
    · rw [hSout T y fun j q _ he => hr ⟨(j, q), he⟩, directTime, h1, one_mul]
  · intro j
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ U
    · have hev : D j =ᶠ[𝓝 p] Dax j := by
        filter_upwards [hUo.mem_nhds hp] with w hw using if_pos hw
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hT : ContDiff ℝ ∞ fun p : ℂ × ℂ => (handleTube p).2 :=
        (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
      rcases eq_or_ne p.2 0 with h2 | h2
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt hT.continuous continuous_const).mem_nhds
          (show (handleTube p).2 < M - 1 by
            simp only [handleTube, h2, norm_zero]
            nlinarith [norm_nonneg p.1])] with w (hw : (handleTube w).2 < M - 1)
        simp only [Dax, switch_of_le (sub_one_lt M) hw.le, zero_mul]
      · have hsw' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Prod.swap p :=
          (contDiff_snd.prodMk contDiff_fst).contMDiff p
        have hcf : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞
            (fun p : ℂ × ℂ => (cofootCoord φ κ' (c j) (handleTube p.swap).1).1) p :=
          ((contMDiff_fst.comp (h.contMDiff_cofootCoord hA hA' j)) _).comp p
            (contMDiffAt_fst.comp p ((handleChart.contMDiffOn_toFun.contMDiffAt
              (x := p.swap) (handleChart.open_source.mem_nhds h2)).comp p hsw'))
        exact ((contDiff_switch (M - 1) M).comp hT).contDiffAt.mul
          (((hT.contDiffAt.add contDiffAt_const).add
            (contMDiffAt_iff_contDiffAt.1 hcf)).sub
              ((contDiffAt_snd.norm ℝ h2).log (norm_ne_zero_iff.2 h2)) |>.add
                (((contDiffAt_const.add (((contDiff_fst (𝕜 := ℝ)).norm_sq ℝ).mul
                  (contDiff_snd.norm_sq ℝ)).contDiffAt).log (by positivity)).div_const 2))
    · have hp1 : p.1 ≠ 0 := fun h0 => hp
        ⟨show (-1 : ℝ) < ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 by
          rw [h0, norm_zero]; nlinarith [sq_nonneg ‖p.2‖], by simp [h0]⟩
      have hev : D j =ᶠ[𝓝 p] fun p => mix j ((handleTube p).2, (handleTube p).1) -
          ((sideCoord φ κ (c j) (handleTube p).1).1 - Real.log ‖p.1‖) := by
        filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hp1] with w hw
        by_cases hwU : w ∈ U
        · rw [show D j w = Dax j w from if_pos hwU]
          exact (hDeq j w hw hwU).symm
        · exact if_neg hwU
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hHT : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ handleTube p :=
        handleChart.contMDiffOn_toFun.contMDiffAt (handleChart.open_source.mem_nhds hp1)
      have hswapped : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
          (fun p => ((handleTube p).2, (handleTube p).1)) p :=
        (contMDiffAt_snd.comp p hHT).prodMk (contMDiffAt_fst.comp p hHT)
      refine contMDiffAt_iff_contDiffAt.1 (((hmixsm j _ ?_).comp p hswapped).sub ?_)
      · exact (handleTube_mem hp1).elim .inl .inr
      · refine ((contMDiffAt_fst.comp p ((contMDiff_sideCoord hA.isLocalDiffeomorph_orbitPoint
          hA.injective (h.isFlowBox j) (h.sidePoint_mem_range j) _).comp p
            (contMDiffAt_fst.comp p hHT)))).sub ?_
        exact ((contDiffAt_fst.norm ℝ hp1).log (norm_ne_zero_iff.2 hp1)).contMDiffAt
  · intro j p hp
    rw [hSft]
    by_cases hpU : p ∈ U
    · rw [show D j p = Dax j p from if_pos hpU, ← hDeq j p hp hpU]
      ring
    · rw [show D j p = _ from if_neg hpU]
      ring
  · intro j
    have hlt : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), (handleTube p).2 < M - 1 := by
      refine (isOpen_lt ?_ continuous_const).mem_nhds (show (handleTube (0 : ℂ × ℂ)).2 < M - 1 by
        simp [handleTube]; linarith)
      exact (continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2)
    filter_upwards [hUo.mem_nhds (show (0 : ℂ × ℂ) ∈ U by simp [U, handleTube]), hlt] with p hp hp'
    rw [show D j p = Dax j p from if_pos hp]
    simp only [Dax, switch_of_le (sub_one_lt M) hp'.le, zero_mul, Pi.zero_apply]
  · intro j v r hr
    set G : ℝ → ℝ := fun r => r ^ 2 + C + (cofootCoord φ κ' (c j) (v, 0)).1 - Real.log r
    set s := switch (M - 1) M (r ^ 2)
    set s' := deriv (switch (M - 1) M) (r ^ 2)
    refine ⟨s' * (2 * r) * G r + s * (2 * r - r⁻¹), ?_, ?_⟩
    · have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hs : HasDerivAt (fun r : ℝ => switch (M - 1) M (r ^ 2)) (s' * (2 * r)) r :=
        (((contDiff_switch (M - 1) M).differentiable (by simp) _).hasDerivAt).comp r h2
      have hG : HasDerivAt G (2 * r - r⁻¹) r :=
        ((h2.add_const C).add_const _).sub (Real.hasDerivAt_log hr.ne')
      refine (hs.mul hG).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hr] with u hu
      rw [show D j (0, u • (v : ℂ)) = Dax j _ from if_pos (hax v u hu).1, (hax v u hu).2 j]
      rfl
    · have hnn : 0 ≤ s' * G r := by
        refine deriv_switch_mul_nonneg (sub_one_lt M) fun hT => ?_
        have hn : ‖r • (v : ℂ)‖ = r := by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
        have hT2 : (handleTube ((0 : ℂ), r • (v : ℂ))).2 = r ^ 2 := by
          simp only [handleTube, hn, norm_zero]
          ring
        have h₂ := log_norm_snd_le (p := ((0 : ℂ), r • (v : ℂ))) (by simp)
          (by rw [hT2]; linarith [hT.1])
        rw [hT2] at h₂
        simp only [hn] at h₂
        have := (abs_le.1 (hbd j (v, 0) (by simp)).2).1
        show 0 ≤ r ^ 2 + C + _ - _
        linarith [hT.1]
      have e : 1 + r * (s' * (2 * r) * G r + s * (2 * r - r⁻¹)) =
          (1 - s) + 2 * r ^ 2 * s + 2 * r ^ 2 * (s' * G r) := by
        field_simp
        ring
      rw [e]
      have hs1 : s ≤ 1 := switch_le_one _ _ _
      have hr2 : 0 < r ^ 2 := by positivity
      rcases eq_or_lt_of_le (switch_nonneg (M - 1) M (r ^ 2)) with h0 | h0
      · rw [show s = 0 from h0.symm]
        nlinarith [mul_nonneg hr2.le hnn]
      · nlinarith [mul_nonneg hr2.le hnn, mul_pos hr2 h0]
  · intro j v r hr hT
    rw [show D j (0, r • (v : ℂ)) = Dax j _ from if_pos (hax v r hr).1, (hax v r hr).2 j,
      switch_of_ge (sub_one_lt M) hT, one_mul]

end IsFlowBand

end BordismPresentation.Signature

end
