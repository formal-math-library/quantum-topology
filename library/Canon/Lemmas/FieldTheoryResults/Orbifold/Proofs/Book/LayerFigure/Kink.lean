/-
Kinks along a hyperplane, removed near a point.
-/
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Removing a kink

Two linear maps that agree on a hyperplane and keep its sides are together one homeomorphism with
a kink.  A homeomorphism supported near the origin that fixes one side pointwise and is regular on
the other turns it into the linear map of the fixed side near the origin.

The homeomorphism is a composite of small steps `z ↦ z + min (χ z * ℓ z) 0 • W`, each a Lipschitz
perturbation of the identity.

## Main results

* `FieldTheoryResults.Orbifold.exists_kinkRemoval`: the homeomorphism with a given germ on one side.
* `FieldTheoryResults.Orbifold.exists_kinkSmoothing`: two linear maps smoothed to one.
-/

open Set Filter Function Topology
open Port (IsRegularAt)
open scoped ContDiff NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The steps of kink removal: supported in `K`, the identity on the nonnegative side, regular on
the other, which they keep. -/
structure IsKinkMove (ℓ : E →L[ℝ] ℝ) (K : Set E) (e : E → E) : Prop where
  /-- Points outside `K` are fixed. -/
  eq_self : ∀ z, z ∉ K → e z = z
  /-- Points of the nonnegative side are fixed. -/
  eq_self_of_nonneg : ∀ z, 0 ≤ ℓ z → e z = z
  /-- The negative side is kept. -/
  neg : ∀ z, ℓ z < 0 → ℓ (e z) < 0
  /-- On the negative side the map is regular. -/
  regular : ∀ z, ℓ z < 0 → IsRegularAt e z

namespace IsKinkMove

variable {ℓ : E →L[ℝ] ℝ} {K : Set E}

/-- The identity is a move. -/
theorem refl : IsKinkMove ℓ K (id : E → E) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ => IsRegularAt.id⟩

/-- Moves compose. -/
theorem comp {e e' : E → E} (h' : IsKinkMove ℓ K e') (h : IsKinkMove ℓ K e) :
    IsKinkMove ℓ K (e' ∘ e) where
  eq_self z hz := by rw [comp_apply, h.eq_self z hz, h'.eq_self z hz]
  eq_self_of_nonneg z hz := by
    rw [comp_apply, h.eq_self_of_nonneg z hz, h'.eq_self_of_nonneg z hz]
  neg z hz := h'.neg _ (h.neg z hz)
  regular z hz := (h'.regular _ (h.neg z hz)).comp (h.regular z hz)

end IsKinkMove

/-- A small step: near the origin a shear of the negative side by `W`. -/
theorem exists_kinkStep [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (h0 : ∀ z, 0 ≤ χ z) (h1 : ∀ z, χ z ≤ 1)
    (hone : ∀ᶠ z in 𝓝 0, χ z = 1) :
    ∃ κ > 0, ∀ W : E, ‖W‖ < κ → ∃ e : E ≃ₜ E, IsKinkMove ℓ (tsupport χ) e ∧
      ∀ᶠ z in 𝓝 0, ℓ z ≤ 0 → e z = z + ℓ z • W := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ContDiff ℝ ∞ fun z => χ z * ℓ z := hχ.mul ℓ.contDiff
  obtain ⟨L, hL⟩ := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    (hsupp.mul_right) one_ne_zero
  refine ⟨1 / ((L : ℝ) + ‖ℓ‖ + 1), by positivity, fun W hW => ?_⟩
  have hW' : ‖W‖ * ((L : ℝ) + ‖ℓ‖ + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hW
  set g : E → ℝ := fun z => min (χ z * ℓ z) 0 with hg
  have hgL : LipschitzWith L g := hL.min_const 0
  have happrox : ApproximatesLinearOn (fun z => z + g z • W)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (L * ‖W‖₊) := by
    refine ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.2
      (LipschitzWith.lipschitzOnWith ?_)
    have e : (fun z => z + g z • W) -
        ⇑((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) = fun z => g z • W := by
      funext z
      simp
    rw [e]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_mul, coe_nnnorm]
    calc |g x - g y| * ‖W‖ ≤ (L * dist x y) * ‖W‖ :=
          mul_le_mul_of_nonneg_right (hgL.dist_le_mul x y) (norm_nonneg W)
      _ = L * ‖W‖ * dist x y := by ring
  have hsmall : (L : ℝ) * ‖W‖ < 1 := lt_of_le_of_lt
    (by nlinarith [norm_nonneg W, norm_nonneg ℓ]) hW'
  have hc : Subsingleton E ∨
      L * ‖W‖₊ < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    · refine .inr ?_
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnnorm, ContinuousLinearMap.norm_id, inv_one]
      simpa using hsmall
  let e : E ≃ₜ E := happrox.toHomeomorph _ hc
  have he : ∀ z, e z = z + g z • W := fun z => rfl
  refine ⟨e, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · simp [he, hg, image_eq_zero_of_notMem_tsupport hz]
  · simp [he, hg, mul_nonneg (h0 z) hz]
  · have hgz : g z = χ z * ℓ z := min_eq_left (mul_nonpos_of_nonneg_of_nonpos (h0 z) hz.le)
    have hlW : |ℓ W| < 1 := lt_of_le_of_lt ((ℓ.le_opNorm W).trans
      (by nlinarith [norm_nonneg W, L.coe_nonneg])) hW'
    have hpos : 0 < 1 + χ z * ℓ W := by
      nlinarith [abs_lt.1 hlW, h0 z, h1 z]
    rw [he, hgz, map_add, map_smul, smul_eq_mul,
      show ℓ z + χ z * ℓ z * ℓ W = ℓ z * (1 + χ z * ℓ W) by ring]
    exact mul_neg_of_neg_of_pos hz hpos
  · have hev : (e : E → E) =ᶠ[𝓝 z] fun y => y + (χ y * ℓ y) • W := by
      filter_upwards [(isOpen_lt ℓ.continuous continuous_const).mem_nhds hz] with y hy
      rw [he, hg]
      simp [mul_nonpos_of_nonneg_of_nonpos (h0 y) (le_of_lt hy)]
    refine IsRegularAt.congr_of_eventuallyEq ?_ hev
    have hdiff : DifferentiableAt ℝ (fun y => χ y * ℓ y) z :=
      hf.contDiffAt.differentiableAt (by simp)
    refine .of_injective rfl (contDiffAt_id.add (hf.contDiffAt.smul contDiffAt_const))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hd : HasFDerivAt (fun y => y + (χ y * ℓ y) • W)
        (ContinuousLinearMap.id ℝ E + (fderiv ℝ (fun y => χ y * ℓ y) z).smulRight W) z :=
      (hasFDerivAt_id z).add (hdiff.hasFDerivAt.smul_const W)
    rw [hd.fderiv] at hv
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hv
    have hbound : |fderiv ℝ (fun y => χ y * ℓ y) z v| ≤ L * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg v))
    have hn : ‖v‖ ≤ L * ‖v‖ * ‖W‖ := by
      calc ‖v‖ = ‖fderiv ℝ (fun y => χ y * ℓ y) z v • W‖ := by
            rw [← norm_neg, neg_eq_of_add_eq_zero_right hv]
        _ ≤ _ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hbound (norm_nonneg W)
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  · filter_upwards [hone] with z hz hlz
    simp [he, hg, hz, hlz]

/-- **A kink is removed.**  Any shear of the negative side that keeps it is, near the origin, a
homeomorphism supported in a given neighbourhood that fixes the other side pointwise and is
regular on this one. -/
theorem exists_kinkRemoval [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) {V : E} (hV : 0 < 1 + ℓ V)
    {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ (e : E ≃ₜ E) (K : Set E), IsCompact K ∧ K ⊆ U ∧ IsKinkMove ℓ K e ∧
      ∀ᶠ z in 𝓝 0, ℓ z ≤ 0 → e z = z + ℓ z • V := by
  obtain ⟨U', hU'U, hU', h0U⟩ := mem_nhds_iff.1 hU
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU'.mem_nhds h0U)
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨κ, hκ, hstep⟩ := exists_kinkStep ℓ b.contDiff b.hasCompactSupport
    (fun _ => b.nonneg) (fun _ => b.le_one) (b.eventuallyEq_one.mono fun _ h => h)
  have hKU : tsupport b ⊆ U := b.tsupport_eq ▸ hball.trans hU'U
  set m : ℝ := min 1 (1 + ℓ V) with hm
  have hm0 : 0 < m := lt_min one_pos hV
  obtain ⟨n, hn⟩ := exists_nat_gt (‖V‖ / (m * κ))
  set N : ℝ := n + 1 with hN
  have hN0 : 0 < N := by positivity
  suffices ∀ j : ℕ, (j : ℝ) ≤ N → ∃ e : E ≃ₜ E, IsKinkMove ℓ (tsupport b) e ∧
      ∀ᶠ z in 𝓝 0, ℓ z ≤ 0 → e z = z + ℓ z • ((j / N) • V) by
    obtain ⟨e, he, hev⟩ := this (n + 1) (by simp [hN])
    refine ⟨e, _, b.hasCompactSupport, hKU, he, ?_⟩
    simpa [hN, div_self (show ((n : ℝ) + 1) ≠ 0 by positivity)] using hev
  intro j
  induction j with
  | zero => exact fun _ => ⟨.refl E, IsKinkMove.refl, .of_forall fun z _ => by simp⟩
  | succ j ih =>
    intro hj
    push_cast at hj
    obtain ⟨e, he, hev⟩ := ih (by linarith)
    set s : ℝ := j / N with hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
    have hden : m ≤ 1 + s * ℓ V := by
      rcases le_or_gt 0 (ℓ V) with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have hden0 : 0 < 1 + s * ℓ V := hm0.trans_le hden
    set W : E := ((1 / N) / (1 + s * ℓ V)) • V with hW
    have hWκ : ‖W‖ < κ := by
      rw [hW, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_div, one_div_mul_eq_div,
        div_lt_iff₀ (by positivity)]
      have h1 : ‖V‖ < N * (m * κ) := by
        have := (div_lt_iff₀ (mul_pos hm0 hκ)).1 hn
        nlinarith [mul_pos hm0 hκ]
      nlinarith [mul_le_mul_of_nonneg_left hden (mul_nonneg hκ.le hN0.le)]
    obtain ⟨e', he', hev'⟩ := hstep W hWκ
    refine ⟨e.trans e', he'.comp he, ?_⟩
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by
      simpa [he.eq_self_of_nonneg 0 (by simp)] using e.continuous.tendsto 0
    filter_upwards [hev, ht.eventually hev'] with z hz hz' hlz
    have hel : ℓ (e z) = ℓ z * (1 + s * ℓ V) := by
      rw [hz hlz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hle : ℓ (e z) ≤ 0 := hel ▸ mul_nonpos_of_nonpos_of_nonneg hlz hden0.le
    rw [Homeomorph.trans_apply, hz' hle, hel, hz hlz, hW, smul_smul, smul_smul, smul_smul,
      add_assoc, ← add_smul]
    congr 2
    calc ℓ z * s + ℓ z * (1 + s * ℓ V) * (1 / N / (1 + s * ℓ V))
        = ℓ z * (s + (1 + s * ℓ V) / (1 + s * ℓ V) * (1 / N)) := by ring
      _ = ℓ z * ((↑(j + 1) : ℝ) / N) := by
          rw [div_self hden0.ne', hs]
          push_cast
          ring

/-- **Two linear maps that agree on a hyperplane are smoothed to one.**  If `A` on the side
`0 < m` and `B` on the side `m < 0` agree on the hyperplane and go to the sides of `ℓ`, a
homeomorphism supported in a given neighbourhood, fixed on the side of `A`, turns them into `A`
near the origin. -/
theorem exists_kinkSmoothing [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A B : F ≃L[ℝ] E) (m : F →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) {w : F} (hw : m w = 1)
    (hA : ∀ x, 0 < m x → 0 < ℓ (A x)) (hB : ∀ x, m x < 0 → ℓ (B x) < 0)
    (hAB : ∀ x, m x = 0 → A x = B x) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ (e : E ≃ₜ E) (K : Set E), IsCompact K ∧ K ⊆ U ∧ IsKinkMove ℓ K e ∧
      ∀ᶠ x in 𝓝 0, (0 ≤ m x → e (A x) = A x) ∧ (m x ≤ 0 → e (B x) = A x) := by
  have hb : ℓ (B w) ≠ 0 := fun h => by
    have := hB (-w) (by simp [hw])
    simp [h] at this
  have hb0 : 0 < ℓ (B w) := by
    have := hB (-w) (by simp [hw])
    simpa using this
  have hsplit : ∀ x, x - m x • w ∈ {y | m y = 0} := fun x => by simp [hw]
  -- on the hyperplane both maps land in that of `ℓ`
  have hzero : ∀ y, m y = 0 → ℓ (A y) = 0 ∧ ℓ (B y) = 0 := fun y hy => by
    suffices ℓ (B y) = 0 from ⟨hAB y hy ▸ this, this⟩
    by_contra hne
    have := hB (((ℓ (B w) + 1) / ℓ (B y)) • y - w) (by simp [hy, hw])
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hl : ∀ x, ℓ (B x) = m x * ℓ (B w) := fun x => by
    have := (hzero _ (hsplit x)).2
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  have hlA : ∀ x, ℓ (A x) = m x * ℓ (A w) := fun x => by
    have := (hzero _ (hsplit x)).1
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  have hdiff : ∀ x, A x - B x = m x • (A w - B w) := fun x => by
    have := hAB _ (hsplit x)
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_sub_iff_sub_eq_sub] at this
    rw [this, smul_sub]
  set V : E := (ℓ (B w))⁻¹ • (A w - B w) with hV
  have hV0 : 0 < 1 + ℓ V := by
    rw [hV, map_smul, map_sub, smul_eq_mul, show (1 : ℝ) + (ℓ (B w))⁻¹ * (ℓ (A w) - ℓ (B w)) =
      ℓ (A w) / ℓ (B w) by field_simp; ring]
    exact div_pos (hA w (hw ▸ one_pos)) hb0
  obtain ⟨e, K, hK, hKU, he, hev⟩ := exists_kinkRemoval ℓ hV0 hU
  have ht : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  refine ⟨e, K, hK, hKU, he, ?_⟩
  filter_upwards [ht.eventually hev] with x hx
  refine ⟨fun h => he.eq_self_of_nonneg _ ?_, fun h => ?_⟩
  · rw [hlA]
    exact mul_nonneg h (hA w (hw ▸ one_pos)).le
  · rw [hx (by rw [hl]; exact mul_nonpos_of_nonpos_of_nonneg h hb0.le), hl, hV, smul_smul,
      mul_assoc, mul_inv_cancel₀ hb, mul_one, ← hdiff]
    abel

end FieldTheoryResults.Orbifold
