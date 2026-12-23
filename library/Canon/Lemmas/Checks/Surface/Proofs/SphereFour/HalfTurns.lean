/-
The quarter turn carries the half turn about two marked points to that about the next two.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.QuarterTurn

/-!
# The half turns of the four-marked sphere

The quarter turn `ρ` of a sphere with four marked points moves each marked point to the next.  So
it conjugates the half turn about the first two into one about the second and the third: the
Möbius transformations `z ↦ (z + 1) / (1 - t z)` join the translation by one to `ρ`, and they all
carry the disc round `-1` and `0` to a disc round `0` and `1` without the other two points.

## Main results

* `Checks.SphereFour.RealChart.quarter`: the quarter turn as a marked diffeomorphism.
* `Checks.SphereFour.RealChart.mk_quarter_conj`: the conjugate of the left half turn.
-/

noncomputable section

open Set Function Metric Complex Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour

/-- The half turns about the two centres differ by a translation. -/
theorem turn_true_add_one (z : ℂ) :
    (turn true : ℂ ≃ₜ ℂ) (z + 1) = (turn false : ℂ ≃ₜ ℂ) z + 1 := by
  have hr : ∀ (a : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (s : ℝ) (w : ℂ),
      rotation (a + 1) β hβ s (w + 1) = rotation a β hβ s w + 1 := fun a β hβ s w => by
    show a + 1 + (w + 1 - (a + 1)) * phase β s (w + 1 - (a + 1)) =
      a + (w - a) * phase β s (w - a) + 1
    rw [add_sub_add_right_eq_sub]
    ring
  have hp : ∀ (c : ℝ) side, pairPoint (c + 1) side = pairPoint c side + 1 := fun c side => by
    simp only [pairPoint]
    push_cast
    ring
  have h : ∀ c t : ℝ, turnPath (c + 1) t (z + 1) = turnPath c t z + 1 := fun c t => by
    rw [turnPath_apply, turnPath_apply, spins_apply, spins_apply, hp, hp, hr, hr, ofReal_add,
      ofReal_one, hr]
  have h' := h (-(1 / 2)) (1 / 2)
  norm_num at h'
  show turnPath (1 / 2) (1 / 2) (z + 1) = turnPath (-(1 / 2)) (1 / 2) z + 1
  norm_num
  exact h'

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

namespace RealChart

variable {o : ManifoldOrientation (𝓡 2) M} {P : Finset M} (R : RealChart o P)

omit [T2Space M] [CompactSpace M] in
/-- Every point is the pole or lies in the chart. -/
theorem eq_pole_or (x : M) : x = R.pole ∨ ∃ z, R.chart z = x := by
  by_cases h : x = R.pole
  · exact .inl h
  · exact .inr (R.range_chart.symm.subset h)

omit [T2Space M] [CompactSpace M] in
/-- The pole is not in the chart. -/
theorem chart_ne_pole (z : ℂ) : R.chart z ≠ R.pole := fun h => by
  have := mem_range_self (f := R.chart) z
  rw [R.range_chart, h] at this
  exact this rfl

omit [T2Space M] [CompactSpace M] in
/-- The marked points. -/
theorem coe_eq : (P : Set M) = insert R.pole (R.chart '' (points : Set ℂ)) := by
  obtain ⟨q, hq, hP⟩ := R.isPlaneChart.exists_infinity
  rwa [singleton_injective (compl_injective (hq.symm.trans R.range_chart))] at hP

omit [T2Space M] [CompactSpace M] in
/-- The transformation with parameter zero is the identity. -/
theorem trans_zero (y : ℝ) (x : M) : R.trans 0 y x = x := by
  rcases R.eq_pole_or x with rfl | ⟨z, rfl⟩
  · exact R.trans_pole_of_eq_zero 0 y (zero_mul _)
  · rw [R.trans_chart 0 y z (by simp)]
    simp

omit [T2Space M] [CompactSpace M] in
/-- The quarter turn in the chart. -/
theorem trans_one_chart {z : ℂ} (hz : z ≠ 1) :
    R.trans 1 1 (R.chart z) = R.chart ((z + 1) / (1 - z)) := by
  rw [R.trans_chart 1 1 z (by simpa [sub_eq_zero] using hz.symm)]
  simp

omit [T2Space M] [CompactSpace M] in
/-- The quarter turn at the exceptional points. -/
theorem trans_one_exceptional : R.trans 1 1 (R.chart 1) = R.pole ∧
    R.trans 1 1 R.pole = R.chart (-1) := by
  refine ⟨R.trans_chart_of_eq_zero 1 1 1 (by simp), ?_⟩
  rw [R.trans_pole 1 1 (by simp)]
  simp

/-- The quarter turn preserves the orientation. -/
theorem isOrientationPreserving_trans_one : IsOrientationPreserving o o (R.trans 1 1) := by
  obtain ⟨k, -, hk⟩ := exists_trivial_of_family o (P := (∅ : Set M)) (fun s => R.trans s 1)
    (R.contMDiff_trans.comp ((((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk
      (contDiff_const (c := (1 : ℝ)))).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (R.trans_zero 1) fun _ _ h => h.elim
  have h : ((k : M ≃ₜ M) : M → M) = R.trans 1 1 := funext hk
  exact h ▸ k.2.2.1

omit [T2Space M] [CompactSpace M] in
/-- The quarter turn moves the marked points on. -/
theorem trans_one_points : R.trans 1 1 (R.chart (-1)) = R.chart 0 ∧
    R.trans 1 1 (R.chart 0) = R.chart 1 := by
  refine ⟨?_, ?_⟩ <;> rw [R.trans_one_chart (by norm_num)] <;> norm_num

omit [T2Space M] [CompactSpace M] in
/-- The quarter turn keeps the marked points. -/
theorem image_trans_one : R.trans 1 1 '' (P : Set M) = P := by
  rw [R.coe_eq]
  simp only [points, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
    R.trans_one_points.1, R.trans_one_points.2, R.trans_one_exceptional.1,
    R.trans_one_exceptional.2]
  aesop

/-- The quarter turn as a marked diffeomorphism. -/
def quarter : markedDiffeomorphismGroup o (P : Set M) :=
  ⟨(R.trans 1 1).toHomeomorph, ⟨(R.trans 1 1).contMDiff, (R.trans 1 1).symm.contMDiff⟩,
    R.isOrientationPreserving_trans_one, R.image_trans_one⟩

/-- The quarter turn has order four. -/
theorem quarter_pow_four : R.quarter ^ 4 = 1 :=
  Subtype.ext (Homeomorph.ext R.iterate_trans)

/-- **The conjugate of the left half turn by the quarter turn** is the right half turn. -/
theorem mk_quarter_conj {S T : markedDiffeomorphismGroup o (P : Set M)}
    (hSp : (S : M ≃ₜ M) R.pole = R.pole) (hS : Reads R.chart S (turn false))
    (hTp : (T : M ≃ₜ M) R.pole = R.pole) (hT : Reads R.chart T (turn true)) :
    MappingClassGroup.mk o _ (R.quarter * S * R.quarter⁻¹) = MappingClassGroup.mk o _ T := by
  have hfar : ∀ {b : Bool} {U : markedDiffeomorphismGroup o (P : Set M)},
      Reads R.chart U (turn b) → ∀ {z : ℂ}, 1 ≤ ‖z - twistCentre b‖ →
        (U : M ≃ₜ M) (R.chart z) = R.chart z := fun {b U} hU z hz => by
    rw [← hU]
    exact congrArg R.chart (turnPath_of_one_le hz _)
  let D : markedDiffeomorphismGroup o (P : Set M) → (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M) := fun f =>
    { toEquiv := (f : M ≃ₜ M).toEquiv
      contMDiff_toFun := f.2.1.1
      contMDiff_invFun := f.2.1.2 }
  let τ := Real.smoothTransition
  let Φ : ℝ → (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M) := fun s =>
    (((R.trans 1 (τ s)).symm.trans (D S)).trans (R.trans 1 (τ s))).trans (D T).symm
  have hΦ : ∀ s m, Φ s m =
      (T : M ≃ₜ M).symm (R.trans 1 (τ s) ((S : M ≃ₜ M) (R.trans (-1) (τ s) m))) := fun s m => by
    rw [← R.symm_trans]
    rfl
  have hfam : ∀ x : ℝ, ∀ {g : ℝ × M → M}, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ g →
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × M => R.trans x (τ q.1) (g q) := by
    intro x g hg
    have h : ContDiff ℝ ∞ fun s : ℝ => (x, τ s) :=
      contDiff_const.prodMk Real.smoothTransition.contDiff
    have hp : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ∞
        fun q : ℝ × M => ((x, τ q.1), g q) := (h.contMDiff.comp contMDiff_fst).prodMk hg
    exact R.contMDiff_trans.comp hp
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × M => Φ q.1 q.2 :=
    (T.2.1.2.comp (hfam 1 (S.2.1.1.comp (hfam (-1) contMDiff_snd)))).congr fun q => hΦ _ _
  have hfix : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ {m}, m ∈ (P : Set M) →
      R.trans 1 y ((S : M ≃ₜ M) (R.trans (-1) y m)) = (T : M ≃ₜ M) m := by
    intro y hy0 hy1 m hm
    obtain ⟨hl0, hlm, -⟩ := turn_apply false
    obtain ⟨hr0, hr1, -⟩ := turn_apply true
    simp only [cond_false, cond_true] at hl0 hlm hr0 hr1
    have hinv : R.trans 1 y (R.trans (-1) y m) = m := by
      rw [← R.symm_trans, Diffeomorph.apply_symm_apply]
    have hsq : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
    have hreal : ∀ r : ℝ, 1 ≤ |r + 1 / 2| → (S : M ≃ₜ M) (R.chart r) = R.chart r := fun r hr =>
      hfar hS (by
        rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simpa [twistCentre] using hr)
    rw [R.coe_eq] at hm
    rcases hm with rfl | ⟨z, hz, rfl⟩
    · have hw : (S : M ≃ₜ M) (R.trans (-1) y R.pole) = R.trans (-1) y R.pole := by
        rcases hy0.eq_or_lt with rfl | hy
        · rw [R.trans_pole_of_eq_zero _ _ (by simp), hSp]
        · rw [R.trans_pole _ _ (by simp [hy.ne'])]
          refine hreal _ ?_
          have h1 : 1 ≤ -1 / (-1 * y ^ 2) := by
            rw [neg_one_mul, neg_div_neg_eq, one_le_div (by positivity)]
            exact hsq
          rw [abs_of_pos (by linarith)]
          linarith
      rw [hw, hinv, hTp]
    · simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · have hw : (S : M ≃ₜ M) (R.trans (-1) y (R.chart (-1))) = R.trans (-1) y (R.chart (-1)) := by
          rcases hy1.eq_or_lt with rfl | hy
          · rw [R.trans_chart_of_eq_zero _ _ _ (by simp), hSp]
          · have hp : 0 < 1 - y ^ 2 := by nlinarith
            have e : 1 - ((-1 * y ^ 2 : ℝ) : ℂ) * -1 = ((1 - y ^ 2 : ℝ) : ℂ) := by
              push_cast
              ring
            rw [R.trans_chart _ _ _ (by rw [e]; exact ofReal_ne_zero.2 hp.ne'), e,
              show (-1 + ((-1 : ℝ) : ℂ)) / ((1 - y ^ 2 : ℝ) : ℂ) =
                ((-2 / (1 - y ^ 2) : ℝ) : ℂ) by push_cast; norm_num]
            refine hreal _ ?_
            have h1 : -2 / (1 - y ^ 2) ≤ -2 := by
              rw [div_le_iff₀ hp]
              nlinarith
            rw [abs_of_neg (by linarith)]
            linarith
        rw [hw, hinv, hfar hT (by norm_num [twistCentre])]
      · rw [R.trans_chart _ _ _ (by simp), ← hT, hr0]
        simp only [zero_add, mul_zero, sub_zero, div_one, ofReal_neg, ofReal_one]
        rw [← hS, hlm, R.trans_chart _ _ _ (by simp)]
        simp
      · have hp : (1 + y ^ 2 : ℂ) ≠ 0 := by
          have : (0 : ℝ) < 1 + y ^ 2 := by positivity
          exact_mod_cast this.ne'
        rw [R.trans_chart _ _ _ (by simpa using hp), ← hT, hr1]
        simp only [ofReal_neg, ofReal_one, add_neg_cancel, zero_div]
        rw [← hS, hl0, R.trans_chart _ _ _ (by simpa using hp)]
        simp
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one
  obtain ⟨k, hk1, hk⟩ := exists_trivial_of_family o Φ hsm (fun m => by
      rw [hΦ, Homeomorph.symm_apply_eq, hτ0]
      rcases R.eq_pole_or m with rfl | ⟨z, rfl⟩
      · rw [R.trans_pole_of_eq_zero _ _ (by simp), hSp, R.trans_pole_of_eq_zero _ _ (by simp), hTp]
      · rw [R.trans_chart _ _ _ (by simp), ← hS, R.trans_chart _ _ _ (by simp), ← hT]
        simp [← turn_true_add_one]) (P := (P : Set M)) fun s m hm => by
      rw [hΦ, Homeomorph.symm_apply_eq]
      exact hfix (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s) hm
  have he : R.quarter * S * R.quarter⁻¹ = T * k := by
    refine Subtype.ext (Homeomorph.ext fun m => ?_)
    show R.trans 1 1 ((S : M ≃ₜ M) ((R.trans 1 1).symm m)) = (T : M ≃ₜ M) ((k : M ≃ₜ M) m)
    rw [hk, hΦ, Homeomorph.apply_symm_apply, R.symm_trans, hτ1]
  rw [he, map_mul, hk1, mul_one]

end RealChart

end Checks.SphereFour
