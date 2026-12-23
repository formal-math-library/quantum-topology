/-
The size of the blends at small scales.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Analysis

/-!
# The blends are small changes

At the scale `d` a blend differs from the rescaled family by a term which, multiplied back by
`d ^ 6`, tends to zero uniformly on every ball, and so does the family itself less its value at
the birth.

## Main definitions

* `BordismPresentation.blendTerm`: that term, multiplied back.

## Main results

* `BordismPresentation.eventually_forall_blendTerm_small`: the estimates.
-/

open scoped ContDiff Topology
open Set Filter Function Metric Canon Canon.BirthJet Canon.BirthModel

noncomputable section

namespace BordismPresentation

/-- The change that a blend with the parameters `q` makes at the scale `d` to the family `h`
divided by `A`. -/
def blendTerm (h : ℝ × Space → ℝ) (A s s' d : ℝ) (q : ℝ × ℝ × ℝ) (p : Space) : ℝ :=
  d ^ 6 / A * (blend s s' q.1 q.2.1 (rescaled h d q.2.2) p - rescaled h d q.2.2 p)

/-- The change vanishes far out. -/
theorem blendTerm_eq_zero {h : ℝ × Space → ℝ} {A s s' d : ℝ} (q : ℝ × ℝ × ℝ) {p : Space}
    (hp : 368 ≤ ‖p‖) : blendTerm h A s s' d q p = 0 := by
  have : cutoff p = 0 := cutoff_eq_zero (by nlinarith [norm_nonneg p])
  simp [blendTerm, blend, birthBump, blendCutoff_eq_zero hp, this]

/-- The change is smooth where the family is. -/
theorem contDiffOn_blendTerm {h : ℝ × Space → ℝ} {T : Set Space} (h0 : (0 : Space) ∈ T)
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ T)) (A s s' d : ℝ) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space => blendTerm h A s s' d (γ q.1) q.2)
      (univ ×ˢ (scale d ⁻¹' T)) := by
  have hr : ContDiffOn ℝ ∞ (fun q : ℝ × Space => rescaled h d (γ q.1).2.2 q.2)
      (univ ×ˢ (scale d ⁻¹' T)) := by
    unfold rescaled
    refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
    · exact hh.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => ⟨trivial, hq.2⟩
    · exact hh.comp (ContDiff.contDiffOn (by fun_prop)) fun q _ => ⟨trivial, h0⟩
  have h1 := contDiff_blendCutoff
  have h2 := contDiff_flat s s'
  have h3 := contDiff_birthBump
  simp only [blendTerm, blend]
  fun_prop

/-- **The estimates.**  At small scales, uniformly for parameters in a compact set and points in
a ball, the scaled point is small, and so are the family less its value at the birth and the
change of the blend. -/
theorem eventually_forall_blendTerm_small {h : ℝ × Space → ℝ} {T : Set Space} {s s' : ℝ}
    (hh : IsNormalBirth h T s s') {A : ℝ} (hA : A ≠ 0) {Q : Set (ℝ × ℝ × ℝ)} (hQ : IsCompact Q)
    (R : ℝ) {N : Set Space} (hN : N ∈ 𝓝 (0 : Space)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, ∀ p ∈ closedBall (0 : Space) R,
      scale d p ∈ N ∧ |(h (d ^ 4 * q.2.2, scale d p) - h (0, 0)) / A| < η ∧
        |blendTerm h A s s' d q p| < η := by
  set W : ℝ → (ℝ × ℝ × ℝ) × Space → ℝ := fun d x =>
    x.1.1 * (blendCutoff x.2 * (d ^ 6 / A * flat s s' x.2 -
      (h (d ^ 4 * x.1.2.2, scale d x.2) - h (d ^ 4 * x.1.2.2, 0)) / A)) -
      2 * x.1.2.1 * (d ^ 6 / A * birthBump x.2)
  have hd : ∀ d, d ≠ 0 → ∀ q p, blendTerm h A s s' d q p = W d (q, p) := fun d hd q p => by
    simp only [blendTerm, blend, rescaled, W]
    field_simp
    ring
  suffices ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ Q ×ˢ closedBall (0 : Space) R,
      scale d x.2 ∈ N ∧ |(h (d ^ 4 * x.1.2.2, scale d x.2) - h (0, 0)) / A| < η ∧
        |W d x| < η by
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hx hd0
      q hq p hp
    rw [hd d (ne_of_gt hd0)]
    exact hx (q, p) (mk_mem_prod hq hp)
  refine (hQ.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    fun x _ => ?_
  have hs : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => scale w.1 w.2.2) (0, x) :=
    (continuous_scale_apply.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousAt
  have hs0 : scale 0 x.2 = 0 := by ext i; fin_cases i <;> simp [weight]
  have hc : ContinuousAt h (0, 0) :=
    (hh.smooth.continuousOn).continuousAt (hh.isOpen_domain.mem_nhds ⟨trivial, hh.zero_mem⟩)
  have hh1 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) =>
      h (w.1 ^ 4 * w.2.1.2.2, scale w.1 w.2.2)) (0, x) :=
    ContinuousAt.comp (by simpa [hs0] using hc)
      ((by fun_prop : Continuous fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) =>
        w.1 ^ 4 * w.2.1.2.2).continuousAt.prodMk hs)
  have hh2 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) =>
      h (w.1 ^ 4 * w.2.1.2.2, 0)) (0, x) :=
    ContinuousAt.comp (by simpa using hc) ((by fun_prop : Continuous
      fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => (w.1 ^ 4 * w.2.1.2.2, (0 : Space))).continuousAt)
  have hW : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => W w.1 w.2) (0, x) := by
    have hp : Continuous fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => w.2.2 := by fun_prop
    have h1 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => blendCutoff w.2.2) (0, x) :=
      (contDiff_blendCutoff.continuous.comp hp).continuousAt
    have h2 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => flat s s' w.2.2) (0, x) :=
      ((contDiff_flat s s').continuous.comp hp).continuousAt
    have h3 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => birthBump w.2.2) (0, x) :=
      (contDiff_birthBump.continuous.comp hp).continuousAt
    have hμ : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => w.2.1.1) (0, x) := by fun_prop
    have hν : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => 2 * w.2.1.2.1) (0, x) := by
      fun_prop
    have hd6 : ContinuousAt (fun w : ℝ × ((ℝ × ℝ × ℝ) × Space) => w.1 ^ 6 / A) (0, x) := by
      fun_prop
    exact (hμ.mul (h1.mul ((hd6.mul h2).sub ((hh1.sub hh2).div_const A)))).sub
      (hν.mul (hd6.mul h3))
  refine (hs.eventually (show ∀ᶠ y in 𝓝 (scale 0 x.2), y ∈ N by rw [hs0]; exact hN)).and ?_
  refine ((((hh1.sub continuousAt_const).div_const A).abs.eventually
    (eventually_lt_nhds (by simpa [hs0] using hη)))).and (hW.abs.eventually
      (eventually_lt_nhds (by simpa [W, hs0] using hη)))

end BordismPresentation
