/-
A positive homeomorphism of the closed disc turns the circle forwards.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique

/-!
# The turn of the boundary of a disc

A homeomorphism of the closed disc with positive determinant at one inner point turns the circle
once forwards.

## Main results

* `FloerAnalysis.exists_increasing_boundary`: the boundary angle increases.
-/

noncomputable section

open Set Metric Complex Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real

namespace FloerAnalysis

open NICE

/-- **A positive homeomorphism of the disc turns the circle forwards.**  An injective map of the
closed disc that keeps the circle and the open disc and has positive determinant at an inner point
has an increasing angle on the circle, which runs through one turn. -/
theorem exists_increasing_boundary {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hi : InjOn h (closedBall 0 1)) (hs : MapsTo h (sphere 0 1) (sphere 0 1))
    (hb : MapsTo h (ball 0 1) (ball 0 1)) {a : ℂ} (ha : ‖a‖ < 1) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt h L a) (hdet : 0 < L.det) :
    ∃ ψ : ℝ → ℝ, (∀ t ∈ Icc (-(π / 2)) (3 * π / 2), circlePoint (ψ t) = h (circlePoint t)) ∧
      StrictMonoOn ψ (Icc (-(π / 2)) (3 * π / 2)) ∧ ψ (3 * π / 2) = ψ (-(π / 2)) + 2 * π := by
  have hw1 : HasWinding (fun z => h z - h a) 1 := by
    have := hasWinding_sum_of_transverse (hc.sub continuousOn_const) (Z := {a})
      (ε := fun _ => 1) (g := fun z => h z - h a) (fun z hz => ?_) fun z hz => ?_
    · simpa using this
    · rw [sub_eq_zero, Finset.mem_singleton]
      exact ⟨fun e => hi hz (mem_closedBall_zero_iff.2 ha.le) e, fun e => e ▸ rfl⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact ⟨ha, L, hL.sub_const _, Or.inl rfl, by simpa using hdet⟩
  have hn : ∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ = 1 := fun z hz =>
    mem_sphere_zero_iff_norm.1 (hs (mem_sphere_zero_iff_norm.2 hz))
  have hw : HasWinding h 1 := by
    have hlt : ‖h a‖ < 1 := mem_ball_zero_iff.1 (hb (mem_ball_zero_iff.2 ha))
    have := MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => h z - ((1 - s : ℝ) : ℂ) * h a) ?_
      (fun s hs' z hz e => ?_) (hw1.congr fun z _ => by simp)
    · exact this.congr fun z _ => by simp
    · exact ((hc.mono sphere_subset_closedBall).comp continuousOn_snd fun p hp => hp.2).sub
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.sub continuousOn_fst)).mul continuousOn_const)
    · have h1 := hn z hz
      rw [sub_eq_zero.1 e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hs'.2)] at h1
      nlinarith [norm_nonneg (h a), hs'.1]
  obtain ⟨ϑ₁, ϑ₂, hc1, hc2, he1, he2, hsum⟩ := hw
  have hval : ∀ t : ℝ, h (exp (t * I)) / ‖h (exp (t * I))‖ = h (circlePoint t) := fun t => by
    rw [hn _ (norm_exp_ofReal_mul_I t), ofReal_one, div_one, circlePoint]
  set δ := ϑ₁ (π / 2) - ϑ₂ (π / 2) with hδ
  set ψ : ℝ → ℝ := fun t => if t ≤ π / 2 then ϑ₁ t else ϑ₂ t + δ with hψ
  have hπ := Real.pi_pos
  have hψ1 : EqOn ψ ϑ₁ (Icc (-(π / 2)) (π / 2)) := fun t ht => if_pos ht.2
  have hψ2 : EqOn ψ (fun t => ϑ₂ t + δ) (Icc (π / 2) (3 * π / 2)) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hψ, hδ]
    · exact if_neg hlt.not_ge
  have hexp : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), circlePoint (ψ t) = h (circlePoint t) := by
    intro t ht
    rcases le_total t (π / 2) with hle | hle
    · rw [hψ1 ⟨ht.1, hle⟩, ← hval, ← he1 t ⟨ht.1, hle⟩, circlePoint]
    · rw [hψ2 ⟨hle, ht.2⟩, circlePoint_add, ← hval, ← he2 t ⟨hle, ht.2⟩]
      have e1 : circlePoint δ = 1 := by
        have em : circlePoint (ϑ₁ (π / 2)) = circlePoint (ϑ₂ (π / 2)) :=
          (he1 _ ⟨by linarith, le_rfl⟩).trans (he2 _ ⟨le_rfl, by linarith⟩).symm
        rw [hδ, sub_eq_add_neg, circlePoint_add, em, ← circlePoint_add, add_neg_cancel]
        simp [circlePoint]
      rw [e1, mul_one]
      rfl
  have hend : ψ (3 * π / 2) = ψ (-(π / 2)) + 2 * π := by
    rw [hψ1 ⟨le_rfl, by linarith⟩, hψ2 ⟨by linarith, le_rfl⟩]
    push_cast at hsum
    simp only [hδ]
    linarith
  have hcont : ContinuousOn ψ (Icc (-(π / 2)) (3 * π / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (show -(π / 2) ≤ π / 2 by linarith)
      (show π / 2 ≤ 3 * π / 2 by linarith)]
    exact (hc1.congr hψ1).union_of_isClosed ((hc2.add continuousOn_const).congr hψ2)
      isClosed_Icc isClosed_Icc
  have hinj : InjOn ψ (Icc (-(π / 2)) (3 * π / 2)) := by
    intro s hs' t ht e
    have he := hi (mem_closedBall_zero_iff.2 (norm_circlePoint s).le)
      (mem_closedBall_zero_iff.2 (norm_circlePoint t).le) (by rw [← hexp s hs', ← hexp t ht, e])
    rcases lt_trichotomy s t with hlt | rfl | hlt
    · by_cases hfull : t < s + 2 * π
      · exact absurd he (circlePoint_ne hlt hfull)
      · rw [show s = -(π / 2) by linarith [hs'.1, ht.2],
          show t = 3 * π / 2 by linarith [hs'.1, ht.2], hend] at e
        linarith
    · rfl
    · by_cases hfull : s < t + 2 * π
      · exact absurd he.symm (circlePoint_ne hlt hfull)
      · rw [show t = -(π / 2) by linarith [ht.1, hs'.2],
          show s = 3 * π / 2 by linarith [ht.1, hs'.2], hend] at e
        linarith
  exact ⟨ψ, hexp, hcont.strictMonoOn_of_injOn_Icc (by linarith) (by rw [hend]; linarith) hinj,
    hend⟩

end FloerAnalysis
