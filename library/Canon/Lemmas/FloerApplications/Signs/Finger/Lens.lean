/-
The two graphs between the crossings born at a tangency.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings

/-!
# The lens of a finger

Near a tangency of the cores the fixed curves are the graph of a function `q` in the band, and the
moved circles the graph of a small multiple of the wave.  For a small positive multiple the two
graphs bound a lens between the two new crossings: both are smooth and low on an interval about
them, they cross transversally at the ends and do not meet between, and in the box over the
interval they are all there is of the curves and of the circles.

## Main definitions

* `FarFloer.Signs.IsGraphLens`: two graphs bounding a lens.
* `FarFloer.Signs.openGraphLens`: the open lens.

## Main results

* `FarFloer.Signs.IsTangencyAt.eventually_isGraphLens`: the lens of a finger.
-/

noncomputable section

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

/-- The graphs of `q` and `f` bound a lens over `[a, b]` in the box `(lo, hi) × (-ρ, ρ)`: they
cross transversally over `a` and `b`, do not meet between, and stay below a third of the height. -/
structure IsGraphLens (q f : ℝ → ℝ) (lo a b hi ρ : ℝ) : Prop where
  /-- The first crossing is inside the interval. -/
  lo_lt : lo < a
  /-- The crossings are in order. -/
  lt : a < b
  /-- The second crossing is inside the interval. -/
  lt_hi : b < hi
  /-- The interval is narrower than a turn. -/
  width : hi - lo < 2 * π
  /-- The box lies in the strip. -/
  height : ρ ≤ 1
  /-- The first function is smooth on the interval. -/
  contDiffOn : ContDiffOn ℝ ∞ q (Ioo lo hi)
  /-- The second function is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The graphs cross over `a`. -/
  eq_left : q a = f a
  /-- The graphs cross over `b`. -/
  eq_right : q b = f b
  /-- Transversally over `a`. -/
  deriv_left : deriv q a ≠ deriv f a
  /-- Transversally over `b`. -/
  deriv_right : deriv q b ≠ deriv f b
  /-- They do not meet between. -/
  ne : ∀ u ∈ Ioo a b, q u ≠ f u
  /-- Both are low. -/
  small : ∀ u ∈ Ioo lo hi, |q u| < ρ / 3 ∧ |f u| < ρ / 3

/-- The open part between the graphs of `q` and `f` over `(a, b)`. -/
def openGraphLens (q f : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (min (q p.1) (f p.1)) (max (q p.1) (f p.1))}

/-- The interval is not empty and holds the closed one between the crossings. -/
theorem IsGraphLens.Icc_subset {q f : ℝ → ℝ} {lo a b hi ρ : ℝ} (L : IsGraphLens q f lo a b hi ρ) :
    Icc a b ⊆ Ioo lo hi :=
  fun _ hu => ⟨L.lo_lt.trans_le hu.1, hu.2.trans_lt L.lt_hi⟩

/-- The lens lies in the box. -/
theorem IsGraphLens.openGraphLens_subset {q f : ℝ → ℝ} {lo a b hi ρ : ℝ}
    (L : IsGraphLens q f lo a b hi ρ) :
    openGraphLens q f a b ⊆ Ioo lo hi ×ˢ Ioo (-ρ) ρ := by
  rintro p ⟨hu, hy₁, hy₂⟩
  have hu' := L.Icc_subset (Ioo_subset_Icc_self hu)
  obtain ⟨hq, hf⟩ := L.small _ hu'
  obtain ⟨hq₁, hq₂⟩ := abs_lt.1 hq
  obtain ⟨hf₁, hf₂⟩ := abs_lt.1 hf
  refine ⟨hu', ?_, ?_⟩
  · rcases min_choice (q p.1) (f p.1) with e | e <;> rw [e] at hy₁ <;> linarith
  · rcases max_choice (q p.1) (f p.1) with e | e <;> rw [e] at hy₂ <;> linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}
variable {K L : Set S} {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} {α : m → ℝ → S} {i₀ : n} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- The curves being smooth circles, their function is smooth inside the square. -/
theorem IsTangencyAt.contDiffAt_of_lt (W : IsTangencyAt G h α i₀ u₀ q ρ) (hG : IsBand (G i₀))
    (hα : IsCircleSystem L α) {u : ℝ} (hu : |u - u₀| < ρ) (hq : |q u| < ρ) :
    ContDiffAt ℝ ∞ q u := by
  have hρ1 := W.radius_lt
  obtain ⟨j, σ, hσ⟩ := (W.square u (q u) hu.le hq.le).2 rfl
  obtain ⟨Q, hQ, hQ₀, hev, -⟩ := hG.exists_lift (g := fun _ => 0) (fun _ => rfl)
    (hα.contMDiff j) (q := (u, q u)) (hq.trans hρ1) hσ.symm
  set U : ℝ → ℝ := fun s => (Q s).1
  set Y : ℝ → ℝ := fun s => (Q s).2
  have hU : ContDiffAt ℝ ∞ U σ := contDiffAt_fst.comp σ hQ
  have hY : ContDiffAt ℝ ∞ Y σ := contDiffAt_snd.comp σ hQ
  have hU₀ : U σ = u := congrArg Prod.fst hQ₀
  have hqd : DifferentiableAt ℝ q u := (W.contDiffOn.contDiffAt (Icc_mem_nhds
    (by linarith [(abs_lt.1 hu).1]) (by linarith [(abs_lt.1 hu).2]))).differentiableAt (by simp)
  have hYq : Y =ᶠ[𝓝 σ] q ∘ U := by
    filter_upwards [hev,
      (continuous_abs.continuousAt.comp (hU.continuousAt.sub continuousAt_const)).eventually_lt
        (continuousAt_const (y := ρ)) (show |U σ - u₀| < ρ by rwa [hU₀]),
      (continuous_abs.continuousAt.comp hY.continuousAt).eventually_lt
        (continuousAt_const (y := ρ)) (show |Y σ| < ρ by simpa [Y, hQ₀] using hq)]
      with s h1 h2 h3
    exact (W.square (U s) (Y s) h2.le h3.le).1 ⟨j, s, h1⟩
  have hU₁ : deriv U σ ≠ 0 := by
    intro h0
    have hY₁ : deriv Y σ = 0 := by
      rw [hYq.deriv_eq, deriv_comp σ (by rw [hU₀]; exact hqd) (hU.differentiableAt (by simp)),
        h0, mul_zero]
    refine hα.velocity_ne_zero j σ ?_
    rw [hG.curveVelocity_eq ((hU.differentiableAt (by simp)).hasDerivAt.prodMk
      (hY.differentiableAt (by simp)).hasDerivAt) hev, h0, hY₁, Prod.mk_zero_zero, map_zero]
  have hUd : HasFDerivAt U ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hU₁) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) σ := by
    refine (hU.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  set E := hU.toOpenPartialHomeomorph U hUd (by simp)
  set σinv : ℝ → ℝ := hU.localInverse hUd (by simp)
  have hσinv : ContDiffAt ℝ ∞ σinv u := hU₀ ▸ hU.to_localInverse hUd (by simp)
  have hσ₀ : σinv u = σ := by rw [← hU₀]; exact hU.localInverse_apply_image hUd (by simp)
  have hEu : u ∈ E.target := hU₀ ▸ hU.image_mem_toOpenPartialHomeomorph_target hUd (by simp)
  refine (ContDiffAt.comp u (by rw [hσ₀]; exact hY) hσinv).congr_of_eventuallyEq
    (f₁ := q) (f := Y ∘ σinv) ?_
  filter_upwards [E.open_target.mem_nhds hEu,
    (show Tendsto σinv (𝓝 u) (𝓝 σ) from hσ₀ ▸ hσinv.continuousAt.tendsto).eventually hYq]
    with v hv hv'
  rw [comp_apply, hv', comp_apply]
  exact congrArg q (E.right_inv hv).symm

variable [Finite n]

/-- **The lens of a finger.**  For every small positive multiple and the two crossings born at
the tangency the graphs bound a lens, and in the box over it the curves and the moved circles are
the two graphs. -/
theorem IsTangencyAt.eventually_isGraphLens (W : IsTangencyAt G h α i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hα : IsCircleSystem L α) :
    ∀ᶠ c in 𝓝 (0 : ℝ), 0 < c → ∀ a ∈ Ioo (u₀ - ρ) u₀, ∀ b ∈ Ioo u₀ (u₀ + ρ),
      q a = c * h i₀ a → q b = c * h i₀ b → (∀ u ∈ Ioo a b, q u ≠ c * h i₀ u) →
      ∃ lo hi, IsGraphLens q (fun u => c * h i₀ u) lo a b hi ρ ∧
        ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ →
          (G i₀ (u, y) ∈ ⋃ j, range (α j) ↔ y = q u) ∧
          (G i₀ (u, y) ∈ ⋃ i, range (bandGraph G h c i) ↔ y = c * h i₀ u) := by
  choose za zb hz using W.twoCrossing
  have hρ := W.radius_pos
  have hρ1 := W.radius_lt
  have hqc : ContinuousAt q u₀ := (W.contDiffOn.contDiffAt
    (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    ((continuous_abs.continuousAt.comp hqc).eventually_lt
      (continuousAt_const (y := ρ / 3)) (by simp [W.apply_eq_zero, hρ]))
  obtain ⟨r, hr, hrρ, -, hroots⟩ := exists_zeros_of_double_zero hρ W.contDiffOn W.apply_eq_zero
    W.deriv_eq_zero ((hz i₀).contDiff.of_le (WithTop.coe_le_coe.2 le_top)) W.birth
    (δ := η / 2) (by linarith)
  have hqsmall : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), |u - u₀| < ρ ∧ |q u| < ρ / 3 := fun u hu => by
    have hur : |u - u₀| < r := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨hur.trans hrρ, hη' (by rw [Real.dist_eq]; linarith [hr.2])⟩
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), (∀ v, |c * h i₀ v| < ρ / 3) ∧ ∀ i v, |c * h i v| < 1 :=
    (eventually_abs_mul_lt (hz i₀).contDiff.continuous (hz i₀).periodic (by linarith)).and
      (eventually_all.2 fun i => eventually_abs_mul_lt (hz i).contDiff.continuous
        (hz i).periodic one_pos)
  filter_upwards [hroots, hsmall] with c hcr ⟨hcs, hc1⟩ hc a ha b hb hqa hqb hne
  obtain ⟨a', ha', b', hb', hiff, hda, hdb⟩ := hcr.2 hc
  have ha'I : a' ∈ Icc (u₀ - r) (u₀ + r) := ⟨ha'.1.le, by linarith [ha'.2, hr.1]⟩
  have hb'I : b' ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith [hb'.1, hr.1], hb'.2.le⟩
  obtain rfl : a = a' := by
    rcases lt_trichotomy a a' with hlt | rfl | hlt
    · exact absurd ((hiff a' ha'I).2 (Or.inl rfl)) (hne a' ⟨hlt, by linarith [ha'.2, hb.1]⟩)
    · rfl
    · rcases (hiff a ⟨by linarith [ha'.1], by linarith [ha.2, hr.1]⟩).1 hqa with e | e
      · exact e
      · linarith [hb'.1, ha.2]
  obtain rfl : b = b' := by
    rcases lt_trichotomy b b' with hlt | rfl | hlt
    · rcases (hiff b ⟨by linarith [hb.1, hr.1], by linarith [hb'.2]⟩).1 hqb with e | e
      · linarith [hb.1, ha'.2]
      · exact e
    · rfl
    · exact absurd ((hiff b' hb'I).2 (Or.inr rfl)) (hne b' ⟨by linarith [hb'.1, ha.2], hlt⟩)
  have hf : ContDiff ℝ ∞ fun u => c * h i₀ u := contDiff_const.mul (hz i₀).contDiff
  have hdf : ∀ u, deriv (fun u => c * h i₀ u) u = c * deriv (h i₀) u := fun u =>
    (((hz i₀).contDiff.differentiable (by simp)) u).hasDerivAt.const_mul c |>.deriv
  refine ⟨u₀ - r, u₀ + r, ⟨ha'.1, by linarith [ha'.2, hb'.1], hb'.2,
    by linarith [hrρ, Real.two_le_pi], hρ1.le, fun u hu => ?_, hf, hqa, hqb,
    by rw [hdf]; exact hda, by rw [hdf]; exact hdb, hne,
    fun u hu => ⟨(hqsmall u hu).2, hcs u⟩⟩, fun u hu y hy => ⟨?_, ?_⟩⟩
  · exact (W.contDiffAt_of_lt (hG.isBand i₀) hα (hqsmall u hu).1
      ((hqsmall u hu).2.trans (by linarith))).contDiffWithinAt
  · rw [mem_iUnion]
    exact W.square u y (hqsmall u hu).1.le hy.le
  · rw [mem_iUnion]
    constructor
    · rintro ⟨i, v, hv⟩
      obtain rfl := hG.eq_of_apply_eq i i₀ (v, c * h i v) (u, y) (hc1 i v) (hy.trans hρ1) hv
      obtain ⟨hy', k, hk⟩ := (hG.isBand i).injective (v, c * h i v) (u, y) (hc1 i v)
        (hy.trans hρ1) hv
      simp only at hy' hk
      rw [← hy', show v = u + k * (2 * π) by linarith, (hz i).periodic.int_mul k]
    · rintro rfl
      exact ⟨i₀, u, rfl⟩

end FarFloer.Signs

end
