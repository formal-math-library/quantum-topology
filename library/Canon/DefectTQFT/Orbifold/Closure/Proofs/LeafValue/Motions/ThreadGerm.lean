/-
The germs of threads of a diagram over the heights.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Straighten
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Germs of threads

Near a point that a ribbon passes without being horizontal the ribbons of a diagram are one curve
over the heights.  So a continuous path over a segment of heights in the ribbons, which nowhere
are horizontal on it, extends to a smooth thread over a larger segment, which follows them near
each of its points.

## Main results

* `FurtherProofs.Orbifold.exists_threadGerm`: the curve near a pass.
* `FurtherProofs.Orbifold.exists_threadExtension`: the extended thread.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB
open RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- The time of a pass as a smooth function of the height. -/
theorem exists_passTime (r : Fin D.graph.ribbons) {s : ℝ}
    (hd : (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ (J : Set ℝ) (g : ℝ → ℝ), IsOpen J ∧ (D.strand r s).2.2 ∈ J ∧ ContDiffOn ℝ ∞ g J ∧
      g (D.strand r s).2.2 = s ∧ (∀ z ∈ J, (D.strand r (g z)).2.2 = z) ∧
      ∀ᶠ v in 𝓝 s, g (D.strand r v).2.2 = v := by
  set f : ℝ → ℝ := fun v => (D.strand r v).2.2
  have hf : ContDiff ℝ ∞ f := (D.strand_contDiff r).snd.snd
  have hf' : ∀ v, deriv f v = (deriv (D.strand r) v).2.2 := fun v =>
    (D.hasDerivAt_strand_height r v).deriv
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hs : deriv f s ≠ 0 := by rwa [hf']
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (continuous_const.mul hc) :
      IsOpen {v | 0 < deriv f s * deriv f v}) s (mul_self_pos.2 hs)
  have hinj : InjOn f (Metric.ball s ε) := by
    have hconv := convex_ball s ε
    have hmono : StrictMonoOn (fun v => deriv f s * f v) (Metric.ball s ε) :=
      strictMonoOn_of_deriv_pos hconv (continuous_const.mul hf.continuous).continuousOn
        fun v hv => by
          rw [deriv_const_mul _ (hf.differentiable (by simp) v)]
          exact hball (interior_subset hv)
    exact fun x hx y hy e => hmono.injOn hx hy (by simp [e])
  obtain ⟨hJ, hg⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv Metric.isOpen_ball
    hf.contDiffOn hinj fun v hv => by
      have hv0 : deriv f v ≠ 0 := right_ne_zero_of_mul (ne_of_gt (hball hv))
      have h : ∀ x, fderiv ℝ f v x = x * deriv f v := fun x => by
        rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      refine ⟨fun x y e => ?_, fun y => ⟨y / deriv f v, ?_⟩⟩
      · rw [h, h] at e
        exact mul_right_cancel₀ hv0 e
      · rw [h, div_mul_cancel₀ _ hv0]
  refine ⟨_, _, hJ, mem_image_of_mem f (Metric.mem_ball_self hε), hg,
    hinj.leftInvOn_invFunOn (Metric.mem_ball_self hε), fun z hz => invFunOn_eq hz, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s hε] with v hv using hinj.leftInvOn_invFunOn hv

/-- **The curve over the heights near a pass**: every ribbon through its point follows it and
near this point the ribbons are on it. -/
theorem exists_threadGerm (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ (J : Set ℝ) (L : ℝ → ℝ × ℝ × ℝ), IsOpen J ∧ (D.strand r s).2.2 ∈ J ∧ ContDiffOn ℝ ∞ L J ∧
      L (D.strand r s).2.2 = D.strand r s ∧ (∀ z ∈ J, (L z).2.2 = z) ∧
      (∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D.strand r' s' = D.strand r s →
        ∀ᶠ v in 𝓝 s', D.strand r' v = L (D.strand r' v).2.2) ∧
      ∀ᶠ y in 𝓝 (D.strand r s), y ∈ (⋃ r', D.strand r' '' Icc 0 1) → y = L y.2.2 := by
  obtain ⟨J, g, hJ, hmem, hg, hgs, hgz, hev⟩ := exists_passTime D r hd
  set L : ℝ → ℝ × ℝ × ℝ := fun z => D.strand r (g z)
  have hL : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D.strand r' s' = D.strand r s →
      ∀ᶠ v in 𝓝 s', D.strand r' v = L (D.strand r' v).2.2 := by
    intro r' s' hs' e
    obtain ⟨rfl, h⟩ := D.strand_injective r' r s' s hs' hs e
    have hshift : ∀ v, D.strand r' (v + (s - s')) = D.strand r' v := fun v => by
      rcases h with rfl | ⟨ha, h⟩
      · simp
      · have hp := (D.annular_periodic _ ha).1
        rcases (abs_eq zero_le_one).1 h with h | h
        · rw [show s - s' = -1 by linarith, ← sub_eq_add_neg, hp.sub_eq]
        · rw [show s - s' = 1 by linarith]
          exact hp v
    have ht : Tendsto (fun v => v + (s - s')) (𝓝 s') (𝓝 s) := by
      simpa using (continuous_add_const (s - s')).tendsto s'
    filter_upwards [ht.eventually hev] with v hv
    rw [hshift] at hv
    show _ = D.strand r' (g _)
    rw [hv, hshift]
  refine ⟨J, L, hJ, hmem, (D.strand_contDiff r).comp_contDiffOn hg, ?_, hgz, hL, ?_⟩
  · show D.strand r (g _) = _
    rw [hgs]
  set G : Set (Fin D.graph.ribbons × ℝ) :=
    {x | ∀ᶠ v in 𝓝 x.2, D.strand x.1 v = L (D.strand x.1 v).2.2}
  set R : Set (ℝ × ℝ × ℝ) :=
    ⋃ r', D.strand r' '' (Icc 0 1 \ {v | (r', v) ∈ G})
  have hR : IsClosed R := isClosed_iUnion_of_finite fun r' =>
    ((isCompact_Icc.diff (show IsOpen {v | (r', v) ∈ G} from
      isOpen_setOfPred_eventually_nhds (p := fun v => D.strand r' v = L (D.strand r' v).2.2))).image
      (D.strand_contDiff r').continuous).isClosed
  have hp : D.strand r s ∉ R := fun h => by
    obtain ⟨r', v, ⟨hv, hv'⟩, e⟩ := mem_iUnion.1 h
    exact hv' (hL r' v hv e)
  filter_upwards [hR.isOpen_compl.mem_nhds hp] with y hy hyr
  obtain ⟨r', v, hv, rfl⟩ := mem_iUnion.1 hyr
  have hG : (r', v) ∈ G := by_contra fun h => hy (mem_iUnion.2 ⟨r', v, ⟨hv, h⟩, rfl⟩)
  exact hG.self_of_nhds

/-- **A thread extended**: a continuous path over a segment of heights through passes of the
ribbons is, over a larger segment, a smooth path that the ribbons follow near each of its points
on the segment. -/
theorem exists_threadExtension {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hz : ∀ z ∈ Icc a b, (γ z).2.2 = z)
    (hshow : ∀ z ∈ Icc a b, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = γ z ∧ (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ (δ : ℝ) (γ' : ℝ → ℝ × ℝ × ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ γ' (Ioo (a - δ) (b + δ)) ∧
      EqOn γ' γ (Icc a b) ∧ ∀ z ∈ Icc a b,
        (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ z →
          ∀ᶠ v in 𝓝 s, D.strand r v = γ' (D.strand r v).2.2) ∧
        ∀ᶠ y in 𝓝 (γ z), y ∈ (⋃ r, D.strand r '' Icc 0 1) → y = γ' y.2.2 := by
  have key : ∀ z : Icc a b, ∃ (J : Set ℝ) (L : ℝ → ℝ × ℝ × ℝ), IsOpen J ∧ (z : ℝ) ∈ J ∧
      ContDiffOn ℝ ∞ L J ∧
      (∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D.strand r' s' = γ z →
        ∀ᶠ v in 𝓝 s', D.strand r' v = L (D.strand r' v).2.2) ∧
      (∀ᶠ y in 𝓝 (γ z), y ∈ (⋃ r', D.strand r' '' Icc 0 1) → y = L y.2.2) ∧
      ∀ᶠ w in 𝓝[Icc a b] (z : ℝ), γ w = L w := by
    rintro ⟨z, hm⟩
    obtain ⟨r, s, hs, e, hd⟩ := hshow z hm
    obtain ⟨J, L, hJ, hJm, hL, -, -, h1, h2⟩ := exists_threadGerm D r hs hd
    rw [e] at h1 h2 hJm
    rw [hz z hm] at hJm
    refine ⟨J, L, hJ, hJm, hL, h1, h2, ?_⟩
    filter_upwards [(hγ z hm).eventually h2, self_mem_nhdsWithin] with w hw hwm
    obtain ⟨r', s', hs', e', -⟩ := hshow w hwm
    simpa only [hz w hwm] using hw (mem_iUnion.2 ⟨r', s', hs', e'⟩)
  choose J L hJ hJm hL hfol hnear heq using key
  set la := L ⟨a, left_mem_Icc.2 hab.le⟩
  set lb := L ⟨b, right_mem_Icc.2 hab.le⟩
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ > (0 : ℝ), Metric.ball a δ ⊆ J ⟨a, left_mem_Icc.2 hab.le⟩ ∧
      Metric.ball b δ ⊆ J ⟨b, right_mem_Icc.2 hab.le⟩ := by
    obtain ⟨δ₁, h₁, h₁'⟩ := Metric.isOpen_iff.1 (hJ _) _ (hJm ⟨a, left_mem_Icc.2 hab.le⟩)
    obtain ⟨δ₂, h₂, h₂'⟩ := Metric.isOpen_iff.1 (hJ _) _ (hJm ⟨b, right_mem_Icc.2 hab.le⟩)
    exact ⟨min δ₁ δ₂, lt_min h₁ h₂, (Metric.ball_subset_ball (min_le_left _ _)).trans h₁',
      (Metric.ball_subset_ball (min_le_right _ _)).trans h₂'⟩
  set γ' : ℝ → ℝ × ℝ × ℝ := fun w => if w < a then la w else if w ≤ b then γ w else lb w
  have hloc : ∀ z : Icc a b, γ' =ᶠ[𝓝 (z : ℝ)] L z := by
    rintro ⟨z, hm⟩
    have h := eventually_nhdsWithin_iff.1 (heq ⟨z, hm⟩)
    rcases hm.1.eq_or_lt with rfl | ha
    · filter_upwards [h, gt_mem_nhds hab] with w hw hwb
      by_cases hwa : w < a
      · simp [γ', hwa, la]
      · simp [γ', hwa, hwb.le, hw ⟨not_lt.1 hwa, hwb.le⟩]
    rcases hm.2.eq_or_lt with rfl | hb
    · filter_upwards [h, lt_mem_nhds ha] with w hw hwa
      by_cases hwb : w ≤ z
      · simp [γ', hwa.not_gt, hwb, hw ⟨hwa.le, hwb⟩]
      · simp [γ', hwa.not_gt, hwb, lb]
    · filter_upwards [h, lt_mem_nhds ha, gt_mem_nhds hb] with w hw hwa hwb
      simp [γ', hwa.not_gt, hwb.le, hw ⟨hwa.le, hwb.le⟩]
  refine ⟨δ, γ', hδ, fun w hw => ?_, fun w hw => by simp [γ', hw.1.not_gt, hw.2],
    fun z hm => ⟨fun r s hs e => ?_, ?_⟩⟩
  · refine (?_ : ContDiffAt ℝ ∞ γ' w).contDiffWithinAt
    by_cases hwa : w < a
    · refine ((hL _).contDiffAt ((hJ _).mem_nhds (hδa ?_))).congr_of_eventuallyEq
        ?_
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.1]
      · filter_upwards [gt_mem_nhds hwa] with v hv
        simp [γ', hv, la]
    by_cases hwb : b < w
    · refine ((hL _).contDiffAt ((hJ _).mem_nhds (hδb ?_))).congr_of_eventuallyEq
        ?_
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.2]
      · filter_upwards [lt_mem_nhds hwb] with v hv
        simp [γ', hv.not_ge, (hab.trans hv).not_gt, lb]
    · exact ((hL ⟨w, not_lt.1 hwa, not_lt.1 hwb⟩).contDiffAt
        ((hJ _).mem_nhds (hJm _))).congr_of_eventuallyEq (hloc ⟨w, not_lt.1 hwa, not_lt.1 hwb⟩)
  · have ht : Tendsto (fun v => (D.strand r v).2.2) (𝓝 s) (𝓝 z) := by
      have h := (D.strand_contDiff r).continuous.snd.snd.tendsto s
      rwa [e, hz z hm] at h
    filter_upwards [hfol ⟨z, hm⟩ r s hs e, ht.eventually (hloc ⟨z, hm⟩)] with v hv hv'
    rw [hv']
    exact hv
  · have ht : Tendsto (fun y : ℝ × ℝ × ℝ => y.2.2) (𝓝 (γ z)) (𝓝 z) := by
      have h := (continuous_snd.snd (X := ℝ × ℝ × ℝ)).tendsto (γ z)
      simpa only [hz z hm] using h
    filter_upwards [hnear ⟨z, hm⟩, ht.eventually (hloc ⟨z, hm⟩)] with y hy hy' hyr
    rw [hy']
    exact hy hyr

end FurtherProofs.Orbifold

end
