import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.LevelGraphs
import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue

/-!
# A tilt at a horizontal tangent

Where a framing points to the side in the plane, a horizontal direction of a strand has a part to
the right or to the left. A strand which runs upwards or downwards except at one such point is made
steep there by adding to the height a small function of the first coordinate.

## Main results

* `RibbonSkein.OtherBridge.exists_tilt_at`: the function.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPoint IsPositiveEmbedding coord)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (IsEnd)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- A function whose derivative times a sign is positive away from zero is, times that sign,
strictly increasing through zero. -/
theorem strictMonoOn_smul_of_deriv_pos {f : ℝ → ℝ} {σ τ : ℝ} (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (h : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → 0 < σ * deriv f t) :
    StrictMonoOn (fun t => σ * f t) (Icc (-τ) τ) := by
  have hd : ∀ t, deriv (fun t => σ * f t) t = σ * deriv f t := fun t =>
    deriv_const_mul _ (hf t)
  have key : ∀ {p q : ℝ}, -τ ≤ p → q ≤ τ → (0 : ℝ) ∉ Ioo p q →
      StrictMonoOn (fun t => σ * f t) (Icc p q) := fun {p q} hp hq h0 =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.continuous.const_mul σ).continuousOn
      fun t ht => by
        rw [interior_Icc] at ht
        rw [hd]
        exact h t ⟨by linarith [ht.1], by linarith [ht.2]⟩ fun h' => h0 (h' ▸ ht)
  rw [← Icc_union_Icc_eq_Icc (show -τ ≤ 0 by linarith) hτ.le]
  exact StrictMonoOn.union (key le_rfl hτ.le fun h => lt_irrefl _ h.2)
    (key (by linarith) le_rfl fun h => lt_irrefl _ h.1) (isGreatest_Icc (by linarith))
    (isLeast_Icc hτ.le)

/-- The sign of a vertical part in the words of an end. -/
theorem isEnd_iff {d : RibbonPoint κ (𝓡 3) Space} {x : TangleEnd κ} :
    IsEnd d x ↔ d.colour = x.1 ∧ 0 < (bif x.2 then (1 : ℝ) else -1) * coord 1 d.direction := by
  refine and_congr_right fun _ => ?_
  cases x.2 <;> simp

/-- **A tilt at a point.** Near a point of a path over the heights with one end at all other heights
a function of the first coordinate, small and zero away from the point, added to the height gives
that end at all heights and keeps the heights increasing. -/
theorem exists_tilt_at [T2Space M] (hφ : IsPositiveEmbedding o φ) {γ : ℝ → Space} {c x₀ : ℝ}
    {e : TangleEnd κ} (hx₀ : γ c 0 = x₀)
    (hγy : ∀ᶠ y in 𝓝 c, γ y 1 = y ∧ γ y ∈ strandSet φ T)
    (huniq : ∀ᶠ z in 𝓝 (γ c), z ∈ strandSet φ T → z = γ (z 1))
    (hqc : γ c ∉ couponSet φ T)
    (hend : ∀ᶠ y in 𝓝 c, ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ y → y ≠ c → IsEnd d e)
    (hleft : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ c → 0 < planeDet d)
    {δ₀ w₀ : ℝ} (hδ₀ : 0 < δ₀) (hw₀ : 0 < w₀) :
    ∃ δ w : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < w ∧ w ≤ w₀ ∧ ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
      (∀ x, |v x| ≤ δ / 4) ∧ (∀ x, w < |x - x₀| → v =ᶠ[𝓝 x] 0) ∧
      (∀ y ∈ Icc (c - δ) (c + δ), δ / 2 < |y - c| → v =ᶠ[𝓝 (γ y 0)] 0) ∧
      StrictMonoOn (fun y => y + v (γ y 0)) (Icc (c - δ) (c + δ)) ∧
      ∀ y ∈ Icc (c - δ) (c + δ), ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ y →
        d.colour = e.1 ∧
          0 < (bif e.2 then (1 : ℝ) else -1) *
            (coord 1 d.direction + deriv v (γ y 0) * coord 0 d.direction) := by
  set q := γ c
  obtain ⟨-, hqs⟩ := hγy.self_of_nhds
  obtain ⟨a, J, N, k₀, ha, ha0, -, -, -, h0J, -, hJnhds, hN, hqN, hinj, hset, hdir⟩ :=
    exists_directedArc hφ T ((ribbonSet_spacePicture hφ).superset hqs)
  set σ : ℝ := bif e.2 then (1 : ℝ) else -1
  have hσ : σ = 1 ∨ σ = -1 := by cases he : e.2 <;> simp [σ, he]
  set f : ℝ → ℝ := fun t => a t 1
  set g : ℝ → ℝ := fun t => a t 0
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun t => a t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha
  have hder : ∀ (i : Fin 3) t, deriv (fun t => a t i) t = deriv a t i := fun i t =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (ha.differentiable (by simp) t).hasDerivAt).deriv
  have hf : Differentiable ℝ f := (hproj 1).differentiable (by simp)
  have hfc : f 0 = c := by
    simp only [f, ha0]
    exact hγy.self_of_nhds.1
  -- parameters near zero
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J ∧ a t ∈ strandSet φ T ∧ a t = γ (f t) ∧
      (f t ≠ c → ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = a t → IsEnd d e) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ N ∧ (a t ∈ strandSet φ T → a t = γ (f t)) :=
      (show Tendsto a (𝓝 0) (𝓝 q) by
        have h := ha.continuous.tendsto 0
        rwa [ha0] at h).eventually
        ((show ∀ᶠ z in 𝓝 q, z ∈ N from hN.mem_nhds hqN).and huniq)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ d ∈ (spacePicture φ T).ribbons,
        d.framed.proj = γ (f t) → f t ≠ c → IsEnd d e :=
      (show Tendsto f (𝓝 0) (𝓝 c) from hfc ▸ hf.continuous.tendsto 0).eventually hend
    filter_upwards [show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J from hJnhds hqc, h1, h2] with t htJ ⟨htN, htγ⟩ hte
    have hts : a t ∈ strandSet φ T :=
      (ribbonSet_spacePicture hφ).subset (hset.superset ⟨⟨t, htJ, rfl⟩, htN⟩).1
    exact ⟨htJ, hts, htγ hts, fun hne d hd he => hte d hd (he.trans (htγ hts)) hne⟩
  obtain ⟨τ₀, hτ₀, hτev⟩ := Metric.eventually_nhds_iff.1 hev
  set τ₁ := τ₀ / 2
  have hτ₁ : 0 < τ₁ := half_pos hτ₀
  have hI : ∀ t ∈ Icc (-τ₁) τ₁, dist t 0 < τ₀ := fun t ht => by
    rw [Real.dist_eq, sub_zero]
    linarith [show |t| ≤ τ₁ from abs_le.2 ⟨ht.1, ht.2⟩, show τ₁ < τ₀ from half_lt_self hτ₀]
  have hptJ : ∀ t ∈ Icc (-τ₁) τ₁, t ∈ J := fun t ht => (hτev (hI t ht)).1
  have hcol : k₀ = e.1 ∧ ∀ t ∈ Icc (-τ₁) τ₁, t ≠ 0 → 0 < σ * deriv f t := by
    have hne : ∀ t ∈ Icc (-τ₁) τ₁, t ≠ 0 → f t ≠ c := fun t ht h0 h => by
      have h1 := (hτev (hI t ht)).2.2.1
      rw [h] at h1
      exact h0 (hinj (hptJ t ht) h0J (h1.trans ha0.symm))
    have key : ∀ t ∈ Icc (-τ₁) τ₁, t ≠ 0 → k₀ = e.1 ∧ 0 < σ * deriv f t := fun t ht h0 => by
      obtain ⟨-, hts, -, hte⟩ := hτev (hI t ht)
      obtain ⟨d, hd, hde⟩ := (ribbonSet_spacePicture hφ).superset hts
      obtain ⟨hk, r, hr, hdd⟩ := hdir d hd t (hptJ t ht) hde
      obtain ⟨h1, h2⟩ := isEnd_iff.1 (hte (hne t ht h0) d hd hde)
      refine ⟨hk.symm.trans h1, ?_⟩
      rw [show deriv f t = deriv a t 1 from hder 1 t]
      have h3 : coord 1 d.direction = r * deriv a t 1 := by
        show EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) d.direction.2 = _
        rw [hdd]
        simp
      rw [h3, mul_left_comm] at h2
      exact pos_of_mul_pos_right h2 hr.le
    exact ⟨(key τ₁ ⟨by linarith, le_rfl⟩ hτ₁.ne').1, fun t ht h0 => (key t ht h0).2⟩
  have hend' : ∀ {v : ℝ → ℝ} {t : ℝ}, t ∈ Icc (-τ₁) τ₁ → ∀ d ∈ (spacePicture φ T).ribbons,
      d.framed.proj = a t → 0 < σ * (deriv f t + deriv v (g t) * deriv g t) →
      d.colour = e.1 ∧ 0 < σ * (coord 1 d.direction + deriv v (g t) * coord 0 d.direction) := by
    intro v t ht d hd hde h
    obtain ⟨hk, r, hr, hdd⟩ := hdir d hd t (hptJ t ht) hde
    refine ⟨hk.trans hcol.1, ?_⟩
    have hci : ∀ i : Fin 3, coord i d.direction = r * deriv (fun t => a t i) t := fun i => by
      show EuclideanSpace.proj (𝕜 := ℝ) i d.direction.2 = _
      rw [hdd, hder]
      simp
    rw [hci 1, hci 0]
    nlinarith [mul_pos hr h]
  have hmono₁ := strictMonoOn_smul_of_deriv_pos hf hτ₁ hcol.2
  have hcont : ∀ i : Fin 3, Continuous fun t => deriv (fun t => a t i) t := fun i =>
    (hproj i).continuous_deriv (by simp)
  have hσf0 : 0 ≤ σ * deriv f 0 := by
    refine ge_of_tendsto ((((hcont 1).const_mul σ).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioc_mem_nhdsGT hτ₁] with t ht
    exact (hcol.2 t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne').le
  -- the direction in which to tilt
  obtain ⟨ε₀, τ, hτ, hττ₁, hgood, hflat⟩ : ∃ ε₀ τ : ℝ, 0 < τ ∧ τ ≤ τ₁ ∧
      (∀ t ∈ Icc (-τ) τ, ∀ lam : ℝ, 0 < lam → 0 < σ * (deriv f t + lam * ε₀ * deriv g t)) ∧
      (ε₀ ≠ 0 → StrictMonoOn (fun t => σ * (ε₀ * g t)) (Icc (-τ) τ)) := by
    by_cases h0 : deriv f 0 = 0
    · have hg0 : deriv g 0 ≠ 0 := by
        intro hg0
        obtain ⟨d, hd, hde⟩ := (ribbonSet_spacePicture hφ).superset hqs
        obtain ⟨-, r, -, hdd⟩ := hdir d hd 0 h0J (hde.trans ha0.symm)
        have hci : ∀ i : Fin 3, coord i d.direction = r * deriv (fun t => a t i) 0 := fun i => by
          show EuclideanSpace.proj (𝕜 := ℝ) i d.direction.2 = _
          rw [hdd, hder]
          simp
        have := hleft d hd hde
        rw [planeDet, hci 0, hci 1, hg0, h0] at this
        simp at this
      have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < σ * (σ * deriv g 0) * deriv g t := by
        refine continuousAt_const.eventually_lt (continuousAt_const.mul (hcont 0).continuousAt) ?_
        rw [show σ * (σ * deriv g 0) * deriv g 0 = (σ * deriv g 0) * (σ * deriv g 0) by ring]
        exact mul_self_pos.2 (mul_ne_zero (by rcases hσ with h | h <;> simp [h]) hg0)
      obtain ⟨τ₂, hτ₂, hτ₂pos⟩ := Metric.eventually_nhds_iff.1 hpos
      refine ⟨σ * deriv g 0, min τ₁ (τ₂ / 2), lt_min hτ₁ (half_pos hτ₂), min_le_left _ _, ?_, ?_⟩
      · intro t ht lam hlam
        have hd : dist t 0 < τ₂ := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [ht.1, ht.2, min_le_right τ₁ (τ₂ / 2)]
        have h1 : 0 ≤ σ * deriv f t := by
          rcases eq_or_ne t 0 with rfl | htne
          · exact hσf0
          · exact (hcol.2 t ⟨by linarith [ht.1, min_le_left τ₁ (τ₂ / 2)],
              ht.2.trans (min_le_left _ _)⟩ htne).le
        nlinarith [mul_pos hlam (hτ₂pos hd)]
      · intro _
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((continuous_const.mul (continuous_const.mul (hproj 0).continuous)).continuousOn)
          fun t ht => ?_
        rw [interior_Icc] at ht
        have hd : dist t 0 < τ₂ := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [ht.1, ht.2, min_le_right τ₁ (τ₂ / 2)]
        rw [deriv_const_mul _ (((hproj 0).differentiable (by simp) t).const_mul _),
          deriv_const_mul _ ((hproj 0).differentiable (by simp) t)]
        have := hτ₂pos hd
        show 0 < σ * (σ * deriv g 0 * deriv g t)
        linarith [show σ * (σ * deriv g 0 * deriv g t) = σ * (σ * deriv g 0) * deriv g t by ring]
    · refine ⟨0, τ₁, hτ₁, le_rfl, fun t ht lam _ => ?_, fun h => absurd rfl h⟩
      rw [mul_zero, zero_mul, add_zero]
      rcases eq_or_ne t 0 with rfl | htne
      · exact lt_of_le_of_ne hσf0 fun h =>
            h0 (by rcases hσ with e' | e' <;> simpa [e'] using h.symm)
      · exact hcol.2 t ht htne
  have hsub : Icc (-τ) τ ⊆ Icc (-τ₁) τ₁ := Icc_subset_Icc (by linarith) hττ₁
  -- the heights covered by these parameters
  have h0τ : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  have hlo := hmono₁ (hsub (left_mem_Icc.2 (by linarith))) (hsub h0τ) (by linarith : -τ < 0)
  have hhi := hmono₁ (hsub h0τ) (hsub (right_mem_Icc.2 (by linarith))) hτ
  simp only [hfc] at hlo hhi
  set δ := min δ₀ (min (σ * c - σ * f (-τ)) (σ * f τ - σ * c))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
  have hparam : ∀ y ∈ Icc (c - δ) (c + δ), ∃ t ∈ Icc (-τ) τ, f t = y ∧ a t = γ y := by
    intro y hy
    have hle : δ ≤ min (σ * c - σ * f (-τ)) (σ * f τ - σ * c) := min_le_right _ _
    have h1 := hle.trans (min_le_left _ _)
    have h2 := hle.trans (min_le_right _ _)
    have hσy : σ * y ∈ Icc (σ * f (-τ)) (σ * f τ) := by
      rcases hσ with e' | e' <;> simp only [e', one_mul, neg_one_mul] at h1 h2 ⊢ <;>
        constructor <;> linarith [hy.1, hy.2]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ)
      (hf.continuous.const_mul σ).continuousOn hσy
    have hfy : f t = y := mul_left_cancel₀ (by rcases hσ with e' | e' <;> simp [e']) hft
    exact ⟨t, ht, hfy, hfy ▸ (hτev (hI t (hsub ht))).2.2.1⟩
  -- the width: where the function does not vanish the heights are near the level
  obtain ⟨w, hw, hww₀, hwnear⟩ : ∃ w > 0, w ≤ w₀ ∧ (ε₀ ≠ 0 → ∀ t ∈ Icc (-τ) τ,
      |g t - x₀| ≤ w → |f t - c| ≤ δ / 2) := by
    by_cases hε : ε₀ = 0
    · exact ⟨w₀, hw₀, le_rfl, fun h => absurd hε h⟩
    set K := {t ∈ Icc (-τ) τ | δ / 2 ≤ |f t - c|}
    have hK : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (hf.continuous.sub continuous_const).abs)
    have hKpos : ∀ t ∈ K, 0 < |g t - x₀| := by
      rintro t ⟨ht, htf⟩
      refine abs_pos.2 (sub_ne_zero.2 fun h => ?_)
      have hg00 : g 0 = x₀ := by simp only [g, ha0]; exact hx₀
      have : t = 0 := (hflat hε).injOn ht h0τ
        (show σ * (ε₀ * g t) = σ * (ε₀ * g 0) by rw [h, hg00])
      rw [this, hfc, sub_self, abs_zero] at htf
      linarith
    obtain ⟨ρ, hρ, hρK⟩ := hK.exists_forall_le' (a := 0) (f := fun t => |g t - x₀|)
      ((hproj 0).continuous.sub continuous_const).abs.continuousOn hKpos
    refine ⟨min w₀ (ρ / 2), lt_min hw₀ (half_pos hρ), min_le_left _ _, fun _ t ht htw => ?_⟩
    by_contra h
    linarith [hρK t ⟨ht, (not_le.1 h).le⟩, min_le_right w₀ (ρ / 2)]
  -- the function
  let β : ContDiffBump x₀ := ⟨w / 2, w, half_pos hw, half_lt_self hw⟩
  set b : ℝ → ℝ := fun x => β x * (x - x₀)
  have hb : ContDiff ℝ ∞ b := β.contDiff.mul (contDiff_id.sub contDiff_const)
  have hb1 : ∀ x, |x - x₀| < w / 2 → deriv b x = 1 := fun x hx => by
    have h : b =ᶠ[𝓝 x] fun x => x - x₀ := by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
        hx] with z hz
      simp [b, β.one_of_mem_closedBall (show z ∈ Metric.closedBall x₀ (w / 2) by
        rw [Metric.mem_closedBall, Real.dist_eq]; exact le_of_lt hz)]
    rw [h.deriv_eq]
    simp
  have hb0 : ∀ x, w < |x - x₀| → b =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds
      hx] with z hz
    simp [b, β.zero_of_le_dist (show w ≤ dist z x₀ by rw [Real.dist_eq]; exact le_of_lt hz)]
  have hbw : ∀ x, |b x| ≤ w := fun x => by
    rcases le_or_gt |x - x₀| w with h | h
    · rw [abs_mul, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans h
    · simp [(hb0 x h).self_of_nhds, hw.le]
  -- a small factor
  set Φ : ℝ → ℝ → ℝ := fun lam t => σ * (deriv f t + lam * ε₀ * deriv b (g t) * deriv g t)
  have hΦ : Continuous fun p : ℝ × ℝ => Φ p.1 p.2 :=
    continuous_const.mul (((hcont 1).comp continuous_snd).add (((continuous_fst.mul
      continuous_const).mul (((hb.continuous_deriv (by simp)).comp
        (hproj 0).continuous).comp continuous_snd)).mul ((hcont 0).comp continuous_snd)))
  set K₂ := {t ∈ Icc (-τ) τ | w / 2 ≤ |g t - x₀|}
  have hK₂ : IsCompact K₂ := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((hproj 0).continuous.sub continuous_const).abs)
  have hK₂pos : ∀ t ∈ K₂, ∀ᶠ p in 𝓝 ((0 : ℝ), t), 0 < Φ p.1 p.2 := fun t ⟨ht, htw⟩ => by
    refine continuousAt_const.eventually_lt hΦ.continuousAt ?_
    have h0 : t ≠ 0 := fun h => by
      rw [h, show g 0 = x₀ by simp only [g, ha0]; exact hx₀, sub_self, abs_zero] at htw
      linarith
    simpa [Φ] using hcol.2 t (hsub ht) h0
  obtain ⟨μ, hμ, hμK⟩ := Metric.eventually_nhds_iff.1
    (hK₂.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun l t => 0 < Φ l t) hK₂pos)
  set lam := min (μ / 2) (δ / 4 / ((|ε₀| + 1) * w))
  have hlam : 0 < lam := lt_min (half_pos hμ) (by positivity)
  have hlamμ : dist lam 0 < μ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
    linarith [min_le_left (μ / 2) (δ / 4 / ((|ε₀| + 1) * w))]
  set v : ℝ → ℝ := fun x => lam * ε₀ * b x
  have hdv : ∀ x, deriv v x = lam * ε₀ * deriv b x := fun x =>
    deriv_const_mul _ (hb.differentiable (by simp) x)
  have hpos : ∀ t ∈ Icc (-τ) τ, 0 < σ * (deriv f t + deriv v (g t) * deriv g t) := fun t ht => by
    rw [hdv]
    rcases lt_or_ge |g t - x₀| (w / 2) with h | h
    · rw [hb1 _ h, mul_one]
      exact hgood t ht lam hlam
    · exact hμK hlamμ t ⟨ht, h⟩
  refine ⟨δ, w, hδ, min_le_left _ _, hw, hww₀, v, contDiff_const.mul hb, fun x => ?_,
    fun x hx => ?_, fun y hy hyd => ?_, ?_, fun y hy d hd hde => ?_⟩
  · show |lam * ε₀ * b x| ≤ δ / 4
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    calc lam * |ε₀| * |b x| ≤ lam * ((|ε₀| + 1) * w) := by
          rw [mul_assoc]
          gcongr
          · linarith
          · exact hbw x
      _ ≤ δ / 4 / ((|ε₀| + 1) * w) * ((|ε₀| + 1) * w) := by
          gcongr
          exact min_le_right _ _
      _ = δ / 4 := div_mul_cancel₀ _ (by positivity)
  · filter_upwards [hb0 x hx] with z hz
    simp [v, hz]
  · by_cases hε : ε₀ = 0
    · exact Eventually.of_forall fun z => by simp [v, hε]
    obtain ⟨t, ht, hft, hat⟩ := hparam y hy
    have hwx : w < |γ y 0 - x₀| := by
      by_contra h
      have := hwnear hε t ht (by simp only [g]; rw [hat]; exact not_lt.1 h)
      rw [hft] at this
      linarith
    filter_upwards [hb0 _ hwx] with z hz
    simp [v, hz]
  · intro y hy y' hy' hlt
    obtain ⟨t, ht, rfl, hat⟩ := hparam y hy
    obtain ⟨t', ht', rfl, hat'⟩ := hparam y' hy'
    show f t + v (γ (f t) 0) < f t' + v (γ (f t') 0)
    rw [← hat, ← hat']
    have hF : StrictMonoOn (fun t => σ * (f t + v (g t))) (Icc (-τ) τ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_const.mul
        (hf.continuous.add
            ((contDiff_const.mul hb).continuous.comp (hproj 0).continuous))).continuousOn
        fun z hz => ?_
      rw [interior_Icc] at hz
      have hd : HasDerivAt (fun t => σ * (f t + v (g t)))
          (σ * (deriv f z + deriv v (g z) * deriv g z)) z :=
        ((hf z).hasDerivAt.fun_add
            ((((contDiff_const.mul hb).differentiable (by simp) (g z)).hasDerivAt).comp
          z ((hproj 0).differentiable (by simp) z).hasDerivAt)).const_mul σ
      rw [hd.deriv]
      exact hpos z (Ioo_subset_Icc_self hz)
    have hiff := (hmono₁.mono hsub).lt_iff_lt ht ht'
    rcases hσ with e' | e'
    · simp only [e', one_mul] at hiff hF
      exact hF ht ht' (hiff.1 hlt)
    · simp only [e', neg_one_mul, neg_lt_neg_iff] at hiff hF
      have hiff' := (hmono₁.mono hsub).lt_iff_lt ht' ht
      simp only [e', neg_one_mul, neg_lt_neg_iff] at hiff'
      exact neg_lt_neg_iff.1 (hF ht' ht (hiff'.1 hlt))
  · obtain ⟨t, ht, hft, hat⟩ := hparam y hy
    rw [← hat]
    exact hend' (v := v) (hsub ht) d hd (hde.trans hat.symm) (hpos t ht)

end RibbonSkein.OtherBridge
