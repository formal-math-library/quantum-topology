/-
Smooth parametrisations of rising curves.
-/
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.Lemmas.FieldTheoryResults.FramedCurves.PlaneFrames
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth parametrisations of rising curves

A curve that meets every horizontal hyperplane once can be horizontal at some points, so that the
height is no smooth parameter.  But a function near the height is one.

## Main results

* `FieldTheoryResults.FramedCurves.IsRising.exists_param`
-/

open Set Filter Topology Function Module
open FurtherTheorems FurtherTheorems.FramedCurves HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {x : E} {c : ℕ} {F : E → Fin c → ℝ} {s : E → ℝ} {γ : ℝ → E} {t : ℝ}

/-- A smooth function that is regular on a curve is a smooth parameter of the curve. -/
theorem exists_section (hc : c + 1 = finrank ℝ E) (hF : IsLocalEquation S x F) (hx : x ∈ S)
    (hs : ContDiff ℝ ∞ s) (hd : ∀ e ∈ tangentSpace S x, fderiv ℝ s x e = 0 → e = 0) :
    ∃ ψ : ℝ → E, ContDiffAt ℝ ∞ ψ (s x) ∧ ∀ᶠ y in 𝓝 x, y ∈ S → ψ (s y) = y := by
  have hx0 := hF.apply_eq_zero hx
  rw [tangentSpace_eq_ker hF hx] at hd
  obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hF
  have h1 : fderiv ℝ (fun e => (F e, s e)) x = (fderiv ℝ F x).prod (fderiv ℝ s x) :=
    ((hsm.differentiable (by simp) x).hasFDerivAt.prodMk
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv
  have hinj : Injective ((fderiv ℝ F x).prod (fderiv ℝ s x)) :=
    (injective_iff_map_eq_zero _).2 fun e he =>
      hd e (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hbij : Bijective ((fderiv ℝ F x).prod (fderiv ℝ s x)) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
      ((fderiv ℝ F x).prod (fderiv ℝ s x)).toLinearMap) (by simp [← hc])).1 hinj⟩
  obtain ⟨V, W, g, hV, hxV, hVU, hW, hxW, hg, hleft, -⟩ :=
    TangleGeneral.exists_smoothLocalInverse hU (hsm.prodMk hs).contDiffOn hxU (by rwa [h1])
  refine ⟨fun r => g (0, r), ?_, ?_⟩
  · have h2 : ((0 : Fin c → ℝ), s x) ∈ W := by rwa [← hx0]
    exact (hg.contDiffAt (hW.mem_nhds h2)).comp (s x)
      (contDiff_const.prodMk contDiff_id).contDiffAt
  · filter_upwards [hV.mem_nhds hxV] with y hy hyS
    have h2 : F y = 0 := ((Set.ext_iff.1 hMU y).1 ⟨hyS, hVU hy⟩).1
    rw [← h2]
    exact (hleft y hy).2

/-- A continuous curve with a smooth parameter is smooth. -/
theorem contDiffAt_of_section (hc : c + 1 = finrank ℝ E) (hF : IsLocalEquation S (γ t) F)
    (hγ : ContinuousAt γ t) (hγS : ∀ t, γ t ∈ S) (hs : ContDiff ℝ ∞ s) (hsγ : ∀ t, s (γ t) = t)
    (hd : ∀ e ∈ tangentSpace S (γ t), fderiv ℝ s (γ t) e = 0 → e = 0) : ContDiffAt ℝ ∞ γ t := by
  obtain ⟨ψ, hψ, h1⟩ := exists_section hc hF (hγS t) hs hd
  rw [hsγ] at hψ
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hγ.eventually h1] with r hr
  rw [← hr (hγS r), hsγ]

end Section

theorem mul_nonneg_of_hasDerivAt {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : ∀ᶠ r in 𝓝 x, 0 ≤ (f r - f x) * (g r - g x)) : 0 ≤ a * b := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mul (hasDerivAt_iff_tendsto_slope.1 hg))
    ?_
  filter_upwards [nhdsWithin_le_nhds h] with r hr
  rw [slope_def_field, slope_def_field, div_mul_div_comm]
  exact div_nonneg hr (mul_self_nonneg _)

variable {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin (k + 2)))} {p : ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {t t₀ : ℝ}

/-- The curve `p` is a part of the smooth curve `S`.  It meets every horizontal hyperplane once, and
its projection to the plane of the row and the height has no stops. -/
structure IsRising (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
    (p : ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  continuous : Continuous p
  height_eq t : p t height = t
  mem t : p t ∈ S
  exists_localEquation t : ∃ F : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → ℝ,
    IsLocalEquation S (p t) F
  eventually_eq t : ∀ᶠ y in 𝓝 (p t), y ∈ S → y = p (y height)
  turned_ne t : ∀ e ∈ tangentSpace S (p t), e ≠ 0 → turned e ≠ 0
  row_mem t : p t row ∈ Ioo (0 : ℝ) 1
  upright t : t ∉ Ioo (0 : ℝ) 1 → ∀ e ∈ tangentSpace S (p t), e height = 0 → e = 0

namespace IsRising

variable (h : IsRising S p)
include h

/-- Every tangent vector is the velocity of a motion along the curve. -/
theorem exists_motion {e : EuclideanSpace ℝ (Fin (k + 2))} (he : e ∈ tangentSpace S (p t)) :
    ∃ θ : ℝ → ℝ, θ 0 = t ∧ HasDerivAt θ (e height) 0 ∧ HasDerivAt (fun r => p (θ r)) e 0 := by
  obtain ⟨F, hF⟩ := h.exists_localEquation t
  obtain ⟨ε, hε, β, hβ, hβS, hβ0, rfl⟩ :=
    (mem_tangentSpace_iff_exists_smooth_curve hF (h.mem t) e).1 he
  have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_iff_pos.2 hε) hε
  have h1 : HasDerivAt β (deriv β 0) 0 :=
    ((hβ.contDiffAt h0).differentiableAt (by simp)).hasDerivAt
  refine ⟨fun r => β r height, (congrArg (fun x => x height) hβ0).trans (h.height_eq t),
    ((EuclideanSpace.proj height :
      EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1 :),
    h1.congr_of_eventuallyEq ?_⟩
  filter_upwards [h0, h1.continuousAt.eventually (hβ0 ▸ h.eventually_eq t)] with r hr hr'
  exact (hr' (hβS r hr)).symm

/-- Near a point where the curve is not horizontal it is nowhere horizontal. -/
theorem eventually_not_horizontal (ht : ∀ e ∈ tangentSpace S (p t), e height = 0 → e = 0) :
    ∀ᶠ r in 𝓝 t, ∀ e ∈ tangentSpace S (p r), e height = 0 → e = 0 := by
  obtain ⟨F, hF⟩ := h.exists_localEquation t
  let s : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj height
  have h1 : ContDiffAt ℝ ∞ p t := contDiffAt_of_section (s := s) (by simp) hF
    h.continuous.continuousAt h.mem s.contDiff h.height_eq fun e he he' =>
      ht e he (by rwa [s.fderiv] at he')
  filter_upwards [(h1.of_le (m := 1) (by simp)).eventually (by simp)] with r hr e he he0
  obtain ⟨θ, rfl, h2, h3⟩ := h.exists_motion he
  have h4 := (hr.differentiableAt one_ne_zero).hasDerivAt.scomp 0 h2
  rw [he0, zero_smul] at h4
  exact h3.unique h4

/-- Near a point where the curve is horizontal it moves in one direction along the row. -/
theorem exists_strictMonoOn {e₀ : EuclideanSpace ℝ (Fin (k + 2))} (he₀ : e₀ ∈ tangentSpace S (p t))
    (h0 : e₀ ≠ 0) (hh : e₀ height = 0) : ∃ δ > 0,
      StrictMonoOn (fun t => p t row) (Ioo (t - δ) (t + δ)) ∨
        StrictAntiOn (fun t => p t row) (Ioo (t - δ) (t + δ)) := by
  obtain ⟨F, hF⟩ := h.exists_localEquation t
  let s : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj row
  have hrow : e₀ row ≠ 0 := fun h1 => h.turned_ne t e₀ he₀ h0 (turned_eq_zero_iff.2 ⟨hh, h1⟩)
  have hT : finrank ℝ (tangentSpace S (p t)) = 1 := by
    have h1 := hF.finrank_ker_add
    rw [finrank_euclideanSpace_fin] at h1
    rw [tangentSpace_eq_ker hF (h.mem t)]
    omega
  obtain ⟨ψ, -, h1⟩ := exists_section (s := s) (by simp) hF (h.mem t) s.contDiff fun e he he' => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hT (x := ⟨e₀, he₀⟩)
      (fun h => h0 (congrArg Subtype.val h)) ⟨e, he⟩
    obtain rfl : c • e₀ = e := congrArg Subtype.val hc
    have h2 : c * e₀ row = 0 := by rwa [s.fderiv] at he'
    rw [(mul_eq_zero.1 h2).resolve_right hrow, zero_smul]
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h.continuous.continuousAt.eventually h1)
  rw [Real.ball_eq_Ioo] at h2
  refine ⟨δ, hδ, ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) ?_ fun r hr r' hr' hrr => ?_⟩
  · exact ((EuclideanSpace.proj row : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous.comp
      h.continuous).continuousOn
  · have h3 : p r = p r' := by
      rw [← h2 r hr (h.mem r), ← h2 r' hr' (h.mem r')]
      exact congrArg ψ hrr
    rw [← h.height_eq r, h3, h.height_eq]

omit h in
open Classical in
/-- The direction in which the curve moves along the row. -/
def sense (p : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (t : ℝ) : ℝ :=
  if ∀ᶠ r in 𝓝[>] t, p t row < p r row then 1 else -1

/-- Near a point where the curve is horizontal it rises in one direction. -/
theorem eventually_sense {e₀ : EuclideanSpace ℝ (Fin (k + 2))} (he₀ : e₀ ∈ tangentSpace S (p t))
    (h0 : e₀ ≠ 0) (hh : e₀ height = 0) : ∀ᶠ r in 𝓝 t, sense p r = sense p t ∧
      ∀ e ∈ tangentSpace S (p r), 0 ≤ sense p t * (e height * e row) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_strictMonoOn he₀ h0 hh
  set I := Ioo (t - δ) (t + δ)
  have hI : ∀ r ∈ I, I ∈ 𝓝 r := fun r hr => isOpen_Ioo.mem_nhds hr
  have ht : t ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, (∀ r ∈ I, sense p r = κ) ∧
      ∀ r ∈ I, ∀ r' ∈ I, 0 ≤ κ * ((r' - r) * (p r' row - p r row)) := by
    rcases h1 with h1 | h1
    · refine ⟨1, fun r hr => if_pos ?_, fun r hr r' hr' => ?_⟩
      · filter_upwards [nhdsWithin_le_nhds (hI r hr), self_mem_nhdsWithin] with r' hr' hrr
        exact h1 hr hr' hrr
      · rw [one_mul]
        rcases le_total r r' with h2 | h2
        · exact mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h1.monotoneOn hr hr' h2))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h2)
            (sub_nonpos.2 (h1.monotoneOn hr' hr h2))
    · refine ⟨-1, fun r hr => if_neg fun h2 => ?_, fun r hr r' hr' => ?_⟩
      · have h3 : ∀ᶠ r' in 𝓝[>] r, p r' row < p r row := by
          filter_upwards [nhdsWithin_le_nhds (hI r hr), self_mem_nhdsWithin] with r' hr' hrr
          exact h1 hr hr' hrr
        obtain ⟨r', h4, h5⟩ := (h2.and h3).exists
        exact h4.not_gt h5
      · rw [neg_one_mul, neg_nonneg]
        rcases le_total r r' with h2 | h2
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h2)
            (sub_nonpos.2 (h1.antitoneOn hr hr' h2))
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h2)
            (sub_nonneg.2 (h1.antitoneOn hr' hr h2))
  rw [hκ t ht]
  filter_upwards [hI t ht] with r hr
  refine ⟨hκ r hr, fun e he => ?_⟩
  obtain ⟨θ, rfl, h2, h3⟩ := h.exists_motion he
  have h4 : HasDerivAt (fun r => κ * p (θ r) row) (κ * e row) 0 :=
    ((EuclideanSpace.proj row : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      0 h3).const_mul κ
  rw [mul_left_comm]
  refine mul_nonneg_of_hasDerivAt h2 h4 ?_
  filter_upwards [h2.continuousAt.eventually (hI _ hr)] with r' hr'
  have := hκ' _ hr _ hr'
  linarith

/-- There is a smooth function of the height with the sense of the curve where it is horizontal. -/
theorem exists_weight : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t ∉ Ioo (0 : ℝ) 1, w t = 0) ∧
    ∀ t, ∀ e ∈ tangentSpace S (p t), 0 ≤ w t * (e height * e row) ∧
      (e ≠ 0 → e height = 0 → w t ≠ 0) := by
  let C : ℝ → Set ℝ := fun t => {w | (t ∉ Ioo (0 : ℝ) 1 → w = 0) ∧
    ∀ e ∈ tangentSpace S (p t), 0 ≤ w * (e height * e row) ∧
      (e ≠ 0 → e height = 0 → 0 < w * sense p t)}
  have hC : ∀ t, Convex ℝ (C t) := fun t w hw w' hw' a b ha hb hab => by
    refine ⟨fun ht => by rw [hw.1 ht, hw'.1 ht]; simp, fun e he => ⟨?_, fun h0 h1 => ?_⟩⟩
    · have h2 := mul_nonneg ha (hw.2 e he).1
      have h3 := mul_nonneg hb (hw'.2 e he).1
      simp only [smul_eq_mul]
      linarith
    · have h2 := convex_Ioi (0 : ℝ) ((hw.2 e he).2 h0 h1) ((hw'.2 e he).2 h0 h1) ha hb hab
      simp only [smul_eq_mul, mem_Ioi] at h2 ⊢
      linarith
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ ℝ) hC fun t => by
    by_cases hor : ∀ e ∈ tangentSpace S (p t), e height = 0 → e = 0
    · refine ⟨0, ?_⟩
      filter_upwards [h.eventually_not_horizontal hor] with r hr
      exact ⟨fun _ => rfl, fun e he => ⟨by simp, fun h0 h1 => absurd (hr e he h1) h0⟩⟩
    · push Not at hor
      obtain ⟨e₀, he₀, hh, h0⟩ := hor
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        by_contra ht
        exact h0 (h.upright t ht e₀ he₀ hh)
      refine ⟨sense p t, ?_⟩
      filter_upwards [h.eventually_sense he₀ h0 hh, isOpen_Ioo.mem_nhds ht] with r hr hr'
      refine ⟨fun h1 => absurd hr' h1, fun e he => ⟨hr.2 e he, fun _ _ => ?_⟩⟩
      rw [hr.1]
      refine mul_self_pos.2 ?_
      unfold sense
      split_ifs <;> norm_num
  exact ⟨w, w.contMDiff.contDiff, fun t => (hw t).1, fun t e he =>
    ⟨((hw t).2 e he).1, fun h0 h1 h2 => by simpa [h2] using ((hw t).2 e he).2 h0 h1⟩⟩

/-- **A rising curve has a smooth parameter** close to the height. -/
theorem exists_param {ε : ℝ} (hε : 0 < ε) : ∃ (γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (τ : ℝ → ℝ),
    ContDiff ℝ ∞ γ ∧ StrictMono τ ∧ Surjective τ ∧ (∀ t, γ t = p (τ t)) ∧ (∀ t, |τ t - t| ≤ ε) ∧
      (∀ t ∉ Ioo (0 : ℝ) 1, τ t = t) ∧ ∀ t, deriv γ t ≠ 0 := by
  obtain ⟨w, hw, hw0, hwT⟩ := h.exists_weight
  have hcs : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    fun t ht => Ioo_subset_Icc_self (not_imp_comm.1 (hw0 t) ht)
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B', hB'⟩ := (hw.continuous_deriv (by simp)).bounded_above_of_compact_support hcs.deriv
  set D := |B| + |B'| + 1
  have hD : 0 < D := by positivity
  set η := min ε (1 / 2) / D
  have hη : 0 < η := div_pos (lt_min hε (by norm_num)) hD
  have hηD : η * D = min ε (1 / 2) := div_mul_cancel₀ _ hD.ne'
  have h1 : ∀ t, |η * w t| ≤ ε := fun t => by
    rw [abs_mul, abs_of_pos hη]
    refine (mul_le_mul_of_nonneg_left ((hB t).trans ?_) hη.le).trans
      (hηD.le.trans (min_le_left _ _))
    linarith [le_abs_self B, abs_nonneg B']
  have h2 : ∀ t, |η * deriv w t| ≤ 1 / 2 := fun t => by
    rw [abs_mul, abs_of_pos hη]
    refine (mul_le_mul_of_nonneg_left ((hB' t).trans ?_) hη.le).trans
      (hηD.le.trans (min_le_right _ _))
    linarith [le_abs_self B', abs_nonneg B]
  let ρ : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj row
  let ζ : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj height
  let s : EuclideanSpace ℝ (Fin (k + 2)) → ℝ := fun x => ζ x + η * w (ζ x) * ρ x
  have hs : ContDiff ℝ ∞ s :=
    ζ.contDiff.add ((contDiff_const.mul (hw.comp ζ.contDiff)).mul ρ.contDiff)
  have hds : ∀ x e, fderiv ℝ s x e =
      e height + (η * deriv w (x height) * e height * x row + η * w (x height) * e row) := by
    intro x e
    have h3 : HasDerivAt (fun r : ℝ => x + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h4 : HasDerivAt (fun r : ℝ => s (x + r • e)) (fderiv ℝ s x e) 0 := by
      have := (hs.differentiable (by simp) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 h3
      simpa [Function.comp_def] using this
    have h5 := ζ.hasFDerivAt.comp_hasDerivAt 0 h3
    have h6 := ρ.hasFDerivAt.comp_hasDerivAt 0 h3
    have h7 := (hw.differentiable (by simp) (ζ (x + (0 : ℝ) • e))).hasDerivAt.comp 0 h5
    have h8 := h5.add ((h7.const_mul η).mul h6)
    refine h4.unique (h8.congr_deriv ?_)
    simp only [Function.comp_apply, zero_smul, add_zero]
    change _ = ζ e + (η * deriv w (ζ x) * ζ e * ρ x + η * w (ζ x) * ρ e)
    ring
  have hd : ∀ t, ∀ e ∈ tangentSpace S (p t), fderiv ℝ s (p t) e = 0 → e = 0 := by
    intro t e he h0
    by_contra hne
    rw [hds, h.height_eq] at h0
    obtain ⟨h3, h4⟩ := hwT t e he
    by_cases h5 : e height = 0
    · have h6 : e row ≠ 0 := fun h6 => h.turned_ne t e he hne (turned_eq_zero_iff.2 ⟨h5, h6⟩)
      rw [h5] at h0
      exact mul_ne_zero (mul_ne_zero hη.ne' (h4 hne h5)) h6 (by linarith)
    · have h6 : 0 < e height * e height := mul_self_pos.2 h5
      have h7 := abs_le.1 (h2 t)
      have h8 := h.row_mem t
      have h9 : 0 < 1 + η * deriv w t * p t row := by nlinarith [h7.1, h7.2, h8.1, h8.2]
      have h10 := mul_pos h6 h9
      have h11 := mul_nonneg hη.le h3
      have h12 : e height *
          (e height + (η * deriv w t * e height * p t row + η * w t * e row)) = 0 := by
        rw [h0, mul_zero]
      nlinarith
  -- the new parameter, as a function of the height
  let T : ℝ → ℝ := fun t => s (p t)
  have hT : ∀ t, T t = t + η * w t * p t row := fun t => by
    change p t height + η * w (p t height) * p t row = _
    rw [h.height_eq]
  have hTc : Continuous T := hs.continuous.comp h.continuous
  have hT0 : ∀ t ∉ Ioo (0 : ℝ) 1, T t = t := fun t ht => by rw [hT, hw0 t ht]; ring
  have hinj : Injective T := by
    by_contra hinj
    simp only [Injective, not_forall] at hinj
    obtain ⟨t₁, t₂, h3, h4⟩ := hinj
    wlog h5 : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ h3.symm (Ne.symm h4) (lt_of_le_of_ne (not_lt.1 h5) (Ne.symm h4))
    obtain ⟨c, -, hc⟩ := exists_isLocalExtr_Ioo h5 hTc.continuousOn h3
    obtain ⟨e, he, he0⟩ : ∃ e ∈ tangentSpace S (p c), e ≠ 0 := by
      obtain ⟨F, hF⟩ := h.exists_localEquation c
      have h6 := hF.finrank_ker_add
      rw [finrank_euclideanSpace_fin, ← tangentSpace_eq_ker hF (h.mem c)] at h6
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h7 => ?_
      rw [h7, finrank_bot] at h6
      omega
    obtain ⟨θ, rfl, h6, h7⟩ := h.exists_motion he
    refine he0 (hd _ e he ?_)
    have h8 : HasFDerivAt s (fderiv ℝ s (p (θ 0))) ((fun r => p (θ r)) 0) :=
      (hs.differentiable (by simp) _).hasFDerivAt
    exact IsLocalExtr.hasDerivAt_eq_zero (f := T ∘ θ) (hc.comp_tendsto h6.continuousAt)
      (h8.comp_hasDerivAt 0 h7)
  have hmono : StrictMono T := (hTc.strictMono_of_inj hinj).resolve_right fun h3 => by
    have h4 := h3 (zero_lt_one' ℝ)
    rw [hT0 0 (by simp), hT0 1 (by simp)] at h4
    linarith
  have hsurj : Surjective T := hTc.surjective
    (tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht using (hT0 t fun h => h.2.not_ge ht).symm))
    (tendsto_id.congr' (by
      filter_upwards [eventually_le_atBot 0] with t ht using (hT0 t fun h => h.1.not_ge ht).symm))
  let τ := (hmono.orderIsoOfSurjective T hsurj).symm
  have hτ : ∀ t, T (τ t) = t := (hmono.orderIsoOfSurjective T hsurj).apply_symm_apply
  have hγ : ContDiff ℝ ∞ fun t => p (τ t) := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨F, hF⟩ := h.exists_localEquation (τ t)
    exact contDiffAt_of_section (γ := fun t => p (τ t)) (s := s) (by simp) hF
      (h.continuous.comp τ.continuous).continuousAt (fun t => h.mem _) hs hτ (hd _)
  refine ⟨fun t => p (τ t), τ, hγ, τ.strictMono, τ.surjective, fun t => rfl, fun t => ?_,
    fun t ht => ?_, fun t h0 => ?_⟩
  · have h3 : τ t - t = -(η * w (τ t) * p (τ t) row) := by
      have := hτ t
      rw [hT] at this
      linarith
    have h4 := h.row_mem (τ t)
    rw [h3, abs_neg, abs_mul, abs_of_pos h4.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h4.2.le).trans (h1 _)
  · exact hinj ((hτ t).trans (hT0 t ht).symm)
  · have h3 := (hs.differentiable (by simp) (p (τ t))).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt
    have h4 : (s ∘ fun t => p (τ t)) = id := funext hτ
    rw [h0, map_zero, h4] at h3
    exact one_ne_zero ((hasDerivAt_id t).unique h3)

end IsRising

end FieldTheoryResults.FramedCurves
