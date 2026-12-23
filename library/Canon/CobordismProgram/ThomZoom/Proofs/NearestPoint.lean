import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Compactness.Compact

/-!
# The point of a family of submanifolds nearest to the origin

Near the parameters at which a closed family of submanifolds of a Euclidean space passes through
the origin, each member has a single point nearest to the origin.  It depends continuously on the
parameter and is orthogonal to the member.

## Main results

* `CobordismProgram.exists_nearestPoint`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology InnerProductSpace

namespace CobordismProgram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

omit [TopologicalSpace P] [FiniteDimensional ℝ E] in
/-- A point of least norm of a set is orthogonal to its tangent vectors there. -/
theorem inner_eq_zero_of_isNearest {A : Set E} {e : E} (hmin : ∀ x ∈ A, ‖e‖ ≤ ‖x‖) {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {σ : G → E} {D : G →L[ℝ] E} {y : G}
    (hσ : HasFDerivAt σ D y) (hy : σ y = e) (hA : ∀ᶠ z in 𝓝 y, σ z ∈ A) (v : G) :
    ⟪e, D v⟫_ℝ = 0 := by
  have hloc : IsLocalMin (fun z ↦ ‖σ z‖ ^ 2) y := hA.mono fun z hz ↦ by
    show ‖σ y‖ ^ 2 ≤ ‖σ z‖ ^ 2
    rw [hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ hz) 2
  have h := DFunLike.congr_fun (IsLocalMin.hasFDerivAt_eq_zero hloc hσ.norm_sq) v
  simpa [hy] using h

/-- Near a parameter at which a closed family passes through the origin, the members have single
points nearest to the origin. -/
theorem exists_nhds_unique_nearest (hS : IsFibrewiseSubmanifold d S) (hcl : IsClosed S) {s₀ : P}
    (hs₀ : ((0 : E), s₀) ∈ S) :
    ∀ᶠ s in 𝓝 s₀, ∃! e : E, (e, s) ∈ S ∧ ∀ x, (x, s) ∈ S → ‖e‖ ≤ ‖x‖ := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, s₀) ∈ S} (0 : E)) with hT
  set π : E →L[ℝ] T := T.orthogonalProjectionOnto
  have hπ : ∀ x : T, π x = x := fun x ↦ T.orthogonalProjectionOnto_mem_subspace_eq_self x
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hS.exists_graph hs₀ hT π hπ
  obtain ⟨h0O, h0σ⟩ := huniq _ hpW hs₀
  simp only [map_zero] at h0O h0σ
  -- the derivative at the origin is the inclusion
  set D₀ := fibreDeriv σ ((0 : T), s₀)
  have hrange : LinearMap.range D₀.toLinearMap = T := by
    have h := span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq (p := ((0 : E), s₀)) hpW hs₀
    simp only [map_zero] at h
    exact h.symm
  have hD₀ : ∀ v, D₀ v = (v : E) := fun v ↦ by
    obtain ⟨w, hw⟩ : ∃ w : T, (w : E) = D₀ v :=
      ⟨⟨D₀ v, hrange.le ⟨v, rfl⟩⟩, rfl⟩
    have := hσ.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
      (fun x hx ↦ by simpa using (hval x hx).2) h0O v
    rw [show Canon.Bordism.fibreDeriv σ ((0 : T), s₀) v = D₀ v from rfl, ← hw, hπ] at this
    rw [← hw, this]
    rfl
  set M := ‖fibreDeriv (fibreDeriv σ) ((0 : T), s₀)‖ + 1
  have hM : 0 < M := by positivity
  have hev : ∀ᶠ z in 𝓝 ((0 : T), s₀), z ∈ O ∧ ‖fibreDeriv σ z - D₀‖ < 1 / 8 ∧
      ‖fibreDeriv (fibreDeriv σ) z‖ < M := by
    refine (hO.eventually_mem h0O).and (Eventually.and ?_ ?_)
    · refine ((((hσ.fibreDeriv hO).continuousOn.continuousAt (hO.mem_nhds h0O)).sub
        continuousAt_const).norm.tendsto).eventually_lt_const ?_
      simp
    · exact ((((hσ.fibreDeriv hO).fibreDeriv hO).continuousOn.continuousAt
        (hO.mem_nhds h0O)).norm.tendsto).eventually_lt_const (lt_add_one _)
  rw [nhds_prod_eq] at hev
  obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := eventually_prod_iff.1 hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hq₁
  have hnear : ∀ᶠ q in 𝓝 ((0 : E), s₀), q ∈ W ∧ ‖π q.1‖ < r := by
    refine (hW.eventually_mem hpW).and ?_
    exact ((π.continuous.comp continuous_fst).norm.tendsto' _ _ (by simp)).eventually_lt_const hr
  rw [nhds_prod_eq] at hnear
  obtain ⟨r₁, hr₁, r₂, hr₂, hrq⟩ := eventually_prod_iff.1 hnear
  obtain ⟨η₀, hη₀, hball'⟩ := Metric.eventually_nhds_iff_ball.1 hr₁
  set η := min η₀ (1 / (8 * M))
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hsmall : ∀ᶠ s in 𝓝 s₀, ((0 : T), s) ∈ O ∧ ‖σ ((0 : T), s)‖ < η := by
    have hc : ContinuousAt (fun s ↦ σ ((0 : T), s)) s₀ :=
      (hσ.continuousOn.continuousAt (hO.mem_nhds h0O)).comp
        (Continuous.prodMk_right (0 : T)).continuousAt
    exact ((Continuous.prodMk_right (0 : T)).continuousAt.eventually_mem (hO.mem_nhds h0O)).and
      (hc.norm.tendsto.eventually_lt_const (by simp [h0σ, hη]))
  filter_upwards [hsmall, hq₂, hr₂] with s hs hsq hsr
  -- existence
  have hK : IsCompact ({e : E | (e, s) ∈ S} ∩ Metric.closedBall 0 η) :=
    (isCompact_closedBall _ _).inter_left (hcl.preimage (Continuous.prodMk_left s))
  obtain ⟨e, ⟨heS, heη⟩, hemin⟩ := hK.exists_isMinOn
    ⟨σ ((0 : T), s), (hval _ hs.1).1, by simpa using hs.2.le⟩ continuous_norm.continuousOn
  have hle : ‖e‖ ≤ ‖σ ((0 : T), s)‖ := hemin ⟨(hval _ hs.1).1, by simpa using hs.2.le⟩
  have hemin' : ∀ x, (x, s) ∈ S → ‖e‖ ≤ ‖x‖ := fun x hx ↦ by
    rcases le_or_gt ‖x‖ η with h | h
    · exact hemin ⟨hx, by simpa using h⟩
    · exact hle.trans (hs.2.le.trans h.le)
  -- a nearest point is a critical value of the section near the origin
  have hchar : ∀ x, (x, s) ∈ S → (∀ z, (z, s) ∈ S → ‖x‖ ≤ ‖z‖) →
      ‖x‖ < η ∧ π x ∈ Metric.ball (0 : T) r ∧ σ (π x, s) = x ∧
        ∀ v, ⟪x, fibreDeriv σ (π x, s) v⟫_ℝ = 0 := fun x hx hxmin ↦ by
    have hxη : ‖x‖ < η := (hxmin _ (hval _ hs.1).1).trans_lt hs.2
    obtain ⟨hxW, hxr⟩ := hrq (hball' x (by simpa using hxη.trans_le (min_le_left _ _))) hsr
    obtain ⟨hxO, hxσ⟩ := huniq _ hxW hx
    refine ⟨hxη, by simpa using hxr, hxσ, fun v ↦ inner_eq_zero_of_isNearest
      (A := {z | (z, s) ∈ S}) hxmin (hσ.hasFDerivAt hxO) hxσ ?_ v⟩
    exact ((hO.preimage (Continuous.prodMk_left s)).eventually_mem hxO).mono fun z hz ↦
      (hval _ hz).1
  refine ⟨e, ⟨heS, hemin'⟩, fun x ⟨hx, hxmin⟩ ↦ ?_⟩
  obtain ⟨hxη, hxr, hxσ, hxperp⟩ := hchar x hx hxmin
  obtain ⟨heη', her, heσ, heperp⟩ := hchar e heS hemin'
  set y₁ := π x
  set y₂ := π e
  set h := y₁ - y₂
  have hb : ∀ y ∈ Metric.ball (0 : T) r, (y, s) ∈ O ∧ ‖fibreDeriv σ (y, s) - D₀‖ < 1 / 8 ∧
      ‖fibreDeriv (fibreDeriv σ) (y, s)‖ < M := fun y hy ↦ hq (hball y hy) hsq
  have hR : ‖σ (y₁, s) - σ (y₂, s) - D₀ h‖ ≤ 1 / 8 * ‖h‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun y ↦ σ (y, s))
      (fun y hy ↦ (hσ.hasFDerivAt (q := (y, s)) (hb y hy).1).differentiableAt)
      (fun y hy ↦ (hb y hy).2.1.le) (convex_ball _ _) her hxr
  have hD12 : ‖fibreDeriv σ (y₁, s) - fibreDeriv σ (y₂, s)‖ ≤ M * ‖h‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y ↦ fibreDeriv σ (y, s))
      (fun y hy ↦ ((hσ.fibreDeriv hO).hasFDerivAt (q := (y, s)) (hb y hy).1).differentiableAt)
      (fun y hy ↦ (hb y hy).2.2.le) (convex_ball _ _) her hxr
  have hkey : ⟪x - e, fibreDeriv σ (y₁, s) h⟫_ℝ +
      ⟪e, (fibreDeriv σ (y₁, s) - fibreDeriv σ (y₂, s)) h⟫_ℝ = 0 := by
    rw [sub_apply, inner_sub_left, inner_sub_right, hxperp, heperp]
    abel
  set a := x - e - (h : E)
  set b := fibreDeriv σ (y₁, s) h - (h : E)
  have ha : ‖a‖ ≤ 1 / 8 * ‖h‖ := by
    simpa [a, hxσ, heσ, hD₀] using hR
  have hb' : ‖b‖ ≤ 1 / 8 * ‖h‖ := by
    have := (fibreDeriv σ (y₁, s) - D₀).le_opNorm h
    rw [sub_apply, hD₀] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hb y₁ hxr).2.1.le (norm_nonneg _))
  have hexp : ⟪x - e, fibreDeriv σ (y₁, s) h⟫_ℝ =
      ‖h‖ ^ 2 + ⟪(h : E), b⟫_ℝ + ⟪a, fibreDeriv σ (y₁, s) h⟫_ℝ := by
    rw [show x - e = (h : E) + a by simp [a], inner_add_left,
      show fibreDeriv σ (y₁, s) h = (h : E) + b by simp [b], inner_add_right,
      real_inner_self_eq_norm_sq, Submodule.coe_norm]
  have h1 : |⟪(h : E), b⟫_ℝ| ≤ 1 / 8 * ‖h‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq, ← Submodule.coe_norm]
    nlinarith [mul_le_mul_of_nonneg_left hb' (norm_nonneg h)]
  have h2 : |⟪a, fibreDeriv σ (y₁, s) h⟫_ℝ| ≤ 9 / 64 * ‖h‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖fibreDeriv σ (y₁, s) h‖ ≤ 9 / 8 * ‖h‖ := by
      have := norm_le_insert' (fibreDeriv σ (y₁, s) h) (h : E)
      rw [← Submodule.coe_norm] at this
      linarith
    calc ‖a‖ * ‖fibreDeriv σ (y₁, s) h‖ ≤ (1 / 8 * ‖h‖) * (9 / 8 * ‖h‖) :=
          mul_le_mul ha this (norm_nonneg _) (by positivity)
      _ = 9 / 64 * ‖h‖ ^ 2 := by ring
  have h3 : |⟪e, (fibreDeriv σ (y₁, s) - fibreDeriv σ (y₂, s)) h⟫_ℝ| ≤ 1 / 8 * ‖h‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖e‖ * ‖(fibreDeriv σ (y₁, s) - fibreDeriv σ (y₂, s)) h‖
        ≤ (1 / (8 * M)) * (M * ‖h‖ * ‖h‖) := by
          refine mul_le_mul (heη'.le.trans (min_le_right _ _)) ?_ (norm_nonneg _) (by positivity)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hD12 (norm_nonneg _))
      _ = 1 / 8 * ‖h‖ ^ 2 := by field_simp
  have hzero : ‖h‖ ^ 2 ≤ 0 := by
    rw [hexp] at hkey
    linarith [abs_le.1 h1, abs_le.1 h2, abs_le.1 h3]
  have hh : y₁ = y₂ := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg h] : ‖h‖ = 0))
  rw [← hxσ, ← heσ, hh]

/-- Near the parameters at which a closed family passes through the origin there is a continuous
choice of the point of the member nearest to the origin, and it is orthogonal to the member. -/
theorem exists_nearestPoint (hS : IsFibrewiseSubmanifold d S) (hcl : IsClosed S) :
    ∃ (V : Set P) (p : P → E), IsOpen V ∧ (∀ s, ((0 : E), s) ∈ S → s ∈ V) ∧ ContinuousOn p V ∧
      ∀ s ∈ V, (p s, s) ∈ S ∧ (∀ x, (x, s) ∈ S → ‖p s‖ ≤ ‖x‖) ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, s) ∈ S} (p s)), ⟪p s, v⟫_ℝ = 0 := by
  classical
  let V₀ : Set P := {s | ∃! e : E, (e, s) ∈ S ∧ ∀ x, (x, s) ∈ S → ‖e‖ ≤ ‖x‖}
  let p : P → E := fun s ↦
    if h : ∃! e : E, (e, s) ∈ S ∧ ∀ x, (x, s) ∈ S → ‖e‖ ≤ ‖x‖ then h.choose else 0
  have hp : ∀ s ∈ V₀, ((p s, s) ∈ S ∧ ∀ x, (x, s) ∈ S → ‖p s‖ ≤ ‖x‖) ∧
      ∀ e, (e, s) ∈ S → (∀ x, (x, s) ∈ S → ‖e‖ ≤ ‖x‖) → e = p s := fun s hs ↦ by
    have h : p s = hs.choose := dif_pos hs
    exact ⟨h ▸ hs.choose_spec.1, fun e he hmin ↦ h ▸ hs.choose_spec.2 e ⟨he, hmin⟩⟩
  have hmem : ∀ s ∈ interior V₀, s ∈ V₀ := fun s hs ↦ interior_subset hs
  refine ⟨interior V₀, p, isOpen_interior,
    fun s hs ↦ mem_interior_iff_mem_nhds.2 (exists_nhds_unique_nearest hS hcl hs), ?_, ?_⟩
  · intro s₁ hs₁
    obtain ⟨⟨h₁, -⟩, h₁u⟩ := hp s₁ (hmem _ hs₁)
    obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, s₁) ∈ S} (p s₁))).subtype
      (Submodule.ker_subtype _)
    obtain ⟨O, W, σ, hO, -, hW, hσ, hval, huniq⟩ :=
      hS.exists_graph (p := (p s₁, s₁)) h₁ rfl π₀.toContinuousLinearMap
        fun y ↦ DFunLike.congr_fun hπ₀ y
    obtain ⟨hyO, hyσ⟩ := huniq _ hW h₁
    set y := π₀.toContinuousLinearMap (p s₁)
    -- a competitor which tends to the nearest point
    have hcomp : ContinuousAt (fun s ↦ σ (y, s)) s₁ :=
      (hσ.continuousOn.continuousAt (hO.mem_nhds hyO)).comp
        (Continuous.prodMk_right y).continuousAt
    have hev : ∀ᶠ s in 𝓝 s₁, s ∈ V₀ ∧ ‖p s‖ ≤ ‖σ (y, s)‖ := by
      filter_upwards [isOpen_interior.eventually_mem hs₁,
        (Continuous.prodMk_right y).continuousAt.eventually_mem (hO.mem_nhds hyO)] with s hs hsO
      exact ⟨hmem s hs, (hp s (hmem s hs)).1.2 _ (hval _ hsO).1⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (isCompact_closedBall (0 : E) (‖p s₁‖ + 1)).tendsto_nhds_of_unique_mapClusterPt ?_
      fun e _ he ↦ ?_
    · filter_upwards [hev, hcomp.norm.tendsto.eventually_lt_const
        (show ‖σ (y, s₁)‖ < ‖p s₁‖ + 1 by rw [hyσ]; exact lt_add_one _)] with s hs hs'
      simpa using hs.2.trans hs'.le
    · have hcl₁ : (e, s₁) ∈ closure {q : E × P | q ∈ S ∧ ‖q.1‖ ≤ ‖σ (y, q.2)‖} := by
        refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
        obtain ⟨N₁, hN₁, N₂, hN₂, hNN⟩ := mem_nhds_prod_iff.1 hN
        obtain ⟨s, hsN₁, hsN₂, hs⟩ := ((he.frequently hN₁).and_eventually
          ((show ∀ᶠ s in 𝓝 s₁, s ∈ N₂ from hN₂).and hev)).exists
        exact ⟨(p s, s), hNN ⟨hsN₁, hsN₂⟩, (hp s hs.1).1.1, hs.2⟩
      refine h₁u e (hcl.closure_subset (closure_mono (fun (q : E × P) (hq : q ∈ {q : E × P | q ∈ S ∧
          ‖q.1‖ ≤ ‖σ (y, q.2)‖}) ↦ hq.1) hcl₁)) fun x hx ↦ ?_
      have hne : (𝓝[{q : E × P | q ∈ S ∧ ‖q.1‖ ≤ ‖σ (y, q.2)‖}] (e, s₁)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 hcl₁
      have hle : ‖e‖ ≤ ‖σ (y, s₁)‖ := le_of_tendsto_of_tendsto
        ((continuous_fst.norm.tendsto (e, s₁)).mono_left nhdsWithin_le_nhds)
        ((hcomp.norm.tendsto.comp (continuous_snd.tendsto (e, s₁))).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun (q : E × P) (hq : q ∈ {q : E × P | q ∈ S ∧
          ‖q.1‖ ≤ ‖σ (y, q.2)‖}) ↦ hq.2)
      exact hle.trans (by rw [hyσ]; exact (hp s₁ (hmem _ hs₁)).1.2 x hx)
  · intro s hs
    obtain ⟨⟨hsS, hmin⟩, -⟩ := hp s (hmem s hs)
    refine ⟨hsS, hmin, fun v hv ↦ ?_⟩
    obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, s) ∈ S} (p s))).subtype (Submodule.ker_subtype _)
    have hπ := fun y ↦ DFunLike.congr_fun hπ₀ y
    obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ :=
      hS.exists_graph (p := (p s, s)) hsS rfl π₀.toContinuousLinearMap hπ
    obtain ⟨hyO, hyσ⟩ := huniq _ hpW hsS
    rw [span_tangentConeAt_of_graph π₀.toContinuousLinearMap hπ hO hW hσ hval huniq
      (p := (p s, s)) hpW hsS] at hv
    obtain ⟨w, rfl⟩ := hv
    exact inner_eq_zero_of_isNearest (A := {x | (x, s) ∈ S}) hmin (hσ.hasFDerivAt hyO) hyσ
      (((hO.preimage (Continuous.prodMk_left s)).eventually_mem hyO).mono fun z hz ↦
        (hval _ hz).1) w

end CobordismProgram
