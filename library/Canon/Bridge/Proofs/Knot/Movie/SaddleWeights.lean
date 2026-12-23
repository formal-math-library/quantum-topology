import Canon.Bridge.Proofs.Knot.Movie.SaddleSigns
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weights for the shear of a saddle

There are smooth functions `β q t`, `u t` and `v t`, nought at the ends, of which `β` has the radial
sign at every critical point over the parallelogram, and `u + 2 v q` the sign of the direction of
the time along the middle line; about the time of the change the latter is `± 2 (q - m)` for a zero
`m` of the profile, so that `u q + v q²` has there its only stationary point at `m`.

## Main definitions

* `Canon.LinkCobordism.IsSaddleWeight`.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.exists_saddleWeight`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Canon.LinkCobordism

variable {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h : ℝ} {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {τ σ : ℝ}
  {γ : ℝ → ℝ → ℝ} {p : SpaceTime}

/-- The derivative of `u q + v q²` along the middle line at a point of space-time. -/
def axialSlope (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (u v : ℝ → ℝ) (w : SpaceTime) : ℝ :=
  u w.2 + 2 * v w.2 * (squareCoords e w).2

/-- The weights `β`, `u`, `v` fit the saddle with the middle `m`: they are smooth, vanish at the
ends, point at each critical point with the time, and near the time of the change the axial ones
are `-2 σ m` and `σ`. -/
structure IsSaddleWeight (S : LinkCobordism L₀ L₁) (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h τ σ m : ℝ)
    (β : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) : Prop where
  /-- The radial weight is smooth. -/
  contDiff_radial : ContDiff ℝ ∞ β
  /-- So is the linear axial weight. -/
  contDiff_linear : ContDiff ℝ ∞ u
  /-- So is the quadratic one. -/
  contDiff_square : ContDiff ℝ ∞ v
  /-- They vanish at the ends. -/
  ends : ∀ q t : ℝ, t = 0 ∨ t = 1 → β (q, t) = 0 ∧ u t = 0 ∧ v t = 0
  /-- Near the time of the change the axial weights are constant. -/
  near_time : ∀ᶠ t in 𝓝 τ, u t = -(2 * σ * m) ∧ v t = σ
  /-- The radial weight has the radial sign. -/
  radial : ∀ w, S.IsCriticalPoint w → ∀ s, S.HasRadialSign e w s →
    0 < s * β ((squareCoords e w).2, w.2)
  /-- Along the middle line the time does not move against the slope. -/
  axial : ∀ w, S.IsCriticalPoint w → (squareCoords e w).1 = 0 →
    (∀ᶠ x in 𝓝[S.carrier] w ×ˢ 𝓝[S.carrier] w, (squareCoords e x.1).1 = 0 →
      (squareCoords e x.2).1 = 0 → (squareCoords e x.1).2 < (squareCoords e x.2).2 →
        0 < axialSlope e u v x.1 * axialSlope e u v x.2 →
          0 ≤ axialSlope e u v x.1 * (x.2.2 - x.1.2)) ∧
    ∀ᶠ x in 𝓝[S.carrier] w, (squareCoords e x).1 = 0 → axialSlope e u v x = 0 →
      x = squarePoint e h (0, m) τ

/-- The radial sign of a point is that of its neighbours. -/
theorem HasRadialSign.eventually {s : ℝ} (hs : S.HasRadialSign e p s) :
    ∀ᶠ w in 𝓝[S.carrier] p, S.HasRadialSign e w s := by
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hs
  filter_upwards [eventually_eventually_nhdsWithin.2 hpa, eventually_eventually_nhdsWithin.2 hpb]
    with w hwa hwb
  exact (hwa.prod_mk hwb).mono fun x hx => hab hx.1 hx.2

/-- The axial sign of a point is that of its neighbours. -/
theorem HasAxialSign.eventually {s : ℝ} (hs : S.HasAxialSign e p s) :
    ∀ᶠ w in 𝓝[S.carrier] p, S.HasAxialSign e w s := by
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hs
  filter_upwards [eventually_eventually_nhdsWithin.2 hpa, eventually_eventually_nhdsWithin.2 hpb]
    with w hwa hwb
  exact (hwa.prod_mk hwb).mono fun x hx => hab hx.1 hx.2

/-- Where the upward vector is tangent near the ends, the critical points form a compact set. -/
theorem isCompact_criticalPoints (hup : S.IsUprightNearEnds) :
    IsCompact {w | S.IsCriticalPoint w} := by
  refine S.isCompact.of_isClosed_subset (isClosed_of_closure_subset fun q hq => ?_) fun w hw => hw.1
  have hqS : q ∈ S.carrier :=
    S.isCompact.isClosed.closure_subset (closure_mono (fun w hw => hw.1) hq)
  refine by_contra fun hn => ?_
  have hno : ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] q,
      ¬ S.IsShearCritical (fun _ => (0 : ℝ)) x.1 x.2 := by
    by_cases hi : q.2 ∈ Ioo (0 : ℝ) 1
    · exact eventually_not_isShearCritical contDiff_const hqS hi hn
    · exact eventually_not_isShearCritical_of_upward contDiff_const (hup q hqS hi)
  have h0 := ((tendsto_const_nhds (x := (0 : ℝ))).prodMk tendsto_id).eventually hno
  obtain ⟨O, hO, hOq, hOsub⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
  obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 hq O hOq hOsub
  exact hO w hwO hw.1 ((isShearCritical_zero_iff (B := fun _ => (0 : ℝ)) hw.1).2 hw)

/-- A property near the points of a compact set in one fibre holds on it near that fibre. -/
theorem eventually_fibre {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {C : Set X} (hC : IsCompact C) {π : X → Y} (hπ : Continuous π) {P : X → Prop} {y : Y}
    (h : ∀ w ∈ C, π w = y → ∀ᶠ v in 𝓝[C] w, P v) :
    ∀ᶠ y' in 𝓝 y, ∀ w ∈ C, π w = y' → P w := by
  refine hC.induction_on (p := fun s => ∀ᶠ y' in 𝓝 y, ∀ w ∈ s, π w = y' → P w)
    (Eventually.of_forall fun _ w hw => absurd hw (notMem_empty w))
    (fun s t hst h => h.mono fun _ hy w hw => hy w (hst hw))
    (fun s t hs ht => (hs.and ht).mono fun _ hy w hw => hw.elim (hy.1 w) (hy.2 w))
    fun w hw => ?_
  by_cases he : π w = y
  · exact ⟨{v | P v}, h w hw he, Eventually.of_forall fun _ v hv _ => hv⟩
  · obtain ⟨V, W, hV, hW, hwV, hyW, hd⟩ := t2_separation he
    exact ⟨π ⁻¹' V, mem_nhdsWithin_of_mem_nhds ((hV.preimage hπ).mem_nhds hwV),
      Filter.mem_of_superset (hW.mem_nhds hyW) fun y' (hy' : y' ∈ W) v hv he' =>
        absurd (show π v ∈ W by rw [he']; exact hy') (Set.disjoint_left.1 hd hv)⟩

namespace IsSaddleShape

/-- The radial weight. -/
theorem exists_radialWeight (hS : S.IsSaddleShape e h τ σ γ) (hup : S.IsUprightNearEnds) :
    ∃ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ ∀ w, S.IsCriticalPoint w → ∀ s, S.HasRadialSign e w s →
      0 < s * β ((squareCoords e w).2, w.2) := by
  have hC := isCompact_criticalPoints hup
  set key : SpaceTime → ℝ × ℝ := fun w => ((squareCoords e w).2, w.2)
  have hkey : Continuous key := (continuous_squareCoords e).snd.prodMk continuous_snd
  set C : ℝ × ℝ → Set ℝ := fun y => {b | ∀ w, S.IsCriticalPoint w → key w = y → ∀ s,
    S.HasRadialSign e w s → 0 < s * b}
  have hconvex : ∀ y, Convex ℝ (C y) := fun y a ha b hb c d hc hd hcd w hw hwy s hs => by
    have h1 := ha w hw hwy s hs
    have h2 := hb w hw hwy s hs
    simp only [smul_eq_mul]
    rcases hc.eq_or_lt with rfl | hc'
    · rw [zero_add] at hcd; subst hcd; linarith
    · nlinarith [mul_pos hc' h1, mul_nonneg hd h2.le]
  have hloc : ∀ y, ∃ b : ℝ, ∀ᶠ y' in 𝓝 y, b ∈ C y' := by
    intro y
    by_cases hy : ∃ w, S.IsCriticalPoint w ∧ key w = y
    swap
    · refine ⟨0, ?_⟩
      filter_upwards [eventually_fibre hC hkey (P := fun _ => False)
        (y := y) fun w hw hwy => absurd ⟨w, hw, hwy⟩ hy] with y' hy' w hw hwy
      exact (hy' w hw hwy).elim
    obtain ⟨w₀, hw₀, rfl⟩ := hy
    obtain ⟨hi₀, hint₀⟩ := hS.coords_mem_of_isCriticalPoint hup hw₀
    obtain ⟨s₀, hs₀, hrad₀⟩ := hS.exists_radialSign hw₀ hi₀ hint₀
    have hfib : ∀ w, S.IsCriticalPoint w → key w = key w₀ → S.HasRadialSign e w s₀ := by
      intro w hw hwy
      obtain ⟨hi, -⟩ := hS.coords_mem_of_isCriticalPoint hup hw
      obtain ⟨hh₀, hsq₀⟩ := hS.height_and_sq hw₀.1 (interior_subset hi₀)
      obtain ⟨hh, hsq⟩ := hS.height_and_sq hw.1 (interior_subset hi)
      obtain ⟨hq, ht⟩ := Prod.ext_iff.1 hwy
      simp only [key] at hq ht
      rw [eq_squarePoint (e := e) hh, ht]
      rw [hq, ht, ← hsq₀] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hp | hp
      · rw [show squareCoords e w = squareCoords e w₀ from Prod.ext hp hq,
          ← eq_squarePoint (e := e) hh₀]
        exact hrad₀
      · rw [show squareCoords e w = (-(squareCoords e w₀).1, (squareCoords e w₀).2) from
          Prod.ext hp hq]
        exact hS.hasRadialSign_mirror hi₀ (by rwa [← eq_squarePoint (e := e) hh₀])
    refine ⟨s₀, ?_⟩
    filter_upwards [eventually_fibre hC hkey (P := fun w => S.HasRadialSign e w s₀)
      fun w hw hwy => ((hfib w hw hwy).eventually.filter_mono (nhdsWithin_mono w fun _ h' => h'.1))]
      with y' hy' w hw hwy s hs
    obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hw
    obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hw hi hint
    exact hs.unique hG (hy' w hw hwy)
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ × ℝ) hconvex hloc
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun w hw s hs => hg _ w hw rfl s hs⟩

/-- The axial weights. -/
theorem exists_axialWeight (hS : S.IsSaddleShape e h τ σ γ) (hup : S.IsUprightNearEnds) {a b m : ℝ}
    (hiff : ∀ x ∈ Icc (-1 : ℝ) 1, γ x τ = 0 ↔ x ∈ Icc a b) (ha : -1 < a) (hb : b < 1)
    (hm : m ∈ Icc a b) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ᶠ t in 𝓝 τ, u t = -(2 * σ * m) ∧ v t = σ) ∧
      ∀ w, S.IsCriticalPoint w → (squareCoords e w).1 = 0 →
        (∀ᶠ x in 𝓝[S.carrier] w ×ˢ 𝓝[S.carrier] w, (squareCoords e x.1).1 = 0 →
          (squareCoords e x.2).1 = 0 → (squareCoords e x.1).2 < (squareCoords e x.2).2 →
            0 < axialSlope e u v x.1 * axialSlope e u v x.2 →
              0 ≤ axialSlope e u v x.1 * (x.2.2 - x.1.2)) ∧
        ∀ᶠ x in 𝓝[S.carrier] w, (squareCoords e x).1 = 0 → axialSlope e u v x = 0 →
          x = squarePoint e h (0, m) τ := by
  set D : Set SpaceTime := {w | S.IsCriticalPoint w ∧ (squareCoords e w).1 = 0}
  have hD : IsCompact D := (isCompact_criticalPoints hup).inter_right
    (isClosed_singleton.preimage (continuous_squareCoords e).fst)
  -- about the time of the change the valleys decide
  let Val : SpaceTime → Prop := fun w => ∀ᶠ x in 𝓝[S.carrier] w ×ˢ 𝓝[S.carrier] w,
    (squareCoords e x.1).1 = 0 → (squareCoords e x.2).1 = 0 →
      (squareCoords e x.1).2 < (squareCoords e x.2).2 →
        ((squareCoords e x.2).2 ≤ m → σ * x.2.2 ≤ σ * x.1.2) ∧
          (m ≤ (squareCoords e x.1).2 → σ * x.1.2 ≤ σ * x.2.2)
  have hfib : ∀ᶠ t in 𝓝 τ, ∀ w ∈ D, w.2 = t → Val w ∧
      ∀ᶠ x in 𝓝[S.carrier] w, (squareCoords e x).1 = 0 → (squareCoords e x).2 = m →
        x = squarePoint e h (0, m) τ := by
    refine eventually_fibre hD continuous_snd fun w ⟨hw, hw0⟩ hwt => ?_
    obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hw
    obtain ⟨hh, hsq⟩ := hS.height_and_sq hw.1 (interior_subset hi)
    set q := (squareCoords e w).2
    have hzero : γ q τ = 0 := by rw [hw0, hwt] at hsq; simpa using hsq.symm
    have hwP : w = squarePoint e h (0, q) τ := by
      rw [← hwt, ← show squareCoords e w = ((0 : ℝ), q) from Prod.ext hw0 rfl]
      exact eq_squarePoint hh
    have hval := hS.eventually_valley hiff ha hb hm (interior_subset hi).2 hzero
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hwP.symm ▸ hval)
    have hmid : ∀ᶠ x in 𝓝[S.carrier] w, (squareCoords e x).1 = 0 → (squareCoords e x).2 = m →
        x = squarePoint e h (0, m) τ := by
      obtain ⟨hmi, hmS⟩ := hS.squarePoint_zero_mem (q := m) ⟨by linarith [hm.1], by linarith [hm.2]⟩
        ((hiff m ⟨by linarith [hm.1], by linarith [hm.2]⟩).2 hm)
      obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hw hi hint
      rcases eq_or_ne q m with hqm | hqm
      · filter_upwards [hG.eventually_mem] with x hx hx0 hxm
        have hfm : f (0, m) = τ := by
          have := hG.apply_coords
          rw [show squareCoords e w = ((0 : ℝ), m) from Prod.ext hw0 hqm] at this
          rw [this, hwt]
        rw [hx.2, show squareCoords e x = ((0 : ℝ), m) from Prod.ext hx0 hxm, hfm]
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          ((continuous_squareCoords e).snd.continuousAt.eventually_ne hqm)] with x hx _ hxm
        exact absurd hxm hx
    refine Eventually.filter_mono (nhdsWithin_mono w fun x hx => hx.1.1) ?_
    filter_upwards [eventually_eventually_nhdsWithin.2 hpa, eventually_eventually_nhdsWithin.2 hpb,
      eventually_eventually_nhdsWithin.2 hmid] with x hxa hxb hxm
    exact ⟨(hxa.prod_mk hxb).mono fun y hy e₁ e₂ hlt => hab hy.1 hy.2 e₁ e₂ hlt.le, hxm⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hfib
  have hclose : ∀ w ∈ D, |w.2 - τ| < ε → w.2 ≠ τ → ∀ s, S.HasAxialSign e w s →
      0 < s * (-(2 * σ * m) + 2 * σ * (squareCoords e w).2) := by
    intro w hwD ht hne s hs
    obtain ⟨hval, hmid⟩ := hnear w.2 (by rwa [Metric.mem_ball, Real.dist_eq]) w hwD rfl
    obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hwD.1
    obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hwD.1 hi hint
    have hqm : (squareCoords e w).2 ≠ m := fun e' =>
      hne (congrArg Prod.snd (hmid.self_of_nhdsWithin hwD.1.1 hwD.2 e'))
    have hz : ∀ k : ℝ, Tendsto (fun r : ℝ => squareCoords e w + ((0, k * r) : ℝ × ℝ))
        (𝓝[>] 0) (𝓝 (squareCoords e w)) := fun k =>
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hsame := ((hz 2).eventually (continuous_snd.continuousAt.eventually_ne hqm))
    have ht2 := (hG.tendsto_lift.comp (hz 1)).prodMk (hG.tendsto_lift.comp (hz 2))
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 2 * r < |(squareCoords e w).2 - m| :=
      nhdsWithin_le_nhds ((continuous_const_mul (2 : ℝ)).continuousAt.eventually_lt
          continuousAt_const
        (by simpa using sub_ne_zero.2 hqm))
    obtain ⟨r, ⟨⟨hv, ha'⟩, hr2⟩, hr : 0 < r⟩ :=
      (((ht2.eventually (hval.and hs)).and hsmall).and self_mem_nhdsWithin).exists
    have h0 : (squareCoords e w).1 = 0 := hwD.2
    simp only [Function.comp_apply, squareCoords_squarePoint, squarePoint_snd, Prod.snd_add,
      Prod.fst_add, h0, add_zero, forall_const] at hv ha'
    have hd := ha' (by linarith)
    obtain ⟨hl, hr'⟩ := hv (by linarith)
    set d := f (squareCoords e w + (0, 2 * r)) - f (squareCoords e w + (0, 1 * r)) with hd'
    rcases hS.sign with rfl | rfl <;> rcases lt_or_gt_of_ne hqm with hq | hq
    · rw [abs_of_neg (sub_neg.2 hq)] at hr2
      have := hl (by linarith)
      rcases lt_or_ge s 0 with hs0 | hs0 <;> nlinarith
    · rw [abs_of_pos (sub_pos.2 hq)] at hr2
      have := hr' (by linarith)
      rcases lt_or_ge 0 s with hs0 | hs0 <;> nlinarith
    · rw [abs_of_neg (sub_neg.2 hq)] at hr2
      have := hl (by linarith)
      rcases lt_or_ge 0 s with hs0 | hs0 <;> nlinarith
    · rw [abs_of_pos (sub_pos.2 hq)] at hr2
      have := hr' (by linarith)
      rcases lt_or_ge s 0 with hs0 | hs0 <;> nlinarith
  -- elsewhere the axial signs decide
  set C : ℝ → Set (ℝ × ℝ) := fun t => {c |
    (|t - τ| ≤ ε / 2 → c = (-(2 * σ * m), σ)) ∧
    (t ≠ τ → ∀ w ∈ D, w.2 = t → ∀ s, S.HasAxialSign e w s →
      0 < s * (c.1 + 2 * c.2 * (squareCoords e w).2))}
  have hconvex : ∀ t, Convex ℝ (C t) := by
    intro t x hx y hy c d hc hd hcd
    refine ⟨fun ht => ?_, fun ht w hw hwt s hs => ?_⟩
    · rw [hx.1 ht, hy.1 ht, ← add_smul, hcd, one_smul]
    · have h1 := hx.2 ht w hw hwt s hs
      have h2 := hy.2 ht w hw hwt s hs
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases hc.eq_or_lt with rfl | hc'
      · rw [zero_add] at hcd; subst hcd; linarith
      · nlinarith [mul_pos hc' h1, mul_nonneg hd h2.le]
  have hloc : ∀ t, ∃ c : ℝ × ℝ, ∀ᶠ t' in 𝓝 t, c ∈ C t' := by
    intro t
    rcases lt_or_ge |t - τ| ε with ht | ht
    · refine ⟨(-(2 * σ * m), σ), ?_⟩
      filter_upwards [(continuous_abs.comp (continuous_sub_right τ)).continuousAt.eventually_lt
        continuousAt_const ht] with t' ht'
      exact ⟨fun _ => rfl, fun hne w hw hwt s hs => hclose w hw (hwt.symm ▸ ht') (hwt.trans_ne hne)
          s hs⟩
    have htτ : t ≠ τ := fun e' => by rw [e'] at ht; simp at ht; linarith
    -- a linear function with given signs at the two zeros
    obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, ∀ w ∈ D, w.2 = t → ∀ s, S.HasAxialSign e w s →
        0 < s * (c.1 + 2 * c.2 * (squareCoords e w).2) := by
      have hzero : ∀ w ∈ D, w.2 = t → (squareCoords e w).2 ∈ Icc (-1 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
          γ (squareCoords e w).2 t = 0 ∧ w = squarePoint e h (0, (squareCoords e w).2) t := by
        rintro w ⟨hw, hw0⟩ rfl
        obtain ⟨hi, -⟩ := hS.coords_mem_of_isCriticalPoint hup hw
        obtain ⟨hh, hsq⟩ := hS.height_and_sq hw.1 (interior_subset hi)
        rw [hw0] at hsq
        refine ⟨(interior_subset hi).2, S.mem_slab w hw.1, by simpa using hsq.symm, ?_⟩
        rw [← show squareCoords e w = ((0 : ℝ), (squareCoords e w).2) from Prod.ext hw0 rfl]
        exact eq_squarePoint hh
      have hsign : ∀ q : ℝ, ∃ s₀ : ℝ, ∀ w ∈ D, w.2 = t → (squareCoords e w).2 = q →
          ∀ s, S.HasAxialSign e w s → 0 < s * s₀ := fun q => by
        by_cases hq : ∃ w ∈ D, w.2 = t ∧ (squareCoords e w).2 = q
        swap
        · exact ⟨0, fun w hw h1 h2 => absurd ⟨w, hw, h1, h2⟩ hq⟩
        obtain ⟨w₀, hw₀, ht₀, hq₀⟩ := hq
        obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hw₀.1
        obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hw₀.1 hi hint
        obtain ⟨s₀, -, hs₀⟩ := hS.exists_axialSign hw₀.1 hi hint hw₀.2 (ht₀.trans_ne htτ)
        refine ⟨s₀, fun w hw hwt hwq s hs => ?_⟩
        rw [(hzero w hw hwt).2.2.2, hwq, ← hq₀, ← (hzero w₀ hw₀ ht₀).2.2.2] at hs
        exact hs.unique hG hw₀.2 hs₀
      by_cases hcut : t ∈ Icc (0 : ℝ) 1 ∧ 0 < σ * (t - τ)
      swap
      · refine ⟨0, fun w hw hwt => absurd ⟨(hzero w hw hwt).2.1, ?_⟩ hcut⟩
        obtain ⟨hq, ht01, hz, -⟩ := hzero w hw hwt
        exact (hS.side_nonneg_of_zero hq ht01 hz).lt_of_ne fun e' =>
          htτ (by rcases hS.sign with rfl | rfl <;> linarith)
      obtain ⟨q₁, q₂, -, h₁₂, -, hcuts⟩ := hS.cut t hcut.1 hcut.2
      obtain ⟨s₁, hs₁⟩ := hsign q₁
      obtain ⟨s₂, hs₂⟩ := hsign q₂
      refine ⟨((s₁ * q₂ - s₂ * q₁) / (q₂ - q₁), (s₂ - s₁) / (2 * (q₂ - q₁))),
        fun w hw hwt s hs => ?_⟩
      obtain ⟨hq, -, hz, -⟩ := hzero w hw hwt
      have hne : q₂ - q₁ ≠ 0 := sub_ne_zero.2 h₁₂.ne'
      have key₁ : (s₁ * q₂ - s₂ * q₁) / (q₂ - q₁) + 2 * ((s₂ - s₁) / (2 * (q₂ -
          q₁))) * q₁ = s₁ := by
        field_simp; ring
      have key₂ : (s₁ * q₂ - s₂ * q₁) / (q₂ - q₁) + 2 * ((s₂ - s₁) / (2 * (q₂ -
          q₁))) * q₂ = s₂ := by
        field_simp; ring
      rcases (hcuts _ hq).2.1 hz with e' | e' <;> simp only [e']
      · rw [key₁]; exact hs₁ w hw hwt e' s hs
      · rw [key₂]; exact hs₂ w hw hwt e' s hs
    have hopen : ∀ᶠ t' in 𝓝 t, ∀ w ∈ D, w.2 = t' → ∀ s, S.HasAxialSign e w s →
        0 < s * (c.1 + 2 * c.2 * (squareCoords e w).2) := by
      refine eventually_fibre hD continuous_snd fun w hw hwt => ?_
      obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hw.1
      obtain ⟨s₀, -, hs₀⟩ := hS.exists_axialSign hw.1 hi hint hw.2 (hwt.trans_ne htτ)
      have hpos := hc w hw hwt s₀ hs₀
      filter_upwards [(hs₀.eventually.filter_mono (nhdsWithin_mono w fun x hx => hx.1.1)),
        self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds ((continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.mul (continuous_squareCoords e).snd.continuousAt)))
          |>.eventually_const_lt hpos)] with x hxs hxD hxpos s hs
      obtain ⟨hxi, hxint⟩ := hS.coords_mem_of_isCriticalPoint hup hxD.1
      obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hxD.1 hxi hxint
      simp only [Pi.mul_apply, Pi.add_apply] at hxpos
      nlinarith [mul_pos (hs.unique hG hxD.2 hxs) hxpos, sq_nonneg s₀]
    refine ⟨c, ?_⟩
    filter_upwards [hopen, (continuous_abs.comp (continuous_sub_right τ)).continuousAt
      |>.eventually_const_lt (show ε / 2 < |t - τ| by linarith)] with t' ht' hfar
    exact ⟨fun h' => absurd h' (not_le.2 hfar), fun _ w hw hwt s hs => ht' w hw hwt s hs⟩
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ) hconvex hloc
  have hgd : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  refine ⟨fun t => (g t).1, fun t => (g t).2, hgd.fst, hgd.snd, ?_, fun w hw hw0 => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds τ (half_pos hε)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    exact Prod.ext_iff.1 ((hg t).1 ht.le)
  set k := axialSlope e (fun t => (g t).1) (fun t => (g t).2)
  have hk : Continuous k := by
    have := hgd.continuous
    have := continuous_squareCoords e
    unfold k axialSlope; fun_prop
  by_cases ht : w.2 = τ
  · obtain ⟨hval, hmid⟩ := hnear w.2 (by simpa [ht] using hε) w ⟨hw, hw0⟩ rfl
    have hknear : ∀ᶠ x in 𝓝[S.carrier] w, k x = 2 * σ * ((squareCoords e x).2 - m) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (((continuous_abs.comp (continuous_sub_right τ)).comp continuous_snd).continuousAt
          |>.eventually_lt continuousAt_const (show |w.2 - τ| < ε / 2 by simpa [ht] using hε))]
        with x hx
      simp only [Function.comp_apply] at hx
      simp only [k, axialSlope, (hg x.2).1 hx.le]
      ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hval, hknear.prod_mk hknear] with x hx hkk e₁ e₂ hlt hpos
      obtain ⟨hl, hr⟩ := hx e₁ e₂ hlt
      rw [hkk.1, hkk.2] at hpos
      rw [hkk.1]
      have hσ2 : σ ^ 2 = 1 := by rcases hS.sign with rfl | rfl <;> norm_num
      have hprod : 0 < ((squareCoords e x.1).2 - m) * ((squareCoords e x.2).2 - m) := by
        nlinarith
      rcases mul_pos_iff.1 hprod with ⟨a₁, -⟩ | ⟨a₁, a₂⟩
      · nlinarith [mul_nonneg a₁.le (sub_nonneg.2 (hr (by linarith)))]
      · nlinarith [mul_nonneg (neg_nonneg.2 a₁.le) (sub_nonneg.2 (hl (by linarith)))]
    · filter_upwards [hmid, hknear] with x hx hkx hx0 hk0
      rw [hkx] at hk0
      exact hx hx0 (sub_eq_zero.1 ((mul_eq_zero.1 hk0).resolve_left
        (by rcases hS.sign with rfl | rfl <;> norm_num)))
  · obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hw
    obtain ⟨s, hs1, hs⟩ := hS.exists_axialSign hw hi hint hw0 ht
    have hpos : 0 < s * k w := (hg w.2).2 ht w ⟨hw, hw0⟩ rfl s hs
    have hevk : ∀ᶠ x in 𝓝[S.carrier] w, 0 < s * k x :=
      eventually_nhdsWithin_of_eventually_nhds
        ((continuousAt_const.mul hk.continuousAt).eventually_const_lt hpos)
    refine ⟨?_, hevk.mono fun x hx _ hk0 => ?_⟩
    · filter_upwards [hs, hevk.prod_mk hevk] with x hx hkk e₁ e₂ hlt _
      have hd := hx e₁ e₂ hlt
      have h1 := hkk.1
      rcases hs1 with rfl | rfl
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [show k x = 0 from hk0, mul_zero] at hx
      exact absurd hx (lt_irrefl 0)

/-- A saddle has weights, with a zero of its profile at the time of the change as the middle. -/
theorem exists_saddleWeight (hS : S.IsSaddleShape e h τ σ γ) (hup : S.IsUprightNearEnds) :
    ∃ (m : ℝ) (β : ℝ × ℝ → ℝ) (u v : ℝ → ℝ), m ∈ Ioo (-1 : ℝ) 1 ∧ γ m τ = 0 ∧
      (∀ q ∈ Icc (-1 : ℝ) 1, γ q τ = 0 → S.HasRadialSign e (squarePoint e h (0, q) τ) (-σ)) ∧
      S.IsSaddleWeight e h τ σ m β u v := by
  obtain ⟨a, b, hab, ha, hb, hiff⟩ := hS.exists_zero_interval
  set m := (a + b) / 2 with hmdef
  have hm : m ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmI : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  obtain ⟨β₀, hβ₀, hrad⟩ := hS.exists_radialWeight hup
  obtain ⟨u₀, v₀, hu₀, hv₀, hnear, haxial⟩ := hS.exists_axialWeight hup hiff ha hb hm
  -- a cutoff that is one at the critical times
  obtain ⟨η, hη, hη2, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ t : ℝ,
      t = τ ∨ t ∈ (fun w : SpaceTime => w.2) '' {w | S.IsCriticalPoint w} → η < t ∧ t < 1 - η := by
    set K : Set ℝ := insert τ ((fun w : SpaceTime => w.2) '' {w | S.IsCriticalPoint w})
    have hK : IsCompact K := ((isCompact_criticalPoints hup).image continuous_snd).insert τ
    have hK01 : K ⊆ Ioo 0 1 := by
      rintro t (rfl | ⟨w, hw, rfl⟩)
      exacts [hS.time_mem, (hS.coords_mem_of_isCriticalPoint hup hw).2]
    obtain ⟨l, hl, hlK⟩ := hK.exists_isLeast ⟨τ, mem_insert _ _⟩
    obtain ⟨g, hg, hgK⟩ := hK.exists_isGreatest ⟨τ, mem_insert _ _⟩
    obtain ⟨hl0, hl1⟩ := hK01 hl
    obtain ⟨hg0, hg1⟩ := hK01 hg
    refine ⟨min l (1 - g) / 2, half_pos (lt_min hl0 (by linarith)), ?_, fun t ht => ?_⟩
    · linarith [min_le_left l (1 - g)]
    · have htK : t ∈ K := ht
      constructor <;>
        linarith [hlK htK, hgK htK, min_le_left l (1 - g), min_le_right l (1 - g)]
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - η, 1 / 2, by linarith, by linarith⟩
  have hone : ∀ t : ℝ, η < t → t < 1 - η → χ t = 1 := fun t h1 h2 => χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [χ] <;> linarith)
  have hzero : ∀ t : ℝ, t = 0 ∨ t = 1 → χ t = 0 := fun t ht => χ.zero_of_le_dist (by
    rcases ht with rfl | rfl <;> norm_num [χ, Real.dist_eq])
  refine ⟨m, fun x => χ x.2 * β₀ x, fun t => χ t * u₀ t, fun t => χ t * v₀ t,
    hS.mem_Ioo_of_zero hmI ((hiff m hmI).2 hm), (hiff m hmI).2 hm,
    fun q hq hz => hS.hasRadialSign_of_zero hiff ha hb hq hz,
    ⟨(χ.contDiff.comp contDiff_snd).mul hβ₀, χ.contDiff.mul hu₀, χ.contDiff.mul hv₀,
      fun q t ht => by simp [hzero t ht], ?_, fun w hw s hs => ?_, fun w hw hw0 => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hηC τ (.inl rfl)
    filter_upwards [hnear, Ioo_mem_nhds h1 h2] with t ht ht'
    simp [hone t ht'.1 ht'.2, ht.1, ht.2]
  · obtain ⟨h1, h2⟩ := hηC w.2 (.inr ⟨w, hw, rfl⟩)
    simpa [hone _ h1 h2] using hrad w hw s hs
  · obtain ⟨h1, h2⟩ := hηC w.2 (.inr ⟨w, hw, rfl⟩)
    have hev : ∀ᶠ x in 𝓝[S.carrier] w,
        axialSlope e (fun t => χ t * u₀ t) (fun t => χ t * v₀ t) x = axialSlope e u₀ v₀ x := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (continuous_snd.continuousAt.eventually (Ioo_mem_nhds h1 h2))] with x hx
      simp [axialSlope, hone _ hx.1 hx.2]
    obtain ⟨ha1, ha2⟩ := haxial w hw hw0
    refine ⟨?_, ?_⟩
    · filter_upwards [ha1, hev.prod_mk hev] with x hx hk
      rw [hk.1, hk.2]
      exact hx
    · filter_upwards [ha2, hev] with x hx hk
      rw [hk]
      exact hx

end IsSaddleShape

end Canon.LinkCobordism

end
