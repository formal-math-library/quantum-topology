/-
Where the discs of two zeros of a slab cross along an orbit inside its band.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Band
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Construction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.FootChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SheetPattern

/-!
# Crossings inside the band

An orbit inside the band of a slab between two of its zeros lies over an orbit of the sheet
between two saddles, so over one saddle, at an angle where the speed is not zero.  There the
coordinates of the foot in the chart at the saddle and the angle form a chart: on the slice of the
angle the disc out of the one zero is in the first line, as backwards from off it the height of
the sheet falls below that of the saddle, and the disc into the other contains the second line.

## Main results

* `Canon.Sutured.SheetFlow.eventually_axis_of_tendsto`
* `Canon.Sutured.SheetTube.IsProductField.exists_footChart`
* `Canon.Sutured.BetweenData.IsProduct.exists_bandCrossing`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {φ : N → ℂ}

namespace SheetFlow

omit [CompactSpace N] in
/-- Next to a saddle a point whose backward orbit runs in the open sheet to the saddle is on the
first axis of its chart. -/
theorem eventually_axis_of_tendsto (G : SheetFlow o h s φ) {θ : ℝ → N → N}
    (hθ : IsFlowOf θ G.field) (z : Fin G.size) :
    ∀ᶠ q in 𝓝 (G.saddle z), (∀ t ≤ 0, 0 < h (θ t q) ∧ φ (θ t q) = 1) →
      Tendsto (fun t => θ t q) atBot (𝓝 (G.saddle z)) → G.chart z q 1 = 0 := by
  set e := G.chart z
  obtain ⟨hat, hze, he0⟩ := G.chart_mem z
  obtain ⟨R, hR0, hR⟩ := exists_coordBox_subset (U := e.target)
    (e.open_target.mem_nhds (he0 ▸ e.map_source hze))
  have hbox : ∀ {a c : ℝ}, |a| ≤ R → |c| ≤ R → point a c 0 ∈ coordBox R := fun ha hc l => by
    fin_cases l
    exacts [ha, hc, by simpa using hR0.le]
  have hd : ∀ q t, HasDerivAt (fun u => G.height (θ u q))
      (rateAlong G.field G.height (θ t q)) t := fun q t =>
    hθ.hasDerivAt_comp (G.contMDiff_height.mdifferentiable (by simp)) q t
  have hnn : ∀ y, 0 ≤ h y → φ y = 1 → 0 ≤ rateAlong G.field G.height y := fun y hy hy1 => by
    by_cases hr : y ∈ range G.saddle
    · obtain ⟨w, rfl⟩ := hr
      let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height (G.saddle w)
      show 0 ≤ L (G.field (G.saddle w))
      rw [(G.saddle_mem w).2.2, map_zero]
    · exact (G.increases y hy hy1 hr).le
  -- the ends of the other axis are lower than the saddle
  have hlow : ∀ σ : ℝ, |σ| = R → G.height (e.symm (point 0 σ 0)) < G.height (G.saddle z) := by
    intro σ hσ
    have h00 : |(0 : ℝ)| ≤ R := by simpa using hR0.le
    set x := e.symm (point 0 σ 0)
    have hsmall : ∀ t, 0 ≤ t → |σ * Real.exp (-t)| ≤ R := fun t ht => by
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hσ.le
    have hfl : ∀ t, 0 ≤ t → θ t x = e.symm (point 0 (σ * Real.exp (-t)) 0) := fun t ht => by
      simpa [x, e] using G.flow_chart_symm hθ z hR (a := 0) (b := σ) (t := t) h00 hσ.le
        (by simpa using hR0.le) (hsmall t ht)
    have hpos : ∀ t, 0 ≤ t → 0 < rateAlong G.field G.height (θ t x) := fun t ht => by
      have hp := hR (hbox h00 (hsmall t ht))
      obtain ⟨h1, h2, -⟩ := G.chart_sheet z _ (e.map_target hp)
      have hq1 : φ (e.symm (point 0 (σ * Real.exp (-t)) 0)) = 1 :=
        h2.2 (by rw [e.right_inv hp]; rfl)
      rw [hfl t ht]
      refine G.increases _ h1.le hq1 fun ⟨w, hw⟩ => ?_
      have h3 := G.chart_field z _ (e.map_target hp) hq1
      rw [← hw, (G.saddle_mem w).2.2] at h3
      let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) e (G.saddle w)
      have h4 := (map_zero L).symm.trans h3
      rw [hw, e.right_inv hp] at h4
      have h5 := congrArg (fun p : E3 => p 1) h4
      simp [point] at h5
      rw [h5, abs_zero] at hσ
      exact hR0.ne hσ
    have hm : StrictMonoOn (fun t => G.height (θ t x)) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hd x t).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hd x t).deriv]; exact hpos t (interior_subset (s := Ici (0 : ℝ)) ht)
    have h1 : G.height x < G.height (θ 1 x) := by
      simpa [hθ.map_zero] using hm self_mem_Ici (show (1 : ℝ) ∈ Ici 0 by simp) one_pos
    refine h1.trans_le (ge_of_tendsto ?_
      ((eventually_ge_atTop 1).mono fun t ht =>
        hm.monotoneOn (show (1 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from zero_le_one.trans ht) ht))
    have hc : Continuous fun c : ℝ => point 0 c 0 :=
      (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
    have h0 : point 0 (σ * 0) 0 = e (G.saddle z) := by
      rw [he0]; ext i; fin_cases i <;> simp [point]
    have hl := ((e.continuousAt_symm (e.map_source hze)).tendsto).comp
      ((hc.tendsto' (σ * 0) _ h0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul σ))
    rw [e.left_inv hze] at hl
    exact (G.contMDiff_height.continuous.tendsto _).comp
      (hl.congr' ((eventually_ge_atTop 0).mono fun t ht => (hfl t ht).symm))
  have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ σ ∈ ({R, -R} : Set ℝ),
      G.height (e.symm (point a σ 0)) < G.height (G.saddle z) := by
    refine (toFinite ({R, -R} : Set ℝ)).eventually_all.2 fun σ hσ => ?_
    have hs : |σ| = R := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hR0]
    refine ((G.contMDiff_height.continuous.continuousAt.comp
      ((e.continuousAt_symm (hR (hbox (a := 0) (by simpa using hR0.le) hs.le))).comp_of_eq
        (contDiff_point (n := ∞) contDiff_id contDiff_const contDiff_const).continuous.continuousAt
        rfl)).eventually_lt_const (hlow σ hs))
  obtain ⟨δ, hδ, hδn⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  have hsm : ∀ l, ∀ᶠ q in 𝓝 (G.saddle z), |e q l| ≤ min δ R := fun l => by
    have hc : ContinuousAt (fun q => |e q l|) (G.saddle z) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.continuousAt.comp (e.continuousAt hze)).abs
    exact (hc.eventually (gt_mem_nhds (show |e (G.saddle z) l| < min δ R by
      rw [show e (G.saddle z) = 0 from he0]; simp [hδ, hR0]))).mono fun q hq => le_of_lt hq
  filter_upwards [e.open_source.mem_nhds hze, hsm 0, hsm 1] with q hq h0 h1 hpast hlim
  by_contra hne
  set a := e q 0
  set c := e q 1
  have haR := h0.trans (min_le_right _ _)
  have hcR := h1.trans (min_le_right _ _)
  have hpc := abs_pos.2 hne
  set T := Real.log (|c| / R)
  have hT : T ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hR0).2 hcR)
  have hend : c * Real.exp (-T) ∈ ({R, -R} : Set ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rcases lt_or_gt_of_ne hne with h' | h'
    · right; rw [abs_of_neg h']; field_simp; exact rfl
    · left; rw [abs_of_pos h']; field_simp
  have haT : |a * Real.exp T| ≤ |a| := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 hT)
  have hflow : θ T q = e.symm (point (a * Real.exp T) (c * Real.exp (-T)) 0) := by
    have h2 : e q 2 = 0 := (G.chart_sheet z q hq).2.1.1 (by
      simpa [hθ.map_zero] using (hpast 0 le_rfl).2)
    conv_lhs => rw [show q = e.symm (point a c 0) by
      conv_rhs => rw [← h2, point_eta, e.left_inv hq]]
    refine G.flow_chart_symm hθ z hR haR hcR (haT.trans haR) ?_
    rcases hend with e' | (e' : c * Real.exp (-T) = -R) <;> simp [e', abs_of_pos hR0]
  have hlt : G.height (θ T q) < G.height (G.saddle z) := hflow ▸ hδn
    (show a * Real.exp T ∈ Metric.closedBall (0 : ℝ) δ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact haT.trans (h0.trans (min_le_left _ _))) _ hend
  have hm : MonotoneOn (fun t => G.height (θ t q)) (Iic 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun t _ => (hd q t).continuousAt.continuousWithinAt)
      (fun t _ => (hd q t).hasDerivWithinAt) fun t ht =>
        have ht' := hpast t (interior_subset (s := Iic (0 : ℝ)) ht)
        hnn _ ht'.1.le ht'.2
  exact hlt.not_ge (le_of_tendsto ((G.contMDiff_height.continuous.tendsto _).comp hlim)
    ((eventually_le_atBot T).mono fun t ht => hm (ht.trans hT) hT ht))

end SheetFlow

open SheetFlow (point contDiff_point)

namespace SheetTube.IsProductField

variable {T : SheetTube h φ} {G : SheetFlow o h s φ} {Z : N → EuclideanSpace ℝ (Fin 3)}
  {F : ℝ → ℝ} {b : ℝ} (hP : T.IsProductField Z G.field F b)

include hP

omit [CompactSpace N] in
/-- The coordinates of the foot and the angle are those of a chart over a saddle. -/
theorem exists_footChart (z : Fin G.size) {a₀ : ℝ} (ha₀ : |a₀| < b) {V : Set N}
    (hV : V ∈ 𝓝 (T.flow a₀ (G.saddle z))) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, T.flow a₀ (G.saddle z) ∈ e.source ∧ e.source ⊆ V ∧
      e (T.flow a₀ (G.saddle z)) = 0 ∧ ∀ y ∈ e.source, e y 0 = (φ y).arg - a₀ ∧
        e y 1 = G.chart z (T.foot y) 1 ∧ e y 2 = G.chart z (T.foot y) 0 := by
  obtain ⟨hc, hzc, hc0⟩ := G.chart_mem z
  set p := T.flow a₀ (G.saddle z)
  obtain ⟨hp, hpa, hpf⟩ := hP.flow_spec (G.saddle_mem z).1 (G.saddle_mem z).2.1 ha₀.le
  have hw : |(φ p).arg| < T.width := hpa ▸ ha₀.trans_le hP.le_width
  obtain ⟨U, hUV, hU, hpU⟩ :=
    mem_nhds_iff.1 (inter_mem hV (T.isOpen_domain.mem_nhds (T.cover p hp.le hw.le).1))
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).arg - a₀) U := fun y hy =>
    ((T.contMDiffOn_arg.contMDiffAt (T.isOpen_domain.mem_nhds (hUV hy).2)).sub
      contMDiffAt_const).contMDiffWithinAt
  obtain ⟨e, he, hpe, he0, hev⟩ := T.exists_foot_chart hc
    (fun q hq _ h1 => (G.chart_sheet z q hq).2.1.1 h1) hp hw (by rwa [hpf]) (by rw [hpf, hc0])
    hU hpU hg (by simp [hpa]) fun v hv => by
      simp_rw [sub_eq_add_neg] at hv
      rwa [rateAlong_add _ (v := fun _ => -a₀)
        ((T.contMDiffAt_arg hp.le hw.le).mdifferentiableAt (by simp)) mdifferentiableAt_const,
        rateAlong_const, add_zero] at hv
  -- the same chart with the angle first
  let L : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)
  refine ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (L.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
        L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun u hu => hu.2),
    ⟨hpe, trivial⟩, fun y hy => (hUV (hev y hy.1).1).1, ?_, fun y hy => ?_⟩
  · show L (e p) = 0
    rw [he0, map_zero]
  · obtain ⟨-, -, -, -, -, h0, h1, h2⟩ := hev y hy.1
    exact ⟨h2, h1, h0⟩

end SheetTube.IsProductField

namespace BetweenData.IsProduct

variable {B : BetweenData h s φ} {T : SheetTube h φ} {G : SheetFlow o h s φ}

/-- **A crossing inside the band.**  At a point on an orbit inside the band from a slab zero of
index one to one of index two a function has rate and is the first coordinate of a chart in which,
on its zero set, the disc out of the first zero lies in the first line and the disc into the
second contains the second. -/
theorem exists_bandCrossing (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr4 : 4 * r ≤ 1)
    (hw : slabAngle r 4 ≤ T.width) {Z : N → EuclideanSpace ℝ (Fin 3)}
    (hZs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    {ψ : ℝ → N → N} (hψ : IsFlowOf ψ Z)
    (hZ : ∀ x ∈ {x | 0 ≤ h x ∧ Real.cos (slabAngle r 4) ≤ (φ x).re}, Z x = B.field r x)
    {pl ph : Fin G.size ⊕ Fin G.size → N}
    (hpl : pl = Sum.elim (fun z => T.flow (slabAngle r (-1)) (G.saddle z))
      fun z => T.flow (slabAngle r 3) (G.saddle z))
    (hph : ph = Sum.elim (fun z => T.flow (slabAngle r 1) (G.saddle z))
      fun z => T.flow (slabAngle r (-3)) (G.saddle z))
    (a b : Fin G.size ⊕ Fin G.size) {p : N}
    (hp : p ∈ unstableIn h Z (pl a) ∩ stableIn h Z (ph b))
    (hK : ∀ t, ψ t p ∈ {x | 0 ≤ h x ∧ Real.cos (slabAngle r 4) ≤ (φ x).re}) :
    ∃ (f : N → ℝ) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))),
      rateAlong Z f p ≠ 0 ∧ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N ∧ p ∈ c.source ∧ c p = 0 ∧
      ∀ z ∈ c.source, c z 0 = f z ∧ (f z = 0 → (z ∈ unstableIn h Z (pl a) → c z 1 = 0) ∧
        (c z 2 = 0 → z ∈ stableIn h Z (ph b))) := by
  have hmono := strictMono_slabAngle hr
  set w := slabAngle r 4
  set α := slabAngle r (-3)
  set β := slabAngle r 3
  have hβw : β < w := hmono (by norm_num)
  have hαβ : α = -β := slabAngle_neg r 3
  have hβ0 : 0 < β := (slabAngle_zero r).symm.trans_lt (hmono (by norm_num))
  have hwI : w ∈ Icc 0 Real.pi :=
    ⟨by linarith, by linarith [T.width_lt_one, Real.two_le_pi]⟩
  have hband : ∀ x, 0 ≤ h x → (|(φ x).arg| ≤ w ↔ Real.cos w ≤ (φ x).re) := fun x hx =>
    abs_arg_le_iff (T.norm_eq_one x hx) hwI
  have hP := hB.isProductField G.contMDiff_field hZs hr.ne' hw
    fun y hy ha => hZ y ⟨hy, (hband y hy).1 ha⟩
  have hN := hP.neg
  have hzero : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (slabAngle r τ) = 0 :=
    fun τ hτ => slabRate_slabAngle hr.ne' (by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_two]
      rcases hτ with e | e | e | e <;> subst e <;> norm_num <;> linarith) hτ
  have hα0 : slabRate r α = 0 := hzero (-3) (by simp)
  have hβ0' : slabRate r β = 0 := hzero 3 (by simp)
  obtain ⟨za, la, hla', hpa, hla1, hla2⟩ : ∃ za la,
      (la = slabAngle r (-1) ∨ la = slabAngle r 3) ∧
      pl a = T.flow la (G.saddle za) ∧ α < la ∧ la ≤ β := by
    subst hpl
    rcases a with z | z
    exacts [⟨z, _, .inl rfl, rfl, hmono (by norm_num), (hmono (by norm_num)).le⟩,
      ⟨z, _, .inr rfl, rfl, hmono (by norm_num), le_rfl⟩]
  obtain ⟨zb, lb, hlb', hpb, hlb1, hlb2⟩ : ∃ zb lb,
      (lb = slabAngle r 1 ∨ lb = slabAngle r (-3)) ∧
      ph b = T.flow lb (G.saddle zb) ∧ α ≤ lb ∧ lb < β := by
    subst hph
    rcases b with z | z
    exacts [⟨z, _, .inl rfl, rfl, (hmono (by norm_num)).le, hmono (by norm_num)⟩,
      ⟨z, _, .inr rfl, rfl, le_rfl, hmono (by norm_num)⟩]
  have hne_ab : la ≠ lb := fun e => by
    rcases hla' with h | h <;> rcases hlb' with h' | h' <;>
      (have := hmono.injective (h.symm.trans (e.trans h')); norm_num at this)
  have hlaw : |la| ≤ w := abs_le.2 ⟨by linarith, by linarith⟩
  have hlbw : |lb| ≤ w := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hUp, hUl⟩ := (mem_unstableIn_iff hZs hψ).1 hp.1
  obtain ⟨hSp, hSl⟩ := (mem_stableIn_iff hZs hψ).1 hp.2
  have hpos : ∀ t, 0 < h (ψ t p) := fun t => (le_total t 0).elim (hUp t) (hSp t)
  have hp0 : 0 < h p := by simpa [hψ.map_zero] using hpos 0
  have habs : ∀ t, |(φ (ψ t p)).arg| ≤ w := fun t => (hband _ (hK t).1).2 (hK t).2
  set g := fun t => (φ (ψ t p)).arg with hg
  have hd : ∀ t, HasDerivAt g (slabRate r (g t)) t := fun t =>
    hP.hasDerivAt_arg hψ (hK t).1 (habs t)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hga : Tendsto g atBot (𝓝 la) := by
    obtain ⟨h1, h2, -⟩ := hP.flow_spec (G.saddle_mem za).1 (G.saddle_mem za).2.1 hlaw
    rw [← h2]
    exact (T.contMDiffAt_arg h1.le (by rw [h2]; exact hlaw.trans hw)).continuousAt.tendsto.comp
      (hpa ▸ hUl)
  have hgb : Tendsto g atTop (𝓝 lb) := by
    obtain ⟨h1, h2, -⟩ := hP.flow_spec (G.saddle_mem zb).1 (G.saddle_mem zb).2.1 hlbw
    rw [← h2]
    exact (T.contMDiffAt_arg h1.le (by rw [h2]; exact hlbw.trans hw)).continuousAt.tendsto.comp
      (hpb ▸ hSl)
  -- the angle is between the outer zeros and at none
  obtain ⟨t₀, ht₀⟩ : ∃ t, g t ∈ Icc α β := by
    obtain ⟨t₁, ht₁⟩ := (hgb.eventually (gt_mem_nhds hlb2)).exists
    obtain ⟨t₂, ht₂⟩ := (hga.eventually (lt_mem_nhds hla1)).exists
    by_cases hα1 : α ≤ g t₁
    · exact ⟨t₁, hα1, le_of_lt ht₁⟩
    · obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hgc.continuousOn (a := t₁) (b := t₂)
        (show α ∈ uIcc (g t₁) (g t₂) from mem_uIcc.2 (Or.inl ⟨(not_le.1 hα1).le, le_of_lt ht₂⟩))
      exact ⟨t, ht.ge, ht.le.trans (by linarith)⟩
  have hg0 : g 0 = (φ p).arg := by simp [hg, hψ.map_zero]
  have hmem : (φ p).arg ∈ Icc α β := by
    rw [← hg0]
    rcases le_total t₀ 0 with ht | ht
    · exact mem_Icc_of_hasDerivAt_comp (contDiff_slabRate hr.ne') (x := t₀) (y := 0)
        (fun t _ => hd t) hα0.ge hβ0'.le ht₀ 0 ⟨ht, le_rfl⟩
    · simpa using mem_Icc_of_hasDerivAt_comp (contDiff_slabRate hr.ne').neg (x := -t₀) (y := 0)
        (f := fun t => g (-t)) (fun t _ => ((hd (-t)).comp t (hasDerivAt_neg t)).congr_deriv
          (by simp)) (by simp [hα0]) (by simp [hβ0']) (by simpa using ht₀) 0
        ⟨neg_nonpos.2 ht, le_rfl⟩
  have hF0 : slabRate r (φ p).arg ≠ 0 := by
    intro h0
    have hconst : ∀ t, g t = (φ p).arg := fun t =>
      eq_const_of_hasDerivAt_comp (contDiff_slabRate hr.ne') (x := min t 0) (y := max t 0)
        (fun u _ => hd u) h0 ⟨min_le_right _ _, le_max_right _ _⟩ hg0 t
        ⟨min_le_left _ _, le_max_left _ _⟩
    rw [funext hconst] at hga hgb
    exact hne_ab ((tendsto_nhds_unique hga tendsto_const_nhds).trans
      (tendsto_nhds_unique tendsto_const_nhds hgb))
  -- the foot is a saddle
  obtain ⟨hx0, hx1, hfl⟩ :=
    T.foot_spec hp0.le (by simpa [hψ.map_zero] using (habs 0).trans hw)
  have hU := (hP.of_mem_unstableIn_repelling (G.saddle_mem za).1 (G.saddle_mem za).2.1
    (by linarith) hβw hα0.le hβ0'.ge hlaw (hpa ▸ hp.1) hmem).1
  have hS := (hN.of_mem_unstableIn_repelling (α := α) (β := β) (G.saddle_mem zb).1
    (G.saddle_mem zb).2.1 (by linarith) hβw (by simp [hα0]) (by simp [hβ0']) hlbw
    (by rw [unstableIn_neg]; exact hpb ▸ hp.2) hmem).1
  rw [unstableIn_neg] at hS
  have hfoot : T.foot p = G.saddle za := G.no_connection za zb _ ⟨hU, hS⟩ hx1
  have hzab : za = zb := by
    obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
    obtain ⟨-, hl⟩ := (mem_stableIn_iff G.contMDiff_field hΘ).1 (hfoot ▸ hS)
    exact G.injective (tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
      (hΘ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem za).2.2 t).symm) hl)
  set a₀ := (φ p).arg
  -- the band of the zero the angle runs to
  obtain ⟨α', β', m, hαw', hβw', hα', hβ', hm, hneg, hpos', hin⟩ : ∃ α' β' m, -w < α' ∧ β' < w ∧
      slabRate r α' = 0 ∧ slabRate r β' = 0 ∧ slabRate r m = 0 ∧
      (∀ x ∈ Ioo α' m, 0 < slabRate r x) ∧ (∀ x ∈ Ioo m β', slabRate r x < 0) ∧
      a₀ ∈ Ioo α' β' := by
    have h3 : 3 * r ≤ 1 := by linarith
    have h1 := hmono (show (-3 : ℝ) < -1 by norm_num)
    have h2 := hmono (show (-1 : ℝ) < 1 by norm_num)
    have h4 := hmono (show (1 : ℝ) < 3 by norm_num)
    have hne : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → a₀ ≠ slabAngle r τ :=
      fun τ hτ e => hF0 (e ▸ hzero τ hτ)
    have hlo := hmem.1.lt_of_ne (hne (-3) (by simp)).symm
    have hhi := hmem.2.lt_of_ne (hne 3 (by simp))
    have hz1 := hzero (-1) (by simp)
    have hz2 := hzero 1 (by simp)
    rcases lt_or_gt_of_ne (hne (-1) (by simp)) with hc | hc
    · exact ⟨α, _, α, by linarith, by linarith, hα0, hz1, hα0,
        fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _),
        fun x hx => slabRate_neg hr h3 (Or.inl hx), hlo, hc⟩
    · rcases lt_or_gt_of_ne (hne 1 (by simp)) with hc' | hc'
      · exact ⟨_, _, _, by linarith, by linarith, hz1, hz2, hz2,
          fun x hx => slabRate_pos hr h3 hx,
          fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _), hc, hc'⟩
      · exact ⟨_, β, _, by linarith, hβw, hz2, hβ0', hz2,
          fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _),
          fun x hx => slabRate_neg hr h3 (Or.inr hx), hc', hhi⟩
  have hinto : ∀ y, 0 < h y → (φ y).arg = a₀ → T.foot y ∈ stableIn h G.field (G.saddle za) →
      y ∈ stableIn h Z (T.flow m (G.saddle za)) := fun y hy hya hyf => by
    rw [← unstableIn_neg] at hyf ⊢
    exact hN.mem_unstableIn_of_repelling hαw' hβw' (by simp [hα']) (by simp [hβ']) (by simp [hm])
      (fun x hx => neg_neg_of_pos (hneg x hx)) (fun x hx => neg_pos.2 (hpos' x hx))
      ⟨hy, hya ▸ hin, hyf⟩
  have hbm : ph b = T.flow m (G.saddle za) := tendsto_nhds_unique hSl
    ((mem_stableIn_iff hZs hψ).1 (hinto p hp0 rfl
      (hfoot ▸ (mem_unstableIn_self (G.saddle_mem za).1 (G.saddle_mem za).2.2).2))).2
  -- the chart
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
  have hflow : T.flow a₀ (G.saddle za) = p := by rw [← hfoot]; exact hfl
  have ha₀ : |a₀| < w := abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hV : {y | 0 < h y ∧ |(φ y).arg| ≤ T.width ∧
      ((∀ t ≤ 0, 0 < h (Θ t (T.foot y)) ∧ φ (Θ t (T.foot y)) = 1) →
        Tendsto (fun t => Θ t (T.foot y)) atBot (𝓝 (G.saddle za)) →
          G.chart za (T.foot y) 1 = 0) ∧
      (G.chart za (T.foot y) 0 = 0 → T.foot y ∈ stableIn h G.field (G.saddle za))} ∈ 𝓝 p := by
    have hcf := (T.contMDiffAt_foot hp0.le (ha₀.le.trans hw)).continuousAt.tendsto
    have hca := (T.contMDiffAt_arg hp0.le (ha₀.le.trans hw)).continuousAt.abs
    rw [hfoot] at hcf
    filter_upwards [(isOpen_lt continuous_const T.contMDiff_height.continuous).mem_nhds hp0,
      hca.eventually_lt_const (ha₀.trans_le hw),
      hcf.eventually (G.eventually_axis_of_tendsto hΘ za),
      hcf.eventually (G.eventually_axes za)] with y hy0 hya hy1 hy2
    exact ⟨hy0, le_of_lt hya, hy1, (hy2 (T.foot_spec (le_of_lt hy0) (le_of_lt hya)).2.1).2⟩
  obtain ⟨c, hc, hpc, hcV, hcp, hcv⟩ := hP.exists_footChart za ha₀ (hflow.symm ▸ hV)
  rw [hflow] at hpc hcp
  refine ⟨fun y => (φ y).arg - a₀, c, ?_, hc, hpc, hcp, fun y hy =>
    ⟨(hcv y hy).1, fun hy0 => ?_⟩⟩
  · have hda := (T.contMDiffAt_arg hp0.le (ha₀.le.trans hw)).mdifferentiableAt (by simp)
    simp_rw [sub_eq_add_neg]
    rw [rateAlong_add Z (v := fun _ => -a₀) hda mdifferentiableAt_const, rateAlong_const,
      add_zero, hP.rate_arg p hp0.le ha₀.le]
    exact hF0
  obtain ⟨hy', hyw, haxis, haxis'⟩ := hcV hy
  have hya : (φ y).arg = a₀ := sub_eq_zero.1 hy0
  refine ⟨fun hyU => ?_, fun hy2 => hbm ▸ hinto y hy' hya (haxis' ((hcv y hy).2.2 ▸ hy2))⟩
  rw [(hcv y hy).2.1]
  rw [hpa] at hyU
  obtain ⟨hy1, -⟩ := (mem_unstableIn_iff hZs hψ).1 hyU
  have hymem : (φ y).arg ∈ Icc α β := hya ▸ hmem
  have hyf := (hP.of_mem_unstableIn_repelling (G.saddle_mem za).1 (G.saddle_mem za).2.1
    (by linarith) hβw hα0.le hβ0'.ge hlaw hyU hymem).1
  refine haxis (fun t ht => ?_) ((mem_unstableIn_iff G.contMDiff_field hΘ).1 hyf).2
  obtain ⟨h1, h2, h3⟩ := hP.past_of_pos hψ hΘ (by linarith) hβw hα0.le hβ0'.ge hy1 hymem ht
  exact ⟨h3, h2 ▸ (T.foot_spec (hy1 t ht).le ((hP.abs_le_of_mem (by linarith) hβw.le h1).2)).2.1⟩

end BetweenData.IsProduct

end Canon.Sutured

end
