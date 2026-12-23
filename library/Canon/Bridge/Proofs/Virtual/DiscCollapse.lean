import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Collapsing discs of a surface to their centres

A surface less a closed disc is the surface less the centre of the disc, by an orientation
preserving diffeomorphism which is the identity on any given closed set off the disc.  This
compares cutting and capping by discs with cutting and capping by points.

* `Canon.collapseProfile`, `Canon.planeCollapse`: the radial collapse of the unit disc.
* `Canon.exists_partialDiffeomorph_discCollapse`, `Canon.exists_discsCollapse`: one disc,
  two disjoint discs.
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Topology Manifold ContDiff

namespace Canon

/-- The plane that parametrises discs. -/
abbrev CollapsePlane : Type := EuclideanSpace ℝ (Fin 2)

variable {r : ℝ}

/-- A smooth increasing function of the radius which is `0` at `1` and the identity from `r` on. -/
def collapseProfile (r t : ℝ) : ℝ := t - Real.smoothTransition ((r - t) / (r - 1))

/-- The profile is smooth. -/
theorem contDiff_collapseProfile (r : ℝ) : ContDiff ℝ ∞ (collapseProfile r) :=
  contDiff_id.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The profile increases with slope at least one. -/
theorem one_le_deriv_collapseProfile (hr : 1 < r) (t : ℝ) : 1 ≤ deriv (collapseProfile r) t := by
  have hanti : Antitone fun t => Real.smoothTransition ((r - t) / (r - 1)) := fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  have hd : DifferentiableAt ℝ (fun t => Real.smoothTransition ((r - t) / (r - 1))) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.comp t
      (((differentiableAt_const r).sub differentiableAt_id).div_const _)
  show 1 ≤ deriv (fun t => t - Real.smoothTransition ((r - t) / (r - 1))) t
  rw [deriv_fun_sub (f := fun t => t) differentiableAt_id hd, deriv_id'']
  linarith [hanti.deriv_nonpos (x := t)]

/-- The profile is strictly increasing. -/
theorem strictMono_collapseProfile (hr : 1 < r) : StrictMono (collapseProfile r) :=
  strictMono_of_deriv_pos fun t => zero_lt_one.trans_le (one_le_deriv_collapseProfile hr t)

/-- The profile vanishes at one. -/
theorem collapseProfile_one (hr : 1 < r) : collapseProfile r 1 = 0 := by
  simp [collapseProfile, div_self (sub_pos.2 hr).ne']

/-- The profile is the identity from `r` on. -/
theorem collapseProfile_of_le (hr : 1 < r) {t : ℝ} (ht : r ≤ t) : collapseProfile r t = t := by
  simp [collapseProfile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : r - t ≤ 0) (by linarith : (0 : ℝ) ≤ r - 1))]

/-- The profile is positive beyond one. -/
theorem collapseProfile_pos (hr : 1 < r) {t : ℝ} (ht : 1 < t) : 0 < collapseProfile r t :=
  collapseProfile_one hr ▸ strictMono_collapseProfile hr ht

/-- The radial collapse of the closed unit disc of the plane to its centre: the disc goes to the
origin, and a vector beyond it is rescaled to the length that the profile gives. -/
def planeCollapse (r : ℝ) (v : CollapsePlane) : CollapsePlane :=
  (max 0 (collapseProfile r ‖v‖) / ‖v‖) • v

/-- The closed unit disc collapses to the origin. -/
theorem planeCollapse_of_norm_le_one (hr : 1 < r) {v : CollapsePlane} (hv : ‖v‖ ≤ 1) :
    planeCollapse r v = 0 := by
  rw [planeCollapse, max_eq_left (collapseProfile_one hr ▸
    (strictMono_collapseProfile hr).monotone hv), zero_div, zero_smul]

/-- Beyond the disc the collapse rescales by the profile. -/
theorem planeCollapse_eq (hr : 1 < r) {v : CollapsePlane} (hv : 1 < ‖v‖) :
    planeCollapse r v = (collapseProfile r ‖v‖ / ‖v‖) • v := by
  rw [planeCollapse, max_eq_right (collapseProfile_pos hr hv).le]

/-- Beyond the disc the collapse changes the length by the profile. -/
theorem norm_planeCollapse (hr : 1 < r) {v : CollapsePlane} (hv : 1 < ‖v‖) :
    ‖planeCollapse r v‖ = collapseProfile r ‖v‖ := by
  have hp := collapseProfile_pos hr hv
  rw [planeCollapse_eq hr hv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hp (by linarith)), div_mul_cancel₀ _ (by linarith)]

/-- The collapse is the identity at radii of at least `r`. -/
theorem planeCollapse_of_le (hr : 1 < r) {v : CollapsePlane} (hv : r ≤ ‖v‖) :
    planeCollapse r v = v := by
  rw [planeCollapse_eq hr (hr.trans_le hv), collapseProfile_of_le hr hv, div_self (by linarith),
    one_smul]

/-- The collapse is injective beyond the disc. -/
theorem injOn_planeCollapse (hr : 1 < r) :
    InjOn (planeCollapse r) {v : CollapsePlane | 1 < ‖v‖} := by
  intro v hv w hw h
  have hn : ‖v‖ = ‖w‖ := (strictMono_collapseProfile hr).injective (by
    rw [← norm_planeCollapse hr hv, ← norm_planeCollapse hr hw, h])
  have hne : collapseProfile r ‖v‖ / ‖v‖ ≠ 0 :=
    (div_pos (collapseProfile_pos hr hv) (zero_lt_one.trans hv)).ne'
  have h' : (collapseProfile r ‖v‖ / ‖v‖) • v = (collapseProfile r ‖v‖ / ‖v‖) • w := by
    rw [← planeCollapse_eq hr hv, h, planeCollapse_eq hr hw, hn]
  exact smul_right_injective CollapsePlane hne h'

/-- Every vector but zero is the collapse of one beyond the disc. -/
theorem exists_planeCollapse_eq (hr : 1 < r) {w : CollapsePlane} (hw : w ≠ 0) :
    ∃ v : CollapsePlane, 1 < ‖v‖ ∧ planeCollapse r v = w := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set M := max r (‖w‖ + 1) with hM
  have hM1 : ‖w‖ ≤ collapseProfile r M := by
    rw [hM, collapseProfile_of_le hr (le_max_left _ _)]
    exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨t, ht, htw⟩ := intermediate_value_Icc (hr.le.trans (le_max_left _ _) : (1 : ℝ) ≤ M)
    (contDiff_collapseProfile r).continuous.continuousOn
    ⟨by rw [collapseProfile_one hr]; exact h0.le, hM1⟩
  have ht1 : 1 < t := lt_of_le_of_ne ht.1 fun e => by
    rw [← e, collapseProfile_one hr] at htw
    linarith
  have hnorm : ‖(t / ‖w‖) • w‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (zero_lt_one.trans ht1) h0),
      div_mul_cancel₀ _ h0.ne']
  refine ⟨(t / ‖w‖) • w, hnorm.symm ▸ ht1, ?_⟩
  rw [planeCollapse_eq hr (hnorm.symm ▸ ht1), hnorm, htw, smul_smul,
    show ‖w‖ / t * (t / ‖w‖) = 1 by field_simp, one_smul]

/-- Near a vector beyond the disc the collapse rescales by the profile. -/
theorem planeCollapse_eventuallyEq (hr : 1 < r) {v : CollapsePlane} (hv : 1 < ‖v‖) :
    planeCollapse r =ᶠ[𝓝 v] fun x => (collapseProfile r ‖x‖ / ‖x‖) • x :=
  (continuous_norm.continuousAt.eventually_const_lt hv).mono fun _ => planeCollapse_eq hr

/-- The collapse is smooth beyond the disc. -/
theorem contDiffAt_planeCollapse (hr : 1 < r) {v : CollapsePlane} (hv : 1 < ‖v‖) :
    ContDiffAt ℝ ∞ (planeCollapse r) v :=
  have h0 : v ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hv)
  ((((contDiff_collapseProfile r).contDiffAt.comp v (contDiffAt_norm ℝ h0)).div
    (contDiffAt_norm ℝ h0) (norm_ne_zero_iff.2 h0)).smul contDiffAt_id).congr_of_eventuallyEq
      (planeCollapse_eventuallyEq hr hv)

/-- The differential of the collapse is bijective beyond the disc. -/
theorem bijective_fderiv_planeCollapse (hr : 1 < r) {v : CollapsePlane} (hv : 1 < ‖v‖) :
    Bijective (fderiv ℝ (planeCollapse r) v) := by
  have h0 : v ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hv)
  set t := ‖v‖ with ht
  have htne : t ≠ 0 := by positivity
  have hN : DifferentiableAt ℝ (fun x : CollapsePlane => ‖x‖) v :=
    (contDiffAt_norm ℝ h0 (n := 1)).differentiableAt (by simp)
  have hp : HasDerivAt (collapseProfile r) (deriv (collapseProfile r) t) t :=
    ((contDiff_collapseProfile r).differentiable (by simp) t).hasDerivAt
  have hq := hp.div (hasDerivAt_id t) htne
  set L := fderiv ℝ (fun x : CollapsePlane => ‖x‖) v with hL
  have hLv : L v = t := hN.fderiv_norm_self
  set p' := deriv (collapseProfile r) t
  have hD : HasFDerivAt (planeCollapse r)
      ((collapseProfile r t / t) • ContinuousLinearMap.id ℝ CollapsePlane +
      (((p' * t - collapseProfile r t * 1) / t ^ 2) • L).smulRight v) v := by
    have h1 : HasFDerivAt (fun x : CollapsePlane => collapseProfile r ‖x‖ / ‖x‖)
        (((p' * t - collapseProfile r t * 1) / t ^ 2) • L) v :=
      hq.comp_hasFDerivAt (f := fun x : CollapsePlane => ‖x‖) v hN.hasFDerivAt
    exact (h1.smul (hasFDerivAt_id v)).congr_of_eventuallyEq (planeCollapse_eventuallyEq hr hv)
  rw [hD.fderiv]
  suffices hinj : Injective ((collapseProfile r t / t) • ContinuousLinearMap.id ℝ CollapsePlane +
      (((p' * t - collapseProfile r t * 1) / t ^ 2) • L).smulRight v :
        CollapsePlane →L[ℝ] CollapsePlane) from
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have ha : collapseProfile r t / t ≠ 0 :=
    (div_pos (collapseProfile_pos hr hv) (zero_lt_one.trans hv)).ne'
  set a := collapseProfile r t / t with hadef
  set b := (p' * t - collapseProfile r t * 1) / t ^ 2 with hbdef
  have hw' : a • w + (b * L w) • v = 0 := by simpa using hw
  have hwc : w = (-(b * L w) / a) • v := by
    have h2 : a • w = -((b * L w) • v) := eq_neg_of_add_eq_zero_left hw'
    rw [div_eq_inv_mul, mul_smul, neg_smul, ← h2, inv_smul_smul₀ ha]
  set c := -(b * L w) / a with hc
  have hLw : L w = c * t := by rw [hwc, map_smul, hLv, smul_eq_mul]
  have hcz : c * (a + b * t) = 0 := by
    have h3 : c * a = -(b * L w) := by rw [hc, div_mul_cancel₀ _ ha]
    rw [hLw] at h3
    linear_combination h3
  have hne : a + b * t = p' := by
    rw [hadef, hbdef]
    field_simp
    ring
  rw [hne] at hcz
  rw [hwc, (mul_eq_zero.1 hcz).resolve_right
    (zero_lt_one.trans_le (one_le_deriv_collapseProfile hr t)).ne', zero_smul]

variable {S : ClosedOrientedManifold 2}

/-- An injective immersion of the plane into a surface is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_injective_mfderiv {d : CollapsePlane → S.carrier}
    (hd : ContMDiff (𝓡 2) (𝓡 2) ∞ d) (himm : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d z)) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d :=
  isLocalDiffeomorph_of_bijective_mfderiv hd fun z => by
    let A : CollapsePlane →ₗ[ℝ] CollapsePlane := (mfderiv (𝓡 2) (𝓡 2) d z).toLinearMap
    exact ⟨himm z, (LinearMap.injective_iff_surjective (f := A)).1 (himm z)⟩

/-- A surface less the closed disc given by an injective immersion of the plane goes onto the
surface less the centre by an orientation preserving diffeomorphism fixing a given closed set
off the disc. -/
theorem exists_partialDiffeomorph_discCollapse {d : CollapsePlane → S.carrier}
    (hd : ContMDiff (𝓡 2) (𝓡 2) ∞ d)
    (hinj : Injective d) (himm : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d z))
    {K : Set S.carrier} (hK : IsClosed K) (hKd : Disjoint K (d '' closedBall 0 1)) :
    ∃ g : PartialDiffeomorph (𝓡 2) (𝓡 2) S.carrier S.carrier ∞,
      g.source = (d '' closedBall 0 1)ᶜ ∧ g.target = {d 0}ᶜ ∧ (∀ x ∈ K, g x = x) ∧
      ∀ x ∈ g.source, PreservesOrientationAt S.orientation S.orientation g x := by
  classical
  have : Nonempty S.carrier := ⟨d 0⟩
  have hld := isLocalDiffeomorph_of_injective_mfderiv hd himm
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_closedBall (0 : CollapsePlane) 1).exists_cthickening_subset_open
    (hK.preimage hd.continuous).isOpen_compl fun v hv hvK => disjoint_left.1 hKd hvK ⟨v, hv, rfl⟩
  set r := 1 + δ with hr_def
  have hr : 1 < r := by rw [hr_def]; linarith
  rw [cthickening_closedBall hδ.le zero_le_one, add_comm δ 1] at hδK
  let Φ := hld.toPartialDiffeomorphOfInjective hinj
  have hΦ : ∀ v, Φ.symm (d v) = v := fun v => Φ.left_inv (mem_univ v)
  let G : S.carrier → S.carrier := fun x =>
    if x ∈ range d then d (planeCollapse r (Φ.symm x)) else x
  have hGd : ∀ v, G (d v) = d (planeCollapse r v) := fun v =>
    (if_pos ⟨v, rfl⟩).trans (congrArg (fun w => d (planeCollapse r w)) (hΦ v))
  have hGn : ∀ x, x ∉ range d → G x = x := fun x hx => if_neg hx
  set B := d '' closedBall 0 r
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hd.continuous).isClosed
  have hfix : ∀ x, x ∉ B → G x = x := by
    intro x hx
    by_cases h : x ∈ range d
    · obtain ⟨v, rfl⟩ := h
      rw [hGd, planeCollapse_of_le hr (not_le.1 fun h => hx ⟨v, by simpa using h, rfl⟩).le]
    · exact hGn x h
  have hev : ∀ x, x ∉ B → G =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hB.isOpen_compl.mem_nhds hx) hfix
  set U := (d '' closedBall 0 1)ᶜ
  have hU : IsOpen U := ((isCompact_closedBall _ _).image hd.continuous).isClosed.isOpen_compl
  have hUv : ∀ v, d v ∈ U ↔ 1 < ‖v‖ := fun v => by simp [U, hinj.mem_set_image]
  have hcases : ∀ x ∈ U, x ∉ B ∨ ∃ v, 1 < ‖v‖ ∧ d v = x := by
    intro x hx
    by_cases h : x ∈ range d
    · obtain ⟨v, rfl⟩ := h
      exact .inr ⟨v, (hUv v).1 hx, rfl⟩
    · exact .inl fun ⟨v, _, hv⟩ => h ⟨v, hv⟩
  have hGs : ∀ x ∈ U, ContMDiffAt (𝓡 2) (𝓡 2) ∞ G x := by
    intro x hx
    rcases hcases x hx with hB' | ⟨v, hv, rfl⟩
    · exact contMDiffAt_id.congr_of_eventuallyEq (hev x hB')
    · have hr' : range d ∈ 𝓝 (d v) := hld.isOpen_range.mem_nhds ⟨v, rfl⟩
      have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ Φ.symm (d v) :=
        Φ.symm.contMDiffOn_toFun.contMDiffAt hr'
      have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (planeCollapse r) (Φ.symm (d v)) := by
        rw [hΦ]
        exact (contDiffAt_planeCollapse hr hv).contMDiffAt
      exact (hd.contMDiffAt.comp _ (h2.comp _ h1)).congr_of_eventuallyEq
        (eventually_of_mem hr' fun y hy => if_pos hy)
  have hGi : InjOn G U := by
    intro x hx y hy h
    by_cases hxr : x ∈ range d <;> by_cases hyr : y ∈ range d
    · obtain ⟨v, rfl⟩ := hxr
      obtain ⟨w, rfl⟩ := hyr
      rw [hGd, hGd] at h
      rw [injOn_planeCollapse hr ((hUv v).1 hx) ((hUv w).1 hy) (hinj h)]
    · obtain ⟨v, rfl⟩ := hxr
      rw [hGd, hGn y hyr] at h
      exact absurd ⟨_, h⟩ hyr
    · obtain ⟨w, rfl⟩ := hyr
      rw [hGd, hGn x hxr] at h
      exact absurd ⟨_, h.symm⟩ hxr
    · rwa [hGn x hxr, hGn y hyr] at h
  have hGb : ∀ x ∈ U, Bijective (mfderiv (𝓡 2) (𝓡 2) G x) := by
    intro x hx
    rcases hcases x hx with hB' | ⟨v, hv, rfl⟩
    · rw [(hev x hB').mfderiv_eq, mfderiv_id]
      exact bijective_id
    · have hc := contDiffAt_planeCollapse hr hv
      have h1 := mfderiv_comp v ((hGs _ hx).mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp v (hd.mdifferentiableAt (x := planeCollapse r v) (by simp))
        (hc.contMDiffAt.mdifferentiableAt (by simp))
      rw [show G ∘ d = d ∘ planeCollapse r from funext hGd, h2, mfderiv_eq_fderiv] at h1
      have hb : Bijective (mfderiv (𝓡 2) (𝓡 2) d (planeCollapse r v) ∘
          fderiv ℝ (planeCollapse r) v) :=
        (bijective_differential (hld _) (by simp)).comp (bijective_fderiv_planeCollapse hr hv)
      have h3 : mfderiv (𝓡 2) (𝓡 2) G (d v) ∘ mfderiv (𝓡 2) (𝓡 2) d v =
          mfderiv (𝓡 2) (𝓡 2) d (planeCollapse r v) ∘ fderiv ℝ (planeCollapse r) v :=
        congrArg DFunLike.coe h1.symm
      rw [← h3] at hb
      exact (Bijective.of_comp_iff _ (bijective_differential (hld v) (by simp))).1 hb
  have hon : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ G U := fun x =>
    isLocalDiffeomorphAt_of_injOn hU (fun y hy => (hGs y hy).contMDiffWithinAt) hGi hGb x.2
  refine ⟨hon.toPartialDiffeomorphOfInjOn hGi hU, rfl, ?_, fun x hx => hfix x fun ⟨v, hv, e⟩ =>
    hδK hv (by simpa [← e] using hx), ?_⟩
  · show G '' U = _
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ (h : G x = d 0)
      rcases hcases x hx with hB' | ⟨v, hv, rfl⟩
      · rw [hfix x hB'] at h
        exact hx ⟨0, by simp, h.symm⟩
      · rw [hGd] at h
        have := norm_planeCollapse hr hv
        rw [hinj h, norm_zero] at this
        linarith [collapseProfile_pos hr hv]
    · intro hy
      by_cases h : y ∈ range d
      · obtain ⟨w, rfl⟩ := h
        obtain ⟨v, hv, rfl⟩ := exists_planeCollapse_eq hr (w := w) fun e => hy (by simp [e])
        exact ⟨d v, (hUv v).2 hv, hGd v⟩
      · exact ⟨y, fun ⟨v, _, e⟩ => h ⟨v, e⟩, hGn y h⟩
  · intro x hx
    have hout : ∀ z, z ∉ B → PreservesOrientationAt S.orientation S.orientation G z := fun z hz =>
      (preservesOrientationAt_id z).congr (hev z hz)
    rcases hcases x hx with hB' | ⟨v, hv, rfl⟩
    · exact hout x hB'
    · have h0 : 0 < ‖v‖ := zero_lt_one.trans hv
      set s := (fun t : ℝ => d (t • v)) '' Ici 1
      have hs : IsPreconnected s := isPreconnected_Ici.image _
        (hd.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      have hsU : s ⊆ U := by
        rintro _ ⟨t, ht, rfl⟩
        refine (hUv _).2 ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (mem_Ici.1 ht))]
        nlinarith [mem_Ici.1 ht]
      have hfar : d ((r + 1) • v) ∉ B := fun ⟨w, hw, e⟩ => by
        have : w = (r + 1) • v := hinj e
        rw [this, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at hw
        nlinarith
      exact PreservesOrientationAt.of_isPreconnected hs
        (fun y hy => (hGs y (hsU hy)).of_le (by simp)) (fun y hy => hGb y (hsU hy))
        ⟨r + 1, mem_Ici.2 (by linarith), rfl⟩ (hout _ hfar) ⟨1, mem_Ici.2 le_rfl, by simp⟩

/-- A surface less two disjoint closed discs goes onto the surface less their centres by an
orientation preserving diffeomorphism fixing a given closed set off the discs. -/
theorem exists_discsCollapse {d₁ d₂ : CollapsePlane → S.carrier}
    (hd₁ : ContMDiff (𝓡 2) (𝓡 2) ∞ d₁) (hinj₁ : Injective d₁)
    (himm₁ : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d₁ z))
    (hd₂ : ContMDiff (𝓡 2) (𝓡 2) ∞ d₂) (hinj₂ : Injective d₂)
    (himm₂ : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d₂ z))
    (hdisj : Disjoint (d₁ '' closedBall 0 1) (d₂ '' closedBall 0 1))
    {K : Set S.carrier} (hK : IsClosed K)
    (hK₁ : Disjoint K (d₁ '' closedBall 0 1)) (hK₂ : Disjoint K (d₂ '' closedBall 0 1)) :
    ∃ g : PartialDiffeomorph (𝓡 2) (𝓡 2) S.carrier S.carrier ∞,
      g.source = (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ ∧
      g.target = {d₁ 0, d₂ 0}ᶜ ∧ (∀ x ∈ K, g x = x) ∧
      ∀ x ∈ g.source, PreservesOrientationAt S.orientation S.orientation g x := by
  set D₁ := d₁ '' closedBall 0 1
  set D₂ := d₂ '' closedBall 0 1
  have hD₂ : IsClosed D₂ := ((isCompact_closedBall _ _).image hd₂.continuous).isClosed
  have h0 : d₁ 0 ∈ D₁ := ⟨0, by simp, rfl⟩
  obtain ⟨g, hgs, hgt, hgK, hgo⟩ :=
    exists_partialDiffeomorph_discCollapse hd₁ hinj₁ himm₁ (hK.union hD₂)
    (disjoint_union_left.2 ⟨hK₁, hdisj.symm⟩)
  obtain ⟨k, hks, hkt, hkK, hko⟩ := exists_partialDiffeomorph_discCollapse hd₂ hinj₂ himm₂
    (hK.union (isClosed_singleton (x := d₁ 0)))
    (disjoint_union_left.2 ⟨hK₂, disjoint_singleton_left.2 (disjoint_left.1 hdisj h0)⟩)
  have hgD₂ : ∀ x ∈ g.source, g x ∈ D₂ ↔ x ∈ D₂ := fun x hx => by
    constructor
    · intro h
      have hxs : g x ∈ g.source := hgs ▸ fun h' => disjoint_left.1 hdisj h' h
      rwa [← g.toPartialEquiv.injOn hxs hx (hgK _ (.inr h))]
    · intro h
      rw [hgK _ (.inr h)]
      exact h
  refine ⟨g.trans k, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show g.source ∩ g ⁻¹' k.source = _
    ext x
    rw [mem_inter_iff, mem_preimage, hks, mem_compl_iff, compl_union, mem_inter_iff,
      mem_compl_iff, mem_compl_iff, hgs]
    exact and_congr_right fun hx => not_congr (hgD₂ x (hgs.symm ▸ hx))
  · show k.target ∩ k.symm ⁻¹' g.target = _
    ext y
    rw [mem_inter_iff, mem_preimage, hkt, hgt]
    simp only [mem_compl_iff, mem_singleton_iff, mem_insert_iff, not_or]
    rw [and_comm]
    refine and_congr_left fun hy => ?_
    have h1 : d₁ 0 ∈ k.source := hks ▸ fun h => disjoint_left.1 hdisj h0 h
    have hk1 : k.symm (d₁ 0) = d₁ 0 := by
      conv_lhs => rw [← hkK _ (.inr rfl)]
      exact k.left_inv h1
    have hyt : y ∈ k.target := hkt ▸ hy
    exact not_congr ⟨fun h =>
      (k.right_inv hyt).symm.trans ((congrArg k h).trans (hkK _ (.inr rfl))),
      fun h => h ▸ hk1⟩
  · show k (g x) = x
    rw [hgK x (.inl hx), hkK x (.inl hx)]
  · exact (hko _ hx.2).comp (hgo _ hx.1)
      ((k.contMDiffOn_toFun.contMDiffAt (k.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))

/-- The diffeomorphism inverse to an orientation preserving one preserves orientation. -/
theorem preservesOrientationAt_symm {S' : ClosedOrientedManifold 2}
    (g : PartialDiffeomorph (𝓡 2) (𝓡 2) S.carrier S'.carrier ∞)
    (hg : ∀ x ∈ g.source, PreservesOrientationAt S.orientation S'.orientation g x)
    {y : S'.carrier} (hy : y ∈ g.target) :
    PreservesOrientationAt S'.orientation S.orientation g.symm y := by
  have hxs : g.symm y ∈ g.source := g.map_target hy
  refine PreservesOrientationAt.of_comp_left (hg _ hxs) ?_
    ((g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hxs)).mdifferentiableAt (by simp))
    ((g.symm.contMDiffOn_toFun.contMDiffAt (g.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  exact (preservesOrientationAt_id y).congr
    (eventually_of_mem (g.open_target.mem_nhds hy) fun z hz => g.right_inv hz)

/-- Two points off a closed set are the centres of disjoint closed discs off that set. -/
theorem exists_discs {p q : S.carrier} (hpq : p ≠ q) {K : Set S.carrier} (hK : IsClosed K)
    (hp : p ∉ K) (hq : q ∉ K) : ∃ d₁ d₂ : CollapsePlane → S.carrier,
      (ContMDiff (𝓡 2) (𝓡 2) ∞ d₁ ∧ Injective d₁ ∧
        ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d₁ z)) ∧
      (ContMDiff (𝓡 2) (𝓡 2) ∞ d₂ ∧ Injective d₂ ∧
        ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d₂ z)) ∧
      d₁ 0 = p ∧ d₂ 0 = q ∧ Disjoint (d₁ '' closedBall 0 1) (d₂ '' closedBall 0 1) ∧
      Disjoint K (d₁ '' closedBall 0 1) ∧ Disjoint K (d₂ '' closedBall 0 1) := by
  have key : ∀ (x : S.carrier) (W : Set S.carrier), IsOpen W → x ∈ W →
      ∃ d : CollapsePlane → S.carrier,
      (ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧
        ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧ d 0 = x ∧ d '' closedBall 0 1 ⊆ W := by
    intro x W hW hx
    obtain ⟨i, hi, hil, hi0⟩ := exists_isLocalDiffeomorph_univBall (I := 𝓡 2)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := x))
    obtain ⟨c, hc, hcW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hW.preimage hi.continuous).mem_nhds
        (show (0 : CollapsePlane) ∈ i ⁻¹' W by rw [mem_preimage, hi0]; exact hx))
    let e : CollapsePlane ≃L[ℝ] CollapsePlane := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
    refine ⟨i ∘ e, ⟨hil.contMDiff.comp e.contDiff.contMDiff, hi.injective.comp e.injective,
      fun z => ?_⟩, ?_, ?_⟩
    · rw [mfderiv_comp z (hil.contMDiff.mdifferentiableAt (by simp))
        e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, e.fderiv]
      exact (bijective_differential (hil _) (by simp)).1.comp e.injective
    · show i (e 0) = x
      rw [map_zero, hi0]
    · rintro _ ⟨v, hv, rfl⟩
      refine hcW (mem_closedBall_zero_iff.2 ?_)
      show ‖c • v‖ ≤ c
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.1 hv)
  obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation hpq
  obtain ⟨d₁, h₁, h₁0, h₁W⟩ := key p (A ∩ Kᶜ) (hA.inter hK.isOpen_compl) ⟨hpA, hp⟩
  obtain ⟨d₂, h₂, h₂0, h₂W⟩ := key q (B ∩ Kᶜ) (hB.inter hK.isOpen_compl) ⟨hqB, hq⟩
  exact ⟨d₁, d₂, h₁, h₂, h₁0, h₂0,
    hAB.mono (h₁W.trans inter_subset_left) (h₂W.trans inter_subset_left),
    disjoint_compl_right.mono_right (h₁W.trans inter_subset_right),
    disjoint_compl_right.mono_right (h₂W.trans inter_subset_right)⟩

end Canon

end
