/-
Changing a continuous field away from a closed set so that it has finitely many zeros.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Fields with finitely many zeros

A continuous field on a compact surface is made to have finitely many zeros without changing it
near a closed set near which it has finitely many.  The rest of the surface is covered by finitely
many closed discs of charts whose centres lie on none of their circles.  A small change makes the
field nonzero on all the circles, a circle being too thin to reach every small constant, and then
on one disc after another it is replaced by the cone over its values on the circle, which is zero
at the centre alone.

## Main results

* `FloerAnalysis.TransverseField.exists_finite_zeros`: the field with finitely many zeros.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FloerAnalysis.TransverseField

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {V : S → ℂ} {φ : OpenPartialHomeomorph S ℂ}

/-- The component of a field given in a chart is the given one. -/
theorem component_localField (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (g : S → ℂ) {p : S}
    (hp : p ∈ φ.source) : component (localField φ g) φ p = g p := by
  rw [component, localField, if_pos hp, ← mul_assoc,
    ChartChange.deriv_mul_deriv hφ (IsManifold.chart_mem_maximalAtlas p) hφ hp
      (mem_chart_source ℂ p) hp, ChartChange.deriv_self hp, one_mul]

/-- A field vanishes exactly where a component does. -/
theorem component_eq_zero_iff (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (V : S → ℂ) {p : S}
    (hp : p ∈ φ.source) : component V φ p = 0 ↔ V p = 0 := by
  rw [component, mul_eq_zero]
  exact or_iff_right (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hφ
    (mem_chart_source ℂ p) hp)

/-- A continuous change of the component in a chart supported in a compact set of its image. -/
theorem exists_modified (hV : IsContinuousField V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {δ : ℂ → ℂ} (hδ : Continuous δ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ φ.target) (hδK : ∀ z ∉ K, δ z = 0) :
    ∃ W, IsContinuousField W ∧
      (∀ p ∈ φ.source, component W φ p = component V φ p + δ (φ p)) ∧
      ∀ p ∉ φ.symm '' K, W p = V p := by
  set g : S → ℂ := φ.source.indicator (δ ∘ φ)
  have hzero : ∀ p ∉ φ.symm '' K, g p = 0 := fun p hp => by
    by_cases hs : p ∈ φ.source
    · exact (indicator_of_mem hs _).trans (hδK _ fun h => hp ⟨_, h, φ.left_inv hs⟩)
    · exact indicator_of_notMem hs _
  have hsupp : tsupport g ⊆ φ.source := by
    refine (closure_minimal (fun p hp => ?_) (hK.image_of_continuousOn
      (φ.continuousOn_symm.mono hKt)).isClosed).trans ?_
    · by_contra h
      exact hp (hzero p h)
    · rintro _ ⟨z, hz, rfl⟩
      exact φ.map_target (hKt hz)
  have hW : IsContinuousField (localField φ g) :=
    isContinuousField_localField hφ ((hδ.comp_continuousOn φ.continuousOn).congr
      fun p hp => indicator_of_mem hp _) hsupp
  refine ⟨V + localField φ g, fun ψ hψ => ((hV ψ hψ).add (hW ψ hψ)).congr fun p _ =>
    component_add V _ ψ p, fun p hp => ?_, fun p hp => ?_⟩
  · rw [component_add, component_localField hφ g hp]
    exact congrArg _ (indicator_of_mem hp _)
  · simp [localField, hzero p hp]

omit [RiemannSurface S] in
/-- The component in the coordinate is continuous on the image of the chart. -/
theorem continuousOn_component_symm (hV : IsContinuousField V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun z => component V φ (φ.symm z)) φ.target :=
  (hV φ hφ).comp φ.continuousOn_symm fun _ hz => φ.map_target hz

/-- The nearest point of a closed disc. -/
def retract (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  c + (r / max r ‖z - c‖ : ℝ) * (z - c)

/-- The nearest point is continuous. -/
theorem continuous_retract (c : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (retract c r) := by
  refine continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.div
    (continuous_const.max (continuous_id.sub continuous_const).norm) fun z => ?_)).mul
      (continuous_id.sub continuous_const))
  exact (lt_max_of_lt_left hr).ne'

/-- It lies in the disc, and on its boundary from outside. -/
theorem retract_spec (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    retract c r z ∈ closedBall c r ∧ (z ∈ closedBall c r → retract c r z = z) ∧
      (r ≤ ‖z - c‖ → retract c r z ∈ sphere c r) := by
  have hpos : 0 < max r ‖z - c‖ := lt_max_of_lt_left hr
  have hn : ‖retract c r z - c‖ = r / max r ‖z - c‖ * ‖z - c‖ := by
    rw [retract, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hpos)]
  refine ⟨?_, fun hz => ?_, fun hz => ?_⟩
  · rw [mem_closedBall, dist_eq_norm, hn, div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  · rw [mem_closedBall, dist_eq_norm] at hz
    rw [retract, max_eq_left hz, div_self hr.ne']
    simp
  · rw [mem_sphere, dist_eq_norm, hn, max_eq_right hz,
      div_mul_cancel₀ _ (hr.trans_le hz).ne']

/-- **A field nonzero on one more circle.**  It changes only in a larger disc and stays nonzero
on a given compact set where it is. -/
theorem exists_ne_zero_on_circle (hV : IsContinuousField V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : closedBall c R ⊆ φ.target) {A : Set S} (hA : IsCompact A) (hA0 : ∀ p ∈ A, V p ≠ 0) :
    ∃ W, IsContinuousField W ∧ (∀ p ∉ φ.symm '' closedBall c R, W p = V p) ∧
      ∀ p ∈ A ∪ φ.symm '' sphere c r, W p ≠ 0 := by
  have hR0 : 0 < R := hr.trans hrR
  set g : ℂ → ℂ := fun z => component V φ (φ.symm (retract c R z))
  have hg : Continuous g := (continuousOn_component_symm hV hφ).comp_continuous
    (continuous_retract c hR0) fun z => hR (retract_spec c hR0 z).1
  have hD : IsCompact (φ.symm '' closedBall c R) :=
    (isCompact_closedBall c R).image_of_continuousOn (φ.continuousOn_symm.mono hR)
  have hDs : φ.symm '' closedBall c R ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hR hz)
  obtain ⟨ε, hε, hε0⟩ : ∃ ε > (0 : ℝ), ∀ p ∈ A ∩ φ.symm '' closedBall c R,
      ε ≤ ‖component V φ p‖ := by
    rcases (A ∩ φ.symm '' closedBall c R).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := (hA.inter_right hD.isClosed).exists_isMinOn hne
        (((hV φ hφ).mono (inter_subset_right.trans hDs)).norm)
      exact ⟨_, norm_pos_iff.2 fun e => hA0 p₀ hp₀.1
        ((component_eq_zero_iff hφ V (hDs hp₀.2)).1 e), fun p hp => hmin hp⟩
  obtain ⟨P, hP, hPg, -⟩ :=
    hg.exists_contDiff_approx 1 (ε := fun _ => ε / 4) continuous_const fun _ => by positivity
  have hγ : ContDiff ℝ 1 fun θ : ℝ => P (c + r * Complex.exp ((θ : ℂ) * Complex.I)) :=
    hP.comp (contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))))
  obtain ⟨a, ha, had⟩ := (hγ.dense_compl_range_of_finrank_lt_finrank
    (by simp [Complex.finrank_real_complex])).exists_dist_lt 0 (show (0 : ℝ) < ε / 4 by positivity)
  rw [dist_zero_left] at had
  set χ : ℂ → ℝ := fun z => max 0 (1 - |‖z - c‖ - r| / (R - r))
  set δ : ℂ → ℂ := fun z => (χ z : ℂ) * (P z - a - g z) with hδ
  have hδc : Continuous δ := by
    have := hP.continuous
    fun_prop
  have hδK : ∀ z ∉ closedBall c R, δ z = 0 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have : χ z = 0 := by
      refine max_eq_left (sub_nonpos.2 ((one_le_div (sub_pos.2 hrR)).2 ?_))
      exact le_trans (by linarith) (le_abs_self _)
    simp [hδ, this]
  have hδε : ∀ z, ‖δ z‖ < ε := fun z => by
    have h1 : |χ z| ≤ 1 := abs_le.2 ⟨by linarith [le_max_left 0 (1 - |‖z - c‖ - r| / (R - r))],
      max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (sub_pos.2 hrR).le))⟩
    rw [hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ((mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_).trans_lt
      (show ε / 2 < ε by linarith)
    have h2 : dist (P z) (g z) < ε / 4 := hPg z
    rw [dist_eq_norm] at h2
    rw [sub_right_comm]
    linarith [norm_sub_le (P z - g z) a]
  obtain ⟨W, hW, hWc, hWo⟩ := exists_modified hV hφ hδc (isCompact_closedBall c R) hR hδK
  refine ⟨W, hW, hWo, fun p hp => ?_⟩
  rcases hp with hp | ⟨z, hz, rfl⟩
  · by_cases hD' : p ∈ φ.symm '' closedBall c R
    · rw [Ne, ← component_eq_zero_iff hφ W (hDs hD'), hWc p (hDs hD')]
      intro e
      have h := hε0 p ⟨hp, hD'⟩
      rw [eq_neg_of_add_eq_zero_left e, norm_neg] at h
      exact (hδε _).not_ge h
    · rw [hWo p hD']
      exact hA0 p hp
  · have hzR : z ∈ closedBall c R := closedBall_subset_closedBall hrR.le
      (sphere_subset_closedBall hz)
    rw [Ne, ← component_eq_zero_iff hφ W (φ.map_target (hR hzR)), hWc _ (φ.map_target (hR hzR)),
      φ.right_inv (hR hzR)]
    have hn : ‖z - c‖ = r := by rwa [mem_sphere, dist_eq_norm] at hz
    have hχ : χ z = 1 := by simp [χ, hn]
    have hgz : g z = component V φ (φ.symm z) := by
      simp only [g, (retract_spec c hR0 z).2.1 hzR]
    simp only [hδ, hχ, hgz, Complex.ofReal_one, one_mul, add_sub_cancel, sub_eq_zero]
    refine fun e => ha ⟨(z - c).arg, ?_⟩
    show P (c + r * Complex.exp (((z - c).arg : ℂ) * Complex.I)) = a
    rw [← hn, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel, e]

/-- **The cone over a circle.**  A field nonzero on a circle changes inside its disc to one whose
only zero there is the centre. -/
theorem exists_cone (hV : IsContinuousField V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hR : closedBall c r ⊆ φ.target) (h0 : ∀ p ∈ φ.symm '' sphere c r, V p ≠ 0) :
    ∃ W, IsContinuousField W ∧ (∀ p ∉ φ.symm '' closedBall c r, W p = V p) ∧
      ∀ p ∈ φ.symm '' closedBall c r, W p = 0 → p = φ.symm c := by
  set g : ℂ → ℂ := fun z => component V φ (φ.symm z)
  have hg : ContinuousOn g (closedBall c r) := (continuousOn_component_symm hV hφ).mono hR
  set cone : ℂ → ℂ := fun z => (‖z - c‖ / r : ℝ) * g (c + (r / ‖z - c‖ : ℝ) * (z - c)) with hcone
  have hsph : ∀ {z}, z ≠ c → c + (r / ‖z - c‖ : ℝ) * (z - c) ∈ sphere c r := fun {z} hz => by
    have hn := norm_pos_iff.2 (sub_ne_zero.2 hz)
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
  have hcc : Continuous cone := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z c with rfl | hz
    · obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hg
      simp only [ContinuousAt, hcone, sub_self, norm_zero, zero_div, Complex.ofReal_zero, zero_mul]
      refine squeeze_zero_norm' (a := fun y => C * (‖y - z‖ / r)) ?_ ?_
      · filter_upwards [] with y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          mul_comm]
        rcases eq_or_ne y z with rfl | hy
        · simp
        · exact mul_le_mul_of_nonneg_right (hC _ (sphere_subset_closedBall (hsph hy)))
            (by positivity)
      · simpa using ((((continuous_id.sub (continuous_const (y := z))).norm).div_const r).tendsto
          z).const_mul C
    · have hin : ContinuousAt (fun y => c + (r / ‖y - c‖ : ℝ) * (y - c)) z :=
        continuousAt_const.add (((Complex.continuous_ofReal.continuousAt).comp
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm
            (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)))).mul (continuousAt_id.sub continuousAt_const))
      refine ((Complex.continuous_ofReal.continuousAt).comp
        ((continuousAt_id.sub continuousAt_const).norm.div_const r)).mul ?_
      refine ((hg _ (sphere_subset_closedBall (hsph hz))).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hin.tendsto, ?_⟩)
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy using sphere_subset_closedBall (hsph hy)
  set δ : ℂ → ℂ := fun z => cone (retract c r z) - g (retract c r z) with hδ
  have hδc : Continuous δ := (hcc.comp (continuous_retract c hr)).sub
    (hg.comp_continuous (continuous_retract c hr) fun z => (retract_spec c hr z).1)
  have hδK : ∀ z ∉ closedBall c r, δ z = 0 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have h := (retract_spec c hr z).2.2 hz.le
    rw [mem_sphere, dist_eq_norm] at h
    simp [hδ, hcone, h, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  obtain ⟨W, hW, hWc, hWo⟩ := exists_modified hV hφ hδc (isCompact_closedBall c r) hR hδK
  refine ⟨W, hW, hWo, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzero
  have hs := φ.map_target (hR hz)
  rw [← component_eq_zero_iff hφ W hs, hWc _ hs, φ.right_inv (hR hz), hδ] at hzero
  simp only [(retract_spec c hr z).2.1 hz, g, add_sub_cancel, hcone, mul_eq_zero,
    Complex.ofReal_eq_zero, div_eq_zero_iff, norm_eq_zero, sub_eq_zero, hr.ne', or_false] at hzero
  rcases hzero with e | e
  · rw [e]
  · by_contra hne
    have hzc : z ≠ c := fun h => hne (by rw [h])
    exact h0 _ ⟨_, hsph hzc, rfl⟩ ((component_eq_zero_iff hφ V
      (φ.map_target (hR (sphere_subset_closedBall (hsph hzc))))).1 e)

/-- **Finitely many zeros.**  A field with finitely many zeros near a closed set agrees near it
with a field with finitely many zeros. -/
theorem exists_finite_zeros [CompactSpace S] (hV : IsContinuousField V) {F O : Set S}
    (hF : IsClosed F) (hO : IsOpen O) (hFO : F ⊆ O) (hfin : {p ∈ O | V p = 0}.Finite) :
    ∃ W, IsContinuousField W ∧ {p | W p = 0}.Finite ∧ ∀ᶠ p in 𝓝ˢ F, W p = V p := by
  classical
  set F' : Set S := F ∪ {p ∈ O | V p = 0}
  have hF' : IsClosed F' := hF.union hfin.isClosed
  have hex : ∀ x : S, ∃ R > (0 : ℝ), x ∉ F' →
      closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' F'ᶜ := by
    intro x
    by_cases hx : x ∈ F'
    · exact ⟨1, one_pos, fun h => absurd hx h⟩
    · obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
        (((chartAt ℂ x).symm.isOpen_inter_preimage hF'.isOpen_compl).mem_nhds
          ⟨mem_chart_target ℂ x, by simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hx⟩)
      exact ⟨R, hR, fun _ => hball⟩
  choose R hR hball using hex
  obtain ⟨t, htF, ht⟩ := hO.isClosed_compl.isCompact.elim_nhds_subcover
    (fun x => (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (R x / 2)) fun x _ =>
      ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ x, mem_ball_self (half_pos (hR x))⟩
  have hrad : ∀ x, ∃ r ∈ Ioo (R x / 2) (R x),
      r ∉ ((fun y => dist (chartAt ℂ x y) (chartAt ℂ x x)) '' ↑t) := fun x =>
    ((Ioo_infinite (by linarith [hR x])).sdiff (t.finite_toSet.image _)).nonempty
  choose r hr hrt using hrad
  set D : S → Set S := fun x => (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (R x) with hDdef
  set G : S → Set S := fun x => (chartAt ℂ x).symm '' sphere (chartAt ℂ x x) (r x) with hGdef
  have hxF : ∀ x ∈ t, x ∉ F' := fun x hx h => htF x hx (h.elim (fun h => hFO h) fun h => h.1)
  have hsub : ∀ x ∈ t, closedBall (chartAt ℂ x x) (R x) ⊆ (chartAt ℂ x).target :=
    fun x hx => (hball x (hxF x hx)).trans inter_subset_left
  have hr0 : ∀ x, 0 < r x := fun x => (half_pos (hR x)).trans (hr x).1
  have hat := fun x : S => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hclosed : IsClosed (⋃ x ∈ t, D x) := t.finite_toSet.isClosed_biUnion fun x hx =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ x).continuousOn_symm.mono (hsub x hx))).isClosed
  -- the part of the large discs outside the half discs, free of zeros
  set A : Set S := (⋃ x ∈ t, D x) \
    ⋃ x ∈ t, (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (R x / 2) with hA
  have hAc : IsCompact A := (hclosed.sdiff (isOpen_biUnion fun x _ =>
    (chartAt ℂ x).isOpen_inter_preimage isOpen_ball)).isCompact
  have hA0 : ∀ p ∈ A, V p ≠ 0 := fun p hp e => by
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 hp.1
    exact (hball x (hxF x hx) hz).2 (Or.inr ⟨by_contra fun h => hp.2 (ht h), e⟩)
  -- first the circles
  have step1 : ∀ s ⊆ t, ∃ W, IsContinuousField W ∧ (∀ p, (∀ x ∈ t, p ∉ D x) → W p = V p) ∧
      (∀ p ∈ A, W p ≠ 0) ∧ ∀ x ∈ s, ∀ p ∈ G x, W p ≠ 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨V, hV, fun _ _ => rfl, hA0, by simp⟩
    | insert x s hxs ih =>
      intro hst
      obtain ⟨W, hW, hWo, hWA, hWG⟩ := ih ((Finset.subset_insert x s).trans hst)
      have hxt := hst (Finset.mem_insert_self x s)
      obtain ⟨W', hW', hW'o, hW'G⟩ := exists_ne_zero_on_circle hW (hat x) (hr0 x) (hr x).2
        (hsub x hxt) (A := A ∪ ⋃ y ∈ s, G y)
        (hAc.union (s.finite_toSet.isCompact_biUnion fun y hy =>
          (isCompact_sphere _ _).image_of_continuousOn ((chartAt ℂ y).continuousOn_symm.mono
            ((sphere_subset_closedBall.trans (closedBall_subset_closedBall (hr y).2.le)).trans
              (hsub y (hst (Finset.mem_insert_of_mem hy)))))))
        (fun p hp => hp.elim (hWA p) fun hp => by
          obtain ⟨y, hy, hp⟩ := mem_iUnion₂.1 hp
          exact hWG y hy p hp)
      refine ⟨W', hW', fun p hp => (hW'o p (hp x hxt)).trans (hWo p hp),
        fun p hp => hW'G p (Or.inl (Or.inl hp)), fun y hy p hp => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hW'G p (Or.inr hp)
      · exact hW'G p (Or.inl (Or.inr (mem_iUnion₂.2 ⟨y, hy, hp⟩)))
  obtain ⟨W, hW, hWo, hWA, hWG⟩ := step1 t subset_rfl
  set E : S → Set S := fun x => (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (r x) with hEdef
  have hED : ∀ x, E x ⊆ D x := fun x =>
    image_mono (closedBall_subset_closedBall (hr x).2.le)
  have hcentre : ∀ x ∈ t, ∀ y ∈ t, y ∉ G x := by
    rintro x hx y hy ⟨z, hz, hzy⟩
    refine hrt x ⟨y, hy, ?_⟩
    have hzt := hsub x hx (closedBall_subset_closedBall (hr x).2.le (sphere_subset_closedBall hz))
    show dist (chartAt ℂ x y) (chartAt ℂ x x) = r x
    rw [← hzy, (chartAt ℂ x).right_inv hzt]
    exact hz
  -- then the discs
  have step2 : ∀ s ⊆ t, ∃ W', IsContinuousField W' ∧ (∀ p, (∀ x ∈ t, p ∉ D x) → W' p = V p) ∧
      ∀ p, W' p = 0 → p ∈ t ∨ (W p = 0 ∧ ∀ x ∈ s, p ∉ E x) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨W, hW, hWo, fun p hp => Or.inr ⟨hp, by simp⟩⟩
    | insert x s hxs ih =>
      intro hst
      obtain ⟨W₁, hW₁, hW₁o, hW₁z⟩ := ih ((Finset.subset_insert x s).trans hst)
      have hxt := hst (Finset.mem_insert_self x s)
      obtain ⟨W₂, hW₂, hW₂o, hW₂z⟩ := exists_cone hW₁ (hat x) (hr0 x)
        ((closedBall_subset_closedBall (hr x).2.le).trans (hsub x hxt)) fun p hp e => by
          rcases hW₁z p e with h | h
          · exact hcentre x hxt p h hp
          · exact hWG x hxt p hp h.1
      refine ⟨W₂, hW₂, fun p hp => (hW₂o p fun h => hp x hxt (hED x h)).trans (hW₁o p hp),
        fun p hp => ?_⟩
      by_cases hpE : p ∈ E x
      · refine Or.inl ?_
        rw [hW₂z p hpE hp, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact hxt
      · rw [hW₂o p hpE] at hp
        refine (hW₁z p hp).imp_right fun h => ⟨h.1, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        exacts [hpE, h.2 y hy]
  obtain ⟨W', hW', hW'o, hW'z⟩ := step2 t subset_rfl
  refine ⟨W', hW', (t.finite_toSet.union hfin).subset fun p hp => ?_, ?_⟩
  · rcases hW'z p hp with h | ⟨hp0, hpE⟩
    · exact Or.inl h
    have hout : p ∉ ⋃ x ∈ t, (chartAt ℂ x).source ∩
        chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (R x / 2) := fun h => by
      obtain ⟨x, hx, hps, hpb⟩ := mem_iUnion₂.1 h
      exact hpE x hx ⟨_, closedBall_subset_closedBall (hr x).1.le (ball_subset_closedBall hpb),
        (chartAt ℂ x).left_inv hps⟩
    have hpD : ∀ x ∈ t, p ∉ D x := fun x hx h => hWA p ⟨mem_iUnion₂.2 ⟨x, hx, h⟩, hout⟩ hp0
    exact Or.inr ⟨by_contra fun h => hout (ht h), (hWo p hpD).symm.trans hp0⟩
  · refine mem_nhdsSet_iff_forall.2 fun q hq => ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds (fun h => by
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 h
      exact (hball x (hxF x hx) hz).2 (Or.inl hq))] with p hp
    exact hW'o p fun x hx h => hp (mem_iUnion₂.2 ⟨x, hx, h⟩)

end FloerAnalysis.TransverseField
