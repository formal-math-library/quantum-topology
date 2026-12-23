/-
A chart along the two arcs into a saddle of a sheet flow, up to the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchParam
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# A chart along the arcs into a saddle

The two arcs into a saddle of a sheet flow come from points of the rim where `s < 0`.  Along them,
up to and across the rim, there are coordinates `(u, v, w)` in which the sheet is the plane
`w = 0`, as far as it is in the side, and the field on it is `(u, -v, 0)`.

## Main definitions

* `Canon.Sutured.SheetFlow.IsBranchChart`

## Main results

* `Canon.Sutured.SheetFlow.exists_branchChart`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinates along the two arcs into the saddle `z`, which start on the rim at `v = a > 0` and
`v = b < 0`. -/
structure IsBranchChart (G : SheetFlow o P.height s φ) (z : Fin G.size) (a b : ℝ)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N) : Prop where
  /-- The first arc has positive coordinates. -/
  pos : 0 < a
  /-- The second arc has negative coordinates. -/
  neg : b < 0
  /-- The inverse is a chart of the smooth structure. -/
  mem_atlas : Φ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N
  /-- The arcs are covered up to the rim. -/
  segment_subset : ∀ v ∈ Icc b a, point 0 v 0 ∈ Φ.source
  /-- The origin is the saddle. -/
  map_zero : Φ (point 0 0 0) = G.saddle z
  /-- The arcs are in the open side. -/
  height_pos : ∀ v ∈ Ioo b a, 0 < P.height (Φ (point 0 v 0))
  /-- The ends are on the rim, where the field enters. -/
  ends : ∀ v, v = a ∨ v = b → P.height (Φ (point 0 v 0)) = 0 ∧ φ (Φ (point 0 v 0)) = 1 ∧
    s (Φ (point 0 v 0)) < 0
  /-- In the side the sheet is the plane. -/
  sheet_iff : ∀ p ∈ Φ.source, 0 ≤ P.height (Φ p) → (φ (Φ p) = 1 ↔ p 2 = 0)
  /-- On the plane the field is linear. -/
  field_eq : ∀ p ∈ Φ.source, p 2 = 0 →
    mfderiv (𝓡 3) (𝓡 3) Φ p (point (p 0) (-(p 1)) 0) = G.field (Φ p)
  /-- Near the saddle the last coordinate has the sign of `Im φ`. -/
  im_sign : ∀ᶠ p in 𝓝 (point 0 0 0), (0 < (φ (Φ p)).im ↔ 0 < p 2)
  /-- At the saddle the orientation is that of `o`. -/
  positive :
    ∃ B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (G.saddle z)),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) Φ.symm (G.saddle z) (B k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      B.orientation = o.toFun (G.saddle z)

variable (G : SheetFlow o P.height s φ) [T2Space N]

/-- The point of the parametrisation on an arc is on the orbit of a fixed point of it. -/
private theorem branchParam_axis (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R : ℝ} (hR0 : 0 < R)
    (hR : coordBox R ⊆ (G.chart z).target) {σ v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 0 < σ * v) :
    G.branchParam θ z R (point 0 v 0) =
      θ (-Real.log (σ * v / (R / 2))) ((G.chart z).symm (point 0 (σ * (R / 2)) 0)) := by
  set c := σ * v / (R / 2)
  have hc : 0 < c := div_pos hv (half_pos hR0)
  have hvc : v / c = σ * (R / 2) := by
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    rcases hσ with rfl | rfl <;> simp [c] <;> field_simp
  have h := G.flow_branchParam hθ z hR0 le_rfl hR (point_mem_branchDomain hR0 v) rfl hc
    (by simp [hR0.le]) (by
      simp only [point_one, hvc]
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (half_pos hR0)] <;> linarith)
  simp only [point_zero, point_one, zero_mul, hvc] at h
  rw [← h, ← hθ.map_add, neg_add_cancel, hθ.map_zero]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A function that increases where it is not positive is positive after a start at which it is
not negative. -/
private theorem pos_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (h0 : 0 ≤ f 0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t ∨ 0 < f' t) :
    ∀ t ∈ Ioc (0 : ℝ) 1, 0 < f t := by
  intro t ht
  by_contra! hle
  -- the first time from which the value is not positive
  set S := {u ∈ Icc (0 : ℝ) t | f u ≤ 0}
  have hcont : ContinuousOn f (Icc 0 t) := fun u hu =>
    (hf u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
  have hS : IsClosed S := isClosed_Icc.isClosed_le hcont continuousOn_const
  have hne : S.Nonempty := ⟨t, ⟨ht.1.le, le_rfl⟩, hle⟩
  have hbd : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  have hmem := hS.csInf_mem hne hbd
  set u₀ := sInf S
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.1, hmem.1.2.trans ht.2⟩
  have hd : 0 < f' u₀ := (hb u₀ hu₀).resolve_left hmem.2.not_gt
  rcases eq_or_lt_of_le hmem.1.1 with h | h
  · -- at the start the value then rises
    have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), f 0 < f w := by
      rw [← h] at hd
      filter_upwards [((hf 0 ⟨le_rfl, zero_le_one⟩).tendsto_slope_zero_right.eventually
        (eventually_gt_nhds hd)), self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
      rw [zero_add, smul_eq_mul] at hw
      linarith [pos_of_mul_pos_right hw (inv_nonneg.2 hw0.le)]
    by_cases hex : ∃ w ∈ Ioc (0 : ℝ) t, f w ≤ 0
    · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
      set S' := {u ∈ Icc δ t | f u ≤ 0}
      obtain ⟨w, hw, hwle⟩ := hex
      have hδw : δ < w := not_le.1 fun hle' =>
        (lt_of_le_of_lt h0 (hsub ⟨hw.1, hle'⟩ : f 0 < f w)).not_ge hwle
      have hS' : IsClosed S' := isClosed_Icc.isClosed_le
        (hcont.mono (Icc_subset_Icc_left (le_of_lt hδ))) continuousOn_const
      have hmem' := hS'.csInf_mem ⟨w, ⟨hδw.le, hw.2⟩, hwle⟩ ⟨δ, fun u hu => hu.1.1⟩
      set u₁ := sInf S'
      have hu₁ : u₁ ∈ Icc (0 : ℝ) 1 := ⟨(le_of_lt hδ).trans hmem'.1.1, hmem'.1.2.trans ht.2⟩
      have hd₁ : 0 < f' u₁ := (hb u₁ hu₁).resolve_left hmem'.2.not_gt
      have hδu : δ < u₁ := hmem'.1.1.lt_of_ne fun e =>
        (lt_of_le_of_lt h0 (hsub ⟨hδ, le_rfl⟩ : f 0 < f δ)).not_ge (e ▸ hmem'.2)
      obtain ⟨v, hv, hv'⟩ := (((hf u₁ hu₁).tendsto_slope_zero_left.eventually
        (eventually_gt_nhds hd₁)).and
          (Ioo_mem_nhdsLT (show δ - u₁ < 0 by linarith))).exists
      rw [smul_eq_mul] at hv
      have hneg : f (u₁ + v) < f u₁ := by
        nlinarith [inv_lt_zero.2 hv'.2]
      exact (csInf_le ⟨δ, fun u hu => hu.1.1⟩
        (show u₁ + v ∈ S' from ⟨⟨by linarith [hv'.1], by linarith [hv'.2, hmem'.1.2]⟩,
          (hneg.trans_le hmem'.2).le⟩)).not_gt (by linarith [hv'.2])
    · push Not at hex
      exact (hex t ⟨ht.1, le_rfl⟩).not_ge hle
  · obtain ⟨v, hv, hv'⟩ := (((hf u₀ hu₀).tendsto_slope_zero_left.eventually
      (eventually_gt_nhds hd)).and (Ioo_mem_nhdsLT (show -u₀ < 0 by linarith))).exists
    rw [smul_eq_mul] at hv
    have hneg : f (u₀ + v) < f u₀ := by
      nlinarith [inv_lt_zero.2 hv'.2]
    exact (csInf_le hbd (show u₀ + v ∈ S from
      ⟨⟨by linarith [hv'.1], by linarith [hv'.2, hmem.1.2]⟩,
        (hneg.trans_le hmem.2).le⟩)).not_gt (by linarith [hv'.2])

/-- The differential of `q ↦ (q₀, f q, g q)` is bijective if that of `g` kills the plane and is
not zero upwards and that of `f` is not zero along the second axis. -/
theorem bijective_fderiv_point {f g : E3 → ℝ} {p : E3} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hplane : ∀ x y, fderiv ℝ g p (point x y 0) = 0)
    (hv : fderiv ℝ f p (point 0 1 0) ≠ 0) (hw : fderiv ℝ g p (point 0 0 1) ≠ 0) :
    Bijective (fderiv ℝ (fun q => point (q 0) (f q) (g q)) p) := by
  set F := fun q : E3 => point (q 0) (f q) (g q)
  have hF : DifferentiableAt ℝ F p := (differentiableAt_piLp 2).2 fun i => by
    fin_cases i
    · exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).differentiableAt
    · exact hf
    · exact hg
  have hc : ∀ (i : Fin 3) w, fderiv ℝ F p w i = fderiv ℝ (fun q => F q i) p w := fun i w => by
    show _ = fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i ∘ F) p w
    rw [((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hF.hasFDerivAt).fderiv]
    rfl
  refine (fun hi => ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F p).toLinearMap)).1 hi⟩) ((injective_iff_map_eq_zero _).2 fun w h0 => ?_)
  have hz : ∀ i, fderiv ℝ (fun q => F q i) p w = 0 := fun i => by rw [← hc, h0]; rfl
  have h0' : w 0 = 0 := by
    have := hz 0
    rwa [show (fun q => F q 0) = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0 from rfl,
      ContinuousLinearMap.fderiv] at this
  have hsplit : w = point (w 0) (w 1) 0 + w 2 • point 0 0 1 := by
    ext i; fin_cases i <;> simp
  have h2 : w 2 = 0 := by
    have := hz 2
    rw [show (fun q => F q 2) = g from rfl, hsplit, map_add, map_smul, hplane, zero_add,
      smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hw
  have hw' : w = w 1 • point 0 1 0 := by
    ext i; fin_cases i <;> simp [h0', h2]
  have h1 := hz 1
  rw [show (fun q => F q 1) = f from rfl, hw', map_smul, smul_eq_mul] at h1
  rw [hw', (mul_eq_zero.1 h1).resolve_right hv, zero_smul]

omit [T2Space N] in
/-- If near the origin of the parameters the sheet is the plane, then the last coordinate has the
sign of `Im φ` there, as it has on the vertical line. -/
private theorem eventually_im_sign (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R : ℝ}
    (hR0 : 0 < R) (hR : coordBox R ⊆ (G.chart z).target)
    (hB0 : G.branchParam θ z R (point 0 0 0) = G.saddle z)
    (hQ : ∀ᶠ p in 𝓝 (point 0 0 0), φ (G.branchParam θ z R p) = 1 ↔ p 2 = 0) :
    ∀ᶠ p in 𝓝 (point 0 0 0), 0 < (φ (G.branchParam θ z R p)).im ↔ 0 < p 2 := by
  set e := G.chart z
  set B := G.branchParam θ z R
  have hBc : ContinuousOn B (branchDomain R R) :=
    (G.contMDiffOn_branchParam hθ z hR0 le_rfl hR).continuousOn
  have h0 : ∀ᶠ p in 𝓝 (point 0 0 0),
      p ∈ branchDomain R R ∧ B p ∈ e.source ∧ (φ (B p) = 1 ↔ p 2 = 0) := by
    have hD := (isOpen_branchDomain R R).mem_nhds (point_mem_branchDomain (r := R) hR0 0)
    refine Filter.Eventually.and hD (Filter.Eventually.and ?_ hQ)
    exact (hBc.continuousAt hD).preimage_mem_nhds
      (e.open_source.mem_nhds (by rw [hB0]; exact (G.chart_mem z).2.1))
  have hall : ∀ᶠ p in 𝓝 (point 0 0 0), ∀ t ∈ Icc (0 : ℝ) 1,
      (fun q => q ∈ branchDomain R R ∧ B q ∈ e.source ∧ (φ (B q) = 1 ↔ q 2 = 0))
        (point (t * p 0) (t * p 1) (p 2)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : E3 × ℝ => point (q.2 * q.1 0) (q.2 * q.1 1) (q.1 2) :=
      (contDiff_point (n := ∞) (contDiff_snd.mul (((contDiff_piLp 2).1 contDiff_id 0).comp
        contDiff_fst)) (contDiff_snd.mul (((contDiff_piLp 2).1 contDiff_id 1).comp contDiff_fst))
        (((contDiff_piLp 2).1 contDiff_id 2).comp contDiff_fst)).continuous
    exact (hc.tendsto' (point 0 0 0, t) (point 0 0 0) (by simp)).eventually h0
  filter_upwards [hall] with p hp
  obtain ⟨hpD, hpsrc, hp1⟩ : p ∈ branchDomain R R ∧ B p ∈ e.source ∧
      (φ (B p) = 1 ↔ p 2 = 0) := by simpa [point_eta] using hp 1 ⟨zero_le_one, le_rfl⟩
  rw [(G.chart_sheet z _ hpsrc).2.2]
  by_cases h2 : p 2 = 0
  · rw [((G.chart_sheet z _ hpsrc).2.1).1 (hp1.2 h2), h2]
  set f : ℝ → ℝ := fun t => e (B (point (t * p 0) (t * p 1) (p 2))) 2
  have hf : ContinuousOn f (Icc 0 1) := by
    have hl : Continuous fun t : ℝ => point (t * p 0) (t * p 1) (p 2) :=
      (contDiff_point (n := ∞) (by fun_prop) (by fun_prop) contDiff_const).continuous
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      ((e.continuousOn.comp (hBc.comp hl.continuousOn fun t ht => (hp t ht).1))
        fun t ht => (hp t ht).2.1)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht hft =>
    h2 ((hp t ht).2.2.1 (((G.chart_sheet z _ (hp t ht).2.1).2.1).2 hft))
  have hf0 : f 0 = p 2 := by
    have hm := stretchPoint_mem hR0 le_rfl (hp 0 ⟨le_rfl, zero_le_one⟩).1
    have hq : stretchPoint R (point (0 * p 0) (0 * p 1) (p 2)) = point 0 0 (p 2) := by
      simp [stretchPoint]
    rw [hq] at hm
    simp only [f, B, branchParam, point_one, zero_mul, stretch, zero_div,
      zero_pow two_ne_zero, add_zero, Real.sqrt_one, Real.log_one, neg_zero, hθ.map_zero]
    simp [stretchPoint, stretch]
    have h3 : e (e.symm (point 0 0 (p 2))) 2 = point 0 0 (p 2) 2 := by rw [e.right_inv (hR hm)]
    exact h3
  have hf1 : f 1 = e (B p) 2 := by simp [f, point_eta]
  rw [← hf1, ← hf0]
  constructor <;> intro h <;> by_contra! hle
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf
      (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨hle, h.le⟩)
    exact hne t ht hft
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf
      (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨hle, h.le⟩)
    exact hne t ht hft

variable [CompactSpace N]

/-- One arc into a saddle ends on the rim, where `s < 0`. -/
private theorem exists_end (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) (z : Fin G.size) {R : ℝ} (hR0 : 0 < R)
    (hR : coordBox R ⊆ (G.chart z).target) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ a > 0, (∀ v, 0 < σ * v → σ * v < a → 0 < P.height (G.branchParam θ z R (point 0 v 0))) ∧
      P.height (G.branchParam θ z R (point 0 (σ * a) 0)) = 0 ∧
      φ (G.branchParam θ z R (point 0 (σ * a) 0)) = 1 ∧
      s (G.branchParam θ z R (point 0 (σ * a) 0)) < 0 := by
  set e := G.chart z
  set w := σ * (R / 2)
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hw : |w| ≤ R := by
    rw [abs_mul, hσ1, one_mul, abs_of_pos (half_pos hR0)]
    linarith
  have hw0 : w ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp [w, hR0.ne']
  have hbox : ∀ {c}, |c| ≤ R → point 0 c 0 ∈ coordBox R := fun {c} hc l => by
    fin_cases l <;> simp [hR0.le, hc]
  set x := e.symm (point 0 w 0)
  have hx : x ∈ e.source := e.map_target (hR (hbox hw))
  have hxe : e x = point 0 w 0 := e.right_inv (hR (hbox hw))
  have hx1 : φ x = 1 := ((G.chart_sheet z x hx).2.1).2 (by rw [hxe]; rfl)
  have hflow : ∀ t ≥ (0 : ℝ), θ t x = e.symm (point 0 (w * Real.exp (-t)) 0) := fun t ht => by
    have hle : |w * Real.exp (-t)| ≤ R := by
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_right (abs_nonneg w) (Real.exp_le_one_iff.2 (by linarith))).trans hw
    simpa [x] using G.flow_chart_symm hθ z hR (a := 0) (b := w) (t := t) (by simp [hR0.le]) hw
      (by simp [hR0.le]) hle
  have hfwd : ∀ t ≥ (0 : ℝ), 0 < P.height (θ t x) := fun t ht => by
    rw [hflow t ht]
    refine (G.chart_sheet z _ (e.map_target (hR (hbox ?_)))).1
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_right (abs_nonneg w) (Real.exp_le_one_iff.2 (by linarith))).trans hw
  have hstable : x ∈ stableIn P.height G.field (G.saddle z) := by
    refine mem_stableIn_of_flow hθ hfwd ?_
    have h1 : Tendsto (fun t => point 0 (w * Real.exp (-t)) 0) atTop (𝓝 (point 0 0 0)) := by
      have hc : Continuous fun c : ℝ => point 0 c 0 :=
        (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
      refine (hc.tendsto 0).comp ?_
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul w)
    have h2 := (e.continuousAt_symm (hR (hbox (c := 0) (by simp [hR0.le])))).tendsto.comp h1
    have h3 : e.symm (point 0 0 0) = G.saddle z := by
      have h0 : point 0 0 0 = e (G.saddle z) := by
        rw [(G.chart_mem z).2.2]; ext i; fin_cases i <;> rfl
      rw [h0, e.left_inv (G.chart_mem z).2.1]
    rw [h3] at h2
    exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht => (hflow t ht).symm)
  have hno : ∀ z', x ∉ unstableIn P.height G.field (G.saddle z') := fun z' hz' => by
    have hq : x = G.saddle z' := G.no_connection z' z x ⟨hz', hstable⟩ hx1
    have h1 := G.chart_field z x hx hx1
    rw [show G.field x = 0 from hq ▸ (G.saddle_mem z').2.2, hxe] at h1
    have h2 := congrArg (fun q : E3 => q 1) ((map_zero (show E3 →L[ℝ] E3 from
      mfderiv (𝓡 3) (𝓡 3) e x)).symm.trans h1)
    exact hw0 (by simpa using h2.symm)
  obtain ⟨T, hT, hT0, hT1, hTs, hafter⟩ :=
    G.exists_rim_backward hφ hs hθ (by simpa [hθ.map_zero] using hfwd 0 le_rfl) hx1 hno
  refine ⟨R / 2 * Real.exp (-T), by positivity, fun v hv hva => ?_, ?_⟩
  · rw [branchParam_axis G hθ z hR0 hR hσ hv]
    set t := -Real.log (σ * v / (R / 2))
    rcases le_total 0 t with h | h
    · exact hfwd t h
    · refine hafter t ⟨?_, h⟩
      have : Real.log (σ * v / (R / 2)) < -T := by
        rw [Real.log_lt_iff_lt_exp (div_pos hv (half_pos hR0)), div_lt_iff₀ (half_pos hR0)]
        linarith
      simp only [t]
      linarith
  · have hval : G.branchParam θ z R (point 0 (σ * (R / 2 * Real.exp (-T))) 0) = θ T x := by
      rw [branchParam_axis G hθ z hR0 hR hσ (by rw [← mul_assoc, hσσ, one_mul]; positivity)]
      congr 1
      rw [← mul_assoc, hσσ, one_mul, mul_div_cancel_left₀ _ (half_pos hR0).ne', Real.log_exp,
        neg_neg]
    rw [hval]
    exact ⟨hT0, hT1, hTs⟩

/-- **A chart along the arcs into a saddle**, up to and across the rim. -/
theorem exists_branchChart (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) (z : Fin G.size) :
    ∃ (a b : ℝ) (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N),
      G.IsBranchChart z a b Φ := by
  classical
  set e := G.chart z
  obtain ⟨R, hR0, hR⟩ := exists_coordBox_subset (U := e.target) (e.open_target.mem_nhds
    (by have := e.map_source (G.chart_mem z).2.1; rwa [(G.chart_mem z).2.2] at this))
  set B := G.branchParam θ z R
  set D := branchDomain R R
  have hDo : IsOpen D := isOpen_branchDomain R R
  have hDax : ∀ v, point 0 v 0 ∈ D := point_mem_branchDomain hR0
  obtain ⟨a, ha, hpa, hae⟩ := G.exists_end hφ hs hθ z hR0 hR (σ := 1) (Or.inl rfl)
  obtain ⟨a', ha', hpb, hbe⟩ := G.exists_end hφ hs hθ z hR0 hR (σ := -1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hpa hae hpb hbe
  set b := -a'
  have hb : b < 0 := neg_lt_zero.2 ha'
  have hB0 : B (point 0 0 0) = G.saddle z := by
    have h0 : point 0 0 0 = e (G.saddle z) := by
      rw [(G.chart_mem z).2.2]; ext i; fin_cases i <;> rfl
    simp only [B, branchParam, stretchPoint, point_zero, point_one, point_two, stretch]
    simp only [zero_div, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_one, Real.log_one,
      neg_zero, hθ.map_zero]
    rw [h0, e.left_inv (G.chart_mem z).2.1]
  have hpos : ∀ v ∈ Ioo b a, 0 < P.height (B (point 0 v 0)) := fun v hv => by
    rcases lt_trichotomy v 0 with h | h | h
    · exact hpb v (by linarith) (by simp only [b] at hv; linarith [hv.1])
    · subst h; rw [hB0]; exact (G.saddle_mem z).1
    · exact hpa v h hv.2
  have hends : ∀ v, v = a ∨ v = b → P.height (B (point 0 v 0)) = 0 ∧ φ (B (point 0 v 0)) = 1 ∧
      s (B (point 0 v 0)) < 0 := by
    rintro v (rfl | rfl) <;> assumption
  have hnn : ∀ v ∈ Icc b a, 0 ≤ P.height (B (point 0 v 0)) := fun v hv => by
    rcases hv.1.lt_or_eq with h | h
    · rcases hv.2.lt_or_eq with h' | h'
      · exact (hpos v ⟨h, h'⟩).le
      · exact (hends v (Or.inl h')).1.ge
    · exact (hends v (Or.inr h.symm)).1.ge
  -- the parametrisation is a chart along the arcs
  have hsm : ∀ p ∈ D, ContMDiffAt (𝓡 3) (𝓡 3) ∞ B p := fun p hp =>
    (G.contMDiffOn_branchParam hθ z hR0 le_rfl hR).contMDiffAt (hDo.mem_nhds hp)
  have hloc : ∀ v : ℝ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B (point 0 v 0) := fun v =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((hDo.eventually_mem (hDax v)).mono hsm)
      (G.bijective_mfderiv_branchParam hθ z hR0 le_rfl hR v).1
  set K : Set E3 := (fun v => point 0 v 0) '' Icc b a
  have hline : Continuous fun v : ℝ => point 0 v 0 :=
    (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
  have hK : IsCompact K := isCompact_Icc.image hline
  have hinj : InjOn B K := by
    rintro _ ⟨v, -, rfl⟩ _ ⟨v', -, rfl⟩ hvv
    set c := max 1 ((|v| + |v'|) / R)
    have hc : 0 < c := one_pos.trans_le (le_max_left _ _)
    have hle : ∀ {u : ℝ}, |u| ≤ |v| + |v'| → |u / c| ≤ R := fun {u} hu => by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      have h1 : (|v| + |v'|) / R ≤ c := le_max_right _ _
      rw [div_le_iff₀ hR0] at h1
      linarith
    have key : ∀ u : ℝ, |u| ≤ |v| + |v'| →
        θ (Real.log c) (B (point 0 u 0)) = e.symm (point 0 (u / c) 0) ∧
          point 0 (u / c) 0 ∈ e.target := fun u hu => by
      refine ⟨?_, hR fun l => ?_⟩
      · have := G.flow_branchParam hθ z hR0 le_rfl hR (hDax u) rfl hc (by simp [hR0.le])
          (by simpa using hle hu)
        simpa using this
      · fin_cases l <;> simp [hR0.le, hle hu]
    have h1 := key v (le_add_of_nonneg_right (abs_nonneg v'))
    have h2 := key v' (le_add_of_nonneg_left (abs_nonneg v))
    have h3 : point 0 (v / c) 0 = point 0 (v' / c) 0 := by
      refine e.symm.injOn h1.2 h2.2 ?_
      rw [← h1.1, ← h2.1, hvv]
    have h4 : v / c = v' / c := congrArg (fun q : E3 => q 1) h3
    rw [(div_left_inj' hc.ne').1 h4]
  obtain ⟨T, hT, hTinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun p hp => by obtain ⟨v, -, rfl⟩ := hp; exact (hsm _ (hDax v)).continuousAt) (fun p hp => by
      obtain ⟨v, -, rfl⟩ := hp
      obtain ⟨Ψ, hΨ, heq⟩ := hloc v
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds hΨ, fun x hx y hy hxy =>
        Ψ.toPartialEquiv.injOn hx hy ((heq hx).symm.trans (hxy.trans (heq hy)))⟩)
  -- what is to hold near each point of the arcs
  set I : N → ℝ := fun y => (φ y).im
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ I := hφ.contMDiff_im
  have hre : Continuous fun y => (φ y).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  have hhc := P.isCompactSide.contMDiff
  set L : E3 → ℝ := fun p => Real.log (stretch R (p 1))
  have hL : Continuous L := ((contDiff_stretch R).continuous.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).log fun p => (stretch_pos R (p 1)).ne'
  set path : E3 → ℝ → N := fun p u => θ (u * L p) (B p)
  have hpath : ∀ v u, ContinuousAt (uncurry path) (point 0 v 0, u) := fun v u => by
    exact hθ.continuous.continuousAt.comp ((((continuous_snd).mul
      (hL.comp continuous_fst)).continuousAt).prodMk
        (ContinuousAt.comp (x := (point 0 v 0, u)) (f := Prod.fst) (hsm _ (hDax v)).continuousAt
          continuousAt_fst))
  -- along the path back to the chart the side is entered
  have hbase : ∀ v ∈ Icc b a, ∀ u ∈ Icc (0 : ℝ) 1, 0 < P.height (path (point 0 v 0) u) ∨
      0 < L (point 0 v 0) * rateAlong G.field P.height (path (point 0 v 0) u) := by
    intro v hv u hu
    by_cases hin : 0 < P.height (path (point 0 v 0) u)
    · exact Or.inl hin
    · refine Or.inr ?_
      set c := stretch R v
      have hc : 0 < c := stretch_pos R v
      set v₁ := v * Real.exp (-(u * Real.log c))
      have hp1 : path (point 0 v 0) u = B (point 0 v₁ 0) := by
        -- the axis is invariant
        have hcu : 0 < c / Real.exp (u * Real.log c) := by positivity
        have h1 := G.flow_branchParam hθ z hR0 le_rfl hR (hDax v₁) rfl hcu (by simp [hR0.le]) (by
          have : v₁ / (c / Real.exp (u * Real.log c)) = v / c := by
            simp only [v₁, Real.exp_neg]; field_simp
          simp only [point_one, this]
          exact (abs_div_stretch_lt hR0 v).le)
        have h2 := G.flow_branchParam hθ z hR0 le_rfl hR (hDax v) rfl hc (by simp [hR0.le])
          (by simpa using (abs_div_stretch_lt hR0 v).le)
        have h3 : v₁ / (c / Real.exp (u * Real.log c)) = v / c := by
          simp only [v₁, Real.exp_neg]; field_simp
        simp only [point_zero, point_one, zero_mul, h3] at h1 h2
        rw [← h2, Real.log_div hc.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
        have h4 := congrArg (θ (-(Real.log c - u * Real.log c))) h1
        rw [← hθ.map_add, neg_add_cancel, hθ.map_zero, ← hθ.map_add] at h4
        show θ (u * L (point 0 v 0)) (B (point 0 v 0)) = B (point 0 v₁ 0)
        rw [show B (point 0 v₁ 0) = _ from h4]
        simp only [L, point_one]
        congr 1
        ring
      have hcge : 1 ≤ c := one_le_stretch R v
      have hexp : Real.exp (-(u * Real.log c)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [Real.log_nonneg hcge, hu.1])
      have hv₁ : v₁ ∈ Icc b a := by
        have hpos' := Real.exp_pos (-(u * Real.log c))
        constructor <;> rcases le_total 0 v with h | h <;> simp only [v₁] <;>
          nlinarith [hv.1, hv.2]
      have hend : v₁ = a ∨ v₁ = b := by
        by_contra! hne
        exact hin (hp1 ▸ hpos v₁ ⟨hv₁.1.lt_of_ne hne.2.symm, hv₁.2.lt_of_ne hne.1⟩)
      obtain ⟨h0, h1, hneg⟩ := hends v₁ hend
      have hLpos : 0 < L (point 0 v 0) := by
        have hv0 : v ≠ 0 := fun e0 => by
          rcases hend with e1 | e1 <;> simp [v₁, e0] at e1 <;> linarith
        refine Real.log_pos ?_
        rw [point_one, stretch, Real.lt_sqrt zero_le_one, one_pow]
        exact lt_add_of_pos_right _ (by positivity)
      obtain ⟨c', -, hr⟩ := G.rate_rim
      rw [hp1, (hr _ h0 h1).2]
      exact mul_pos hLpos (neg_pos.2 (mul_neg_of_pos_of_neg (hr _ h0 h1).1 hneg))
  have hQ1 : ∀ p₀ ∈ K, ∀ᶠ p in 𝓝 p₀, p 2 = 0 → 0 ≤ P.height (B p) → φ (B p) = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have hopen : ∀ᶠ p in 𝓝 (point 0 v 0), ∀ u ∈ Icc (0 : ℝ) 1,
        0 < P.height (path p u) ∨ 0 < L p * rateAlong G.field P.height (path p u) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      rcases hbase v hv u hu with h | h
      · exact Filter.Eventually.mono (((hhc.continuous.continuousAt.comp
          (hpath v u))).preimage_mem_nhds (Ioi_mem_nhds h)) fun q => Or.inl
      · exact Filter.Eventually.mono (((hL.comp continuous_fst).continuousAt.mul
          ((G.contMDiff_rate hhc).continuous.continuousAt.comp (hpath v u))).preimage_mem_nhds
          (Ioi_mem_nhds h)) fun q => Or.inr
    filter_upwards [hopen, hDo.mem_nhds (hDax v)] with p hp hpD hp2 hp0
    have hd : ∀ u, HasDerivAt (fun u => P.height (path p u))
        (L p * rateAlong G.field P.height (path p u)) u := fun u =>
      have h1 : HasDerivAt (fun r => P.height (θ r (B p)))
          (rateAlong G.field P.height (path p u)) (u * L p) :=
        hθ.hasDerivAt_comp (hhc.mdifferentiable (by simp)) (B p) (u * L p)
      (HasDerivAt.comp (h₂ := fun r => P.height (θ r (B p))) (h := fun x => x * L p) u h1
        (hasDerivAt_mul_const (L p))).congr_deriv (mul_comm _ _)
    have hin := pos_of_deriv_pos (fun u _ => hd u)
      (by simpa [path, hθ.map_zero] using hp0) hp
    have hx1 : φ (path p 1) = 1 := by
      have hqv := stretchPoint_mem hR0 le_rfl hpD
      have he1 : path p 1 = e.symm (stretchPoint R p) := by
        simp only [path, B, branchParam, L, one_mul]
        rw [← hθ.map_add, add_neg_cancel, hθ.map_zero]
      rw [he1]
      refine ((G.chart_sheet z _ (e.map_target (hR hqv))).2.1).2 ?_
      rw [e.right_inv (hR hqv)]
      simp [stretchPoint, hp2]
    have hall : ∀ u ∈ Ioc (0 : ℝ) 1, φ (path p u) = 1 := fun u hu => by
      have hmove : path p u = θ ((u - 1) * L p) (path p 1) := by
        simp only [path]; rw [← hθ.map_add]; congr 1; ring
      rw [hmove]
      refine G.flow_mem_sheet hφ hθ hx1 fun r hr => ?_
      simp only [path]
      rw [← hθ.map_add]
      have hLp : 0 ≤ L p := Real.log_nonneg (one_le_stretch R _)
      rcases hLp.lt_or_eq with hpos' | hzero
      · have hr' := mem_uIcc.1 hr
        have h1 : (r + 1 * L p) / L p ∈ Ioc (0 : ℝ) 1 := by
          constructor
          · refine div_pos ?_ hpos'
            rcases hr' with h | h <;> nlinarith [hu.1, hu.2]
          · rw [div_le_one hpos']
            rcases hr' with h | h <;> nlinarith [hu.1, hu.2]
        have h2 := hin _ h1
        simp only [path] at h2
        rwa [div_mul_cancel₀ _ hpos'.ne'] at h2
      · have hr0 : r = 0 := by
          rw [← hzero, mul_zero, uIcc_self] at hr; exact hr
        have h2 := hin 1 ⟨one_pos, le_rfl⟩
        simp only [path] at h2
        simpa [hr0] using h2
    have hc0 : Tendsto (path p) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (B p)) := by
      have h1 : Continuous (path p) :=
        hθ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
      refine (h1.tendsto' 0 (B p) ?_).mono_left nhdsWithin_le_nhds
      simp [path, hθ.map_zero]
    have := left_nhdsWithin_Ioc_neBot (zero_lt_one (α := ℝ))
    exact tendsto_nhds_unique ((hφ.contMDiff.continuous.tendsto _).comp hc0)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => (hall u hu).symm))
  -- the differential of `Im φ` along the arcs
  set J : E3 → ℝ := fun p => I (B p)
  set H : E3 → ℝ := fun p => P.height (B p)
  have hsJ : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ContDiffOn ℝ ∞ (fun p => u (B p)) D :=
    fun hu => contMDiffOn_iff_contDiffOn.1
      (hu.comp_contMDiffOn (G.contMDiffOn_branchParam hθ z hR0 le_rfl hR))
  have hdJ : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ p ∈ D, ∀ w,
      fderiv ℝ (fun p => u (B p)) p w =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (B p) (mfderiv (𝓡 3) (𝓡 3) B p w) := fun {u} hu p hp w => by
    rw [← mfderiv_eq_fderiv, show (fun p => u (B p)) = u ∘ B from rfl,
      mfderiv_comp p ((hu _).mdifferentiableAt (by simp)) ((hsm p hp).mdifferentiableAt (by simp))]
    rfl
  have hplane : ∀ v ∈ Icc b a, ∀ x y, fderiv ℝ J (point 0 v 0) (point x y 0) = 0 := by
    have hint : ∀ v ∈ Ioo b a, ∀ x y, fderiv ℝ J (point 0 v 0) (point x y 0) = 0 := by
      intro v hv x y
      have hcur : Continuous fun t : ℝ => point (x * t) (v + y * t) 0 :=
        (contDiff_point (n := ∞) (by fun_prop) (by fun_prop) (by fun_prop)).continuous
      have hd : HasDerivAt (fun t : ℝ => point (x * t) (v + y * t) 0) (point x y 0) 0 := by
        have hpi : HasDerivAt (fun t => ![x * t, v + y * t, 0]) ![x, y, 0] 0 :=
          hasDerivAt_pi.2 fun i => by
            fin_cases i
            · simpa using (hasDerivAt_id (0 : ℝ)).const_mul x
            · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add v
            · exact hasDerivAt_const (0 : ℝ) 0
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), J (point (x * t) (v + y * t) 0) = 0 := by
        have h1 : ∀ᶠ p in 𝓝 (point 0 v 0), 0 < H p ∧ (p 2 = 0 → 0 ≤ H p → φ (B p) = 1) :=
          Filter.Eventually.and ((hhc.continuous.continuousAt.comp
            (hsm _ (hDax v)).continuousAt).preimage_mem_nhds (Ioi_mem_nhds (hpos v hv)))
            (hQ1 _ ⟨v, Ioo_subset_Icc_self hv, rfl⟩)
        filter_upwards [(hcur.tendsto' 0 (point 0 v 0) (by simp)).eventually h1] with t ⟨ht, ht1⟩
        simp [J, I, ht1 rfl ht.le]
      have hJd : DifferentiableAt ℝ J (point 0 v 0) :=
        ((hsJ hI).differentiableOn (by simp)).differentiableAt (hDo.mem_nhds (hDax v))
      exact ((hJd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht.symm)).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    intro v hv x y
    have hc : ContinuousOn (fun u => fderiv ℝ J (point 0 u 0) (point x y 0)) (Icc b a) := by
      have h1 : ContinuousOn (fun p => fderiv ℝ J p (point x y 0)) D :=
        ((hsJ hI).continuousOn_fderiv_of_isOpen hDo (by simp)).clm_apply continuousOn_const
      exact h1.comp hline.continuousOn fun u _ => hDax u
    have hab : b < a := hb.trans ha
    exact Set.EqOn.of_subset_closure (s := Ioo b a) (g := fun _ => (0 : ℝ))
      (fun u hu => hint u hu x y) hc continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge hv
  have hdw : ∀ v ∈ Icc b a, fderiv ℝ J (point 0 v 0) (point 0 0 1) ≠ 0 := by
    intro v hv h0
    have hsh : φ (B (point 0 v 0)) = 1 :=
      (hQ1 _ ⟨v, hv, rfl⟩).self_of_nhds rfl (hnn v hv)
    refine hφ.regular _ (hnn v hv) hsh (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨q, rfl⟩ : ∃ q : E3, mfderiv (𝓡 3) (𝓡 3) B (point 0 v 0) q = w :=
      (G.bijective_mfderiv_branchParam hθ z hR0 le_rfl hR v).1.2 w
    refine (hdJ hI _ (hDax v) q).symm.trans ?_
    have hq : q = point (q 0) (q 1) 0 + q 2 • point 0 0 1 := by
      ext i; fin_cases i <;> simp
    rw [show fderiv ℝ (fun p => I (B p)) (point 0 v 0) = fderiv ℝ J (point 0 v 0) from rfl, hq,
      map_add, map_smul, hplane v hv, h0, smul_zero, add_zero]
    rfl
  have hQ2 : ∀ p₀ ∈ K, ∀ᶠ p in 𝓝 p₀, 0 ≤ P.height (B p) → φ (B p) = 1 → p 2 = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    have hp₀ := hDax v
    have hpr : ContDiff ℝ ∞ fun p : E3 => point (p 0) (p 1) 0 :=
      contDiff_point ((contDiff_piLp 2).1 contDiff_id 0) ((contDiff_piLp 2).1 contDiff_id 1)
        contDiff_const
    by_cases hvi : v ∈ Ioo b a
    · -- inside the coordinates and the last function determine the point
      obtain ⟨Λ, hΛ⟩ : ∃ Λ : OpenPartialHomeomorph E3 E3,
          point 0 v 0 ∈ Λ.source ∧ ∀ p ∈ Λ.source, Λ p = point (p 0) (p 1) (J p) := by
        obtain ⟨Λ, h1, -, h2, -⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
          (J := 𝓡 3) (f := fun p : E3 => point (p 0) (p 1) (J p)) (p := point 0 v 0)
          hDo hp₀ (contMDiffOn_iff_contDiffOn.2 ((contDiffOn_piLp 2).2 fun i => by
            fin_cases i
            · exact ((contDiff_piLp 2).1 contDiff_id 0).contDiffOn
            · exact ((contDiff_piLp 2).1 contDiff_id 1).contDiffOn
            · exact hsJ hI)) (by
            simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
              comp_id, id_eq]
            refine bijective_fderiv_point (f := fun q => q 1)
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).differentiableAt
              (((hsJ hI).differentiableOn (by simp)).differentiableAt (hDo.mem_nhds hp₀))
              (hplane v hv) ?_ (hdw v hv)
            rw [show (fun q : E3 => q 1) = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1 from rfl,
              ContinuousLinearMap.fderiv]
            simp)
        exact ⟨Λ, h1, h2⟩
      have h1 : ∀ᶠ p in 𝓝 (point 0 v 0), p ∈ Λ.source ∧ point (p 0) (p 1) 0 ∈ Λ.source ∧
          0 < H (point (p 0) (p 1) 0) ∧
          (0 ≤ H (point (p 0) (p 1) 0) → φ (B (point (p 0) (p 1) 0)) = 1) := by
        have hpre : ∀ {Q : E3 → Prop}, (∀ᶠ p in 𝓝 (point 0 v 0), Q p) →
            ∀ᶠ p in 𝓝 (point 0 v 0), Q (point (p 0) (p 1) 0) := fun hQ =>
          (hpr.continuous.tendsto' (point 0 v 0) (point 0 v 0) (by simp)).eventually hQ
        refine Filter.Eventually.and (Λ.open_source.mem_nhds hΛ.1) (Filter.Eventually.and
          (hpre (Λ.open_source.mem_nhds hΛ.1)) (Filter.Eventually.and
              (hpre (Q := fun p => 0 < H p) ?_) ?_))
        · exact (hhc.continuous.continuousAt.comp (hsm _ hp₀).continuousAt).preimage_mem_nhds
            (Ioi_mem_nhds (hpos v hvi))
        · exact (hpre (hQ1 _ ⟨v, hv, rfl⟩)).mono fun p hp h => hp rfl h
      filter_upwards [h1] with p ⟨hp, hp', hH, hone⟩ hp0 hp1
      have he : Λ p = Λ (point (p 0) (p 1) 0) := by
        rw [hΛ.2 p hp, hΛ.2 _ hp']
        simp [J, I, hp1, hone hH.le]
      simpa using congrArg (fun q : E3 => q 2) (Λ.injOn hp hp' he)
    · -- at an end the first coordinate, the height and the last function do
      have hve : v = a ∨ v = b := by
        by_contra! hne
        exact hvi ⟨hv.1.lt_of_ne hne.2.symm, hv.2.lt_of_ne hne.1⟩
      obtain ⟨hH0, hs1, hsneg⟩ := hends v hve
      have hHv : v * fderiv ℝ H (point 0 v 0) (point 0 1 0) < 0 := by
        obtain ⟨c, -, hr⟩ := G.rate_rim
        have h1 : fderiv ℝ H (point 0 v 0) (point 0 (-v) 0) =
            rateAlong G.field P.height (B (point 0 v 0)) := by
          have h2 := G.mfderiv_branchParam_field hθ z hR0 le_rfl hR hp₀ rfl
          simp only [point_zero, point_one] at h2
          rw [hdJ hhc _ hp₀, h2]
          rfl
        rw [(hr _ hH0 hs1).2, show point 0 (-v) 0 = (-v) • point 0 1 0 by
          ext i; fin_cases i <;> simp, map_smul, smul_eq_mul] at h1
        nlinarith [mul_neg_of_pos_of_neg (hr _ hH0 hs1).1 hsneg]
      have hv0 : v ≠ 0 := fun e0 => by simp [e0] at hHv
      obtain ⟨Λ, hΛ⟩ : ∃ Λ : OpenPartialHomeomorph E3 E3,
          point 0 v 0 ∈ Λ.source ∧ ∀ p ∈ Λ.source, Λ p = point (p 0) (H p) (J p) := by
        obtain ⟨Λ, h1, -, h2, -⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
          (J := 𝓡 3) (f := fun p : E3 => point (p 0) (H p) (J p)) (p := point 0 v 0)
          hDo hp₀ (contMDiffOn_iff_contDiffOn.2 ((contDiffOn_piLp 2).2 fun i => by
            fin_cases i
            · exact ((contDiff_piLp 2).1 contDiff_id 0).contDiffOn
            · exact hsJ hhc
            · exact hsJ hI)) (by
            simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
              comp_id, id_eq]
            exact bijective_fderiv_point
              (((hsJ hhc).differentiableOn (by simp)).differentiableAt (hDo.mem_nhds hp₀))
              (((hsJ hI).differentiableOn (by simp)).differentiableAt (hDo.mem_nhds hp₀))
              (hplane v hv) (fun e0 => by simp [e0] at hHv) (hdw v hv))
        exact ⟨Λ, h1, h2⟩
      -- straddle the rim along the arc
      set W : Set E3 := Λ.source ∩ D ∩ {q | q 2 = 0 → 0 ≤ H q → φ (B q) = 1}
      have hW : W ∈ 𝓝 (point 0 v 0) := inter_mem (inter_mem (Λ.open_source.mem_nhds hΛ.1)
        (hDo.mem_nhds hp₀)) (hQ1 _ ⟨v, hv, rfl⟩)
      have hHd : HasDerivAt (fun t => H (point 0 t 0)) (fderiv ℝ H (point 0 v 0) (point 0 1 0))
          v := by
        have hpi : HasDerivAt (fun t => ![(0 : ℝ), t, 0]) ![0, 1, 0] v :=
          hasDerivAt_pi.2 fun i => by
            fin_cases i
            · exact hasDerivAt_const v 0
            · exact hasDerivAt_id v
            · exact hasDerivAt_const v 0
        exact ((((hsJ hhc).differentiableOn (by simp)).differentiableAt
          (hDo.mem_nhds hp₀)).hasFDerivAt).comp_hasDerivAt v
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt v hpi)
      set d := fderiv ℝ H (point 0 v 0) (point 0 1 0)
      have hd0 : d ≠ 0 := fun e0 => by simp [e0] at hHv
      have hsl : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ w ∈ Icc (-t) t, point 0 (v + w) 0 ∈ interior W) ∧
          H (point 0 (v + t) 0) * H (point 0 (v - t) 0) < 0 := by
        refine Filter.Eventually.and ?_ ?_
        · have h1 : ∀ᶠ w in 𝓝 (0 : ℝ), point 0 (v + w) 0 ∈ interior W :=
            ((hline.comp (continuous_const.add continuous_id)).tendsto' 0 (point 0 v 0)
              (by simp)).eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hW))
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht w hw
          exact hball (by
            rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hw.1, hw.2, ht.2])
        · have h2 := hHd.tendsto_slope_zero
          have hp' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[≠] 0) :=
            tendsto_id.mono_right (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)
          have hm' : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
              nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
                (neg_lt_zero.2 ht).ne⟩
          filter_upwards [((h2.comp hp').mul (h2.comp hm')).eventually
            (eventually_gt_nhds (mul_self_pos.2 hd0)), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
          have hz : H (point 0 v 0) = 0 := hH0
          simp only [comp_apply, hz, sub_zero, smul_eq_mul, ← sub_eq_add_neg] at ht
          rw [inv_neg] at ht
          have : 0 < t⁻¹ * t⁻¹ := by positivity
          nlinarith
      obtain ⟨η, ⟨hηW, hηsign⟩, hη⟩ := (hsl.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      replace hη : 0 < η := hη
      have hsmall : ∀ᶠ p in 𝓝 (point 0 v 0), p ∈ Λ.source ∧
          (∀ w ∈ Icc (-η) η, point (p 0) (v + w) 0 ∈ W) ∧
          (H p - H (point (p 0) (v + η) 0)) * (H p - H (point (p 0) (v - η) 0)) < 0 := by
        refine Filter.Eventually.and (Λ.open_source.mem_nhds hΛ.1) (Filter.Eventually.and ?_ ?_)
        · refine isCompact_Icc.eventually_forall_of_forall_eventually fun w hw => ?_
          have hc : Continuous fun q : E3 × ℝ => point (q.1 0) (v + q.2) 0 :=
            (contDiff_point (n := ∞) (((contDiff_piLp 2).1 contDiff_id 0).comp contDiff_fst)
              (contDiff_const.add contDiff_snd) contDiff_const).continuous
          exact hc.continuousAt.preimage_mem_nhds
            (mem_interior_iff_mem_nhds.1 (by simpa using hηW w hw))
        · have hcH : ∀ c : ℝ, point 0 c 0 ∈ D → ContinuousAt
              (fun p : E3 => H (point (p 0) c 0)) (point 0 v 0) := fun c hc => by
            have h1 : ContinuousAt H (point 0 c 0) :=
              ((hsJ hhc).continuousOn.continuousAt (hDo.mem_nhds hc))
            have h2 : Continuous fun p : E3 => point (p 0) c 0 :=
              (contDiff_point (n := ∞) ((contDiff_piLp 2).1 contDiff_id 0) contDiff_const
                contDiff_const).continuous
            exact ContinuousAt.comp' (by simpa using h1) h2.continuousAt
          have h0 : ContinuousAt H (point 0 v 0) :=
            ((hsJ hhc).continuousOn.continuousAt (hDo.mem_nhds hp₀))
          refine ((h0.sub (hcH _ (hDax _))).mul (h0.sub (hcH _ (hDax _)))).preimage_mem_nhds
            (Iio_mem_nhds ?_)
          simp only [Pi.sub_apply, Pi.mul_apply, point_zero]
          rw [show H (point 0 v 0) = 0 from hH0]
          linarith
      filter_upwards [hsmall] with p ⟨hpΛ, hpW, hpsign⟩ hp0 hp1
      -- a point of the plane at the same height
      obtain ⟨w, hw, hweq⟩ : ∃ w ∈ Icc (-η) η, H (point (p 0) (v + w) 0) = H p := by
        have hc : ContinuousOn (fun w => H (point (p 0) (v + w) 0)) (Icc (-η) η) := by
          refine (hsJ hhc).continuousOn.comp
            (contDiff_point (n := ∞) contDiff_const (contDiff_const.add contDiff_id)
              contDiff_const).continuous.continuousOn fun w hw => ?_
          exact (hpW w hw).1.2
        rcases lt_or_gt_of_ne (fun e0 => by
            rw [e0] at hpsign; simp at hpsign :
          H (point (p 0) (v + η) 0) ≠ H p) with h | h
        · have h' : H p < H (point (p 0) (v - η) 0) := by nlinarith
          obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' (by linarith) hc
            ⟨h.le, by simpa [← sub_eq_add_neg] using h'.le⟩
          exact ⟨w, hw, hw'⟩
        · have h' : H (point (p 0) (v - η) 0) < H p := by nlinarith
          obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc (by linarith) hc
            ⟨by simpa [← sub_eq_add_neg] using h'.le, h.le⟩
          exact ⟨w, hw, hw'⟩
      obtain ⟨⟨hqΛ, -⟩, hq1⟩ := hpW w hw
      have hone := hq1 rfl (show 0 ≤ H _ by rw [hweq]; exact hp0)
      have he : Λ p = Λ (point (p 0) (v + w) 0) := by
        rw [hΛ.2 p hpΛ, hΛ.2 _ hqΛ, hweq]
        simp [J, I, hp1, hone]
      simpa using congrArg (fun q : E3 => q 2) (Λ.injOn hpΛ hqΛ he)
  -- the chart
  obtain ⟨U, hUo, hKU, hUsub⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∩ T ∩
      {p | (p 2 = 0 → 0 ≤ P.height (B p) → φ (B p) = 1) ∧
        (0 ≤ P.height (B p) → φ (B p) = 1 → p 2 = 0)} ∩
      {p | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B p} := by
    have hev : D ∩ T ∩ {p | (p 2 = 0 → 0 ≤ P.height (B p) → φ (B p) = 1) ∧
        (0 ≤ P.height (B p) → φ (B p) = 1 → p 2 = 0)} ∩
        {p | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B p} ∈ 𝓝ˢ K := by
      refine inter_mem (inter_mem (inter_mem ?_ hT) ?_) ?_
      · exact hDo.mem_nhdsSet.2 (by rintro _ ⟨v, -, rfl⟩; exact hDax v)
      · exact eventually_nhdsSet_iff_forall.2 fun p hp => (hQ1 p hp).and (hQ2 p hp)
      · refine eventually_nhdsSet_iff_forall.2 ?_
        rintro _ ⟨v, -, rfl⟩
        obtain ⟨Ψ, hΨ, heq⟩ := hloc v
        filter_upwards [Ψ.open_source.mem_nhds hΨ] with q hq
        exact ⟨Ψ, hq, heq⟩
    obtain ⟨U, h1, h2, h3⟩ := mem_nhdsSet_iff_exists.1 hev
    exact ⟨U, h1, h2, h3⟩
  obtain ⟨Φ, hΦs, -, hΦeq, hΦ1, hΦ2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓡 3) (J := 𝓡 3) (n := ∞) hUo (hTinj.mono fun p hp => (hUsub hp).1.1.2)
    fun p hp => (hUsub hp).2
  refine ⟨a, b, Φ, ⟨ha, hb,
    Φ.symm.mem_maximalAtlas_of_contMDiffOn (by simpa using hΦ2) (by simpa using hΦ1),
    fun v hv => hΦs ▸ hKU ⟨v, hv, rfl⟩, hΦeq ▸ hB0, hΦeq ▸ hpos, hΦeq ▸ hends,
    fun p hp h0 => ?_, fun p hp h2 => ?_, ?_, ?_⟩⟩
  · rw [hΦs] at hp
    rw [hΦeq] at h0 ⊢
    exact ⟨(hUsub hp).1.2.2 h0, fun h2 => (hUsub hp).1.2.1 h2 h0⟩
  · rw [hΦs] at hp
    rw [hΦeq]
    exact G.mfderiv_branchParam_field hθ z hR0 le_rfl hR (hUsub hp).1.1.1 h2
  · rw [hΦeq]
    have h0K : point 0 0 0 ∈ K := ⟨0, ⟨hb.le, ha.le⟩, rfl⟩
    refine G.eventually_im_sign hθ z hR0 hR hB0 ?_
    filter_upwards [hQ1 _ h0K, hQ2 _ h0K,
      (hhc.continuous.continuousAt.comp (hsm _ (hDax 0)).continuousAt).preimage_mem_nhds
        (Ioi_mem_nhds (hpos 0 ⟨hb, ha⟩))] with p h1 h2 h3
    exact ⟨h2 (le_of_lt h3), fun h => h1 h (le_of_lt h3)⟩
  · obtain ⟨Bs, hBs, horient⟩ := G.chart_positive z
    refine ⟨Bs, fun k => ?_, horient⟩
    have h0U : point 0 0 0 ∈ Φ.source := hΦs ▸ hKU ⟨0, ⟨hb.le, ha.le⟩, rfl⟩
    have hΦm : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hΦ1.mdifferentiableOn (by simp), hΦ2.mdifferentiableOn (by simp)⟩
    have hde : mfderiv (𝓡 3) (𝓡 3) Φ (point 0 0 0) = mfderiv (𝓡 3) (𝓡 3) e.symm 0 := by
      rw [hΦeq]; exact (G.bijective_mfderiv_branchParam hθ z hR0 le_rfl hR 0).2
    set w : E3 := EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)
    have h1 := DFunLike.congr_fun
      ((G.mdifferentiable_saddleChart z).symm_comp_deriv (G.chart_mem z).2.1) (Bs k)
    rw [(G.chart_mem z).2.2] at h1
    have h2 : mfderiv (𝓡 3) (𝓡 3) Φ (point 0 0 0) w = Bs k := by
      rw [hde]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) e.symm 0) (hBs k).symm).trans h1
    have h3 := DFunLike.congr_fun (hΦm.symm_comp_deriv h0U) w
    rw [show Φ (point 0 0 0) = G.saddle z from hΦeq ▸ hB0] at h3
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) Φ.symm (G.saddle z)) h2.symm).trans h3

end Canon.Sutured.SheetFlow
