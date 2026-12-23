/-
Almost complex structures of a convergent sequence in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence

/-!
# Almost complex structures in coordinates

A sequence of tamed almost complex structures that tends to `X` is read in coordinates in which `X`
is nearly the standard structure.

## Main definition

* `EmbeddedContact.boxStructure X Φ`: the structure `X` in the coordinates `Φ`.

## Main results

* `EmbeddedContact.IsBox.isBox_boxStructure`: coordinates for one structure are coordinates for all.
* `EmbeddedContact.IsBox.exists_isNearlyStandard`: the structures of a convergent sequence converge
  in coordinates, with one Lipschitz constant.
-/

open scoped Manifold ContDiff Topology
open Complex Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The structure `X` in the coordinates `Φ`. -/
def boxStructure (X : M → ℝ × Space →L[ℝ] ℝ × Space) (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (boxDeriv Φ p).inverse.comp ((X (Φ p).2).comp (boxDeriv Φ p))

variable {X Y : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The differential of coordinates is invertible. -/
theorem IsBox.exists_equiv (h : IsBox X W Φ J) (hp : p ∈ W) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space, (L : ℂ × ℂ →L[ℝ] ℝ × Space) = boxDeriv Φ p := by
  have h1 := h.injective_boxDeriv p hp
  exact ⟨(LinearEquiv.ofBijective (boxDeriv Φ p).toLinearMap ⟨h1,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      h1⟩).toContinuousLinearEquiv, by ext <;> rfl⟩

theorem IsBox.boxDeriv_boxStructure (h : IsBox X W Φ J) (hp : p ∈ W) (u : ℂ × ℂ) :
    boxDeriv Φ p (boxStructure Y Φ p u) = Y (Φ p).2 (boxDeriv Φ p u) := by
  obtain ⟨L, hL⟩ := h.exists_equiv hp
  simp only [boxStructure, ← hL, ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

theorem IsBox.boxStructure_eq (h : IsBox X W Φ J) (hp : p ∈ W) : boxStructure X Φ p = J p :=
  ContinuousLinearMap.ext fun u => h.injective_boxDeriv p hp
    ((h.boxDeriv_boxStructure hp u).trans (h.boxDeriv_apply p hp u).symm)

variable [IsManifold (𝓡 3) ∞ M]

/-- The coordinates `Φ` read in the chart at the image of `p`. -/
def boxChart (Φ : ℂ × ℂ → ℝ × M) (p q : ℂ × ℂ) : ℝ × Space :=
  ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)

/-- The structure in the coordinates from the structure in a chart. -/
def chartBoxStructure (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ)
    (q : (ℂ × ℂ) × (ℝ × Space →L[ℝ] ℝ × Space)) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (fderiv ℝ (boxChart Φ p) q.1).inverse.comp (q.2.comp (fderiv ℝ (boxChart Φ p) q.1))

private theorem chartStructure_lineChange {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (w : ℝ × Space) : chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v))
    (DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source x) hx) w)

theorem IsBox.eventually_boxStructure_eq (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W) :
    ∀ᶠ q in 𝓝 p, ∀ Y : M → ℝ × Space →L[ℝ] ℝ × Space, boxStructure Y Φ q =
      chartBoxStructure Φ p (q, chartStructure Y (Φ p).2 (boxChart Φ p q).2) := by
  obtain ⟨h1, h2⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
  obtain ⟨L, hL⟩ := h.exists_equiv hp
  have h3 := (h1.fderiv_right (m := ∞) (by simp)).continuousAt
  rw [ContinuousAt, h2.fderiv, ← hL] at h3
  filter_upwards [h3.eventually L.nhds, hW.mem_nhds hp, (h.contMDiffOn.contMDiffAt
    (hW.mem_nhds hp)).snd.continuousAt (extChartAt_source_mem_nhds (I := 𝓡 3) (Φ p).2)] with
    q ⟨A, hA⟩ hq hqs Y
  have h4 := fderiv_extChartAt_eq ((h.contMDiffOn.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt
    (by simp)) hqs
  have h5 (v : ℂ × ℂ) : A v = lineChange (Φ q).2 (Φ p).2 (Φ q).2 (boxDeriv Φ q v) :=
    DFunLike.congr_fun (hA.trans h4) v
  refine ContinuousLinearMap.ext fun u => ?_
  have h6 : A (boxStructure Y Φ q u) =
      chartStructure Y (Φ p).2 (boxChart Φ p q).2 (A u) := by
    rw [h5, h5, h.boxDeriv_boxStructure hq]
    exact (chartStructure_lineChange hqs _).symm
  have h7 : fderiv ℝ (boxChart Φ p) q = A := hA.symm
  simp only [chartBoxStructure, h7, ContinuousLinearMap.inverse_equiv]
  exact (A.symm_apply_apply _).symm.trans (congrArg A.symm h6)

theorem IsBox.contDiffAt_chartBoxStructure (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W)
    (S : ℝ × Space →L[ℝ] ℝ × Space) : ContDiffAt ℝ ∞ (chartBoxStructure Φ p) (p, S) := by
  obtain ⟨h1, h2⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
  obtain ⟨L, hL⟩ := h.exists_equiv hp
  have h3 : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × (ℝ × Space →L[ℝ] ℝ × Space) =>
      fderiv ℝ (boxChart Φ p) q.1) (p, S) :=
    (h1.fderiv_right (m := ∞) (by simp)).comp (p, S) contDiffAt_fst
  have h4 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ (boxChart Φ p) p) := by
    rw [show fderiv ℝ (boxChart Φ p) p = L from h2.fderiv.trans hL.symm]
    exact contDiffAt_map_inverse L
  exact (h4.comp (p, S) h3).clm_comp (contDiffAt_snd.clm_comp h3)

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}

theorem IsBox.exists_mem_nhds_lipschitzOnWith (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W)
    (hX : IsInvariantStructure X) (hlim : TendstoStructure α X α' X') : ∃ V ∈ 𝓝 p,
      TendstoUniformlyOn (fun n => boxStructure (X' n) Φ) J atTop V ∧
        ∃ C, ∀ᶠ n in atTop, LipschitzOnWith C (boxStructure (X' n) Φ) V := by
  set x₀ := (Φ p).2 with hx₀
  let b (q : ℂ × ℂ) : Space := extChartAt (𝓡 3) x₀ (Φ q).2
  have hbp : b p ∈ (extChartAt (𝓡 3) x₀).target := mem_extChartAt_target x₀
  have hT := (isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds hbp
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 hT
  obtain ⟨h1, -⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
  obtain ⟨C₁, N, hN, h2⟩ := ((h.contDiffAt_chartBoxStructure hW hp
    (chartStructure X x₀ (b p))).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨C₂, V₂, hV₂, h3⟩ := (h1.snd.of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨C₃, h4⟩ := hlim.exists_lipschitzOnWith x₀ _ (isCompact_closedBall (b p) r) hrT
  rw [nhds_prod_eq] at hN
  obtain ⟨U₁, hU₁, U₂, hU₂, h5⟩ := mem_prod_iff.1 hN
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU₂
  have h6 : TendstoUniformlyOn (fun n => chartStructure (X' n) x₀) (chartStructure X x₀) atTop
      (closedBall (b p) r) := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall _ _)).1 ((hlim.tendsto_structure x₀).mono hrT)
  have h7 : ContinuousAt (chartStructure X x₀) (b p) :=
    (hX.contDiffOn x₀).continuousOn.continuousAt hT
  have h8 : ContinuousAt b p := h1.continuousAt.snd
  let V : Set (ℂ × ℂ) := {q | q ∈ W ∧ q ∈ U₁ ∧ q ∈ V₂ ∧ b q ∈ closedBall (b p) r ∧
    dist (chartStructure X x₀ (b q)) (chartStructure X x₀ (b p)) < ε / 2 ∧
    ∀ Y, boxStructure Y Φ q = chartBoxStructure Φ p (q, chartStructure Y x₀ (b q))}
  have hV : V ∈ 𝓝 p := by
    filter_upwards [hW.mem_nhds hp, hU₁, hV₂, h8.eventually (closedBall_mem_nhds _ hr),
      (h7.comp h8).eventually (ball_mem_nhds _ (half_pos hε)), h.eventually_boxStructure_eq hW hp]
      with q q1 q2 q3 q4 q5 q6 using ⟨q1, q2, q3, q4, q5, q6⟩
  have h9 : ∀ᶠ n in atTop, ∀ q ∈ V, (q, chartStructure (X' n) x₀ (b q)) ∈ N := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h6 _ (half_pos hε)] with n hn q hq
    refine h5 ⟨hq.2.1, hεU ((dist_triangle_left _ _ (chartStructure X x₀ (b q))).trans_lt ?_)⟩
    linarith [hn _ hq.2.2.2.1, hq.2.2.2.2.1]
  refine ⟨V, hV, Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_, C₁ * max 1 (C₃ * C₂), ?_⟩
  · filter_upwards [h9, Metric.tendstoUniformlyOn_iff.1 h6 _ (div_pos hδ (C₁.coe_nonneg.trans_lt
      (lt_add_one _)))] with n hn hn' q hq
    have h10 : (q, chartStructure X x₀ (b q)) ∈ N :=
      h5 ⟨hq.2.1, hεU (hq.2.2.2.2.1.trans (half_lt_self hε))⟩
    rw [← h.boxStructure_eq hq.1, hq.2.2.2.2.2, hq.2.2.2.2.2]
    refine (h2.dist_le_mul _ h10 _ (hn q hq)).trans_lt ?_
    have h11 := hn' _ hq.2.2.2.1
    rw [lt_div_iff₀ (C₁.coe_nonneg.trans_lt (lt_add_one _))] at h11
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    nlinarith [dist_nonneg (x := chartStructure X x₀ (b q)) (y := chartStructure (X' n) x₀ (b q))]
  · filter_upwards [h9] with n hn q hq q' hq'
    rw [hq.2.2.2.2.2, hq'.2.2.2.2.2]
    exact (h2.comp (LipschitzWith.id.lipschitzOnWith.prodMk ((h4 n).comp
      (h3.mono fun q (hq : q ∈ V) => hq.2.2.1) fun q hq => hq.2.2.2.1)) hn) hq hq'

theorem IsBox.isBox_boxStructure (h : IsBox X W Φ J) (hW : IsOpen W) (hY : IsInvariantStructure Y) :
    IsBox Y W Φ (boxStructure Y Φ) where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  injective_boxDeriv := h.injective_boxDeriv
  boxDeriv_apply p hp := h.boxDeriv_boxStructure hp
  contDiffOn p hp := by
    obtain ⟨h1, -⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
    have h2 : ContDiffAt ℝ ∞ (chartStructure Y (Φ p).2) (boxChart Φ p p).2 :=
      (hY.contDiffOn _).contDiffAt ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))
    refine (((h.contDiffAt_chartBoxStructure hW hp _).comp p (contDiffAt_id.prodMk
      (h2.comp p h1.snd))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [h.eventually_boxStructure_eq hW hp] with q hq using hq Y

/-- **The structures in coordinates** converge and have one Lipschitz constant. -/
theorem IsBox.exists_isNearlyStandard (h : IsBox X (ball 0 3) Φ J) (hX : IsInvariantStructure X)
    (hX' : ∀ n, IsInvariantStructure (X' n)) (hlim : TendstoStructure α X α' X')
    (hJ : ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9) :
    TendstoUniformlyOn (fun n => boxStructure (X' n) Φ) J atTop (ball 0 2) ∧
      ∃ K, ∀ᶠ n in atTop, IsNearlyStandard (boxStructure (X' n) Φ) K (ball 0 2) := by
  have h0 : closedBall (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have h1 : TendstoUniformlyOn (fun n => boxStructure (X' n) Φ) J atTop (closedBall 0 2) := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).1 fun u hu p hp => ?_
    obtain ⟨V, hV, h1, -⟩ := h.exists_mem_nhds_lipschitzOnWith isOpen_ball (h0 hp) hX hlim
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h1 u hu⟩
  have h2 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ᶠ n in atTop, ∀ q ∈ closedBall (0 : ℂ × ℂ) 2, ∀ q',
      dist q q' < δ →
        dist (boxStructure (X' n) Φ q) (boxStructure (X' n) Φ q') ≤ C * dist q q' := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) 2).induction_on ⟨0, 1, le_rfl, one_pos, by simp⟩
      ?_ ?_ ?_
    · rintro s t hst ⟨C, δ, hC, hδ, h2⟩
      exact ⟨C, δ, hC, hδ, h2.mono fun n hn q hq => hn q (hst hq)⟩
    · rintro s t ⟨C, δ, hC, hδ, h2⟩ ⟨C', δ', hC', hδ', h2'⟩
      refine ⟨C + C', min δ δ', by positivity, lt_min hδ hδ', ?_⟩
      filter_upwards [h2, h2'] with n hn hn' q hq q' hqq
      rcases hq with hq | hq
      · refine (hn q hq q' (hqq.trans_le (min_le_left _ _))).trans ?_
        gcongr
        linarith
      · refine (hn' q hq q' (hqq.trans_le (min_le_right _ _))).trans ?_
        gcongr
        linarith
    · intro p hp
      obtain ⟨V, hV, -, C, h2⟩ := h.exists_mem_nhds_lipschitzOnWith isOpen_ball (h0 hp) hX hlim
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
      refine ⟨ball p (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)), C, r / 2,
        C.coe_nonneg, half_pos hr, ?_⟩
      filter_upwards [h2] with n hn q hq q' hqq
      refine hn.dist_le_mul _ (hrV (ball_subset_ball (by linarith) hq)) _ (hrV ?_)
      rw [mem_ball] at hq ⊢
      linarith [dist_triangle_left q' p q]
  obtain ⟨C, δ, hC, hδ, h2⟩ := h2
  refine ⟨h1.mono ball_subset_closedBall, C + 1 / δ, ?_⟩
  filter_upwards [h2, Metric.tendstoUniformlyOn_iff.1 h1 (1 / 72) (by norm_num)] with n hn hn'
  have h3 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x : ℂ × ℂ) :
      ‖boxStructure (X' n) Φ p x - I • x‖ ≤ ‖x‖ / 8 := by
    have h4 := hJ p (h0 (ball_subset_closedBall hp)) x
    have h5 := hn' p (ball_subset_closedBall hp)
    rw [dist_comm, dist_eq_norm] at h5
    have h6 := (boxStructure (X' n) Φ p - J p).le_of_opNorm_le h5.le x
    have h7 := norm_add_le ((boxStructure (X' n) Φ p - J p) x) (J p x - I • x)
    rw [sub_apply] at h6 h7
    rw [sub_add_sub_cancel] at h7
    linarith
  refine ⟨fun p hp x => ?_, h3, fun p q hp hq => ?_⟩
  · have hp' := h0 (ball_subset_closedBall hp)
    refine h.injective_boxDeriv p hp' ?_
    rw [h.boxDeriv_boxStructure hp', h.boxDeriv_boxStructure hp', (hX' n).apply_apply, map_neg]
  · rcases lt_or_ge (dist p q) δ with h4 | h4
    · have h5 := hn p (ball_subset_closedBall hp) q h4
      rw [dist_eq_norm, dist_eq_norm] at h5
      exact h5.trans (by gcongr; simp [hδ.le])
    · refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_).trans
        (?_ : 1 ≤ (C + 1 / δ) * ‖p - q‖)
      · rw [sub_apply, ← sub_sub_sub_cancel_right _ _ (I • x)]
        linarith [norm_sub_le (boxStructure (X' n) Φ p x - I • x)
          (boxStructure (X' n) Φ q x - I • x), h3 p hp x, h3 q hq x, norm_nonneg x]
      · rw [dist_eq_norm] at h4
        have h5 := (one_le_div hδ).2 h4
        rw [add_mul, one_div_mul_eq_div]
        nlinarith [norm_nonneg (p - q)]

end EmbeddedContact
