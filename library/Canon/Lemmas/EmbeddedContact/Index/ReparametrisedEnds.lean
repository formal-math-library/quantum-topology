/-
The ends of a punctured surface do not depend on its parametrisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic

/-!
# Ends of reparametrised surfaces

A biholomorphic map `φ` of two closed surfaces sends the small circles round a puncture to curves
that are nearly circles: in polar coordinates the angle changes by a constant, up to an error that
tends to zero with the radius.  The constant moves the starting point on the orbit, and the error
is harmless, since points that are uniformly near a closed path stay near it when the time is
changed a little.

## Main results

* `EmbeddedContact.exists_polar`: small circles in polar coordinates round their image.
* `EmbeddedContact.IsReparametrisation.isEnd`: an end of a surface is one of the reparametrised
  surface.
* `EmbeddedContact.IsReparametrisation.hasEnds`: so both have the same orbit sets at their ends.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Points uniformly near a closed path are uniformly near it after a small shift of the time. -/
theorem exists_mem_nhdsSet_diagonal {M : Type*} [TopologicalSpace M] [T2Space M] {γ : ℝ → M}
    (hγ : Continuous γ) {T : ℝ} (hT : 0 < T) (hp : Periodic γ T) {W : Set (M × M)}
    (hW : W ∈ 𝓝ˢ (diagonal M)) : ∃ W' ∈ 𝓝ˢ (diagonal M), ∃ δ > 0, ∀ x s s',
      |s' - s| < δ → (x, γ s) ∈ W' → (x, γ s') ∈ W := by
  let P (a : (M × M) × ℝ) (θ : ℝ) : Prop := γ θ = a.1.2 → (a.1.1, γ (θ + a.2)) ∈ W
  have hP (a : (M × M) × ℝ) : Periodic (P a) T := fun θ => by
    simp only [P, hp θ, add_right_comm θ T, hp (θ + a.2)]
  have hN (y : M) : ∀ᶠ a in 𝓝 ((y, y), (0 : ℝ)), ∀ θ, P a θ := by
    have h1 : ∀ θ ∈ Icc (0 : ℝ) T, ∀ᶠ z : ((M × M) × ℝ) × ℝ in 𝓝 (((y, y), 0), θ),
        P z.1 z.2 := fun θ _ => by
      have h2 : ContinuousAt (fun z : ((M × M) × ℝ) × ℝ => (γ z.2, z.1.1.2)) (((y, y), 0), θ) := by
        fun_prop
      by_cases h : γ θ = y
      · have h3 : ContinuousAt (fun z : ((M × M) × ℝ) × ℝ => (z.1.1.1, γ (z.2 + z.1.2)))
            (((y, y), 0), θ) := by fun_prop
        have h4 : W ∈ 𝓝 (y, γ (θ + 0)) := by
          rw [add_zero, h]
          exact mem_nhdsSet_iff_forall.1 hW _ rfl
        exact (h3.eventually h4).mono fun z hz _ => hz
      · exact (h2.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono fun z hz h5 =>
          absurd h5 hz
    filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually h1] with a ha θ
    obtain ⟨s, hs, h2⟩ := (hP a).exists_mem_Ico₀ hT θ
    exact h2 ▸ ha s (Ico_subset_Icc_self hs)
  have hC : IsCompact (range γ) := by
    rw [← hp.image_Icc hT 0]
    exact isCompact_Icc.image hγ
  have hK : IsCompact ((fun y => (y, y)) '' range γ) := hC.image (by fun_prop)
  have h1 : {a : (M × M) × ℝ | ∀ θ, P a θ} ∈
      𝓝ˢ (((fun y => (y, y)) '' range γ) ×ˢ ({0} : Set ℝ)) := mem_nhdsSet_iff_forall.2 (by
    rintro ⟨_, _⟩ ⟨⟨y, -, rfl⟩, rfl⟩
    exact hN y)
  rw [hK.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at h1
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 h1
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨U ∪ {p | p.2 ∉ range γ}, mem_nhdsSet_iff_forall.2 ?_, δ, hδ, fun x s s' hs hx => ?_⟩
  · rintro ⟨y, _⟩ (rfl : y = _)
    by_cases hy : y ∈ range γ
    · exact mem_of_superset (mem_nhdsSet_iff_forall.1 hU _ ⟨y, hy, rfl⟩) subset_union_left
    · exact mem_of_superset ((hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy)
        subset_union_right
  · have h2 := hUV (mk_mem_prod (hx.resolve_right (not_not_intro (mem_range_self s)))
      (hδV (by simpa [Real.dist_eq] using hs))) s rfl
    rwa [add_sub_cancel] at h2

/-- The small circles round a point, in polar coordinates. -/
theorem tendsto_circle (c : ℂ) (σ : ℤˣ) :
    Tendsto (fun q : ℝ × ℝ => c + q.1 *
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))
      (𝓝[>] 0 ×ˢ ⊤) (𝓝[≠] c) := by
  have hr : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] 0 ×ˢ (⊤ : Filter ℝ)) (𝓝[>] 0) := tendsto_fst
  obtain ⟨h0, h1⟩ := tendsto_nhdsWithin_iff.1 hr
  have h2 (q : ℝ × ℝ) : ‖(q.1 : ℂ) *
      Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I)‖ = |q.1| := by
    have h2 : (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I) =
        ((-(σ : ℤ) * (2 * Real.pi * q.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h3 := h0.abs
    rw [abs_zero] at h3
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 (h3.congr fun q => (h2 q).symm)).const_add c
  · filter_upwards [h1] with q hq h3
    exact (ne_of_gt hq) (abs_eq_zero.1 ((h2 q).symm.trans (norm_eq_zero.2 (add_eq_left.1 h3))))

/-- A small circle round `c`, in polar coordinates round its image under a holomorphic map: the
angle changes by a constant, up to an error that tends to zero with the radius. -/
theorem exists_polar {G : ℂ → ℂ} {c a : ℂ} (ha : a ≠ 0) (hG : HasDerivAt G a c) (σ : ℤˣ) :
    ∃ (R Θ : ℝ × ℝ → ℝ) (d : ℝ), Tendsto R (𝓝[>] 0 ×ˢ ⊤) (𝓝[>] 0) ∧
      Tendsto (fun q => Θ q - q.2) (𝓝[>] 0 ×ˢ ⊤) (𝓝 d) ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ ⊤,
        G (c + q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I)) =
          G c + R q * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * Θ q : ℝ) * Complex.I) := by
  let w (q : ℝ × ℝ) : ℂ :=
    q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I)
  have hr : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] 0 ×ˢ (⊤ : Filter ℝ)) (𝓝[>] 0) := tendsto_fst
  obtain ⟨hr₀, hr₁⟩ := tendsto_nhdsWithin_iff.1 hr
  have hw : Tendsto w (𝓝[>] 0 ×ˢ ⊤) (𝓝[≠] 0) := by
    simpa only [zero_add] using tendsto_circle 0 σ
  let κ (z : ℂ) : ℂ := (G (c + z) - G c) / z / a
  have hκ : Tendsto (fun q => κ (w q)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 1) := by
    have h1 := (hG.tendsto_slope_zero.div_const a).comp hw
    rw [div_self ha] at h1
    exact h1.congr fun q => by simp [κ, div_eq_inv_mul]
  have hκ₀ : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ ⊤, κ (w q) ≠ 0 := hκ.eventually_ne one_ne_zero
  refine ⟨fun q => ‖a‖ * ‖κ (w q)‖ * q.1,
    fun q => q.2 - (σ : ℤ) * (a.arg + (κ (w q)).arg) / (2 * Real.pi),
    -((σ : ℤ) * a.arg / (2 * Real.pi)), tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using (hκ.norm.const_mul ‖a‖).mul hr₀
  · filter_upwards [hκ₀, hr₁] with q h1 h2
    exact mul_pos (mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 h1)) h2
  · have h1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hκ
    rw [Complex.arg_one] at h1
    have h2 := (((h1.const_add a.arg).const_mul ((σ : ℤ) : ℝ)).div_const (2 * Real.pi)).neg
    rw [add_zero] at h2
    exact h2.congr fun q => by simp [Function.comp]
  · filter_upwards [hw.eventually self_mem_nhdsWithin] with q h1
    have h2 : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have h3 : G (c + w q) = G c + a * κ (w q) * w q := by
      have h4 : w q ≠ 0 := h1
      simp only [κ]
      field_simp
      ring
    refine h3.trans (congrArg (G c + ·) ?_)
    have h5 : (-((σ : ℤ) : ℂ) * (2 * Real.pi * (q.2 - (σ : ℤ) * (a.arg + (κ (w q)).arg) /
        (2 * Real.pi)) : ℝ) * Complex.I) = a.arg * Complex.I + (κ (w q)).arg * Complex.I +
          -((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I := by
      have h6 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      linear_combination (a.arg + (κ (w q)).arg : ℂ) * h2
    rw [h5, Complex.exp_add, Complex.exp_add]
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I a]
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I (κ (w q))]
    simp only [w]
    push_cast
    ring

section Surfaces

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D']

/-- The derivative of a holomorphic map of surfaces is the product with a number. -/
theorem exists_hasMFDerivAt_smul {f : D → D'} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (z : D) :
    ∃ c : ℂ, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f z (c • ContinuousLinearMap.id ℂ ℂ) := by
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f z
  refine ⟨L 1, ((hf z).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext fun e : ℂ => ?_)⟩
  exact (congrArg L (mul_one e).symm).trans ((L.map_smul e 1).trans (mul_comm e (L 1)))

/-- The derivative of a biholomorphic map is the product with a number other than zero, and that
of the inverse is the product with the inverse number. -/
theorem exists_hasMFDerivAt_symm {φ : D ≃ₜ D'} (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ)
    (h' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.symm) (w : D') : ∃ c : ℂ, c ≠ 0 ∧
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ.symm w (c • ContinuousLinearMap.id ℂ ℂ) ∧
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm w) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ) := by
  obtain ⟨c, hc⟩ := exists_hasMFDerivAt_smul h' w
  obtain ⟨d, hd⟩ := exists_hasMFDerivAt_smul h (φ.symm w)
  have h1 := hd.comp w hc
  rw [show φ ∘ φ.symm = id from funext φ.apply_symm_apply] at h1
  have h2 : d * (c * 1) = 1 :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 (hasMFDerivAt_id w)) (1 : ℂ)
  rw [mul_one] at h2
  exact ⟨c, right_ne_zero_of_mul_eq_one h2, hc, eq_inv_of_mul_eq_one_left h2 ▸ hd⟩

end Surfaces

variable {M : Type*} {u u' : Parametrisation M} {φ : u.Domain ≃ₜ u'.Domain}

namespace IsReparametrisation

variable (h : IsReparametrisation u u' φ)
include h

theorem apply_mem_interior_iff (z : u.Domain) : φ z ∈ u'.interior ↔ z ∈ u.interior :=
  (h.mem_punctures_iff z).not

theorem mem_interior_iff (w : u'.Domain) : φ.symm w ∈ u.interior ↔ w ∈ u'.interior := by
  rw [← h.apply_mem_interior_iff, φ.apply_symm_apply]

theorem map_eq_symm {w : u'.Domain} (hw : w ∈ u'.interior) : u'.map w = u.map (φ.symm w) := by
  rw [← h.map_eq _ ((h.mem_interior_iff w).2 hw), φ.apply_symm_apply]

theorem map_eventuallyEq {w : u'.Domain} (hw : w ∈ u'.interior) :
    u'.map =ᶠ[𝓝 w] u.map ∘ φ.symm := by
  have : T1Space u'.Domain := ChartedSpace.t1Space ℂ _
  filter_upwards [u'.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hw] with w' hw'
  exact h.map_eq_symm hw'

/-- The small circles round a point, in the other parametrisation. -/
theorem exists_endPoint (w : u'.Domain) (σ : ℤˣ) :
    ∃ (R Θ : ℝ × ℝ → ℝ) (d : ℝ), Tendsto R (𝓝[>] 0 ×ˢ ⊤) (𝓝[>] 0) ∧
      Tendsto (fun q => Θ q - q.2) (𝓝[>] 0 ×ˢ ⊤) (𝓝 d) ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ ⊤,
        u'.map (u'.endPoint w σ q) = u.map (u.endPoint (φ.symm w) σ (R q, Θ q)) := by
  have : T1Space u'.Domain := ChartedSpace.t1Space ℂ _
  obtain ⟨a, ha, h1, -⟩ := exists_hasMFDerivAt_symm h.contMDiff h.contMDiff_symm w
  let G (ζ : ℂ) : ℂ := chartAt ℂ (φ.symm w) (φ.symm ((chartAt ℂ w).symm ζ))
  have hG : HasDerivAt G a (chartAt ℂ w w) := by
    have h2 : HasFDerivAt G (a • ContinuousLinearMap.id ℂ ℂ) (chartAt ℂ w w) :=
      h1.2.hasFDerivAt (by simp)
    simpa using h2.hasDerivAt
  obtain ⟨R, Θ, d, hR, hΘ, hG'⟩ := exists_polar ha hG σ
  refine ⟨R, Θ, d, hR, hΘ, ?_⟩
  have h2 : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ w w), (chartAt ℂ w).symm ζ ∈ u'.interior ∧
      φ.symm ((chartAt ℂ w).symm ζ) ∈ (chartAt ℂ (φ.symm w)).source := by
    have h3 : Tendsto (chartAt ℂ w).symm (𝓝 (chartAt ℂ w w)) (𝓝 w) := by
      have h3 := (chartAt ℂ w).continuousAt_symm (mem_chart_target ℂ w)
      rwa [ContinuousAt, (chartAt ℂ w).left_inv (mem_chart_source ℂ w)] at h3
    have h4 : ((u'.punctures : Set u'.Domain) \ {w})ᶜ ∈ 𝓝 w :=
      (u'.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl
    have h5 := φ.symm.continuous.continuousAt.eventually
      ((chartAt ℂ (φ.symm w)).open_source.mem_nhds (mem_chart_source ℂ (φ.symm w)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h3.eventually h5),
      mem_nhdsWithin_of_mem_nhds (h3.eventually h4), mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ w).open_target.mem_nhds (mem_chart_target ℂ w))] with ζ h6 h7 h8 h9
    refine ⟨fun h10 => h8 ⟨h10, fun h11 => h6 ?_⟩, h7⟩
    exact ((chartAt ℂ w).right_inv h9).symm.trans (congrArg (chartAt ℂ w) h11)
  filter_upwards [hG', (tendsto_circle (chartAt ℂ w w) σ).eventually h2] with q hq ⟨h3, h4⟩
  refine (h.map_eq_symm h3).trans (congrArg u.map ?_)
  have h5 := congrArg (chartAt ℂ (φ.symm w)).symm hq
  rw [(chartAt ℂ (φ.symm w)).left_inv h4] at h5
  refine h5.trans ?_
  simp only [G, (chartAt ℂ w).left_inv (mem_chart_source ℂ w)]
  rfl

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- An end of a surface is an end of the reparametrised surface. -/
theorem isEnd {w : u'.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    (he : u.IsEnd α (φ.symm w) σ C m) : u'.IsEnd α w σ C m := by
  obtain ⟨hm, γ, T, c, hγ, hC, h1, h2⟩ := he
  obtain ⟨R, Θ, d, hR, hΘ, h3⟩ := h.exists_endPoint w σ
  refine ⟨hm, γ, T, c + m * T * d, hγ, hC, ?_, fun W hW => ?_⟩
  · refine (h1.comp (hR.prodMk (tendsto_top (f := Θ)))).congr' ?_
    filter_upwards [h3] with q hq
    rw [hq]
    rfl
  · obtain ⟨W', hW', δ, hδ, h4⟩ :=
      exists_mem_nhdsSet_diagonal hγ.2.1.1.continuous hγ.1 hγ.2.2.1 hW
    have h5 : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter ℝ), |c + m * T * d + m * T * q.2 -
        (c + m * T * Θ q)| < δ := by
      have h6 := ((hΘ.const_sub d).const_mul (m * T)).abs
      rw [sub_self, mul_zero, abs_zero] at h6
      filter_upwards [h6.eventually (gt_mem_nhds hδ)] with q hq
      rwa [show c + m * T * d + m * T * q.2 - (c + m * T * Θ q) =
        m * T * (d - (Θ q - q.2)) by ring]
    have h6 : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter ℝ), ((u'.map (u'.endPoint w σ q)).2,
        γ (c + m * T * d + m * T * q.2)) ∈ W := by
      filter_upwards [h3, h5, hR.eventually (h2 W' hW')] with q hq h7 h8
      rw [hq]
      exact h4 _ _ _ h7 (h8 (Θ q))
    rw [← principal_univ, eventually_prod_principal_iff] at h6
    exact h6.mono fun r hr t => hr t (mem_univ t)

/-- **The ends of a surface do not depend on its parametrisation.** -/
theorem hasEnds {P N : Set M →₀ ℕ} (hu : u.HasEnds α P N) : u'.HasEnds α P N := by
  obtain ⟨σ, C, k, h1, rfl, rfl⟩ := hu
  refine ⟨σ ∘ φ.symm, C ∘ φ.symm, k ∘ φ.symm, fun w hw => h.isEnd (h1 _ ?_), ?_, ?_⟩
  · rwa [← h.mem_punctures_iff, φ.apply_symm_apply]
  all_goals
    refine Finset.sum_equiv φ.toEquiv (fun z => ?_) fun z _ => ?_
    · simp [h.mem_punctures_iff]
    · simp

end IsReparametrisation

end EmbeddedContact

end
