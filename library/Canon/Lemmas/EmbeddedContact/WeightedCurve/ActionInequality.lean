/-
The action of the ends of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveEnergy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Cylinders
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# The action of the ends of a holomorphic curve

The `dα`-energy of a holomorphic curve in the symplectisation of a closed contact manifold is the
difference of the actions of its positive and negative ends. It is not negative, and curves without
energy are cylinders over closed orbits.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_image_eq_prod`: curves without energy.
* `EmbeddedContact.Parametrisation.IsTamedCurve.action_le_of_hasEnds`: the action of the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Manifold3 FarFloer.Taubes Manifold3.Reeb

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- The action of the negative ends is at most that of the positive ones. **A holomorphic curve**
whose ends have the same action has no energy. -/
theorem Parametrisation.IsTamedCurve.tamingDensity_eq_zero (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ}
    (he : u.HasEnds α p m) : action α m ≤ action α p ∧ (action α m = action α p →
      ∀ c, ∀ ζ ∈ (chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' u.interior,
        tamingDensity α 0 1 (u.map ∘ (chartAt ℂ c).symm) ζ = 0) := by
  obtain ⟨h1, h2, -, h4, -⟩ := id hu
  obtain ⟨N, b, A, hA⟩ := exists_isChartPartition (S := u.Domain)
  have h5 := hA.pieceIntegral_tamingDensity_eq hα hX hu he (f := 1) (a' := 1) (b' := 1)
    contDiff_const (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  have h6 : (fun x : ℝ × M => deriv (1 : ℝ → ℝ) x.1) = 0 := by
    ext x
    simp
  simp only [h6, one_mul] at h5
  obtain ⟨hi, h7⟩ : (∀ j, IntegrableOn (tamingDensity α 0 1 (u.map ∘ (chartAt ℂ (b j)).symm))
      (chartAt ℂ (b j) '' (A j \ u.punctures))) ∧
    pieceIntegral 1 (fun j => chartAt ℂ (b j) '' (A j \ u.punctures))
      (fun j => u.map ∘ (chartAt ℂ (b j)).symm) (tamingDensity α 0 1) =
        action α p - action α m := h5
  have h8 (j : Fin N) : ∀ ζ ∈ chartAt ℂ (b j) '' (A j \ u.punctures),
      0 ≤ tamingDensity α 0 1 (u.map ∘ (chartAt ℂ (b j)).symm) ζ := fun ζ hζ =>
    (hu.isHolomorphicMap_chart (b j)).tamingDensity_nonneg hX
      (hA.image_sdiff_punctures_subset j hζ)
  simp only [pieceIntegral, Pi.one_apply, Nat.cast_one, one_mul] at h7
  have h9 (j : Fin N) := setIntegral_nonneg (μ := MeasureTheory.volume)
    (hA.measurableSet_sdiff_punctures j) (h8 j)
  refine ⟨sub_nonneg.1 (h7 ▸ Finset.sum_nonneg fun j _ => h9 j), fun h c ζ hζ => ?_⟩
  by_contra h0
  rw [h, sub_self] at h7
  have hc := hu.isHolomorphicMap_chart c
  have hU := (chartAt ℂ c).isOpen_inter_preimage_symm hu.isOpen_interior
  have h10 := continuousOn_tamingDensity hα.1 continuous_zero continuous_one hU hc.1
  obtain ⟨r, hr, h11⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hζ) ((h10.continuousAt (hU.mem_nhds hζ)).eventually_ne h0))
  have h12 : IntegrableOn (tamingDensity α 0 1 (u.map ∘ (chartAt ℂ c).symm)) (ball ζ r) :=
    ((h10.mono fun ζ' hζ' => (h11 hζ').1).integrableOn_compact (isCompact_closedBall ζ r)).mono_set
      ball_subset_closedBall
  have h13 := hA.sum_setIntegral_tamingDensity hu isOpen_ball
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (x := c)).mono fun ζ' hζ' =>
      (h11 (ball_subset_closedBall hζ')).1.1) ((chartAt ℂ c).symm.injOn.mono fun ζ' hζ' =>
        (h11 (ball_subset_closedBall hζ')).1.1) (fun ζ' hζ' =>
          (h11 (ball_subset_closedBall hζ')).1.2) h12
  have h14 : 0 < ∫ ζ' in ball ζ r, tamingDensity α 0 1 (u.map ∘ (chartAt ℂ c).symm) ζ' := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ h12).2 ?_
    · exact (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun ζ' hζ' =>
        hc.tamingDensity_nonneg hX (h11 (ball_subset_closedBall hζ')).1)
    · exact (measure_ball_pos _ ζ hr).trans_le (measure_mono fun ζ' hζ' =>
        ⟨(h11 (ball_subset_closedBall hζ')).2, hζ'⟩)
  rw [← h13.2] at h14
  refine h14.not_ge ((Finset.sum_le_sum fun j _ => ?_).trans_eq h7)
  refine setIntegral_mono_set (hi j) ((ae_restrict_iff' (hA.measurableSet_sdiff_punctures j)).2
    (.of_forall (h8 j))) (.of_forall (image_mono fun x hx => ⟨hx.1, ?_⟩))
  obtain ⟨ζ', hζ', rfl⟩ := hx.2
  exact (h11 (ball_subset_closedBall hζ')).1.2

omit [CompactSpace M] in
/-- The orbit of a point of a closed Reeb orbit. -/
theorem orbit_eq_of_mem_reebOrbits {ϕ : Flow ℝ M} (hα : IsContactForm o α) (hϕ : IsReebFlow α ϕ)
    {C : Set M} (hC : C ∈ reebOrbits α) {x : M} (hx : x ∈ C) : ϕ.orbit x = C := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨a, rfl⟩ := hx
  have h : (fun t => ϕ t (γ a)) = γ ∘ (· + a) :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      ((contMDiff_reebField hα).of_le (by simp)) (isMIntegralCurve_field hα (hϕ.2.2 (γ a)))
      ((isMIntegralCurve_field hα hγ.2.1).comp_add a) (by simp [ϕ.map_zero_apply])
  change range (fun t => ϕ t (γ a)) = _
  rw [h]
  exact (Equiv.addRight a).surjective.range_comp γ

/-- **A holomorphic curve without energy** is a cylinder over a closed orbit. -/
theorem Parametrisation.IsTamedCurve.exists_image_eq_prod (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) (h : ∀ c, ∀ ζ ∈ (chartAt ℂ c).target ∩
      (chartAt ℂ c).symm ⁻¹' u.interior, tamingDensity α 0 1 (u.map ∘ (chartAt ℂ c).symm) ζ = 0) :
    ∃ C ∈ reebOrbits α, u.image = univ ×ˢ C := by
  obtain ⟨h1, h2, h3, h4, hs, -⟩ := id hu
  obtain ⟨φ, hφ⟩ := exists_isReebFlow hα
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : Flow ℝ M, ϕ = φ := ⟨⟨φ, hφ.1.continuous, flow_add hα hφ, hφ.2.1⟩, rfl⟩
  -- near each point the curve runs in the cylinder over a trajectory
  have key (z : u.Domain) (hz : z ∈ u.interior) : ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ (chartAt ℂ z z) ∧
      θ (chartAt ℂ z z) = 0 ∧ ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
        u.map ((chartAt ℂ z).symm ζ) = leafMap ϕ (u.map z) (θ ζ) := by
    have h5 : chartAt ℂ z z ∈ (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' u.interior := by
      refine ⟨mem_chart_target ℂ z, ?_⟩
      rwa [mem_preimage, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
    have h6 := (hu.isHolomorphicMap_chart z).exists_leafMap hα hX hφ
      ((chartAt ℂ z).isOpen_inter_preimage_symm hu.isOpen_interior) h5 fun ζ hζ =>
        extDeriv_projDeriv_eq_zero_of_tamingDensity (h z ζ hζ)
    rwa [Function.comp_apply, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h6
  have h5 (z : u.Domain) (hz : z ∈ u.interior) :
      ∀ᶠ w in 𝓝 z, ϕ.orbit (u.map w).2 = ϕ.orbit (u.map z).2 := by
    obtain ⟨θ, -, -, h5⟩ := key z hz
    exact eventually_of_chartAt (h5.mono fun ζ hζ => Flow.orbit_eq_of_mem ⟨_, by rw [hζ]; rfl⟩)
  have h6 (z : u.Domain) (hz : z ∈ u.interior) :
      ∀ᶠ w in 𝓝 (0 : ℂ), leafMap ϕ (u.map z) w ∈ u.image := by
    obtain ⟨θ, hθ, hθ0, h6⟩ := key z hz
    rcases hθ.eventually_constant_or_nhds_le_map_nhds with h7 | h7
    · have := neBot_nhdsNE z
      have h8 : ∀ᶠ w in 𝓝 z, u.map w = u.map z := eventually_of_chartAt <| by
        filter_upwards [h6, h7] with ζ h8 h9
        rw [h8, h9, hθ0, leafMap_zero hφ]
      obtain ⟨w, h9, h10⟩ := ((hu.eventually_map_ne hX.toIsInvariantStructure hz).and
        (eventually_nhdsWithin_of_eventually_nhds h8)).exists
      exact (h9 h10).elim
    · rw [hθ0] at h7
      refine h7 (mem_map.2 ?_)
      have h8 := (chartAt ℂ z).continuousAt_symm (mem_chart_target ℂ z)
      rw [ContinuousAt, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h8
      filter_upwards [h6, h8 (hu.isOpen_interior.mem_nhds hz)] with ζ h9 h10
      exact ⟨_, h10, h9⟩
  obtain ⟨z₀, hz₀, -⟩ := hu.2.2.2.2.2.2.2
  have h7 (w : ℂ) : leafMap ϕ (u.map z₀) w ∈ u.image := by
    have h7 : IsClopen {w | leafMap ϕ (u.map z₀) w ∈ u.image} := by
      refine ⟨(hu.isClosed_image hα).preimage (contMDiff_leafMap hφ _).continuous,
        isOpen_iff_mem_nhds.2 fun w ⟨z, hz, h7⟩ => ?_⟩
      filter_upwards [((continuous_sub_right w).tendsto' w 0 (sub_self w)).eventually (h6 z hz)]
        with w' hw'
      rw [h7] at hw'
      convert hw' using 1
      exact Prod.ext (by simp [leafMap]) (by simp [leafMap, ← ϕ.map_add])
    exact (h7.eq_univ ⟨0, z₀, hz₀, (leafMap_zero hφ _).symm⟩).symm.subset (mem_univ w)
  have h8 : u.image = univ ×ˢ ϕ.orbit (u.map z₀).2 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨trivial, ?_⟩
      rw [hu.isPreconnected_interior.induction₂
        (fun z z' => ϕ.orbit (u.map z').2 = ϕ.orbit (u.map z).2)
        (fun z hz => eventually_nhdsWithin_of_eventually_nhds (h5 z hz))
        (fun _ _ _ _ _ _ h h' => h'.trans h) (fun _ _ _ _ => Eq.symm) hz hz₀]
      exact ϕ.mem_orbit_self _
    · rintro ⟨s, _⟩ ⟨-, t, rfl⟩
      convert h7 ((s - (u.map z₀).1 : ℝ) + t * Complex.I) using 1
      exact Prod.ext (by simp [leafMap]) (congrArg (ϕ · (u.map z₀).2) (by simp))
  -- the trajectory is an orbit at one of the ends
  have h9 : IsClosed (ϕ.orbit (u.map z₀).2) := by
    convert (hu.isClosed_image hα).preimage (Continuous.prodMk_right (0 : ℝ)) using 1
    ext x
    simp [h8]
  obtain ⟨z, hz⟩ : u.punctures.Nonempty := by
    by_contra h10
    have h11 : u.interior = univ := by
      rw [interior, Finset.not_nonempty_iff_eq_empty.1 h10, Finset.coe_empty, compl_empty]
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn (h11 ▸ hs.continuousOn.fst)
    obtain ⟨z, -, hz⟩ : ((R + 1, (u.map z₀).2) : ℝ × M) ∈ u.image :=
      h8 ▸ ⟨trivial, ϕ.mem_orbit_self _⟩
    have h12 := hR z (mem_univ z)
    rw [hz, Real.norm_eq_abs] at h12
    linarith [le_abs_self (R + 1)]
  obtain ⟨σ, C, k, he⟩ := hu.2.2.2.2.2.2.1 z hz
  have hC : C ∈ reebOrbits α := by
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := he
    exact ⟨γ, T, hγ, hC⟩
  obtain ⟨x, hxC, hx⟩ : (C ∩ ϕ.orbit (u.map z₀).2).Nonempty := by
    by_contra h10
    have h11 := (he.tendsToEnd hα).near (N := (ϕ.orbit (u.map z₀).2)ᶜ)
      (h9.isOpen_compl.mem_nhdsSet.2 fun x hx hx' => h10 ⟨x, hx, hx'⟩)
    have h12 : ((u.punctures : Set u.Domain) \ {z})ᶜ ∈ 𝓝 z :=
      (u.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    have := neBot_nhdsNE z
    obtain ⟨w, h13, h14, h15⟩ :=
      (h11.and (inter_mem (mem_nhdsWithin_of_mem_nhds h12) self_mem_nhdsWithin)).exists
    exact h13 0 ⟨le_rfl, zero_le_one⟩ (h8.subset
      (mem_image_of_mem u.map fun h16 => h14 ⟨h16, h15⟩)).2
  refine ⟨C, hC, h8.trans ?_⟩
  rw [← orbit_eq_of_mem_reebOrbits hα hφ hC hxC, Flow.orbit_eq_of_mem hx]

/-- **The action** of the negative ends is at most that of the positive ones, with equality only for
cylinders over closed orbits. -/
theorem Parametrisation.IsTamedCurve.action_le_of_hasEnds (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ}
    (he : u.HasEnds α p m) : action α m ≤ action α p ∧
      (action α m = action α p → ∃ C ∈ reebOrbits α, u.image = univ ×ˢ C) :=
  (hu.tamingDensity_eq_zero hα hX he).imp_right fun h h' => hu.exists_image_eq_prod hα hX (h h')

end EmbeddedContact
