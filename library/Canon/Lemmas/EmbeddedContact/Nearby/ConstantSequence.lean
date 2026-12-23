/-
The constant sequence of almost complex structures, with coordinates near the closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartExistence
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HyperbolicOrbit
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed

/-!
# The constant sequence

A contact form with a compatible structure gives a constant sequence of structures. There are fibred
charts near all closed orbits, and their derivatives are bounded.

## Main results

* `EmbeddedContact.isNearSequence_const`
* `EmbeddedContact.Ends.IsFibredChart.exists_hasRotation`: all covers of a closed orbit of a
  nondegenerate form are nondegenerate in a fibred chart.
* `EmbeddedContact.Ends.IsFibredChart.exists_norm_le`: the derivatives of a chart are bounded.
-/

open Complex Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- A constant sequence of structures converges. -/
theorem tendstoStructure_const (hX : IsInvariantStructure X) :
    TendstoStructure α X (fun _ => α) fun _ => X where
  tendsto_form _ := fun _ hu _ _ => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  tendsto_extDeriv _ := fun _ hu _ _ =>
    ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  tendsto_structure _ := fun _ hu _ _ =>
    ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  exists_lipschitzOnWith x₀ K hK hKx := by
    obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
      (f := chartStructure X x₀) fun x hx => by
        obtain ⟨C, t, ht, h⟩ := ((hX.contDiffOn x₀).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (hKx hx))).of_le (m := 1) (by simp)
            |>.exists_lipschitzOnWith
        exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
    exact ⟨C, fun _ => hC⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a chart does not change under translations. -/
theorem Ends.chartDeriv_add (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    {c : ℝ × ℝ × ℂ} {b : ℝ} (h : ∀ q, Φ (q + c) = raise b (Φ q)) (q : ℝ × ℝ × ℂ) :
    chartDeriv Φ (q + c) = chartDeriv Φ q := by
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · have h2 : (fun q => (Φ (q + c)).1) = fun q => (Φ q).1 + b :=
      funext fun q => congrArg Prod.fst (h q)
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => (Φ q).1) (x := q) c
    rw [h2, fderiv_add_const] at h3
    exact congrArg (fun A => A v) h3.symm
  · have h2 : (fun q => (Φ q).2) ∘ (· + c) = fun q => (Φ q).2 :=
      funext fun q => (congrArg Prod.snd (h q)).trans rfl
    have h1 : HasFDerivAt (· + c) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℂ)) q :=
      (hasFDerivAt_id q).add_const c
    have h3 := ((hΦ.snd.mdifferentiable (by simp) (q + c)).hasMFDerivAt.comp q
      h1.hasMFDerivAt).mfderiv
    rw [h2] at h3
    exact congrArg (fun A => A v) h3.symm

namespace Ends.IsFibredChart

/-- **All covers** of a closed orbit of a nondegenerate form are nondegenerate in a fibred chart. -/
theorem exists_hasRotation [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) :
    (∃ θ, HasRotation K θ) ∧ ∀ N, IsNondegenerateTube N K := by
  obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_linearFlow hΦ.isSymmetricLoop.contDiff.continuous
  obtain ⟨φ, hφ, hn⟩ := hn
  obtain ⟨γ, T, hγ, rfl, h0, hr⟩ := hΦ.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  have hnd (m : ℕ) (hm : 0 < m) (x : ℂ) (h : Ψ m x = x) : x = 0 := by
    by_contra hx
    obtain ⟨v, hv, hαv, hvm⟩ := hΦ.exists_flowDifferential_eq_smul hα hφ hc hr hγ.2.1
      (fun t => congrArg Prod.snd (h0 0 t)) hΨ0 hΨ (k := m) hx (r := 1) (by simpa using h)
    refine hv (hn (γ 0) _ (mul_ne_zero hc (Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 hm.ne'))) ?_ v
      hαv (by simpa using hvm))
    have h1 := (hγ.2.2.1.int_mul ((σ : ℤ) * m)).eq
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, mul_right_comm]
    exact_mod_cast h1
  obtain ⟨θ, hθ⟩ := exists_conleyZehnderIndex_eq_floor_add_ceil hΦ.isSymmetricLoop hΨ0 hΨ hnd
  exact ⟨⟨θ, Ψ, hΨ0, hΨ, hθ⟩, fun N m hm _ hS =>
    injective_loopOperator_pulledBack hΦ.toIsTubeStructure hΨ0 hΨ (hnd m hm) hS⟩

/-- **Small coordinates** are reached at all heights. -/
theorem exists_mem_nhdsSet (hΦ : IsFibredChart α X σ C K Φ) {r : ℝ} (hr : 0 < r) :
    ∃ W ∈ 𝓝ˢ C, ∀ (s : ℝ), ∀ x ∈ W, ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < r ∧ Φ p = (s, x) := by
  obtain ⟨h1, h2⟩ := hΦ.isOpen_and_subset (lt_min hr one_pos) (min_le_right r 1)
  refine ⟨_, h1.mem_nhdsSet.2 h2, ?_⟩
  rintro s _ ⟨p, hp, rfl⟩
  obtain ⟨a, ha⟩ := hΦ.exists_translate p s
  exact ⟨(a, p.2), hp.trans_le (min_le_left r 1), ha⟩

/-- **The derivatives of a fibred chart** are bounded. -/
theorem exists_norm_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΦ : IsFibredChart α' X σ C K Φ) : ∃ B : ℝ, ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 →
      ‖fderiv ℝ K p.2‖ ≤ B ∧ ∀ w, metricLength α J (Φ p).2 (chartDeriv Φ p w) ≤ B * ‖w‖ := by
  let Q : Set (ℝ × ℝ × ℂ) := {0} ×ˢ Icc 0 1 ×ˢ closedBall 0 1
  have hQ : IsCompact Q := isCompact_singleton.prod (isCompact_Icc.prod (isCompact_closedBall 0 1))
  obtain ⟨C₁, hC₁, h1⟩ := exists_metricLength_mfderiv_le hα hJ hΦ.contMDiff.snd hQ
  obtain ⟨C₂, h2⟩ := hQ.exists_bound_of_continuousOn
    (hΦ.contMDiff.fst.contDiff.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C₃, h3⟩ := hQ.exists_bound_of_continuousOn (f := fun p => fderiv ℝ K p.2)
    ((hΦ.contDiff.continuous_fderiv (by simp)).comp continuous_snd).continuousOn
  obtain ⟨γ, T, -, -, -, hr⟩ := hΦ.exists_isReebOrbit
  refine ⟨max C₃ (C₁ * max C₂ 1), fun p hp => ?_⟩
  let q : ℝ × ℝ × ℂ := (0, Int.fract p.2.1, p.2.2)
  let c : ℝ × ℝ × ℂ := (p.1, (⌊p.2.1⌋ : ℝ), 0)
  have hq : q ∈ Q := ⟨rfl, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    mem_closedBall_zero_iff.2 hp.le⟩
  have hqc : q + c = p := by
    ext <;> simp [q, c]
  have hc (x : ℝ × ℝ × ℂ) : Φ (x + c) = raise ((σ : ℤ) * T * p.1) (Φ x) := by
    have h4 := Periodic.zsmul hΦ.map_add_one ⌊p.2.1⌋ x
    rw [← h4, ← hr]
    congr 1
    ext <;> simp [c]
  have hK : fderiv ℝ K p.2 = fderiv ℝ K q.2 := by
    have h4 := Periodic.zsmul hΦ.fderiv_add_one ⌊p.2.1⌋ q.2
    rw [← h4]
    congr 1
    ext <;> simp [q]
  refine ⟨hK ▸ (h3 q hq).trans (le_max_left _ _), fun w => ?_⟩
  rw [← hqc, hc, chartDeriv_add hΦ.contMDiff hc]
  refine (h1 q hq (fderiv ℝ (fun p => (Φ p).1) q w, w)).trans ?_
  refine (mul_le_mul_of_nonneg_left (max_le (((fderiv ℝ (fun p => (Φ p).1) q).le_of_opNorm_le
    (h2 q hq) w).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (norm_nonneg _)))
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right C₂ 1))) hC₁).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Ends.IsFibredChart

variable [T2Space M] [CompactSpace M]

/-- **The constant sequence** is a sequence of nearby structures, with charts at all orbits. -/
theorem isNearSequence_const (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (L : ℝ) :
    IsNearSequence o α J L (fun _ => α) (fun _ => complexStructure α J) ∧
      ∀ C ∈ reebOrbits α, HasCharts α J (fun _ => α) (fun _ => complexStructure α J) C := by
  have hX := isTamedStructure_complexStructure hα hJ
  refine ⟨⟨tendstoStructure_const hX.toIsInvariantStructure, fun _ => hα, fun _ => hX,
    fun _ _ _ _ => .rfl⟩, fun C hC U hU => ?_⟩
  obtain ⟨V, hV, hCV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨K, Φ, hΦ, hΦV, -⟩ := Ends.exists_isFibredChart hX hα
    (isNondegenerateBelow_of_isNondegenerateReeb hn 0) hC 1 hV hCV
  obtain ⟨⟨θ, hθ⟩, hN⟩ := hΦ.exists_hasRotation hα hn
  obtain ⟨B, hB⟩ := hΦ.exists_norm_le hα hJ
  refine ⟨θ, K, Φ, fun _ => K, fun _ => Φ, ⟨hΦ, hθ, hN, fun _ => hΦ, fun _ => hθ, fun _ => hN,
    fun p _ => (hΦ.contMDiff.continuous.tendsto p).comp tendsto_snd,
    fun p hp => ⟨hVU (hΦV p hp), fun _ => hVU (hΦV p hp)⟩, fun r hr => ?_, B, fun _ => hB⟩⟩
  obtain ⟨W, hW, h⟩ := hΦ.exists_mem_nhdsSet hr
  exact ⟨W, hW, .of_forall fun _ => h⟩

end EmbeddedContact
