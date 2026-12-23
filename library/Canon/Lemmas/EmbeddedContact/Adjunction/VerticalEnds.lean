/-
Ends of holomorphic curves that lie on the cylinder over an orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.EndEstimate
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Flat.TubeCriterion
import Canon.Lemmas.EmbeddedContact.Index.EndTurns

/-!
# Ends on the cylinder over an orbit

An end of a holomorphic curve is a graph in coordinates near the orbit.  The end is the graph of
zero if and only if it lies on the cylinder over the orbit, and then the whole curve does so.

## Main results

* `EmbeddedContact.IsGraphEnd.eventually_eq_zero`: ends on the cylinder are graphs of zero.
* `EmbeddedContact.IsGraphEnd.isOrbitCylinder`: only cylinders have such ends.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M} {p : u.Domain} {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {σ : ℤˣ} {a : ℕ} {h : ℝ × ℝ → ℂ}

/-- In coordinates near an orbit only the points of the orbit lie on it. -/
theorem IsFramedTube.eventually_eq_zero [T2Space M] (hΨ : IsFramedTube α J ψ γ T Ψ K) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, Ψ (θ, w) ∈ range γ → w = 0 := by
  obtain ⟨⟨hT, -, -, hγ⟩, hΨ, -⟩ := hΨ
  have hU (t : ℝ) : ∃ U ∈ 𝓝 (t, (0 : ℂ)), InjOn Ψ U :=
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hΨ.contMDiff.contMDiffAt)
      (hΨ.bijective_modelDeriv t)).exists_injOn
  have h1 := Flat.eventually_eq_of_apply_eq (γ := fun t => γ (T * t)) one_pos
    (fun s hs s' hs' h => mul_left_cancel₀ hT.ne' (hγ ⟨mul_nonneg hT.le hs.1,
      mul_lt_of_lt_one_right hT hs.2⟩ ⟨mul_nonneg hT.le hs'.1, mul_lt_of_lt_one_right hT hs'.2⟩ h))
    hΨ.contMDiff.continuous hΨ.map_add_one hΨ.map_zero hU
  have h2 : Tendsto (fun w : ℂ => (w, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h2.eventually h1] with w hw θ ⟨t, ht⟩
  refine (hw θ (t / T) ?_).1
  rw [← ht, hΨ.map_zero, mul_div_cancel₀ _ hT.ne']

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- What holds near the puncture holds at large heights. -/
theorem eventually_endPoint_exp {P : u.Domain → Prop} (h : ∀ᶠ y in 𝓝[≠] p, P y) :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, P (u.endPoint p 1 (Real.exp (-(2 * Real.pi * s)), t)) := by
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => Real.exp_pos _⟩).eventually
    (Parametrisation.eventually_endPoint 1 h)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)

/-- An end that stays on the cylinder over the orbit is the graph of zero. -/
theorem IsGraphEnd.eventually_eq_zero [T2Space M] (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u p σ a h) (hp : ∀ᶠ y in 𝓝[≠] p, (u.map y).2 ∈ range γ) :
    h =ᶠ[comap Prod.fst atTop] 0 := by
  obtain ⟨ha, ⟨δ, hδ, hd⟩, s₀, t₀, w, hw, hh, hm⟩ := hu
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_endPoint_exp hp)
  filter_upwards [(hd.tendsto hδ).eventually hΨ.eventually_eq_zero,
    hh.eventually_exists (max s₀ s₁)] with y hy ⟨z, hz, hzy⟩
  have h1 := hm z ((le_max_left _ _).trans_lt hz)
  have h2 := hs₁ z.1 ((le_max_right _ _).trans hz.le) (z.2 + t₀)
  rw [h1, hzy] at h2
  exact hy _ h2

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- What holds at large heights holds near the puncture. -/
theorem eventually_of_endPoint_exp {P : u.Domain → Prop} (h : ∀ᶠ s : ℝ in atTop, ∀ t : ℝ,
    P (u.endPoint p 1 (Real.exp (-(2 * Real.pi * s)), t))) : ∀ᶠ y in 𝓝[≠] p, P y := by
  refine eventually_nhdsWithin_iff.2 (Parametrisation.eventually_of_endPoint 1 ?_)
  have h1 : Tendsto (fun r : ℝ => -Real.log r / (2 * Real.pi)) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const Real.two_pi_pos
  filter_upwards [h1.eventually h, self_mem_nhdsWithin] with r hr hr0 t
  have h2 := hr t
  rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg, Real.exp_log hr0] at h2

/-- **A curve with an end that is the graph of zero** is the cylinder over the orbit. -/
theorem IsGraphEnd.isOrbitCylinder [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hp : u.IsEnd α p σ (range γ) a)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) (hh : IsGraphEnd T Ψ K u p σ a h)
    (h0 : h =ᶠ[comap Prod.fst atTop] 0) : IsOrbitCylinder α u := by
  have hγ : range γ ∈ reebOrbits α := ⟨γ, T, hΨ.isReebOrbit, rfl⟩
  obtain ⟨ha, -, s₀, t₀, w, hw, hh, hm⟩ := hh
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have haT : (0 : ℝ) < a * T := mul_pos (Nat.cast_pos.2 ha) hΨ.isReebOrbit.1
  -- the height tends to infinity
  have h1 : Tendsto (fun z : ℝ × ℝ => (w z).1) (comap Prod.fst atTop) atTop := by
    refine tendsto_atTop.2 fun R => ?_
    have h2 := eventually_endPoint_exp (eventually_nhdsWithin_iff.2
      (hp.eventually_height (a * T * R)))
    filter_upwards [(h2.and (eventually_gt_atTop s₀)).comap Prod.fst] with z ⟨hz, hz'⟩
    have h3 := hz (z.2 + t₀)
    rw [hm z hz', ← mul_assoc, hσ, one_mul] at h3
    exact (le_of_mul_le_mul_left h3.le haT)
  have h2 : ∀ᶠ z in comap Prod.fst atTop, s₀ < z.1 ∧ (w z).2.2 = 0 := by
    have h3 : Tendsto (fun z : ℝ × ℝ => ((w z).1, (w z).2.1)) (comap Prod.fst atTop)
      (comap Prod.fst atTop) := tendsto_comap_iff.2 h1
    filter_upwards [(eventually_gt_atTop s₀).comap Prod.fst, hh.eventually_eq, h3.eventually h0]
      with z hz hz' hz''
    exact ⟨hz, hz'.trans hz''⟩
  have h3 : ∀ᶠ y in 𝓝[≠] p, u.map y ∈ univ ×ˢ range γ := by
    refine eventually_of_endPoint_exp ((eventually_comap.1 h2).mono fun s hs t => ⟨mem_univ _, ?_⟩)
    obtain ⟨h3, h4⟩ := hs (s, t - t₀) rfl
    have h5 := hm (s, t - t₀) h3
    rw [sub_add_cancel] at h5
    rw [h5]
    exact ⟨_, (hΨ.isTube.map_zero _).symm.trans (congrArg (fun x => Ψ (_, x)) h4.symm)⟩
  have := hu.2.1
  have := Parametrisation.neBot_nhdsNE p
  have h4 : ∀ᶠ y in 𝓝[≠] p, y ∈ u.interior := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((u.punctures.finite_toSet.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl)] with y hy hy' h using hy' ⟨h, hy⟩
  obtain ⟨v, hv, hvi⟩ := exists_isCurve_cylinder hα hJ hγ
  obtain ⟨y, ⟨h5, h6⟩, h7⟩ := ((eventually_eventually_nhdsWithin.2 h3).and h4
    |>.and self_mem_nhdsWithin).exists
  rw [isOpen_compl_singleton.nhdsWithin_eq h7] at h5
  exact ⟨_, hγ, (hu.image_eq_of_eventually hα hJ hv h6 (hvi ▸ h5)).trans hvi⟩

end EmbeddedContact
