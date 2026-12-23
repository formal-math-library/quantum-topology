/-
Holomorphic curves without energy are locally cylinders over trajectories.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LeafMaps

/-!
# Curves without energy

A holomorphic curve with multiplicities without `dα`-energy is near each point the cylinder over a
Reeb trajectory, and its multiplicity is constant along trajectories.

## Main results

* `EmbeddedContact.IsHolomorphicMap.comp`: holomorphic maps in other coordinates.
* `EmbeddedContact.IsWeightedCurve.eventually_leafMap`: the support near a point.
* `EmbeddedContact.IsWeightedCurve.apply_flow_eq`: the multiplicity along a trajectory.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes Manifold3 Manifold3.Reeb

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {ϕ : ℝ → M → M} {m : ℝ × M → ℕ}

namespace IsHolomorphicMap

variable {U V : Set ℂ} {φ : ℂ → ℝ × M} {θ : ℂ → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a holomorphic map in other coordinates. -/
theorem curveDeriv_comp (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) {z : ℂ}
    (hθ : DifferentiableAt ℂ θ z) (hz : θ z ∈ U) (v : ℂ) :
    curveDeriv (planeMap ∅ (φ ∘ θ)) z v = curveDeriv (planeMap ∅ φ) (θ z) (deriv θ z * v) := by
  have h1 := hθ.hasDerivAt.complexToReal_fderiv
  refine (pairDeriv_comp (hφ.mdifferentiableAt hU hz) h1.differentiableAt.mdifferentiableAt
    v).trans (congrArg (pairDeriv φ (θ z)) ?_)
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans h1.fderiv) v

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Holomorphic maps in other coordinates** are holomorphic. -/
theorem comp (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (hV : IsOpen V)
    (hθ : DifferentiableOn ℂ θ V) (h : MapsTo θ V U) : IsHolomorphicMap X V (φ ∘ θ) := by
  refine ⟨hφ.1.comp ((hθ.contDiffOn hV).restrict_scalars ℝ).contMDiffOn h, fun z hz v => ?_⟩
  have h1 := hθ.differentiableAt (hV.mem_nhds hz)
  rw [hφ.curveDeriv_comp hU h1 (h hz), hφ.curveDeriv_comp hU h1 (h hz), mul_left_comm]
  exact hφ.2 _ (h hz) _

end IsHolomorphicMap

section Leaves

variable {T : EReal} (hα : IsContactForm o α) (hX : IsTamedStructure α X)
  (hϕ : IsReebFlow α ϕ) (hm : IsWeightedCurve X {p | T < p.1} m)
  (h : ∀ φ, IsHolomorphicMap X (ball 0 1) φ → (∀ z ∈ ball (0 : ℂ) 1, T < (φ z).1 ∧ m (φ z) ≠ 0) →
    ∀ z ∈ ball (0 : ℂ) 1, ∀ v w : ℂ, Manifold.extDeriv (𝓡 3) α (φ z).2
      ![(planeMap ∅ φ).projDeriv z v, (planeMap ∅ φ).projDeriv z w] = 0)
include hα hX hϕ h

/-- A disc without energy in the support runs in the cylinder over a trajectory. -/
theorem exists_eventually_eq_leafMap [T2Space M] {φ : ℂ → ℝ × M}
    (hφ : IsHolomorphicMap X (ball 0 1) φ) (hT : T < (φ 0).1)
    (hφm : ∀ z ∈ ball (0 : ℂ) 1, m (φ z) ≠ 0) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧ ∀ᶠ z in 𝓝 0, φ z = leafMap ϕ (φ 0) (θ z) := by
  have hU : IsOpen {z ∈ ball (0 : ℂ) 1 | T < (φ z).1} :=
    hφ.1.continuousOn.isOpen_inter_preimage isOpen_ball
      (isOpen_lt continuous_const (continuous_coe_real_ereal.comp continuous_fst))
  refine IsHolomorphicMap.exists_leafMap hα hX hϕ ⟨hφ.1.mono fun z hz => hz.1,
    fun z hz => hφ.2 z hz.1⟩ hU ⟨mem_ball_self one_pos, hT⟩ fun z₀ hz₀ v w => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have h2 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z₀ + δ * z ∈ ball z₀ δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
  have h3 : HasDerivAt (fun z : ℂ => z₀ + δ * z) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (δ : ℂ)).const_add z₀
  have h4 (v : ℂ) : (planeMap ∅ (φ ∘ fun z : ℂ => z₀ + δ * z)).projDeriv (0 : ℂ) (v / δ) =
      (planeMap ∅ φ).projDeriv z₀ v := by
    have h4 := congrArg Prod.snd (hφ.curveDeriv_comp isOpen_ball h3.differentiableAt
      (by simpa using hz₀.1) (v / δ))
    rw [h3.deriv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ.ne'), mul_zero, add_zero] at h4
    exact h4
  have h5 := h _ (hφ.comp isOpen_ball isOpen_ball (θ := fun z : ℂ => z₀ + δ * z) (by fun_prop)
    fun z hz => (h1 (h2 z hz)).1) (fun z hz => ⟨(h1 (h2 z hz)).2, hφm _ (h1 (h2 z hz)).1⟩) 0
      (mem_ball_self one_pos) (v / δ) (w / δ)
  rwa [h4, h4, Function.comp_apply, mul_zero, add_zero] at h5

include hm in
/-- **The support of a curve without energy** is near each point the cylinder over a trajectory. -/
theorem IsWeightedCurve.eventually_leafMap [T2Space M] {p : ℝ × M} (hp : T < p.1) :
    (∀ W ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, m q ≠ 0 → ∃ w ∈ W, leafMap ϕ p w = q) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), m (leafMap ϕ p w) = m p) ∧
      (m p ≠ 0 → ∃ W ∈ 𝓝 (0 : ℂ), InjOn (leafMap ϕ p) W) := by
  obtain ⟨n, χ, k, h1, h2, h3, h4, h5⟩ := hm p hp
  have hinj {j j' : Fin n} {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) (hz' : z' ∈ ball (0 : ℂ) 1)
      (h : χ j z = χ j' z') : j = j' ∧ z = z' := by
    by_cases h0 : z' = 0
    · exact ((h3 j z hz).1 (h.trans (h0 ▸ (h1 j').2.1))).elim
    · exact Prod.mk.inj (h2 (x₁ := (j, z)) hz (x₂ := (j', z')) ⟨hz', h0⟩ h)
  have hpos (j : Fin n) : m p ≠ 0 :=
    h5 ▸ (Finset.sum_pos (fun j _ => (h1 j).1) ⟨j, Finset.mem_univ j⟩).ne'
  have hθ (j : Fin n) : ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, χ j z = leafMap ϕ p (θ z) := by
    have h6 := exists_eventually_eq_leafMap hα hX hϕ h (h1 j).2.2 ((h1 j).2.1.symm ▸ hp)
      fun z hz => ?_
    · rwa [(h1 j).2.1] at h6
    · by_cases h0 : z = 0
      · exact h0 ▸ (h1 j).2.1.symm ▸ hpos j
      · exact (h3 j z ⟨hz, h0⟩).2 ▸ (h1 j).1.ne'
  choose θ hθa hθ0 hθ using hθ
  have hopen (j : Fin n) : 𝓝 (0 : ℂ) ≤ map (θ j) (𝓝 0) := by
    have h6 := (hθa j).eventually_constant_or_nhds_le_map_nhds
    rw [hθ0] at h6
    refine h6.resolve_left fun h6 => ?_
    obtain ⟨z, hz0, hz, hz1, hz2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
      (eventually_nhdsWithin_of_eventually_nhds (h6.and ((hθ j).and
        (ball_mem_nhds 0 one_pos))))).exists
    exact (h3 j z ⟨hz2, hz0⟩).1 (by rw [hz1, hz, leafMap_zero hϕ])
  let V (j : Fin n) : Set ℂ := {z | χ j z = leafMap ϕ p (θ j z)} ∩ ball 0 1
  have hV (j : Fin n) : θ j '' V j ∈ 𝓝 0 :=
    hopen j (image_mem_map (inter_mem (hθ j) (ball_mem_nhds 0 one_pos)))
  have huniq (j j' : Fin n) : j' = j := by
    obtain ⟨w, hw0, ⟨z, hz, hzw⟩, z', hz', hzw'⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
        (mem_nhdsWithin_of_mem_nhds (inter_mem (hV j') (hV j)))).exists
    exact (hinj ⟨hz.2, fun h0 => hw0 (by rw [← hzw, h0, hθ0]; rfl)⟩ hz'.2
      (by rw [hz.1, hz'.1, hzw, hzw'])).1
  have hne (h0 : m p ≠ 0) : Nonempty (Fin n) := by
    by_contra h6
    have := not_nonempty_iff.1 h6
    exact h0 (h5.trans (Fintype.sum_empty _))
  refine ⟨fun W hW => ?_, ?_, fun hp0 => ?_⟩
  · have h6 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, θ j z ∈ W ∧ χ j z = leafMap ϕ p (θ j z) :=
      eventually_all.2 fun j => ((hθa j).continuousAt.eventually_mem ((hθ0 j).symm ▸ hW)).and (hθ j)
    filter_upwards [h4 _ h6] with q hq hq0
    obtain ⟨j, z, hz, rfl⟩ := hq hq0
    exact ⟨θ j z, (hz j).1, (hz j).2.symm⟩
  · by_cases hp0 : m p = 0
    · have h6 := (contMDiff_leafMap hϕ p).continuous.tendsto' 0 p (leafMap_zero hϕ p)
      filter_upwards [h6.eventually (h4 univ univ_mem)] with w hw
      rw [hp0]
      by_contra h0
      exact hpos (hw h0).choose hp0
    · obtain ⟨j⟩ := hne hp0
      refine hopen j (((hθ j).and (ball_mem_nhds 0 one_pos)).mono fun z ⟨hz, hz1⟩ => ?_)
      change m (leafMap ϕ p (θ j z)) = m p
      by_cases h0 : z = 0
      · rw [h0, hθ0, leafMap_zero hϕ]
      · refine (congrArg m hz.symm).trans ((h3 j z ⟨hz1, h0⟩).2.trans ?_)
        exact (h5.trans (Fintype.sum_eq_single j fun j' hj' => (hj' (huniq j j')).elim)).symm
  · obtain ⟨j⟩ := hne hp0
    refine ⟨_, hV j, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzz'
    rw [← hz.1, ← hz'.1] at hzz'
    by_cases h0 : z = 0
    · by_cases h0' : z' = 0
      · rw [h0, h0']
      · rw [(hinj ⟨hz'.2, h0'⟩ hz.2 hzz'.symm).2]
    · rw [(hinj ⟨hz.2, h0⟩ hz'.2 hzz').2]

include hm in
/-- The multiplicity is constant along trajectories and in the direction of the line. -/
theorem IsWeightedCurve.apply_flow_eq [T2Space M] {s s' : ℝ} (hs : T < s) (hs' : T < s') (t : ℝ)
    (x : M) : m (s', ϕ t x) = m (s, x) := by
  have h1 : IsPreconnected {w : ℂ | T < w.re} := by
    have h2 : OrdConnected {s : ℝ | T < s} :=
      ⟨fun a ha b _ c hc => lt_of_lt_of_le ha (EReal.coe_le_coe_iff.2 hc.1)⟩
    exact (h2.convex.linear_preimage Complex.reLm).isPreconnected
  have h2 : ContinuousOn (fun w : ℂ => m (w.re, ϕ w.im x)) {w | T < w.re} := fun w₀ hw₀ => by
    have h3 := (hm.eventually_leafMap hα hX hϕ h (p := (w₀.re, ϕ w₀.im x)) hw₀).2.1
    have h4 : Tendsto (fun w => w - w₀) (𝓝 w₀) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self w₀)
    refine (continuousWithinAt_const (b := m (w₀.re, ϕ w₀.im x))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h4.eventually h3)] with w hw
    refine Eq.trans ?_ hw
    simp [leafMap, ← flow_add hα hϕ]
  have h3 := h1.constant h2 (x := ⟨s', t⟩) (y := ⟨s, 0⟩) hs' hs
  simpa [hϕ.2.1] using h3

end Leaves

end EmbeddedContact
