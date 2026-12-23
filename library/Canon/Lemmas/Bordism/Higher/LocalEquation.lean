import Canon.Lemmas.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# Local equations: curves, kernels and the tangent cone

For a local equation `F` of a set `M` at one of its points `x`, the kernel of the derivative of
`F` at `x` does not depend on `F`: it consists of the velocities of the curves through `x` that
stay in `M`, and it is the tangent cone of `M` at `x`.  The existence of enough curves is the
implicit function theorem.
-/

open scoped ContDiff Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local equation of `M` at a point of `M` vanishes at that point. -/
theorem IsLocalEquation.apply_eq_zero {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) : F x = 0 := by
  obtain ⟨-, -, U, -, hxU, hMU⟩ := hF
  have : x ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hx, hxU⟩
  exact this.1

/-- A local equation of `M` at `x` vanishes eventually along any family of points of `M` that
tends to `x`. -/
theorem IsLocalEquation.eventually_eq_zero {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) {α : Type*} {l : Filter α} {γ : α → E}
    (hγ : Filter.Tendsto γ l (𝓝 x)) (hM : ∀ᶠ t in l, γ t ∈ M) : ∀ᶠ t in l, F (γ t) = 0 := by
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hF
  filter_upwards [hγ (hU.mem_nhds hxU), hM] with t htU htM
  have : γ t ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨htM, htU⟩
  exact this.1

/-- The derivative of a local equation of `M` at `x` kills the velocity at time `0` of every
curve that passes through `x` at time `0` and stays in `M` for small times. -/
theorem IsLocalEquation.fderiv_velocity_eq_zero {M : Set E} {x v : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) {γ : ℝ → E} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = x) (hM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M) : fderiv ℝ F x v = 0 := by
  have hcont : Filter.Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F (γ t) = 0 := hF.eventually_eq_zero hcont hM
  have hd : HasFDerivAt F (fderiv ℝ F x) (γ 0) := by
    rw [h0]
    exact (hF.1.differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F x v) 0 := hd.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (F ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- Implicit function theorem for local equations: every vector killed by the derivative at `x`
of a local equation of `M` at the point `x` of `M` is the velocity at time `0` of a curve that
passes through `x` at time `0` and stays in `M` for small times. -/
theorem IsLocalEquation.exists_curve [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) {v : E}
    (hv : fderiv ℝ F x v = 0) :
    ∃ γ : ℝ → E, HasDerivAt γ v 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M := by
  have hx0 : F x = 0 := hF.apply_eq_zero hx
  obtain ⟨hsm, hsurj, U, hU, hxU, hMU⟩ := hF
  have hstrict : HasStrictFDerivAt F (fderiv ℝ F x) x :=
    (hsm.contDiffAt).hasStrictFDerivAt (by simp)
  have hrange : (fderiv ℝ F x).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let v' : (fderiv ℝ F x).ker := ⟨v, hv⟩
  let φ : (fderiv ℝ F x).ker → E := hstrict.implicitFunction F (fderiv ℝ F x) hrange (F x)
  have hφ : HasStrictFDerivAt φ (fderiv ℝ F x).ker.subtypeL 0 :=
    hstrict.to_implicitFunction hrange
  have hφ0 : φ 0 = x := hstrict.implicitFunction_apply_image hrange
  have hlin : HasDerivAt (fun t : ℝ => t • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
  have hγ : HasDerivAt (fun t : ℝ => φ (t • v')) v 0 := by
    have h0 : HasFDerivAt φ (fderiv ℝ F x).ker.subtypeL ((0 : ℝ) • v') := by
      rw [zero_smul]
      exact hφ.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hlin
  refine ⟨fun t => φ (t • v'), hγ, by simp [hφ0], ?_⟩
  have hmap := hstrict.map_implicitFunction_eq hrange
  have htend : Filter.Tendsto (fun t : ℝ => (F x, t • v')) (𝓝 0) (𝓝 (F x, 0)) := by
    have : Continuous fun t : ℝ => (F x, t • v') := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), F (φ (t • v')) = F x := htend.eventually hmap
  have hcont : Filter.Tendsto (fun t : ℝ => φ (t • v')) (𝓝 0) (𝓝 x) := by
    have := hγ.continuousAt.tendsto
    simpa [hφ0] using this
  filter_upwards [h1, hcont (hU.mem_nhds hxU)] with t ht htU
  have : φ (t • v') ∈ F ⁻¹' {0} ∩ U := ⟨by simp [ht, hx0], htU⟩
  rw [← hMU] at this
  exact this.1

/-- Two local equations of `M` at the same point of `M` have derivatives at that point with the
same kernel. -/
theorem IsLocalEquation.ker_fderiv_eq [CompleteSpace E] {M : Set E} {x : E} {c c' : ℕ}
    {F : E → Fin c → ℝ} {G : E → Fin c' → ℝ} (hF : IsLocalEquation M x F)
    (hG : IsLocalEquation M x G) (hx : x ∈ M) :
    LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) =
      LinearMap.ker (fderiv ℝ G x : E →ₗ[ℝ] Fin c' → ℝ) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hx (by simpa using hv)
    simpa using hG.fderiv_velocity_eq_zero hγ h0 hM
  · intro v hv
    obtain ⟨γ, hγ, h0, hM⟩ := hG.exists_curve hx (by simpa using hv)
    simpa using hF.fderiv_velocity_eq_zero hγ h0 hM

/-- For an open set `U` containing `x`, the sets `M ∩ U` and `M` have the same local equations
at `x`. -/
theorem isLocalEquation_inter_iff {M U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {c : ℕ}
    (G : E → Fin c → ℝ) : IsLocalEquation (M ∩ U) x G ↔ IsLocalEquation M x G := by
  refine ⟨?_, fun h => h.inter_open hU hx⟩
  rintro ⟨h1, h2, V, hV, hxV, h⟩
  refine ⟨h1, h2, U ∩ V, hU.inter hV, ⟨hx, hxV⟩, ?_⟩
  rw [← Set.inter_assoc, h, Set.inter_comm U V, ← Set.inter_assoc, ← h]
  ext y
  simp only [Set.mem_inter_iff]
  tauto

/-- The derivative at `x` of a local equation of a neighbourhood of `x` is zero. -/
theorem IsLocalEquation.fderiv_eq_zero_of_mem_nhds {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hM : M ∈ 𝓝 x) : fderiv ℝ F x = 0 := by
  have hev : F =ᶠ[𝓝 x] fun _ => 0 := hF.eventually_eq_zero Filter.tendsto_id hM
  rw [hev.fderiv_eq]
  simp

/-- The tangent cone of `M` at a point `x` of `M` is the kernel of the derivative at `x` of any
local equation of `M` at `x`. -/
theorem IsLocalEquation.tangentConeAt_eq [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    tangentConeAt ℝ M x = (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) : Set E) := by
  have hx0 : F x = 0 := hF.apply_eq_zero hx
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨a, d, hd0, hds, hcd⟩ := mem_tangentConeAt_iff_exists_seq.mp hy
    have hd : HasFDerivWithinAt F (fderiv ℝ F x) Set.univ x :=
      (hF.1.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    have hlim := hd.lim hd0 (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hcd
    have hxd : Filter.Tendsto (fun n => x + d n) Filter.atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hd0
    have hev : ∀ᶠ n in Filter.atTop, a n • (F (x + d n) - F x) = 0 := by
      filter_upwards [hF.eventually_eq_zero hxd hds] with n hn
      rw [hn, hx0, sub_zero, smul_zero]
    have h0 : Filter.Tendsto (fun n => a n • (F (x + d n) - F x)) Filter.atTop (𝓝 0) :=
      tendsto_nhds_of_eventually_eq hev
    simpa using tendsto_nhds_unique hlim h0
  · intro v hv
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hx (by simpa using hv)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hγ
    have hcont : Filter.Tendsto γ (𝓝[≠] 0) (𝓝 x) :=
      (h0 ▸ hγ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹) (fun t => γ t - x) ?_ ?_ ?_
    · simpa using hcont.sub_const x
    · filter_upwards [hM.filter_mono nhdsWithin_le_nhds] with t ht
      simpa using ht
    · simpa [h0] using hslope

end HigherBord
