import Canon.CobordismProgram.ThomZoom.Proofs.NearestPoint
import Canon.CobordismProgram.ThomZoom.Proofs.Zoom
import Mathlib.Topology.UrysohnsLemma

/-!
# Deforming families of closed submanifolds to affine planes

A closed family of `d`-dimensional submanifolds of a Euclidean space over a normal space of
parameters deforms to one whose members are affine planes or empty: near the parameters at which
the member passes through the origin it is zoomed at its point nearest to the origin, and then,
away from these parameters, it is pushed to infinity by scaling.  Every point of the deformation
magnifies a point of the old family with the same tangent space, so that structures on tangent
spaces follow along, and members that are affine planes or empty remain so throughout.

## Main results

* `CobordismProgram.span_tangentConeAt_plane`: the tangent space of an affine plane.
* `CobordismProgram.zoomSet_plane`: zooming takes affine planes to affine planes or nothing.
* `CobordismProgram.exists_planeDeformation`: the deformation.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology InnerProductSpace unitInterval

namespace CobordismProgram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- A set is an affine plane in the direction `T`, or empty. -/
def IsPlaneOrEmpty (T : Submodule ℝ E) (M : Set E) : Prop :=
  M = ∅ ∨ ∃ a : E, ∀ x, x ∈ M ↔ x - a ∈ T

omit [FiniteDimensional ℝ E] in
/-- The tangent vectors of an affine plane span its direction. -/
theorem span_tangentConeAt_plane {T : Submodule ℝ E} [FiniteDimensional ℝ T] {M : Set E} {a : E}
    (hM : ∀ x, x ∈ M ↔ x - a ∈ T) {x : E} (hx : x ∈ M) :
    Submodule.span ℝ (tangentConeAt ℝ M x) = T := by
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) fun v hv ↦ Submodule.subset_span ?_
  · obtain ⟨α, F, hF, c, z, -, hmz, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    refine T.closed_of_finiteDimensional.mem_of_tendsto hlim (hmz.mono fun i hi ↦ T.smul_mem _ ?_)
    simpa using T.sub_mem ((hM _).1 hi) ((hM x).1 hx)
  · suffices h : segment ℝ x (x + v) ⊆ M by
      simpa using mem_tangentConeAt_of_segment_subset h
    rintro y ⟨r, t, -, -, hrt, rfl⟩
    refine (hM _).2 ?_
    have hy : r • x + t • (x + v) - a = (x - a) + t • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hrt, one_smul]
      abel
    rw [hy]
    exact T.add_mem ((hM x).1 hx) (T.smul_mem t hv)

omit [TopologicalSpace P] in
/-- Zooming takes an affine plane to a plane in the same direction or to nothing. -/
theorem zoomSet_plane {T : Submodule ℝ E} {p : P → E} {c : P → ℝ} {s : P}
    (hM : IsPlaneOrEmpty T {x | (x, s) ∈ S}) :
    IsPlaneOrEmpty T {x | (x, s) ∈ zoomSet S p c} := by
  rcases hM with hM | ⟨a, ha⟩
  · exact .inl <| eq_empty_of_forall_notMem fun x hx ↦ eq_empty_iff_forall_notMem.1 hM _ hx.1
  by_cases hc : c s = 0
  · by_cases hp : p s - a ∈ T
    · refine .inr ⟨p s, fun x ↦ ?_⟩
      have hspan := span_tangentConeAt_plane ha ((ha _).2 hp)
      simp only [mem_ofPred_eq, zoomSet, zoomPoint, hc, zero_smul, add_zero, forall_const, hspan]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(ha _).2 hp, h⟩⟩
    · exact .inl <| eq_empty_of_forall_notMem fun x hx ↦
        hp ((ha _).1 (by simpa [zoomPoint, hc] using hx.1))
  · refine .inr ⟨p s + (c s)⁻¹ • (a - p s), fun x ↦ ?_⟩
    have hx : x - (p s + (c s)⁻¹ • (a - p s)) = (c s)⁻¹ • (p s + c s • (x - p s) - a) := by
      rw [show p s + c s • (x - p s) - a = c s • (x - p s) - (a - p s) by abel,
        smul_sub _ (c s • (x - p s)) (a - p s),
        smul_smul, inv_mul_cancel₀ hc, one_smul]
      abel
    rw [hx, T.smul_mem_iff (inv_ne_zero hc)]
    simp only [mem_ofPred_eq, zoomSet, zoomPoint, hc, false_imp_iff, and_true]
    exact ha (p s + c s • (x - p s))

/-- **The deformation of a closed family to affine planes.**  A closed family of submanifolds over
a normal space of parameters `P` has a closed family over `P × I` which begins with it and ends
with affine planes or empty members, with a map back to the old family that preserves parameters
and tangent spaces, is constant on the final planes, and is the identity at the beginning.  Members
that are planes or empty stay so. -/
theorem exists_planeDeformation [NormalSpace P] (hS : IsFibrewiseSubmanifold d S)
    (hcl : IsClosed S) :
    ∃ (Z : Set (E × (P × I))) (μ : E × (P × I) → E × P),
      IsFibrewiseSubmanifold d Z ∧ IsClosed Z ∧ Continuous μ ∧
      (∀ q ∈ Z, μ q ∈ S ∧ (μ q).2 = q.2.1 ∧
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ Z} q.1) =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2.1) ∈ S} (μ q).1)) ∧
      (∀ x s, ((x, (s, 0)) ∈ Z ↔ (x, s) ∈ S) ∧ μ (x, (s, 0)) = (x, s)) ∧
      (∀ s, ({x | (x, (s, 1)) ∈ Z} = ∅ ∨ ∃ T : Submodule ℝ E, Module.finrank ℝ T = d ∧
          IsPlaneOrEmpty T {x | (x, (s, 1)) ∈ Z}) ∧
        ∀ x y, (x, (s, 1)) ∈ Z → (y, (s, 1)) ∈ Z → μ (x, (s, 1)) = μ (y, (s, 1))) ∧
      ∀ s T, IsPlaneOrEmpty T {x | (x, s) ∈ S} →
        ∀ t, IsPlaneOrEmpty T {x | (x, (s, t)) ∈ Z} := by
  classical
  obtain ⟨V, p₀, hV, hAV, hp₀, hnear⟩ := exists_nearestPoint hS hcl
  set A : Set P := {s | ((0 : E), s) ∈ S}
  have hA : IsClosed A := hcl.preimage (Continuous.prodMk_right (0 : E))
  obtain ⟨U₁, hU₁, hAU₁, hU₁V⟩ := normal_exists_closure_subset hA hV hAV
  obtain ⟨U₂, hU₂, hU₁U₂, hU₂V⟩ := normal_exists_closure_subset isClosed_closure hV hU₁V
  obtain ⟨U₀, hU₀, hAU₀, hU₀U₁⟩ := normal_exists_closure_subset hA hU₁ hAU₁
  obtain ⟨U₃, hU₃, hU₂U₃, hU₃V⟩ := normal_exists_closure_subset isClosed_closure hV hU₂V
  -- the cut-offs: `ρ` zooms, `θ` extends the centre, `ξ` pushes
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ := exists_continuous_zero_one_of_isClosed hU₁.isClosed_compl
    isClosed_closure (disjoint_compl_left.mono_right hU₀U₁)
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_continuous_zero_one_of_isClosed hU₃.isClosed_compl
    isClosed_closure (disjoint_compl_left.mono_right hU₂U₃)
  obtain ⟨ξ, hξ0, hξ1, hξI⟩ := exists_continuous_zero_one_of_isClosed hA hU₀.isClosed_compl
    (disjoint_compl_right.mono_left hAU₀)
  let p : P → E := fun s ↦ θ s • p₀ s
  have hp : Continuous p := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    by_cases hs : s ∈ closure U₃
    · exact θ.continuous.continuousAt.smul (hp₀.continuousAt (hV.mem_nhds (hU₃V hs)))
    · refine continuousAt_const.congr (f := fun _ ↦ (0 : E)) (eventually_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hs) fun z hz ↦ ?_)
      simp [p, hθ0 (show z ∈ U₃ᶜ from fun h ↦ hz (subset_closure h))]
  have hpeq : ∀ s ∈ U₂, p s = p₀ s := fun s hs ↦ by simp [p, hθ1 (subset_closure hs)]
  have hρU : ∀ s, ρ s ≠ 0 → s ∈ U₂ ∧ s ∈ V := fun s hs ↦ by
    have h : s ∈ U₁ := by_contra fun h ↦ hs (hρ1 h)
    exact ⟨hU₁U₂ (subset_closure h), hU₁V (subset_closure h)⟩
  let τ₁ : P × I → ℝ := fun q ↦ min 1 (2 * (q.2 : ℝ))
  let τ₂ : P × I → ℝ := fun q ↦ max 0 (2 * (q.2 : ℝ) - 1)
  let c₁ : P × I → ℝ := fun q ↦ 1 - τ₁ q * ρ q.1
  let c₂ : P × I → ℝ := fun q ↦ 1 - τ₂ q * ξ q.1
  let p₁ : P × I → E := fun q ↦ p q.1
  let S₁ : Set (E × (P × I)) := Prod.map id Prod.fst ⁻¹' S
  have hS₁ : IsFibrewiseSubmanifold d S₁ := hS.preimage continuous_fst
  have hcl₁ : IsClosed S₁ := hcl.preimage (continuous_id.prodMap continuous_fst)
  have hp₁ : Continuous p₁ := hp.comp continuous_fst
  have hc₁ : Continuous c₁ := by fun_prop
  have hc₂ : Continuous c₂ := by fun_prop
  have hcentre₁ : ∀ q, c₁ q = 0 → (p₁ q, q) ∈ S₁ → ∀ᶠ q' in 𝓝 q, (p₁ q', q') ∈ S₁ := by
    intro q hq _
    have hρq : ρ q.1 ≠ 0 := fun h ↦ by simp [c₁, h] at hq
    filter_upwards [((hU₂.inter hV).preimage continuous_fst).mem_nhds (hρU q.1 hρq)] with q' hq'
    show (p q'.1, q'.1) ∈ S
    rw [hpeq _ hq'.1]
    exact (hnear _ hq'.2).1
  set Z₁ := zoomSet S₁ p₁ c₁ with hZ₁
  -- the origin stays outside the zoomed members
  have h0 : ∀ q, ((0 : E), q) ∈ Z₁ → q.1 ∈ A := by
    intro q hq
    by_contra hA'
    have hm : (p₁ q + c₁ q • ((0 : E) - p₁ q), q.1) ∈ S := hq.1
    by_cases hc : c₁ q = 1
    · exact hA' (by simpa [hc, A] using hm)
    have hρq : ρ q.1 ≠ 0 := fun h ↦ hc (by simp [c₁, h])
    obtain ⟨hU, hsV⟩ := hρU q.1 hρq
    obtain ⟨hpS, hmin, hperp⟩ := hnear q.1 hsV
    have hp1 : p₁ q = p₀ q.1 := hpeq _ hU
    have hpne : p₀ q.1 ≠ 0 := fun h ↦ hA' (by simpa [A, h] using hpS)
    have hτ : τ₁ q * ρ q.1 ≤ 1 ∧ 0 ≤ τ₁ q * ρ q.1 :=
      ⟨mul_le_one₀ (min_le_left _ _) (hρI q.1).1 (hρI q.1).2,
        mul_nonneg (le_min zero_le_one (by linarith [q.2.2.1])) (hρI q.1).1⟩
    by_cases hc0 : c₁ q = 0
    · have hT : (0 : E) - p₁ q ∈
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.1) ∈ S} (p₁ q)) := hq.2 hc0
      rw [hp1] at hT
      have h2 := hperp _ hT
      simp only [zero_sub, inner_neg_right, neg_eq_zero, inner_self_eq_zero] at h2
      exact hpne h2
    · rw [hp1, show p₀ q.1 + c₁ q • ((0 : E) - p₀ q.1) = (1 - c₁ q) • p₀ q.1 by
        module] at hm
      have h2 := hmin _ hm
      rw [norm_smul, Real.norm_of_nonneg (by simp [c₁, hτ.2])] at h2
      have hpos : 0 < c₁ q := lt_of_le_of_ne (by simp [c₁, hτ.1]) (Ne.symm hc0)
      nlinarith [norm_pos_iff.2 hpne]
  have hfib₁ : IsFibrewiseSubmanifold d Z₁ := isFibrewiseSubmanifold_zoomSet hS₁ hp₁ hc₁ hcentre₁
  have hcentre₂ : ∀ q, c₂ q = 0 → ((0 : E), q) ∈ Z₁ → ∀ᶠ q' in 𝓝 q, ((0 : E), q') ∈ Z₁ :=
    fun q hq hqZ ↦ absurd hq (by simp [c₂, hξ0 (h0 q hqZ)])
  set Z := zoomSet Z₁ (fun _ ↦ (0 : E)) c₂ with hZ
  let μ : E × (P × I) → E × P := fun q ↦
    Prod.map id Prod.fst (zoomPoint p₁ c₁ (zoomPoint (fun _ ↦ (0 : E)) c₂ q))
  have hone : ∀ s, τ₁ (s, 1) = 1 ∧ τ₂ (s, 1) = 1 := fun s ↦ by norm_num [τ₁, τ₂]
  have hzero : ∀ s, τ₁ (s, 0) = 0 ∧ τ₂ (s, 0) = 0 := fun s ↦ by norm_num [τ₁, τ₂]
  refine ⟨Z, μ, isFibrewiseSubmanifold_zoomSet hfib₁ continuous_const hc₂ hcentre₂,
    isClosed_zoomSet hfib₁ (isClosed_zoomSet hS₁ hcl₁ hp₁ hc₁ hcentre₁) continuous_const hc₂
      hcentre₂,
    (continuous_id.prodMap continuous_fst).comp ((continuous_zoomPoint hp₁ hc₁).comp
      (continuous_zoomPoint continuous_const hc₂)), fun q hq ↦ ⟨hq.1.1, rfl, ?_⟩,
    fun x s ↦ ⟨?_, ?_⟩, fun s ↦ ?_, fun s T hT t ↦ ?_⟩
  · rw [span_tangentConeAt_zoomSet hfib₁ continuous_const hc₂ hcentre₂ hq,
      span_tangentConeAt_zoomSet hS₁ hp₁ hc₁ hcentre₁ hq.1]
    rfl
  · rw [hZ, mem_zoomSet_iff_of_eq_one (by simp [c₂, hzero s]), hZ₁,
      mem_zoomSet_iff_of_eq_one (by simp [c₁, hzero s])]
    rfl
  · simp [μ, zoomPoint, c₁, c₂, hzero s]
  · by_cases hξs : ξ s = 1
    · have hempty : {x | (x, (s, (1 : I))) ∈ Z} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        have h1 := hx.1
        simp only [zoomPoint, c₂, (hone s).2, hξs, mul_one, sub_self, zero_smul, add_zero] at h1
        have h2 : ξ s = 0 := hξ0 (h0 _ h1)
        simp [hξs] at h2
      exact ⟨.inl hempty, fun x y hx _ ↦ absurd hx (eq_empty_iff_forall_notMem.1 hempty x)⟩
    have hsU₀ : s ∈ U₀ := by_contra fun h ↦ hξs (hξ1 h)
    have hρs : ρ s = 1 := hρ0 (subset_closure hsU₀)
    obtain ⟨hU, hsV⟩ := hρU s (by simp [hρs])
    have hc₁0 : c₁ (s, 1) = 0 := by simp [c₁, (hone s).1, hρs]
    have hc₂0 : c₂ (s, 1) ≠ 0 := by
      simp only [c₂, (hone s).2, one_mul]
      exact sub_ne_zero.2 (Ne.symm hξs)
    obtain ⟨hpS, -, -⟩ := hnear s hsV
    have hps : p₁ (s, (1 : I)) = p₀ s := hpeq _ hU
    refine ⟨.inr ⟨_, hS.finrank_span_tangentConeAt hpS, ?_⟩, fun x y hx hy ↦ ?_⟩
    · refine zoomSet_plane (.inr ⟨p₀ s, fun x ↦ ?_⟩)
      show (x, (s, (1 : I))) ∈ zoomSet S₁ p₁ c₁ ↔ _
      simp only [zoomSet, zoomPoint, mem_ofPred_eq, hc₁0, zero_smul, add_zero, forall_const, hps]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpS, h⟩⟩
    · simp [μ, zoomPoint, hc₁0]
  · exact zoomSet_plane (zoomSet_plane hT)

end CobordismProgram
