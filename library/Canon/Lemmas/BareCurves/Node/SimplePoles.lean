/-
Fields along a curve with simple poles.
-/
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.BareCurves.Node.Transition
import Canon.Lemmas.BareCurves.Node.Velocities

/-!
# Fields with simple poles

In flat coordinates a curve is a complex line near a node, and a family of curves that branch off
there begins to move by a field with a simple pole.  The poles of two such fields cancel each other,
if their directions are multiples of each other.

## Main definitions

* `BareCurves.HasPole`: fields with a simple pole.

## Main results

* `BareCurves.IsFlatChart.hasPole`: velocities with a simple pole.
* `BareCurves.HasPole.exists_contMDiffAt`: the difference of two fields with simple poles.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J₁ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

section Pole

variable {S : Type} [TopologicalSpace S]

/-- Near `p` the surface `u` is the line of `e` in the coordinates `φ`, and the field `n` has a
simple pole in the direction `f`, up to the values of `Z`. -/
structure HasPole (φ Z : X → Fin 3 → ℂ) (u : S → X) (n : S → E) (p : S)
    (l : (Fin 3 → ℂ) →L[ℂ] ℂ) (e f : Fin 3 → ℂ) : Prop where
  map_eq_one : l e = 1
  zero : φ (u p) = 0
  contMDiffAt : ∀ᶠ x in 𝓝 (u p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ φ x
  contMDiffAt_field : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Z (u p)
  eventually : ∀ᶠ q in 𝓝 p, φ (u q) = l (φ (u q)) • e ∧ (q ≠ p → l (φ (u q)) ≠ 0 ∧
    coordDeriv φ (u q) (n q) = (l (φ (u q)))⁻¹ • f + Z (u q))

/-- Near `p` the coordinate of the surface is small, and it has no zeros off `p`. -/
private theorem HasPole.tendsto {φ Z : X → Fin 3 → ℂ} {u : S → X} {n : S → E} {p : S}
    {l : (Fin 3 → ℂ) →L[ℂ] ℂ} {e f : Fin 3 → ℂ} (h : HasPole φ Z u n p l e f)
    (hu : ContinuousAt u p) : Tendsto (fun q => l (φ (u q))) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h1 : ContinuousAt (fun q => l (φ (u q))) p := l.continuous.continuousAt.comp
      (h.contMDiffAt.self_of_nhds.continuousAt.comp hu)
    have h2 : l (φ (u p)) = 0 := by rw [h.zero, map_zero]
    exact (h2 ▸ h1.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds h.eventually, self_mem_nhdsWithin] with q hq hqp
      using (hq.2 hqp).1

variable [ChartedSpace (EuclideanHalfSpace 2) S] {φ ψ Z₁ Z₂ : X → Fin 3 → ℂ} {u : S → X}
  {n₁ n₂ : S → E} {p : S}
  {l l' : (Fin 3 → ℂ) →L[ℂ] ℂ} {e f e' f' : Fin 3 → ℂ} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
  (hT : IsTransition E φ ψ (u p) Φ) (h₁ : HasPole φ Z₁ u n₁ p l' e' f')
  (h₂ : HasPole ψ Z₂ u n₂ p l e f) (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p)
include hT h₁ h₂ hu

/-- The change of coordinates preserves the line of the surface. -/
theorem HasPole.exists_smul_eq [NeBot (𝓝[≠] p)] :
    ∃ s : ℂ, s ≠ 0 ∧ fderiv ℝ Φ 0 e = s • e' := by
  have h3 : HasFDerivAt Φ (fderiv ℝ Φ 0) ((0 : ℂ) • e) := by
    rw [zero_smul]
    exact (hT.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h4 := (hasDerivAt_comp_smul h3 fun z => map_complex_smul hT.fderiv_I_smul.self_of_nhds z
    e).tendsto_slope_zero.comp (h₂.tendsto hu.continuousAt)
  have h5 : ∀ᶠ q in 𝓝[≠] p, l' ((l (ψ (u q)))⁻¹ • φ (u q)) • e' = (l (ψ (u q)))⁻¹ • φ (u q) := by
    filter_upwards [nhdsWithin_le_nhds h₁.eventually] with q hq
    rw [map_smul, smul_assoc, ← hq.1]
  have h6 : Tendsto (fun q => (l (ψ (u q)))⁻¹ • φ (u q)) (𝓝[≠] p) (𝓝 (fderiv ℝ Φ 0 e)) := by
    refine h4.congr' ?_
    filter_upwards [nhdsWithin_le_nhds h₂.eventually,
      nhdsWithin_le_nhds (hu.continuousAt.eventually hT.eq)] with q hq hq'
    simp [← hq.1, hT.zero, hq'.1]
  have h7 := tendsto_nhds_unique (h6.congr' (h5.mono fun q hq => hq.symm))
    (((l'.continuous.tendsto _).comp h6).smul_const e')
  refine ⟨l' (fderiv ℝ Φ 0 e), fun h8 => ?_, h7⟩
  rw [h8, zero_smul] at h7
  have h9 := h₂.map_eq_one
  rw [hT.injective (h7.trans (map_zero _).symm), map_zero] at h9
  exact zero_ne_one h9

/-- **The poles cancel.** -/
theorem HasPole.exists_contMDiffAt {s t : ℂ} (hs : s ≠ 0) (he : fderiv ℝ Φ 0 e = s • e')
    (hf : fderiv ℝ Φ 0 f = t • f') {c : ℝ} (hc : s * t = c) :
    ∃ Q : S → Fin 3 → ℂ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ Q p ∧
      (∀ᶠ q in 𝓝 p, q ≠ p → coordDeriv φ (u q) (n₂ q - c • n₁ q) = Q q) ∧
      ∃ k : ℂ, Q p = fderiv ℝ (fderiv ℝ Φ) 0 e f + k • f' +
        (fderiv ℝ Φ 0 (Z₂ (u p)) - c • Z₁ (u p)) := by
  obtain ⟨g, hg, ⟨k, hk⟩, hgq⟩ := exists_contDiffAt_sub hT.contDiffAt hT.fderiv_I_smul hT.zero
    h₁.map_eq_one hs he hf
  have h0 : l (ψ (u p)) = 0 := by rw [h₂.zero, map_zero]
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => ψ (u q)) p :=
    h₂.contMDiffAt.self_of_nhds.comp p hu
  have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun q => l (ψ (u q))) p :=
    (l.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp p h1
  have h3 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) ∞
      (fun q => fderiv ℝ Φ (ψ (u q))) p :=
    (hT.contDiffAt.self_of_nhds.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp_of_eq h1 h₂.zero
  refine ⟨fun q => g (l (ψ (u q))) + (fderiv ℝ Φ (ψ (u q)) (Z₂ (u q)) - c • Z₁ (u q)), ?_, ?_, k,
    ?_⟩
  · exact (hg.contMDiffAt.comp_of_eq h2 h0).add ((h3.clm_apply (h₂.contMDiffAt_field.comp p hu)).sub
      ((contDiff_const_smul c).contMDiff.contMDiffAt.comp p (h₁.contMDiffAt_field.comp p hu)))
  · filter_upwards [h₁.eventually, h₂.eventually, hu.continuousAt.eventually hT.eq,
      (h₂.zero ▸ h1.continuousAt.tendsto).eventually hT.fderiv_I_smul,
      (h0 ▸ h2.continuousAt.tendsto).eventually hgq] with q hq₁ hq₂ hq hqI hqg hqp
    obtain ⟨h4, h5⟩ := hq₁.2 hqp
    obtain ⟨h6, h7⟩ := hq₂.2 hqp
    have h8 := hqg h6
    rw [← hq₂.1, ← hq.1] at h8
    rw [← h8, map_sub, map_smul, h5, hq.2, h7, map_add, map_complex_smul hqI, hc, mul_smul,
      Complex.coe_smul]
    module
  · simp only [h₂.zero, map_zero, hk]

end Pole

/-- The velocity in coordinates. -/
private theorem coordDeriv_velocity {c : ℝ → X} {t : ℝ} {χ : X → Fin 3 → ℂ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t)
    (hχ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) χ (c t)) :
    coordDeriv χ (c t) (velocity E c t) = deriv (χ ∘ c) t := by
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t hχ hc]
  rfl

section Field

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Fields with smooth coordinates are smooth. -/
theorem IsFlatChart.contMDiffAt_of_coordDeriv [IsManifold 𝓘(ℝ, E) ∞ X] (hE : Module.finrank ℝ E = 6)
    (h : IsFlatChart J₁ i φ U) {u : S → X} {w : S → E} {Q : S → Fin 3 → ℂ} {p : S}
    (hp : (0, u p) ∈ U) (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p)
    (hQ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ Q p)
    (hw : ∀ᶠ q in 𝓝 p, coordDeriv (φ 0) (u q) (w q) = Q q) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have : Nonempty X := ⟨u p⟩
  obtain ⟨Z, G, hZ, hG, hGφ, hφG⟩ := h.exists_inverse hE
  have hGs {y : Fin 3 → ℂ} (hy : ((0 : ℝ), y) ∈ Z) :
      ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) ∞ (G 0) y :=
    (hG.contMDiffAt (hZ.mem_nhds hy)).comp (f := Prod.mk 0) y
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => φ 0 (u q)) p :=
    (h.contMDiffAt_slice hp).comp p hu
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : ℝ × S => φ 0 (u q.2) + q.1 • Q q.2) (0, p) :=
    (h1.comp (0, p) contMDiffAt_snd).add (contMDiffAt_fst.smul (hQ.comp (0, p) contMDiffAt_snd))
  have h3 := contMDiffAt_velocity_path (c := fun s q => G 0 (φ 0 (u q) + s • Q q))
    ((hGs (hφG _ hp).1).comp_of_eq h2 (by simp))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hw, (h.isOpen.preimage (by fun_prop : Continuous fun x : X =>
    ((0 : ℝ), x))).mem_nhds hp |> hu.continuousAt.eventually] with q hq hqU
  obtain ⟨h4, h5⟩ := hφG _ hqU
  have h6 : G 0 (φ 0 (u q) + (0 : ℝ) • Q q) = u q := by simpa using h5
  have hl : HasDerivAt (fun s : ℝ => φ 0 (u q) + s • Q q) (Q q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q q)).const_add (φ 0 (u q))
  have h7 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => G 0 (φ 0 (u q) + s • Q q)) 0 :=
    ((hGs h4).mdifferentiableAt (by simp)).comp_of_eq (f := fun s : ℝ => φ 0 (u q) + s • Q q)
      0 hl.differentiableAt.mdifferentiableAt (by simp)
  have h8 := coordDeriv_velocity h7 (χ := φ 0)
    ((h.contMDiffAt_slice (q := (0, _)) (h6.symm ▸ hqU)).mdifferentiableAt (by simp))
  have h9 : (φ 0 ∘ fun s : ℝ => G 0 (φ 0 (u q) + s • Q q)) =ᶠ[𝓝 0]
      fun s : ℝ => φ 0 (u q) + s • Q q := by
    have h10 : ContinuousAt (fun s : ℝ => ((0 : ℝ), φ 0 (u q) + s • Q q)) 0 := by fun_prop
    filter_upwards [h10.eventually (hZ.mem_nhds (by simpa using h4))] with s hs
      using (hGφ _ hs).2
  have h10 : w q = velocity E (fun s : ℝ => G 0 (φ 0 (u q) + s • Q q)) 0 := by
    rw [h9.deriv_eq, hl.deriv, h6] at h8
    exact (h.injective_mfderiv (0, u q) hqU (h8.trans hq.symm)).symm
  have h11 {x : X} {v : E} (hx : x = u q) (hv : w q = v) :
      (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨x, v⟩ := by
    subst hx hv
    rfl
  exact h11 h6 h10

end Field

/-- The coordinates of a moving point, in coordinates that move too. -/
private theorem IsFlatChart.deriv_comp (h : IsFlatChart J₁ i φ U) {c : ℝ → X}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c 0) (hU : (0, c 0) ∈ U) :
    deriv (fun r => φ r (c r)) 0 =
      deriv (fun r => φ r (c 0)) 0 + coordDeriv (φ 0) (c 0) (velocity E c 0) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : ℝ × ℝ => φ q.1 (c q.2)) (0, 0) :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hU)).comp (f := fun q : ℝ × ℝ => (q.1, c q.2))
      (0, 0) (contMDiffAt_fst.prodMk (hc.comp (0, 0) contMDiffAt_snd))
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => φ q.1 (c q.2)) (0, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiffAt.differentiableAt (by simp)
  have h3 (v : ℝ × ℝ) : HasDerivAt (fun r : ℝ => φ (r * v.1) (c (r * v.2)))
      (fderiv ℝ (fun q : ℝ × ℝ => φ q.1 (c q.2)) (0, 0) v) 0 := by
    have h3 : HasDerivAt (fun r : ℝ => (r * v.1, r * v.2)) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).prodMk
        ((hasDerivAt_id (0 : ℝ)).mul_const v.2)
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 h2.hasFDerivAt h3 (by simp)
  have h4 := (h3 (1, 1)).deriv
  have h5 := (h3 (1, 0)).deriv
  have h6 := (h3 (0, 1)).deriv
  simp only [mul_one, mul_zero] at h4 h5 h6
  rw [coordDeriv_velocity (hc.mdifferentiableAt (by simp))
    ((h.contMDiffAt_slice hU).mdifferentiableAt (by simp)), h4, h5]
  refine Eq.trans ?_ (congrArg (_ + ·) h6.symm)
  rw [← map_add]
  simp

/-- The velocity of the coordinates of a point is smooth. -/
private theorem IsFlatChart.contMDiffAt_deriv [IsManifold 𝓘(ℝ, E) ∞ X]
    (h : IsFlatChart J₁ i φ U) {x : X} (hx : (0, x) ∈ U) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun x => deriv (fun r => φ r x) 0) x := by
  have h1 := (contMDiff_snd_tangentBundle_modelSpace (Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)).contMDiffAt.comp x
    (contMDiffAt_velocity_path (c := φ) (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)))
  refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
  exact fderiv_apply_one_eq_deriv.symm.trans
    (congrArg (fun L : ℝ →L[ℝ] Fin 3 → ℂ => L 1) mfderiv_eq_fderiv.symm)

/-- On the threefold the velocity of the coordinates is real. -/
theorem IsFlatChart.im_deriv_eq_zero (h : IsFlatChart J₁ i φ U) {x : X} (hx : (0, x) ∈ U)
    (hi : x ∈ range i) (j : Fin 3) : (deriv (fun r => φ r x) 0 j).im = 0 := by
  let A : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj j)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun r => φ r x) 0 :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).comp (f := fun r : ℝ => (r, x)) 0
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 : (fun r => A (φ r x)) =ᶠ[𝓝 0] fun _ => 0 := by
    have h3 : Continuous fun r : ℝ => (r, x) := by fun_prop
    filter_upwards [h3.continuousAt.eventually (h.isOpen.mem_nhds hx)] with r hr
      using (h.mem_range_iff _ hr).1 hi j
  have h3 := (A.hasFDerivAt.comp_hasDerivAt 0
    (h1.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
  exact h3.symm.trans (h2.deriv_eq.trans (deriv_const 0 0))

/-- The velocity of a family that moves in a line of the coordinates has a pole. -/
theorem IsFlatChart.hasPole [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
    (h : IsFlatChart J₁ i φ U) {path : ℝ → S → X}
    {α : ℂ → S} {H : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : 0 ∈ H) (hH : α '' H ∈ 𝓝 (α 0))
    {l : (Fin 3 → ℂ) →L[ℂ] ℂ} {e f : Fin 3 → ℂ} (hl : l e = 1)
    (hα : ∀ r ∈ ball (0 : ℝ) (ρ ^ 2), ∀ a ∈ H, |r| ≤ ρ * ‖a‖ →
      (r, path r (α a)) ∈ U ∧ φ r (path r (α a)) = a • e + (r / a : ℂ) • f)
    (hp : ∀ a ∈ H, α a ≠ α 0 → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => path r (α a)) 0) :
    HasPole (φ 0) (fun x => -deriv (fun r => φ r x) 0) (path 0)
      (fun p => velocity E (fun r => path r p) 0) (α 0) l e f := by
  have h1 {a : ℂ} (ha : a ∈ H) : (0, path 0 (α a)) ∈ U ∧ φ 0 (path 0 (α a)) = a • e := by
    simpa using hα 0 (by simpa using pow_pos hρ 2) a ha (by simp; positivity)
  have h2 : ∀ᶠ x in 𝓝 (path 0 (α 0)), (0, x) ∈ U :=
    (h.isOpen.preimage (by fun_prop : Continuous fun x : X => ((0 : ℝ), x))).mem_nhds (h1 h0).1
  refine ⟨hl, by simpa using (h1 h0).2, h2.mono fun x hx => h.contMDiffAt_slice hx,
    (h.contMDiffAt_deriv (h1 h0).1).neg, ?_⟩
  filter_upwards [hH] with q hq
  obtain ⟨a, ha, rfl⟩ := hq
  have h3 : l (φ 0 (path 0 (α a))) = a := by rw [(h1 ha).2, map_smul, hl, smul_eq_mul, mul_one]
  rw [h3]
  refine ⟨(h1 ha).2, fun hne => ?_⟩
  have ha0 : a ≠ 0 := fun h => hne (h ▸ rfl)
  refine ⟨ha0, ?_⟩
  have h4 := h.deriv_comp (hp a ha hne) (h1 ha).1
  have h5 : (fun r => φ r (path r (α a))) =ᶠ[𝓝 0] fun r => a • e + (r / a : ℂ) • f := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (pow_pos hρ 2),
      ball_mem_nhds (0 : ℝ) (mul_pos hρ (norm_pos_iff.2 ha0))] with r hr hr'
      using (hα r hr a ha (mem_ball_zero_iff.1 hr').le).2
  have h6 : HasDerivAt (fun r : ℝ => a • e + (r / a : ℂ) • f) (a⁻¹ • f) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).div_const a).smul_const f).const_add
      (a • e)
  rw [h5.deriv_eq, h6.deriv] at h4
  rw [h4]
  abel

/-- The coordinates of tangent vectors are arbitrary. -/
theorem IsFlatChart.exists_coordDeriv_eq (h : IsFlatChart J₁ i φ U)
    (hE : Module.finrank ℝ E = 6) {x : X} (hx : (0, x) ∈ U) (y : Fin 3 → ℂ) :
    ∃ V : E, coordDeriv (φ 0) x V = y := by
  have hE' : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℂ) := by
    rw [hE, Module.finrank_pi_fintype]
    simp
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hE]; norm_num)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (coordDeriv (E := E) (φ 0) x).toLinearMap) hE').1 (h.injective_mfderiv _ hx) y

/-- The real vectors are tangent to the threefold. -/
theorem IsFlatChart.exists_threefoldDeriv_eq_of_im [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (h : IsFlatChart J₁ i φ U)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {m : M} (hm : (0, i m) ∈ U) {V : E}
    (hV : ∀ j, (coordDeriv (E := E) (φ 0) (i m) V j).im = 0) : ∃ v, threefoldDeriv i m v = V := by
  have h0 (v) (j : Fin 3) : (coordDeriv (E := E) (φ 0) (i m) (threefoldDeriv i m v) j).im = 0 :=
    h.im_mfderiv_eq_zero hm (hi.contMDiff.mdifferentiable (by simp) m) v j
  have h1 : Function.Injective (coordDeriv (E := E) (φ 0) (i m)) := h.injective_mfderiv _ hm
  let R : (Fin 3 → ℂ) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun j => Complex.reLm.comp (LinearMap.proj j)
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ :=
    R.comp ((coordDeriv (E := E) (φ 0) (i m)).comp (threefoldDeriv i m)).toLinearMap
  have h2 {v w : Fin 3 → ℂ} (hv : ∀ j, (v j).im = 0) (hw : ∀ j, (w j).im = 0) (hvw : R v = R w) :
      v = w := funext fun j => Complex.ext (congrFun hvw j) ((hv j).trans (hw j).symm)
  have h3 : Function.Injective L := fun v w hvw => by
    have h4 := h1 (h2 (h0 v) (h0 w) hvw)
    exact (hi.isImmersion.injective_mfderiv (by simp) m) h4
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h3
    (R (coordDeriv (E := E) (φ 0) (i m) V))
  exact ⟨v, h1 (h2 (h0 v) hV hv)⟩

section Tangents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {φ Z : X → Fin 3 → ℂ} {u : S → X} {n : S → E} {p : S} {l : (Fin 3 → ℂ) →L[ℂ] ℂ}
  {e f : Fin 3 → ℂ} (h : HasPole φ Z u n p l e f) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
include h hu

/-- The tangent vectors of the surface are multiples of `e`. -/
private theorem HasPole.eventually_coordDeriv_eq : ∀ᶠ q in 𝓝 p, ∀ v,
    coordDeriv φ (u q) (curveDeriv (E := E) u q v) =
      l (coordDeriv φ (u q) (curveDeriv (E := E) u q v)) • e := by
  let T : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := (l.smulRight e).restrictScalars ℝ
  filter_upwards [eventually_eventually_nhds.2 h.eventually,
    hu.continuous.continuousAt.eventually h.contMDiffAt] with q hq hφ v
  have h1 : φ ∘ u =ᶠ[𝓝 q] T ∘ (φ ∘ u) := hq.mono fun q hq => hq.1
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (u q) := hφ.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u q := hu.mdifferentiable (by simp) q
  have h4 := mfderiv_comp q h2 h3
  have h5 := h1.mfderiv_eq.trans (mfderiv_comp q T.mdifferentiableAt (h2.comp q h3))
  rw [h4, ContinuousLinearMap.mfderiv_eq] at h5
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => L v) h5

/-- The multiples of `e` are tangent to the surface. -/
theorem HasPole.mem_range {V : E} (hi : Function.Injective (coordDeriv (E := E) φ (u p)))
    (hup : Function.Injective (curveDeriv (E := E) u p)) {z : ℂ}
    (hV : coordDeriv φ (u p) V = z • e) : V ∈ range (curveDeriv (E := E) u p) := by
  have h1 := (h.eventually_coordDeriv_eq hu).self_of_nhds
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := ((l.restrictScalars ℝ).comp
    ((coordDeriv (E := E) φ (u p)).comp (curveDeriv u p))).toLinearMap
  have h2 : Function.Injective L := fun v w hvw => by
    refine hup (hi ?_)
    rw [h1 v, h1 w]
    exact congrArg (· • e) hvw
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h2 z
  refine ⟨v, hi ?_⟩
  rw [h1 v, hV]
  exact congrArg (· • e) hv

/-- Near the pole the field is not tangent to the surface. -/
theorem HasPole.eventually_notMem_range {m : (Fin 3 → ℂ) →L[ℂ] ℂ} (hm : m e = 0)
    (hm' : m f ≠ 0) : ∀ᶠ q in 𝓝[≠] p, n q ∉ range (curveDeriv (E := E) u q) := by
  have h1 : Tendsto (fun q => l (φ (u q)) * m (Z (u q))) (𝓝[≠] p) (𝓝 (0 * m (Z (u p)))) :=
    ((h.tendsto hu.continuous.continuousAt).mono_right nhdsWithin_le_nhds).mul
      ((m.continuous.continuousAt.comp (h.contMDiffAt_field.continuousAt.comp
        hu.continuous.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds h.eventually, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (h.eventually_coordDeriv_eq hu),
    h1.eventually (isOpen_ne.mem_nhds (show 0 * m (Z (u p)) ≠ -m f by
      simpa [eq_comm] using hm'))] with q hq hqp hd hne
  rintro ⟨v, hv⟩
  obtain ⟨h2, h3⟩ := hq.2 hqp
  have h4 := congrArg m (hd v)
  rw [hv, h3, map_smul, hm, smul_zero, map_add, map_smul, smul_eq_mul] at h4
  refine hne ?_
  field_simp at h4
  linear_combination h4

end Tangents

end BareCurves
