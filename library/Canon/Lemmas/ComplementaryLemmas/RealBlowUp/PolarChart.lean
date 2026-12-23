/-
Polar coordinates around a submanifold: the normal direction of a point of radius zero.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Inward
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalChart

/-!
# Polar coordinates around a submanifold

Let `ι : Y → X` and `π : B → X` be maps of manifolds.  Polar coordinates for `π` around `ι` near a
point `b` are coordinates `θ` of `B` in `Y × [0, ∞) × Sᵏ` and coordinates `Φ` of `X` in `Y × ℝᵏ⁺¹`,
in which `ι` is the zero section and `π` is `(y, r, u) ↦ (y, r u)`.

## Main results

* `ComplementaryLemmas.RealBlowUp.IsPolarAt`: polar coordinates near a point.
* `ComplementaryLemmas.RealBlowUp.IsPolarAt.sameRay`: at a point of radius zero, the ray of the normal
  space of `Y` that contains the values of the derivative of `π` on inward vectors is the ray of the
  direction `u` of the point.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]

/-- A function that is nonnegative near a zero has a nonnegative derivative along every tangent
vector that points into the manifold. -/
theorem hasMFDerivAt_nonneg_of_inward {g : B → ℝ} {b : B} {L : E' →L[ℝ] ℝ}
    (hg : HasMFDerivAt I' 𝓘(ℝ, ℝ) g b L) (h0 : g b = 0) (hpos : ∀ᶠ c in 𝓝 b, 0 ≤ g c) {v : E'}
    (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I' b b + t • v ∈ range I') : 0 ≤ L v := by
  have h1 : HasFDerivWithinAt (writtenInExtChartAt I' 𝓘(ℝ, ℝ) b g) L (range I')
    (extChartAt I' b b) := hg.2
  have h3 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).continuousAt
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.lim (l := 𝓝[>] (0 : ℝ)) (c := fun t => t⁻¹) (d := fun t => t • v) (v := v) h3 hv ?_
  · refine ge_of_tendsto h2 ?_
    have h4 : Tendsto (fun t : ℝ => extChartAt I' b b + t • v) (𝓝[>] 0)
        (𝓝[range I'] (extChartAt I' b b)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add h3, hv⟩
    have h5 : Tendsto (extChartAt I' b).symm (𝓝[range I'] (extChartAt I' b b)) (𝓝 b) := by
      have := (continuousAt_extChartAt_symm (I := I') b).continuousWithinAt.tendsto (s := range I')
      rwa [extChartAt_to_inv] at this
    filter_upwards [self_mem_nhdsWithin, (h5.comp h4).eventually hpos] with t ht h6
    have h7 : writtenInExtChartAt I' 𝓘(ℝ, ℝ) b g (extChartAt I' b b) = 0 := by
      show g ((extChartAt I' b).symm (extChartAt I' b b)) = 0
      rw [extChartAt_to_inv, h0]
    rw [h7, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) h6
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- Polar coordinates for `π : B → X` around `ι : Y → X` near the point `b` of radius zero. -/
structure IsPolarAt (ι : Y → X) (π : B → X) (Φ : Y × 𝔼 (k + 1) → X)
    (θ : B → Y × EuclideanHalfSpace 1 × 𝕊 k) (b : B) : Prop where
  isNormalAt : IsNormalAt I K ι Φ (θ b).1
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt I' (polarModel K k) ∞ θ b
  radius : halfLineCoord (θ b).2.1 = 0
  eventually_eq : ∀ᶠ c in 𝓝 b, π c = Φ (polar (θ c))

namespace IsPolarAt

variable {I I' K} {ι : Y → X} {π : B → X} {Φ : Y × 𝔼 (k + 1) → X}
  {θ : B → Y × EuclideanHalfSpace 1 × 𝕊 k} {b : B}

/-- The polar coordinates of a point of radius zero, as a point of the zero section. -/
theorem polar_eq (h : IsPolarAt I I' K ι π Φ θ b) : polar (θ b) = ((θ b).1, 0) :=
  Prod.ext rfl (polar_snd_eq_zero_iff.2 h.radius)

/-- Polar coordinates near a point are polar coordinates near each point of radius zero near it. -/
theorem eventually (h : IsPolarAt I I' K ι π Φ θ b) :
    ∀ᶠ c in 𝓝 b, halfLineCoord (θ c).2.1 = 0 → IsPolarAt I I' K ι π Φ θ c := by
  have h1 : Tendsto (fun c => (θ c).1) (𝓝 b) (𝓝 (θ b).1) :=
    (continuous_fst.continuousAt.comp h.isLocalDiffeomorphAt.contMDiffAt.continuousAt).tendsto
  filter_upwards [h1.eventually h.isNormalAt.eventually,
    eventually_isLocalDiffeomorphAt h.isLocalDiffeomorphAt,
    eventually_eventually_nhds.2 h.eventually_eq] with c hc₁ hc₂ hc₃ hc using ⟨hc₁, hc₂, hc, hc₃⟩

/-- The derivative of `π` at a point of radius zero with the direction `u` sends a vector with the
polar coordinates `(w, t, v)` to the sum of the tangent vector `w` of `Y` and `t` times the normal
vector `u`. -/
theorem deriv_eq (h : IsPolarAt I I' K ι π Φ θ b) (v : E') :
    deriv I I' π b v = deriv I K ι (θ b).1 (deriv (polarModel K k) I' θ b v).1 +
      (deriv (polarModel K k) I' θ b v).2.1 0 •
        deriv I (normalModel K (k + 1)) Φ ((θ b).1, 0) (0, ((θ b).2.2 : 𝔼 (k + 1))) := by
  let D : E' →L[ℝ] F × 𝔼 1 × 𝔼 k := deriv (polarModel K k) I' θ b
  have hD : HasMFDerivAt I' (polarModel K k) θ b D :=
    (h.isLocalDiffeomorphAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : deriv I I' π b v = deriv I (normalModel K (k + 1)) Φ ((θ b).1, 0)
      (deriv (normalModel K (k + 1)) (polarModel K k) polar (θ b) (D v)) := by
    have h2 : MDifferentiableAt (normalModel K (k + 1)) I Φ (polar (θ b)) :=
      h.polar_eq ▸ h.isNormalAt.isLocalDiffeomorphAt.mdifferentiableAt (by simp)
    have h3 := h2.hasMFDerivAt.comp b
      (((contMDiff_polar K).mdifferentiable (by simp) (θ b)).hasMFDerivAt.comp b hD)
    have h4 : π =ᶠ[𝓝 b] Φ ∘ polar ∘ θ := h.eventually_eq
    rw [← h.polar_eq]
    exact congrArg (fun L : E' →L[ℝ] E => L v) (h4.mfderiv_eq.trans h3.mfderiv)
  rw [h1, h.isNormalAt.deriv_zero, ← map_smul, ← map_add]
  refine congrArg _ ((mfderiv_polar_apply K h.radius (D v)).trans (Prod.ext ?_ ?_))
  · simp [D]
  · simp [D]

/-- The derivative of `π` sends an inward vector at a point of radius zero with the direction `u` to
the sum of a tangent vector of `Y` and a multiple `≥ 0` of the normal vector `u`. -/
theorem exists_deriv_eq (h : IsPolarAt I I' K ι π Φ θ b) {v : E'}
    (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I' b b + t • v ∈ range I') :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ w : F, deriv I I' π b v = deriv I K ι (θ b).1 w +
      s • deriv I (normalModel K (k + 1)) Φ ((θ b).1, 0) (0, ((θ b).2.2 : 𝔼 (k + 1))) := by
  let D : E' →L[ℝ] F × 𝔼 1 × 𝔼 k := deriv (polarModel K k) I' θ b
  have hD : HasMFDerivAt I' (polarModel K k) θ b D :=
    (h.isLocalDiffeomorphAt.mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨_, ?_, _, h.deriv_eq v⟩
  exact hasMFDerivAt_nonneg_of_inward I' (g := fun c => halfLineCoord (θ c).2.1)
    (L := (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ (𝔼 1) (𝔼 k)).comp
        ((ContinuousLinearMap.snd ℝ F (𝔼 1 × 𝔼 k)).comp D)))
    ((hasMFDerivAt_coord (θ b).2.1).comp b ((hasMFDerivAt_fst (θ b).2).comp b
      ((hasMFDerivAt_snd (θ b)).comp b hD))) h.radius
    (.of_forall fun c => halfLineCoord_nonneg _) hv

/-- **The ray of a point of radius zero.**  A ray of the normal space of `Y` that contains the
values of the derivative of `π` on the inward vectors at `b`, not all of them zero, is the ray of
the direction of the point `b`. -/
theorem sameRay (h : IsPolarAt I I' K ι π Φ θ b)
    {r : Module.Ray ℝ (TangentSpace I (ι (θ b).1) ⧸ tangentImage I K ι (θ b).1)}
    (h₁ : ∀ v : E', (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I' b b + t • v ∈ range I') →
      SameRay ℝ ((tangentImage I K ι (θ b).1).mkQ (deriv I I' π b v)) r.someVector)
    (h₂ : ∃ v : E', (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I' b b + t • v ∈ range I') ∧
      (tangentImage I K ι (θ b).1).mkQ (deriv I I' π b v) ≠ 0) :
    SameRay ℝ (normalDir I K ι Φ (θ b).1 ((θ b).2.2 : 𝔼 (k + 1))) r.someVector := by
  obtain ⟨v, hv, hv0⟩ := h₂
  obtain ⟨s, hs, w, hw⟩ := h.exists_deriv_eq hv
  have h3 : (tangentImage I K ι (θ b).1).mkQ (deriv I I' π b v) =
      s • normalDir I K ι Φ (θ b).1 ((θ b).2.2 : 𝔼 (k + 1)) := mkQ_eq_smul hw ⟨w, rfl⟩
  have h4 : s ≠ 0 := fun h => hv0 (by rw [h3, h, zero_smul])
  have h5 := (h3 ▸ h₁ v hv).pos_smul_left (inv_pos.2 (hs.lt_of_ne h4.symm))
  rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at h5

end IsPolarAt

end ComplementaryLemmas.RealBlowUp
