/-
Coordinates near a curve beside a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeSign
import Canon.Lemmas.EmbeddedContact.Index.TubeChart
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Tubes about curves beside a closed orbit

Coordinates `(θ, w)` near a closed orbit are also coordinates near the curve `w = w₀`, for small
`w₀`.

## Main results

* `EmbeddedContact.IsOrbitTube.isCompact_image`: compact parts.
* `EmbeddedContact.IsOrbitTube.shift`: the coordinates near the curve `w = w₀`.
* `EmbeddedContact.IsTubeChart.setOf_mem_eq_image`: the points with given coordinates.
* `EmbeddedContact.IsTubeChart.contMDiffAt_coordinates`: the coordinates are smooth there.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ γ' : ℝ → M}
  {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {N : Set M} {κ η : M → ℂ} {w₀ : ℂ}

/-- Coordinates across the orbit in a compact set give a compact set. -/
theorem IsOrbitTube.isCompact_image (h : IsOrbitTube α γ T Ψ) {B : Set ℂ} (hB : IsCompact B) :
    IsCompact (Ψ '' (univ ×ˢ B)) := by
  convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hB |>.image h.contMDiff.continuous using 1
  refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
  rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
  have h1 : Function.Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => h.map_add_one θ w
  obtain ⟨θ', hθ', h2⟩ := h1.exists_mem_Ico₀ one_pos θ
  exact ⟨(θ', w), ⟨Ico_subset_Icc_self hθ', hw⟩, h2.symm⟩

/-- The curves near a curve in an open set lie in it. -/
theorem IsOrbitTube.eventually_forall_mem (h : IsOrbitTube α γ T Ψ) {V : Set M} (hV : IsOpen V)
    (hw : ∀ θ, Ψ (θ, w₀) ∈ V) : ∀ᶠ w in 𝓝 w₀, ∀ θ, Ψ (θ, w) ∈ V :=
  Ends.eventually_forall_of_periodic (P := fun θ w => Ψ (θ, w) ∈ V)
    (fun θ => (h.contMDiff.continuous.comp continuous_swap).continuousAt (x := (w₀, θ))
      |>.eventually (hV.mem_nhds (hw θ))) fun w θ => by
        beta_reduce
        rw [h.map_add_one]

/-- Near the orbit the coordinates are positive and have values in the neighbourhood. -/
theorem IsTubeChart.eventually_volume_pos {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) (hΨ : IsOrbitTube α γ T Ψ) (h : IsTubeChart γ Ψ ρ N κ η) :
    ∀ᶠ w in 𝓝 (0 : ℂ), (‖w‖ < ρ ∧ ∀ θ, Ψ (θ, w) ∈ N) ∧ ∀ θ : ℝ, 0 < volume α (Ψ (θ, w)) ![(1, 0),
      (0, Ends.modelDeriv Ψ (θ, w) (1, 0)), (0, Ends.modelDeriv Ψ (θ, w) (0, 1)),
        (0, Ends.modelDeriv Ψ (θ, w) (0, Complex.I))] :=
  ((continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using h.pos)).and
    (hΨ.eventually_forall_mem h.isOpen fun θ => hΨ.map_zero θ ▸ h.range_subset
      (mem_range_self _))).and (hΨ.eventually_volume_pos hα)

/-- **The curve beside the orbit** has the same coordinates. -/
theorem IsOrbitTube.shift (h : IsOrbitTube α γ T Ψ) (hT : T ≠ 0)
    (hv : ∀ θ : ℝ, 0 < volume α (Ψ (θ, w₀)) ![(1, 0), (0, Ends.modelDeriv Ψ (θ, w₀) (1, 0)),
      (0, Ends.modelDeriv Ψ (θ, w₀) (0, 1)), (0, Ends.modelDeriv Ψ (θ, w₀) (0, Complex.I))]) :
    IsOrbitTube α (fun t => Ψ (t / T, w₀)) T fun q => Ψ (q.1, w₀ + q.2) where
  contMDiff := h.contMDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, w₀ + q.2)).contMDiff
  map_add_one θ w := h.map_add_one θ _
  map_zero θ := by simp [hT]
  volume_pos θ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, w₀ + q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℂ))
        (θ, 0) :=
      ((hasFDerivAt_id (𝕜 := ℝ) ((θ, 0) : ℝ × ℂ)).const_add ((0 : ℝ), w₀)).congr_of_eventuallyEq
        (.of_forall fun q => Prod.ext (by simp) rfl)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, w₀ + 0) (Ends.modelDeriv Ψ (θ, w₀ + 0)) :=
      (h.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
    have h3 : Ends.modelDeriv (fun q : ℝ × ℂ => Ψ (q.1, w₀ + q.2)) (θ, 0) =
        Ends.modelDeriv Ψ (θ, w₀ + 0) := (h2.comp (θ, (0 : ℂ)) h1.hasMFDerivAt).mfderiv
    have h4 := hv θ
    rw [← add_zero w₀] at h4
    rw [h3]
    exact h4

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points with coordinates across the orbit in a given set. -/
theorem IsTubeChart.setOf_mem_eq_image (h : IsTubeChart γ Ψ ρ N κ η) {B : Set ℂ}
    (hB : ∀ w ∈ B, ‖w‖ < ρ ∧ ∀ θ, Ψ (θ, w) ∈ N) : {y ∈ N | η y ∈ B} = Ψ '' (univ ×ˢ B) := by
  ext y
  refine ⟨fun hy => ⟨(_, η y), ⟨mem_univ _, hy.2⟩,
    congrArg Prod.snd (h.cylinderPoint_eq hy.1 0)⟩, ?_⟩
  rintro ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
  exact ⟨(hB w hw).2 θ, by rwa [(h.map_eq θ (hB w hw).1).2]⟩

/-- The coordinates of the points near the curve beside the orbit are smooth. -/
theorem IsTubeChart.contMDiffAt_coordinates (h : IsTubeChart γ Ψ ρ N κ η)
    (h' : IsOrbitTube α γ' T fun q => Ψ (q.1, w₀ + q.2)) {s : ℝ} {y : M} (hy : y ∈ N)
    (hη : η y = w₀) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℝ × M => (Real.exp q.1 * κ q.2, η q.2 - w₀)) (s, y) := by
  let E (q : ℝ × M) : ℂ × ℂ := (Real.exp q.1 * κ q.2, η q.2 - w₀)
  have hE {q : ℝ × M} (hq : q.2 ∈ N) :
      cylinderPoint (fun q => Ψ (q.1, w₀ + q.2)) (E q) = q := by
    refine Eq.trans ?_ (h.cylinderPoint_eq hq q.1)
    simp [E, cylinderPoint, logPoint]
  have hEy : E (s, y) = (Real.exp s * κ y, 0) := by simp [E, hη]
  have hf := h'.isLocalDiffeomorphAt
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne') (h.ne_zero hy))
  rw [← hEy] at hf
  have h1 : ContinuousAt (fun q : ℝ × M => κ q.2) (s, y) :=
    (h.continuousOn_angle.continuousAt (h.isOpen.mem_nhds hy)).comp (f := Prod.snd) continuousAt_snd
  have h2 : ContinuousAt (fun q : ℝ × M => η q.2) (s, y) :=
    (h.continuousOn.continuousAt (h.isOpen.mem_nhds hy)).comp (f := Prod.snd) continuousAt_snd
  have h3 : ContinuousAt (fun q : ℝ × M => (Real.exp q.1 : ℂ)) (s, y) := by fun_prop
  refine (hf.contMDiffAt_comp_iff_left ((h3.mul h1).prodMk (h2.sub continuousAt_const))).1 ?_
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hy)] with q hq
    using hE hq

end EmbeddedContact
