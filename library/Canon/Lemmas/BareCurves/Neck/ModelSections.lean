/-
Sections of the normal planes over a neck that are given by a model.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Neck.FlatFields
import Canon.Lemmas.BareCurves.Neck.Model

/-!
# Sections over a neck

Over the neck of a curve a rotation of the normal planes is given by a model, in flat coordinates.
The section of the model shows that the rotation is adapted to frames.

## Main results

* `BareCurves.IsTurnModel.isAdapted_section`: the section.
* `BareCurves.IsFlatChart.isAdapted_frame`: frames.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {t : ℝ} (h : IsFlatChart J₀ i φ U)
  {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
include h

/-- Frames that are given by the model, over the neck. -/
theorem IsFlatChart.isAdapted_frame {x : X} (hx : (t, x) ∈ U) {s : ℂ} {I : E →L[ℝ] E}
    (hI : ∀ v, chartVector (φ t) x (I v) = N s (chartVector (φ t) x v)) {v w n : E}
    (h1 : N s (chartVector (φ t) x v) = -N s (N s (chartVector (φ t) x w)))
    (h2 : chartVector (φ t) x n =
      -N s (N s (chartVector (φ t) x v - Complex.I • chartVector (φ t) x w))) :
    I v = -I (I w) ∧ n = -I (I (v - structureAt (J₀ t) x w)) := by
  have h3 : chartVector (E := E) (φ t) x (structureAt (J₀ t) x w) =
    Complex.I • chartVector (E := E) (φ t) x w := h.mfderiv_structure _ hx w
  refine ⟨h.injective_mfderiv _ hx ?_, h.injective_mfderiv _ hx ?_⟩
  · change chartVector (E := E) (φ t) x (I v) = chartVector (E := E) (φ t) x (-I (I w))
    rw [map_neg, hI, hI, hI, h1]
  · change chartVector (E := E) (φ t) x n =
      chartVector (E := E) (φ t) x (-I (I (v - structureAt (J₀ t) x w)))
    rw [map_neg, hI, hI, map_sub, h3, h2]

/-- The section of the model, over the neck. -/
theorem IsTurnModel.isAdapted_section [IsManifold 𝓘(ℝ, E) ∞ X] {Ω : Set ℂ} {τ e : ℂ → Fin 3 → ℂ}
    (hN : IsTurnModel Ω τ N W e) (hΩ : IsOpen Ω) (hE : Module.finrank ℝ E = 6) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X} {p : S}
    (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p) (hp : (t, u p) ∈ U) {κ : S → ℂ}
    (hκ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ κ p) (hκΩ : κ p ∈ Ω) {I : E →L[ℝ] E}
    (hI : ∀ v, chartVector (φ t) (u p) (I v) = N (κ p) (chartVector (φ t) (u p) v))
    {n : S → E} (hn : ∀ᶠ q in 𝓝 p, n q = (chartVector (E := E) (φ t) (u q)).inverse (e (κ q))) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨u q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p ∧
      n p ≠ 0 ∧ I (n p) = structureAt (J₀ t) (u p) (n p) := by
  have h1 : chartVector (E := E) (φ t) (u p) (n p) = e (κ p) := by
    rw [hn.self_of_nhds]
    exact (h.isInvertible_chartVector hE hp).self_apply_inverse _
  obtain ⟨h2, h3⟩ := hN.turn_section _ hκΩ
  refine ⟨?_, fun h0 => h2 ?_, h.injective_mfderiv _ hp ((hI _).trans ?_)⟩
  · exact (h.contMDiffAt_inverse hp hE hu (ContMDiffAt.comp p (g := e)
      (hN.contDiffOn_section.contDiffAt (hΩ.mem_nhds hκΩ)).contMDiffAt hκ)).congr_of_eventuallyEq
        (hn.mono fun q hq => congrArg (fun v => (⟨u q, v⟩ : TangentBundle 𝓘(ℝ, E) X)) hq)
  · rw [← h1, h0, map_zero]
  · rw [h1, h3, ← h1]
    exact (h.mfderiv_structure _ hp (n p)).symm

end BareCurves
