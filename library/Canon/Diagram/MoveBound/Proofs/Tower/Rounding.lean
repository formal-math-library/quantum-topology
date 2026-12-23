/-
Every embedded polygon in regular position has a rounding, unchanged along regular paths.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear

/-!
# Roundings of polygons in regular position

Small roundings of a polygon in regular position are links with generic projections, so their
diagrams are plane isotopic.  Roundings of near polygons being plane isotopic as well, the
rounding does not change along a path of polygons in regular position.

## Main results

* `LowDimensionalTopology.Tower.exists_isRoundingOf`: every embedded configuration in regular position has a
  rounding.
* `LowDimensionalTopology.Tower.planeIsotopic_of_regular_path`: the rounding is constant along regular paths.
-/

open Set Reidemeister Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ} {ε : ℝ} {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}

/-- **Small roundings are links with generic projections.** -/
theorem exists_link_roundedCurve [NeZero m] (hv : Regular (cyclicNext (Fin k) m) v)
    (he : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 4 ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : Diagram.PlaneDiagram k),
        (∀ i t, L i t = roundedCurve ε v i (t * (m / (2 * Real.pi)))) ∧ D.IsProjectionOf L := by
  obtain ⟨δ, hδ, hδ4, hex⟩ := exists_forall_link_roundedCurve he hv
  exact ⟨δ / 2, half_pos hδ, by linarith, fun ε hε =>
    hex ε ⟨hε.1, hε.2.trans_lt (half_lt_self hδ)⟩ v fun a => by simpa using hδ⟩

/-- **Every embedded configuration in regular position has a rounding.** -/
theorem exists_isRoundingOf [NeZero m] (hv : Regular (cyclicNext (Fin k) m) v)
    (he : IsEmbedded (cyclicNext (Fin k) m) v) : ∃ D, IsRoundingOf D v := by
  obtain ⟨ε₀, hε₀, hε4, hex⟩ := exists_link_roundedCurve hv he
  obtain ⟨L₀, D₀, hL₀, hD₀⟩ := hex ε₀ ⟨hε₀, le_rfl⟩
  refine ⟨D₀, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨L, D, hL, hD⟩ := hex ε ⟨hε.1, hε.2.le⟩
  refine ⟨L, D, hL, hD, ?_⟩
  set r : ℝ → ℝ := fun u => ε₀ + Real.smoothTransition u * (ε - ε₀)
  have hr : ∀ u, r u ∈ Ioc (0 : ℝ) ε₀ := fun u => by
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    constructor <;> simp only [r] <;> nlinarith [hε.1, hε.2]
  choose F E hF hE using fun u => hex (r u) (hr u)
  have hr' : ContDiff ℝ ∞ r :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i => by
    have h1 := contDiff_roundedCurve_family hr' (fun u => (hr u).1)
      (fun u => (hr u).2.trans hε4) v i
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 * ((m : ℝ) / (2 * Real.pi))) :=
      contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)
    rw [show (fun p : ℝ × ℝ => F p.1 i p.2) =
      (fun p : ℝ × ℝ => roundedCurve (r p.1) v i p.2) ∘
        fun p : ℝ × ℝ => (p.1, p.2 * ((m : ℝ) / (2 * Real.pi))) from funext fun p => hF _ _ _]
    exact h1.comp h2
  have key := Diagram.numberedIsotopic_of_family F hsmooth zero_le_one E fun u _ => hE u
  have h0 : F 0 = L₀ := Knot.Link.ext fun j t => by
    rw [hF, hL₀, show r 0 = ε₀ by simp [r, Real.smoothTransition.zero]]
  have h1 : F 1 = L := Knot.Link.ext fun j t => by
    rw [hF, hL, show r 1 = ε by simp [r, Real.smoothTransition.one]]
  have e0 : (E 0).IsProjectionOf L₀ := h0 ▸ hE 0
  have e1 : (E 1).IsProjectionOf L := h1 ▸ hE 1
  rw [e0.diagram_eq hD₀, e1.diagram_eq hD] at key
  exact Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic key

/-- **Along a path in regular position the rounding does not change.** -/
theorem planeIsotopic_of_regular_path [NeZero m]
    (γ : ℝ → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ a, ContinuousOn (fun τ => γ τ a) (Icc 0 1))
    (hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext (Fin k) m) (γ τ) ∧
      Regular (cyclicNext (Fin k) m) (γ τ)) {D D' : Diagram.PlaneDiagram k}
    (hD : IsRoundingOf D (γ 0)) (hD' : IsRoundingOf D' (γ 1)) : D.PlaneIsotopic D' := by
  have ex : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ E, IsRoundingOf E (γ τ) := fun τ hτ =>
    exists_isRoundingOf (hγ τ hτ).2 (hγ τ hτ).1
  refine isPreconnected_Icc.induction₂
    (fun σ τ => ∀ E E' : Diagram.PlaneDiagram k,
      IsRoundingOf E (γ σ) → IsRoundingOf E' (γ τ) → E.PlaneIsotopic E')
    (fun τ hτ => ?_) (fun σ τ υ _ hτ _ h h' E E' hE hE' => ?_)
    (fun σ τ _ _ h E E' hE hE' => (h E' E hE' hE).symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) D D' hD hD'
  · obtain ⟨δ, hδ, hiso⟩ := exists_forall_planeIsotopic (hγ τ hτ).1 (hγ τ hτ).2
    have hev : ∀ᶠ σ in 𝓝[Icc 0 1] τ, ∀ a, ‖γ σ a - γ τ a‖ < δ :=
      eventually_all.2 fun a => by
        simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hc a τ hτ) δ hδ
    exact hev.mono fun σ hσ E E' hE hE' => hiso _ hσ E E' hE hE'
  · obtain ⟨E'', hE''⟩ := ex τ hτ
    exact (h E E'' hE hE'').trans (h' E'' E' hE'' hE')

end LowDimensionalTopology.Tower
