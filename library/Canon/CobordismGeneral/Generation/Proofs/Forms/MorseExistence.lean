import Canon.CobordismGeneral.Generation.Proofs.Forms.GlobalExtension
import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCoordinates

/-!
# Neighbourhoods with the Morse form

At a critical point with signed data of index `k` in a bordism at one parameter, every
neighbourhood contains one with the Morse form of index `k`: in the coordinates extending the
times of the rows the last time continues to a function with the form on all coordinates.

## Main results

* `CobordismGeneral.Generation.exists_isMorseForm_nhds`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ}

/-- **Neighbourhoods with the Morse form** around a critical point with signed data of index
`k`. -/
theorem exists_isMorseForm_nhds {m : ℕ} {k₀ : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ ⦋0⦌) (p : y.family.total)
    {k : ℕ} (hcrit : ∃ c, IsFrameChart (fibre y.family.total p.1.2) p.1.1 (value y p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (IsSignedData k) y p) {W₀ : Set (Point (n + 1) 0)} (hW₀ : IsOpen W₀)
    (hp : p.1 ∈ W₀) :
    ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧
      IsMorseForm k y.family.total W := by
  obtain ⟨N, W, y₀, r, φ, f, hW, -, hr, hpatch, hcentre, hf, hf₀, hfS, hlast, hrows⟩ :=
    exists_signedPatch_nhds y p hcrit hdata (S := morseForms k) isOpen_morseForms
      fun B h₁ h₂ ↦ ⟨fun v hv h ↦ h₁ v h hv, fun v hv h ↦ h₂ v h hv⟩
  obtain ⟨F, δ, hδ, hδr, hF, hFS, hFf⟩ := exists_contDiff_forall_fderiv_mem isOpen_morseForms
    convex_morseForms Metric.isOpen_ball (Metric.mem_ball_self hr) hf hf₀
    (hfS _ (Metric.mem_ball_self hr))
  set D : Set (Coord (n + 1) × Canon.TopologicalSimplex 0) := Metric.ball y₀ δ ×ˢ univ
  obtain ⟨W', hW', hpatch'⟩ := hpatch.exists_isPatchOf_subset (D := D)
    (prod_mono hδr subset_rfl) (Metric.isOpen_ball.prod isOpen_univ)
  have hform : IsMorseForm k y.family.total W' :=
    ⟨N, D, φ, fun q ↦ F q.1, hpatch', IsSmoothAlongFibres.of_contDiff hF, fun q ↦ hFS q.1,
      fun q hq ↦ ⟨(hlast q ⟨hδr hq.1, trivial⟩).trans (hFf hq.1).symm,
        fun h i ↦ hrows h q ⟨hδr hq.1, trivial⟩ i (by omega)⟩⟩
  have hp' := (hpatch'.mem_inter (σ := y.family) (q := (y₀, p.1.2))
    ⟨Metric.mem_ball_self hδ, trivial⟩).1
  rw [hcentre] at hp'
  exact ⟨W' ∩ W₀, hW'.inter hW₀, ⟨hp', hp⟩, inter_subset_right,
    hform.restrict (hW'.inter hW₀) fun z hz ↦ hz.1.1⟩

end CobordismGeneral.Generation
