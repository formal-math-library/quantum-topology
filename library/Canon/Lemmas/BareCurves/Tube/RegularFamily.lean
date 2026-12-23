/-
Small regular perturbations of the standard tube.
-/
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.Static.Existence
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Tube.Braids
import Canon.Lemmas.BareCurves.Tube.Confined
import Canon.Lemmas.BareCurves.Tube.Volume

/-!
# Regular perturbations of the tube

The curves in the standard tube that wind `k` times around it have small regular perturbations whose
solutions have closed braids on `k` strands as their boundary.

## Main results

* `BareCurves.exists_family_hasBraids`
-/

open AlgebraicTopology Manifold Set SkeinCount Topology
open Braid (BraidGroup)
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {l c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}

/-- **Small regular perturbations of the tube**: the boundaries of their solutions are closed
braids. -/
theorem exists_family_hasBraids (hcl : IsSpinTest closes) (hl : 0 < l) (hσ : IsProductForm c c' σ)
    (k : ℕ) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    let 𝒜 := areaClass (L := range tubeBrane) σ (k * (2 * Real.pi * Real.log 2 * c))
    ∃ Λ : StaticFamily σ (productStructure l 1) (range tubeBrane), Λ.IsSmall ε ∧
      IsRegularFor closes 𝒜 n Λ ∧ ∀ u ∈ Λ.solutions 𝒜 n (), IsClean (Fin 3 → ℂ) u ∧
        IsEdgeHolomorphic (productStructure l 1) u.toFun ∧ n ≤ eulerCharacteristic u.carrier ∧
          ∃ β β' : BraidGroup k, HasBraids u β β' := by
  intro 𝒜
  obtain ⟨ε₁, hε₁, h1⟩ := exists_hasBraids hl hσ k
  obtain ⟨K, hK, a, ε₀, hε₀, hA⟩ := exists_isConfined_tube (l := fun _ => l) contDiff_const
    (fun _ => hl) continuous_const continuous_const (fun _ => hσ) k n
  obtain ⟨Ω, hΩ⟩ := exists_isRealVolumeForm_tube hl
  have h0 (z : Fin 3 → ℂ) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  have hJ := (isSmoothFamily_productStructure h0 (l := fun _ => l) contDiff_const (fun _ => hl)
    (ρ := fun _ => 1) contDiff_const (fun _ _ => one_pos) 0).isAlmostComplexStructure
  have hσt := isTamed_productStructure h0 hl (fun _ => one_pos) hσ hJ
  obtain ⟨hc, hi⟩ := isLagrangianEmbedding_tubeBrane hσ
  obtain ⟨Λ, h2, ⟨C, hCO, -, h3⟩, h4⟩ := exists_isRegularNear (𝒜 := 𝒜) (n := n) hcl hJ hσt hi hc
    hΩ (IsSmoothEmbedding.of_opens tube) hK hε₀ (by simpa using hA 0 ⟨le_rfl, zero_le_one⟩)
    (O := {z | ‖z.1 0‖ ∈ Ioo (5 / 4) (7 / 4)})
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_subtype_val).norm)
    (fun u hu _ _ p => by
      obtain ⟨q, hq, hq'⟩ := exists_norm_apply_zero_eq hl hu p (r := 3 / 2) (by norm_num)
      exact ⟨q, hq, by rw [mem_ofPred_eq, hq']; norm_num⟩) (lt_min hε hε₁)
  have h5 : Λ.IsSmall ε := fun t u k p x => isWithin_mono hσt (lt_min hε hε₁).le (min_le_left _ _)
    (h2 t u k p x)
  refine ⟨Λ, h5, fun u hu => ⟨(h4 u hu).1, (h4 u hu).2.exists_hasWeight hu.1⟩, fun u hu =>
    ⟨(h4 u hu).1, isEdgeHolomorphic_of_mem_solutions (Λ := Λ) (fun _ _ => rfl) hu, hu.2.1, ?_⟩⟩
  obtain ⟨k', hk'⟩ := hu.1
  exact h1 u (Λ.branch () u k') (h4 u hu).1 hk' (fun p =>
    isWithin_mono hσt (lt_min hε hε₁).le (min_le_right _ _) (h2 () u k' p _)) (fun p hp =>
      h3 () u k' p _ fun h => hp (Ioo_subset_Icc_self (hCO h))) hu.2.2

end BareCurves
