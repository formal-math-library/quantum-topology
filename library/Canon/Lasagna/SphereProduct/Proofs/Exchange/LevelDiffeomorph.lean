/-
Norm preserving diffeomorphisms of four-space that act on each sphere by a stage of a family.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer

/-!
# Diffeomorphisms with prescribed levels

A smooth family of diffeomorphisms `Ψ ρ` of the 3-sphere which is constant at the identity for
small radii acts on the sphere of each radius `ρ` by `Ψ ρ`, and so gives a norm preserving
diffeomorphism of `ℝ⁴`.

## Main results

* `Lasagna.exists_levelDiffeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter Manifold.SphereCone

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The map that acts on the sphere of radius `ρ` by `ψ ρ`. -/
def radialStages (v : S3) (ψ : ℝ → S3 → S3) (x : E4) : E4 :=
  ‖x‖ • (ψ ‖x‖ (radial v x) : E4)

variable (v : S3) {ψ ψ' : ℝ → S3 → S3}

/-- It keeps the norm. -/
theorem norm_radialStages (x : E4) : ‖radialStages v ψ x‖ = ‖x‖ := by
  rw [radialStages, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- Its action on a sphere. -/
theorem radialStages_smul {ρ : ℝ} (hρ : 0 < ρ) (p : S3) :
    radialStages v ψ (ρ • (p : E4)) = ρ • (ψ ρ p : E4) := by
  have hn : ‖ρ • (p : E4)‖ = ρ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le]
  rw [radialStages, hn, radial_smul v hρ]

/-- Inverse stages give an inverse map. -/
theorem radialStages_radialStages (hinv : ∀ s y, ψ' s (ψ s y) = y) (x : E4) :
    radialStages v ψ' (radialStages v ψ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialStages]
  · have h := norm_pos_iff.2 hx
    conv_lhs => rw [← norm_smul_radial v hx]
    rw [radialStages_smul v h, radialStages_smul v h, hinv, norm_smul_radial v hx]

/-- It is the identity near the origin, if the early stages are. -/
theorem radialStages_of_le {ε : ℝ} (h0 : ∀ ρ ≤ ε, ∀ y, ψ ρ y = y) {x : E4} (hx : ‖x‖ ≤ ε) :
    radialStages v ψ x = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [radialStages]
  · rw [radialStages, h0 _ hx, norm_smul_radial v hx0]

/-- It is smooth. -/
theorem contDiff_radialStages
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => ψ p.1 p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ ρ ≤ ε, ∀ y, ψ ρ y = y) : ContDiff ℝ ∞ (radialStages v ψ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : E4) hε] with y hy
    exact radialStages_of_le v h0 (mem_closedBall_zero_iff.1 hy)
  · have h1 : ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖) x := contDiffAt_norm ℝ hx
    have h2 : ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞ (fun x : E4 => ψ ‖x‖ (radial v x)) x :=
      ContMDiffAt.comp x (g := fun p : ℝ × S3 => ψ p.1 p.2) hψ.contMDiffAt
        (h1.contMDiffAt.prodMk ((contMDiffOn_radial v).contMDiffAt (isOpen_ne.mem_nhds hx)))
    exact h1.smul (((contMDiff_coe_sphere (m := ∞)).contMDiffAt.comp x h2).contDiffAt)

/-- **A diffeomorphism with prescribed levels.** -/
theorem exists_levelDiffeomorph {Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => Ψ p.1 p.2)
    (hΨ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => (Ψ p.1).symm p.2) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ ρ ≤ ε, ∀ y, Ψ ρ y = y) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      (∀ x, ‖Φ x‖ = ‖x‖) ∧ ∀ (p : S3) (ρ : ℝ), 0 < ρ → Φ (ρ • (p : E4)) = ρ • (Ψ ρ p : E4) := by
  obtain ⟨v⟩ : Nonempty S3 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h0' : ∀ ρ ≤ ε, ∀ y, (Ψ ρ).symm y = y := fun ρ hρ y => by
    conv_lhs => rw [← h0 ρ hρ y]
    exact (Ψ ρ).symm_apply_apply y
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, ∀ x, Φ x = radialStages v (fun s => ⇑(Ψ s)) x :=
    ⟨{ toFun := radialStages v fun s => ⇑(Ψ s)
       invFun := radialStages v fun s => ⇑(Ψ s).symm
       left_inv := radialStages_radialStages v fun s => (Ψ s).symm_apply_apply
       right_inv := radialStages_radialStages v fun s => (Ψ s).apply_symm_apply
       contMDiff_toFun := (contDiff_radialStages v hΨ hε h0).contMDiff
       contMDiff_invFun := (contDiff_radialStages v hΨ' hε h0').contMDiff }, fun _ => rfl⟩
  refine ⟨Φ, fun x => ?_, fun x => by rw [hΦ, norm_radialStages], fun p ρ hρ => by
    rw [hΦ, radialStages_smul v hρ]⟩
  refine Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ (Φ.contMDiff.of_le (by simp)).contMDiffOn
    (fun y _ => (Φ.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ (0 : E4)) ?_
    (mem_univ x)
  refine (Manifold.Orientation.Preserves.id _ (0 : E4)).congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds (0 : E4) hε] with y hy
  rw [hΦ, radialStages_of_le v h0 (mem_closedBall_zero_iff.1 hy), id]

end Lasagna

end
