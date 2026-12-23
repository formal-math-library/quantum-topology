/-
Cocycles of a closed presented manifold near the complement of its open handlebody.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Complement
import Canon.Bridge.Proofs.Kirby.Dotted.Exact
import Canon.Bridge.Proofs.Kirby.Dotted.HollowRetraction

/-!
# Exactness near the complement of the open handlebody

The complement of the open handlebody deforms onto the closing hollow ball, and a hollow ball is a
retract up to homotopy of the open ball less its flat discs.  Hence the cocycles are coboundaries
near this complement as soon as the open ball less finitely many flat discs has no real second
cohomology.

## Main results

* `Kirby.IsHollowCopy.exists_coboundaryOne_eq_nhds`
-/

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {S : Set ℂ} {ε : ℝ}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {φ : Trace.hollow t S ε → W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}
  {z₀ : ℂ} {S₂ : Set ℂ} {ε₂ : ℝ}

/-- Let a closed oriented manifold be a copy of a hollowed trace closed up by a hollow ball, and
let the open ball less the flat discs of the latter have no real second cohomology.  Then every
cocycle is a coboundary near the complement of the interior of the hollow ball and of the handles
over the disc about `z₀`. -/
theorem IsHollowCopy.exists_coboundaryOne_eq_nhds (hc : IsHollowCopy t S ε φ g η)
    (o : Manifold.Orientation (𝓡 4) W) (hS : S.Finite) (hεpos : 0 < ε)
    (hoff : ∀ j p, ∀ a ∈ S, ε < ‖secondCoord (t j p : E4) - a‖)
    (hc₂ : IsDotConfiguration S₂ ε₂) {ψ : hollowBall S₂ ε₂ → W} (hψ : IsClosedEmbedding ψ)
    (hun : range φ ∪ range ψ = univ)
    (hin : range φ ∩ range ψ = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε})
    (hz : ‖z₀‖ ≤ 1 / 2)
    (hD : ∀ y ∈ Canon.relativeTwoCocycles
        (∅ : Set ↥(ball (0 : E4) 1 \ {p | ∃ b ∈ S₂, secondCoord p = b})),
      ∃ G, ∀ s, y s = Canon.coboundaryOne G s)
    {a : Canon.SingularSimplex W 2 → ℝ} (ha : a ∈ Canon.relativeTwoCocycles (∅ : Set W)) :
    ∃ O : Set W, IsOpen O ∧
      (g '' interior (hollowBall S ε) ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ (1 / 4)))ᶜ ⊆ O ∧
      ∃ b : Canon.SingularSimplex W 1 → ℝ, ∀ s : Canon.SingularSimplex W 2,
        range s ⊆ O → a s = Canon.coboundaryOne b s := by
  set Γ := (g '' interior (hollowBall S ε) ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ (1 / 4)))ᶜ
  obtain ⟨hΓcl, ρ, -, hρ⟩ := hc.exists_retraction_compl hS hεpos hoff hψ.isClosed_range hun hin
    (z₀ := z₀) (r := 1 / 4) (by norm_num) (by linarith)
  obtain ⟨r, hr, hrmem, hrfix⟩ := exists_retraction_hollowBall hc₂
  have : Nonempty W := ⟨ψ ⟨_, hc₂.single_mem_hollowBall⟩⟩
  obtain ⟨N, e, U, q, hU, hq, hqe⟩ := o.exists_euclidean_retraction
  set D : Set E4 := ball (0 : E4) 1 \ {p | ∃ b ∈ S₂, secondCoord p = b}
  have hDo : IsOpen D := by
    refine isOpen_ball.sdiff ?_
    rw [show {p : E4 | ∃ b ∈ S₂, secondCoord p = b} = secondCoord ⁻¹' S₂ by ext; simp]
    exact hc₂.1.isClosed.preimage continuous_secondCoord
  have hDr : ∀ p ∈ D, ‖p‖ ≤ 1 ∧ ∀ a ∈ S₂, secondCoord p ≠ a := fun p hp =>
    ⟨(mem_ball_zero_iff.1 hp.1).le, fun a ha e => hp.2 ⟨a, ha, e⟩⟩
  obtain ⟨c, hc0, hc1, hcε⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ 1 - c < ε₂ :=
    ⟨max 0 (1 - ε₂ / 2), le_max_left _ _, max_lt one_pos (by linarith [hc₂.2.1]),
      by linarith [le_max_right 0 (1 - ε₂ / 2), hc₂.2.1]⟩
  have hshrink : ∀ p ∈ hollowBall S₂ ε₂, ∀ u ∈ Icc c 1,
      ‖u • p‖ ≤ 1 ∧ ∀ a ∈ S₂, secondCoord (u • p) ≠ a := by
    intro p hp u hu
    refine ⟨?_, fun a ha e => ?_⟩
    · rw [norm_smul_of_nonneg (hc0.trans hu.1)]
      exact mul_le_one₀ hu.2 (norm_nonneg p) hp.1
    · have hw : secondCoord (u • p) = u • secondCoord p := by
        apply Complex.ext <;> simp [secondCoord]
      rw [hw] at e
      have h2 := hp.2 a ha
      rw [← e, show secondCoord p - u • secondCoord p = (1 - u) • secondCoord p by module,
        norm_smul_of_nonneg (by linarith [hu.2])] at h2
      nlinarith [(norm_secondCoord_le p).trans hp.1, norm_nonneg (secondCoord p), hu.1, hu.2]
  have hcD : ∀ p ∈ hollowBall S₂ ε₂, c • p ∈ D := by
    intro p hp
    obtain ⟨-, hb⟩ := hshrink p hp c ⟨le_rfl, hc1.le⟩
    refine ⟨mem_ball_zero_iff.2 ?_, fun ⟨a, ha, e⟩ => hb a ha e⟩
    rw [norm_smul_of_nonneg hc0]
    nlinarith [hp.1, norm_nonneg p]
  obtain ⟨i, hi⟩ : ∃ i : hollowBall S₂ ε₂ ≃ₜ range ψ, ∀ x, (i x : W) = ψ x :=
    ⟨hψ.isEmbedding.toHomeomorph, fun _ => rfl⟩
  let v : Γ → hollowBall S₂ ε₂ := fun x => i.symm (ρ x)
  have hv : Continuous v := i.symm.continuous.comp ρ.continuous
  have hψv : ∀ x, ψ (v x) = (ρ x : W) := fun x => by rw [← hi, i.apply_symm_apply]
  let ρD : C(Γ, D) := ⟨fun x => ⟨c • (v x : E4), hcD _ (v x).2⟩,
    ((continuous_const_smul c).comp (continuous_subtype_val.comp hv)).subtype_mk _⟩
  let e₂ : D → hollowBall S₂ ε₂ := fun p => ⟨r p.1, hrmem p.1 (hDr p.1 p.2).1 (hDr p.1 p.2).2⟩
  have hDs : MapsTo (fun p : E4 => p) D {p | ‖p‖ ≤ 1 ∧ ∀ a ∈ S₂, secondCoord p ≠ a} := hDr
  have he₂ : Continuous e₂ :=
    ((hr.comp continuousOn_id hDs).domRestrict).subtype_mk _
  let E : C(D, W) := ⟨fun p => ψ (e₂ p), hψ.continuous.comp he₂⟩
  refine Canon.exists_coboundaryOne_eq_nhds_of_homotopic hU hq hqe hΓcl hDo ρD E
    (fun b hb => hD _ (Canon.comp_mem_relativeTwoCocycles hb E)) ?_ ha
  refine ContinuousMap.Homotopic.trans ?_ hρ
  have hu : ∀ s : I, c + s * (1 - c) ∈ Icc c 1 := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hmem : ∀ p : I × Γ, ‖(c + p.1 * (1 - c)) • (v p.2 : E4)‖ ≤ 1 ∧
      ∀ a ∈ S₂, secondCoord ((c + p.1 * (1 - c)) • (v p.2 : E4)) ≠ a := fun p =>
    hshrink _ (v p.2).2 _ (hu p.1)
  have hcu : Continuous fun p : I × Γ => (c + p.1 * (1 - c)) • (v p.2 : E4) := by fun_prop
  let F : I × Γ → hollowBall S₂ ε₂ := fun p =>
    ⟨r ((c + p.1 * (1 - c)) • (v p.2 : E4)), hrmem _ (hmem p).1 (hmem p).2⟩
  have hF : Continuous F := (hr.comp_continuous hcu hmem).subtype_mk _
  refine ⟨{ toFun := fun p => ψ (F p)
            continuous_toFun := hψ.continuous.comp hF
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · show ψ (F (0, x)) = ψ (e₂ (ρD x))
    exact congrArg ψ (Subtype.ext (by simp [F, e₂, ρD]))
  · show ψ (F (1, x)) = (ρ x : W)
    rw [← hψv]
    exact congrArg ψ (Subtype.ext (by simp [F, hrfix _ (v x).2]))

end Kirby

end
