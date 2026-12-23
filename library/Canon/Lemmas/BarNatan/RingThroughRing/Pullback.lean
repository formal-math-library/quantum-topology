/-
Angles about isotopic surfaces.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.BarNatan.RingThroughRing.Sweep

/-!
# Angles about isotopic surfaces

An isotopy of link cobordisms relative to the boundary carries an angle about one surface to an
angle about the other.  Outside the slab between the heights `0` and `1` the two angles agree.

## Main results

* `AdditionalLemmas.Angle.exists_of_isotopicB`.
-/

open Set Filter Diagram Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas.Angle

/-- An angle about the image of a surface gives one about the surface. -/
theorem exists_comap {C C' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (D : Angle C')
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hc : Continuous c)
    (hR : ∀ R : ℝ, ∃ R' : ℝ, ∀ p, R' ≤ ‖p.1‖ → R ≤ ‖(c p).1‖) (h : c ⁻¹' C' = C) :
    ∃ D' : Angle C, D'.a = c ⁻¹' D.a ∧ D'.b = c ⁻¹' D.b ∧ D'.f = D.f ∘ c ∧
      D'.lift = D.lift ∘ c := by
  subst h
  exact ⟨D.comap c hc hR, rfl, rfl, rfl, rfl⟩

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- **Isotopic surfaces have the same angles**, up to an isotopy between the heights `0` and `1`. -/
theorem exists_of_isotopicB {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S')
    (D' : Angle S'.carrier) : ∃ D : Angle S.carrier, ∀ s : ℝ, s ≤ 0 ∨ 1 ≤ s →
      (∀ x, ((x, s) ∈ D.a ↔ (x, s) ∈ D'.a) ∧ ((x, s) ∈ D.b ↔ (x, s) ∈ D'.b)) ∧
        ∀ ε x k, D.EndsAt ε (x, s) k ↔ D'.EndsAt ε (x, s) k := by
  obtain ⟨ψ, -, -, hfix, hS, -⟩ := h
  have hpre : ψ 1 ⁻¹' S'.carrier = S.carrier := by
    rw [← hS]
    exact preimage_image_eq _ (ψ 1).injective
  have hR : ∀ R : ℝ, ∃ R' : ℝ, ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      R' ≤ ‖p.1‖ → R ≤ ‖(ψ 1 p).1‖ := by
    intro R
    have hK : IsCompact ((ψ 1).symm '' (Metric.closedBall 0 R ×ˢ Icc (0 : ℝ) 1)) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).image (ψ 1).symm.continuous
    obtain ⟨M, hM⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    refine ⟨max R (M + 1), fun p hp => ?_⟩
    by_cases h2 : (ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2
    · have h3 : ψ 1 p = p := (ψ 1).injective (hfix 1 (ψ 1 p) h2)
      rw [h3]
      exact (le_max_left _ _).trans hp
    · by_contra! hlt
      push Not at h2
      have h4 : p ∈ (ψ 1).symm '' (Metric.closedBall 0 R ×ˢ Icc (0 : ℝ) 1) :=
        ⟨ψ 1 p, ⟨mem_closedBall_zero_iff.2 hlt.le, h2.1.le, h2.2.le⟩, (ψ 1).symm_apply_apply p⟩
      have h5 := hM _ (mem_image_of_mem _ h4)
      have h6 := (le_max_right _ _).trans hp
      linarith
  obtain ⟨D, ha, hb, hf, hl⟩ := exists_comap D' (ψ 1).continuous hR hpre
  refine ⟨D, fun s hs => ?_⟩
  have hx : ∀ x, ψ 1 (x, s) = (x, s) := fun x => hfix 1 (x, s) hs
  refine ⟨fun x => ?_, fun ε x k => ?_⟩
  · rw [ha, hb, mem_preimage, mem_preimage, hx]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have : ∀ T, D.level ε T (x, s) = D'.level ε T (x, s) := fun T => by
      rw [level, level, hf, hl]
      simp only [Function.comp_apply, hx]
    simp only [EndsAt, this]

end AdditionalLemmas.Angle

end
