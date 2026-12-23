/-
The saddle that joins two parallels of a cable does not feel their exchange.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverShell
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Permutation

/-!
# The saddle between two parallels and their exchange

Let an algebra ignore the framings of links and let braids act on the homology of cables through
permutations.  A saddle that joins two parallels of one direction to a closed curve, the double
cover of an annulus, absorbs the transposition of the two parallels: sliding once around the
component keeps the saddle and exchanges the parallels.

## Main results

* `Lasagna.Theory.totalMap_comp_permMap_of_isBraidCover`: the theorem.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {σ : CablePerm c} {G : ℝ × ℝ → ℂ} {s : ℝ → ℂ} {δ : ℝ} {T : Knot.Tube L}

/-- **The saddle does not feel the exchange of the two parallels** that it joins, if the algebra
ignores the framings of links and braids act through permutations. -/
theorem Theory.totalMap_comp_permMap_of_isBraidCover {F : Type} [Field F] {A : Theory.{0} F 2}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hG : Knot.IsBraidCover G s δ)
    (h1 : c.1 i = 2) (h2 : c.2 i = 0) (hσ : ∀ a : Strand c, a.1 = i → σ.onStrands a ≠ a)
    (hσ' : ∀ a : Strand c, a.1 ≠ i → σ.onStrands a = a) {K' : SphereLink}
    (E : Diagram (fun _ : Unit => cable T c) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hE : E.surface.carrier = coverShell T c i G) :
    A.totalMap E ∘ₗ A.permMap (hfac c) σ = A.totalMap E := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  replace hG := hG.mono (lt_min hG.margin_pos hh) (min_le_left δ (1 / 2))
  set ε := min δ (1 / 2)
  have hε : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨w, ℓ, M, hw, hℓ, hper, hM, hℓs⟩ := hG.exists_exponent
  obtain ⟨B₀, hB₀⟩ := hG.exists_bound
  obtain ⟨B, hB', hB⟩ : ∃ B : ℝ, 1 / 36 ≤ B ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, Real.exp (2 * M) * ‖G (t, θ)‖ ≤ B :=
    ⟨max (Real.exp (2 * M) * B₀) (1 / 36), le_max_right _ _, fun t ht θ =>
      (mul_le_mul_of_nonneg_left (hB₀ t ht θ) (Real.exp_pos _).le).trans (le_max_left _ _)⟩
  obtain ⟨u, v, hu, hv, hv01, h0, huv, huv', hcase⟩ := Knot.exists_speeds hG.margin_pos hε
  obtain ⟨g, hg, hgo⟩ := exists_isExchange T i w B
  have hmap := hg.isMappedTo hw hB' h1 h2 hσ hσ'
  -- the motion that keeps the saddle
  obtain ⟨R, hF, hF'⟩ := isSolidFamily_slide_spins
    (ℓ := fun ρ => Knot.mixedExponent ℓ w (v ρ)) (Knot.contDiff_mixedExponent hℓ w hv)
    (fun ρ => Knot.mixedExponent_add_two_pi hper (v ρ))
    (fun ρ t => (le_abs_self _).trans (Knot.abs_re_mixedExponent_le hM (hv01 ρ) t)) hu hv B
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_levelDiffeomorph_solidMove T i hF hF'
    (fun s x => by rw [Knot.slide_neg_slide, Knot.unspins_spins])
    (fun s x => by rw [Knot.spins_unspins, Knot.slide_slide_neg]) (ε := 1 / 4) (by norm_num)
    (fun ρ hρ x => by rw [(h0 ρ hρ).1, (h0 ρ hρ).2, Knot.spins_zero, Knot.slide_zero])
  obtain ⟨D, hball, hc, hD⟩ := A.exists_carried_inner hh hn hΦo
    (fun p => by rw [hΦ p _ hh, hg, huv.1, huv.2, Knot.mixedExponent_one]) (fun p => by
      have h := hΦ p 1 one_pos
      rw [one_smul, one_smul] at h
      rw [h, T.solidMove_of_forall_eq i hF (s := 1) fun x => by
        rw [huv'.1, huv'.2, Knot.spins_zero, Knot.slide_zero]]) hgo hmap E hb
  -- it does so
  have hkeep : D.surface.carrier = E.surface.carrier := by
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : S3, T.solidMove i (fun x =>
        Knot.slide (7 / 12) B (Knot.mixedExponent ℓ w (v ((1 + t) / 2))) (u ((1 + t) / 2))
          (Knot.spins (v ((1 + t) / 2)) x)) p ∈ coverLevel T c i G t ↔
          p ∈ coverLevel T c i G t := by
      intro t ht p
      by_cases hp : ∃ x, T i x = p
      · obtain ⟨x, rfl⟩ := hp
        rw [T.solidMove_apply i hF, mem_coverLevel_self hG, mem_coverLevel_self hG,
          hG.slide_spins_mem_iff hw hper hM hℓs hB ht (hv01 _) (hcase t ht)]
      · rw [T.solidMove_of_forall_ne i hF _ fun t z _ e => hp ⟨_, e⟩]
    rw [hc, hE]
    refine Subset.antisymm ?_ fun x hx => ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
    · rintro _ ⟨_, ⟨t, ht, p, hp, rfl⟩, rfl⟩
      rw [hΦ p _ (by linarith [ht.1])]
      exact ⟨t, ht, _, (key t ht p).2 hp, rfl⟩
    · obtain ⟨t, ht, p, hp, e⟩ := hx
      have ht0 : 0 < (1 + t) / 2 := by linarith [ht.1]
      have hnx : ‖Φ.symm x‖ = (1 + t) / 2 := by
        rw [← hn, Φ.apply_symm_apply, e, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg ht0.le]
      obtain ⟨q, hq⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hnx.trans_ne ht0.ne'))
      rw [hnx] at hq
      have h := hΦ q _ ht0
      rw [← hq, Φ.apply_symm_apply, e] at h
      rw [hq]
      refine ⟨t, ht, q, (key t ht q).1 ?_, rfl⟩
      rwa [← Subtype.ext (smul_right_injective E4 ht0.ne' h)]
  rw [← Theory.transportSum_isExchange hI hfac hw hB' h1 h2 hσ hσ' hg hgo hmap]
  refine Eq.trans (congrArg (fun f => f ∘ₗ _) ?_) hD
  have hends := E.smul_mem_carrier_iff hh hb
  have hlow : ∀ p : S3, p ∈ coverLevel T c i G 0 ↔ p ∈ (cable T c).carrier := fun p => by
    rw [← (hends p).1, hE, ← smul_mem_coverShell h01, add_zero]
  have hhigh : ∀ p : S3, p ∈ coverLevel T c i G 1 ↔ p ∈ K'.carrier := fun p => by
    rw [← (hends p).2, hE, ← smul_mem_coverShell h11, add_self_div_two, one_smul]
  have hlev : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ p : S3,
      r • (p : E4) ∈ E.surface.carrier ↔ p ∈ coverLevel T c i G (2 * r - 1) := fun r hr p => by
    rw [hE, ← smul_mem_coverShell ⟨by linarith [hr.1], by linarith [hr.2]⟩, add_sub_cancel,
      mul_div_cancel_left₀ r two_ne_zero]
  refine A.totalMap_eq_of_collars hI E D hh (by norm_num) hb (fun p hp => by rw [hball, hb p hp])
    hkeep.symm (hE ▸ hasAngles_coverShell hG fun p hp => ?_) ⟨ε / 2, half_pos hG.margin_pos,
    fun p r hr => ?_⟩ ⟨ε / 2, half_pos hG.margin_pos, fun p r hr => ?_⟩
  · rw [E.boundary_eq']
    exact .inr (mem_iUnion.2 ⟨(), p, (hlow p).1 hp, hb _ (sphere_subset_closedBall p.2)⟩)
  · rw [hlev r ⟨hr.1, by linarith [hr.2]⟩, ← hlow]
    refine Set.ext_iff.1 (coverLevel_congr fun θ => ?_) p
    rw [hG.eq_of_le _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hG.eq_of_le 0 ⟨le_rfl, hG.margin_pos.le⟩]
  · rw [hlev r ⟨by linarith [hr.1], hr.2⟩, ← hhigh]
    refine Set.ext_iff.1 (coverLevel_congr fun θ => ?_) p
    rw [hG.eq_of_ge _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hG.eq_of_ge 1 ⟨by linarith [hG.margin_pos], le_rfl⟩]

end Lasagna

end
