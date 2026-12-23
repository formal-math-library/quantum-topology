/-
Holomorphic discs in real dimension four.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Existence

/-!
# Holomorphic discs

For an almost complex structure `J` near the origin of `ℂ × ℂ` that is standard at the origin, there
are small holomorphic discs through the points `(x, 0)` with the tangent vectors `(ζ, 1)`, which
depend smoothly on `x` and `ζ`. If `J` depends on a periodic parameter, so do the discs.

## Main results

* `EmbeddedContact.exists_holomorphicDiscs_periodic`, `EmbeddedContact.exists_holomorphicDiscs`:
  these statements.
-/

open Complex Metric Set
open scoped ContDiff

namespace EmbeddedContact

/-- **Holomorphic discs** of an almost complex structure with a periodic parameter, with a given
point and a given tangent vector. -/
theorem exists_holomorphicDiscs_periodic {J : ℝ × ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 1)) (hp : ∀ t p, J (t + 1, p) = J (t, p))
    (h0 : ∀ t u, J (t, 0) u = I • u) :
    ∃ r > 0, ∃ G : ℝ × ℂ × ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ G (univ ×ˢ ball 0 r) ∧
      (∀ t p, G (t + 1, p) = G (t, p)) ∧ MapsTo G (univ ×ˢ ball 0 r) (ball 0 1) ∧
      ∀ t x ζ, ‖x‖ < r → ‖ζ‖ < r → G (t, x, ζ, 0) = (x, 0) ∧
        fderiv ℝ (fun z => G (t, x, ζ, z)) 0 1 = (ζ, 1) ∧ ∀ z, ‖z‖ < r →
          fderiv ℝ (fun z => G (t, x, ζ, z)) z I =
            J (t, G (t, x, ζ, z)) (fderiv ℝ (fun z => G (t, x, ζ, z)) z 1) := by
  obtain ⟨δ, hδ, G, hG, hGp, hGm, h⟩ :=
    HolomorphicDisc.exists_periodic_holomorphicDiscs one_pos hJ hp h0
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  let c : ℝ × ℂ × ℂ × ℂ → ℝ × ℂ × (ℂ × ℂ) × ℂ × ℂ := fun q =>
    (q.1, ε⁻¹ • q.2.2.2, (q.2.1, 0), ε • (q.2.2.1, 1))
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  have hr : 0 < min (min δ 1) (ε * δ) := lt_min (lt_min hδ one_pos) (mul_pos hε hδ)
  have hc : ∀ q, ‖q.2‖ < min (min δ 1) (ε * δ) → ‖(c q).2‖ < δ := fun q hq => by
    simp only [Prod.norm_def, lt_min_iff, max_lt_iff] at hq
    obtain ⟨⟨⟨h1, -⟩, -, h2, -⟩, -, -, h3⟩ := hq
    simp only [c, Prod.norm_def, Prod.smul_mk, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      norm_zero, norm_one, max_lt_iff]
    refine ⟨?_, ⟨h1, hδ⟩, ?_, by linarith⟩
    · rwa [inv_mul_lt_iff₀ hε]
    · exact (mul_le_of_le_one_right hε.le h2.le).trans_lt hεδ
  have hm : MapsTo c (univ ×ˢ ball 0 (min (min δ 1) (ε * δ))) (univ ×ˢ ball 0 δ) := fun q hq =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (hc q (mem_ball_zero_iff.1 hq.2))⟩
  refine ⟨_, hr, fun q => G (c q), hG.comp hcs.contDiffOn hm, fun t p => hGp t _, hGm.comp hm,
    fun t x ζ hx hζ => ?_⟩
  have hq : ∀ z : ℂ, ‖z‖ < min (min δ 1) (ε * δ) → ‖(c (t, x, ζ, z)).2‖ < δ := fun z hz =>
    hc _ (max_lt hx (max_lt hζ hz))
  have hd : ∀ z a : ℂ, fderiv ℝ (fun z => G (c (t, x, ζ, z))) z a =
      ε⁻¹ • fderiv ℝ (fun z => G (t, z, (c (t, x, ζ, z)).2.2)) (c (t, x, ζ, z)).2.1 a :=
    fun z a => DFunLike.congr_fun
      (fderiv_comp_smul (f := fun z => G (t, z, (x, 0), ε • (ζ, 1))) ε⁻¹) a
  have h2 := h t _ _ (hq 0 (by rwa [norm_zero]))
  have h3 : (c (t, x, ζ, 0)).2.1 = 0 := smul_zero _
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · exact (congrArg (fun z => G (t, z, (x, 0), ε • (ζ, 1))) h3).trans h2.1
  · rw [hd, h3, h2.2.1]
    exact inv_smul_smul₀ hε.ne' _
  · rw [hd, hd, (h t _ _ (hq z hz)).2.2, map_smul]

/-- **Holomorphic discs** of an almost complex structure with a given point and a given tangent
vector, in a smooth family. -/
theorem exists_holomorphicDiscs {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ContDiffOn ℝ ∞ J (ball 0 1))
    (h0 : ∀ u, J 0 u = I • u) :
    ∃ r > 0, ∃ G : ℂ × ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ G (ball 0 r) ∧
      MapsTo G (ball 0 r) (ball 0 1) ∧ ∀ x ζ, ‖x‖ < r → ‖ζ‖ < r →
        G (x, ζ, 0) = (x, 0) ∧ fderiv ℝ (fun z => G (x, ζ, z)) 0 1 = (ζ, 1) ∧
        ∀ z, ‖z‖ < r → fderiv ℝ (fun z => G (x, ζ, z)) z I =
          J (G (x, ζ, z)) (fderiv ℝ (fun z => G (x, ζ, z)) z 1) := by
  obtain ⟨r, hr, G, hG, -, hm, h⟩ := exists_holomorphicDiscs_periodic (J := fun p => J p.2)
    (hJ.comp contDiff_snd.contDiffOn fun p hp => hp.2) (fun _ _ => rfl) fun _ => h0
  exact ⟨r, hr, fun p => G (0, p), hG.comp (contDiff_prodMk_right 0).contDiffOn
    fun p hp => ⟨mem_univ _, hp⟩, fun p hp => hm ⟨mem_univ _, hp⟩, h 0⟩

end EmbeddedContact
