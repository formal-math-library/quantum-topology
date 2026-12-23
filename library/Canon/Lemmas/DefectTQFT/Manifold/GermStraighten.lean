/-
Extending a germ of a diffeomorphism along a compact set which it fixes.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Germs fixing a compact set

A smooth map that fixes a compact set `K` pointwise and whose differentials there join the
identity by straight segments of isomorphisms is, near `K`, a diffeomorphism of the space that is
the identity outside a compact part of a given open set; it keeps the sides of the hyperplanes
whose sides the map keeps.

## Main results

* `DefectTQFT.exists_diffeomorph_eq_germ_near`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A germ fixing `K` extends to a diffeomorphism with small support.** -/
theorem exists_diffeomorph_eq_germ_near {K W O : Set E} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {g : E → E} (hg : ContDiffOn ℝ ∞ g W) (hfix : ∀ y ∈ K, g y = y)
    (hder : ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      Bijective ((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ g y))
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ Θ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, Θ x = x) ∧ (∀ᶠ y in 𝓝ˢ K, Θ y = g y) ∧
      ∀ ℓ : E →L[ℝ] ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
        (∀ y ∈ W, SignType.sign (ℓ (g y)) = SignType.sign (ℓ y)) →
          ∀ x, SignType.sign (ℓ (Θ x)) = SignType.sign (ℓ x) := by
  set f : ℝ → E → E := fun s y => (1 - s) • y + s • g y with hf
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hg.comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hfK : ∀ s : ℝ, ∀ y ∈ K, f s y = y := fun s y hy => by
    simp only [hf, hfix y hy, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨Θ, τ, ⟨hΘ, -, ⟨Θ', hΘ', hinv⟩, C, hC, hCO, hout⟩, hsides, -, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅) hK hW hKW hfs
      (fun y _ => by simp [hf]) hO isOpen_empty (fun _ y hy => absurd hy.1 (notMem_empty y))
      (fun s _ y hy z hz h => by rwa [hfK s y hy, hfK s z hz] at h)
      (fun s hs y hy => by
        have hd : HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ g y) y :=
          ((hasFDerivAt_id y).const_smul (1 - s)).add
            ((((hg.differentiableOn (by simp)) y (hKW hy)).differentiableAt
              (hW.mem_nhds (hKW hy))).hasFDerivAt.const_smul s)
        rw [hd.fderiv]
        exact hder y hy s hs)
      fun s _ y hy => Or.inl (by rw [hfK s y hy]; exact hKO hy)
  refine ⟨⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩,
      (hΘ.comp (contDiff_prodMk_right (1 : ℝ))).contMDiff,
      (hΘ'.comp (contDiff_prodMk_right (1 : ℝ))).contMDiff⟩, ⟨C, hC, hCO, hout 1⟩, ?_, ?_⟩
  · filter_upwards [hev] with y hy
    have h := hy 1
    simp only [hτ1, hf, sub_self, zero_smul, zero_add, one_smul] at h
    exact h
  · intro ℓ e he hn hsign x
    have h := hsides ℓ 0 e he hn (fun r hr y hy => ?_) 1 x
    · simp only [sub_zero] at h
      exact h
    have h1 := hsign y hy
    simp only [hf, map_add, map_smul, smul_eq_mul]
    constructor
    · intro h0
      rcases lt_trichotomy (ℓ y) 0 with hlt | heq | hgt
      · rw [sign_neg hlt, sign_eq_neg_one_iff] at h1
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · linarith
        · linarith [mul_neg_of_pos_of_neg hr0 h1,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr.2) hlt.le]
      · exact heq
      · rw [sign_pos hgt, sign_eq_one_iff] at h1
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · linarith
        · linarith [mul_pos hr0 h1, mul_nonneg (sub_nonneg.2 hr.2) hgt.le]
    · intro h0
      rw [h0, sign_zero, sign_eq_zero_iff] at h1
      rw [h0, h1, mul_zero, mul_zero, add_zero]

end DefectTQFT
