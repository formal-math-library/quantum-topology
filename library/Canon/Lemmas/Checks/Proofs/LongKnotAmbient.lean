import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension

/-!
# Isotopies of long knots are ambient

Two long knots are isotopic exactly when an isotopy of space with compact support carries the one
to the other, parameter by parameter.
-/

open Set Function
open scoped Manifold ContDiff

namespace Checks.LongKnot

open Knot

private theorem abs_le_norm_line (t : ℝ) : |t| ≤ ‖LongKnot.line t‖ := by
  simpa [LongKnot.line] using PiLp.norm_apply_le (LongKnot.line t) 0

private theorem contMDiff_prod_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

private theorem injective_mfderiv {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : deriv f t ≠ 0) :
    Injective (mfderiv 𝓘(ℝ) (𝓡 3) f t) := by
  rw [mfderiv_eq_fderiv]
  exact (injective_iff_map_eq_zero (fderiv ℝ f t)).2 fun v hv => by
    rwa [fderiv_eq_smul_deriv, smul_eq_zero, or_iff_left h] at hv

/-- **Isotopy of long knots is ambient isotopy.** Two long knots are isotopic exactly when a smooth
family of diffeomorphisms of space that starts at the identity, all of them the identity outside
one bounded set, carries the first to the second. -/
theorem isotopic_iff_exists_ambientIsotopy {K K' : LongKnot} :
    K.Isotopic K' ↔
      ∃ Φ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
          (∃ r : ℝ, ∀ u x, r ≤ ‖x‖ → Φ u x = x) ∧ ∀ t, Φ 1 (K t) = K' t := by
  constructor
  · rintro ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩
    have hc : IsCompact ((fun p : ℝ × ℝ => F p.1 p.2) '' (Icc 0 1 ×ˢ Icc (-|R|) |R|)) :=
      (isCompact_Icc.prod isCompact_Icc).image hF.continuous
    obtain ⟨r, hr⟩ := hc.isBounded.subset_ball 0
    have hst : ∀ u t, t ∉ Icc (-|R|) |R| → F u t = LongKnot.line t := fun u t ht =>
      hR u t ((le_abs_self R).trans (not_le.1 fun h => ht (abs_le.1 h)).le)
    obtain ⟨Φ, σ, hΦ, -, h0, ⟨C, hC, hCr, hfix⟩, -, -, h1, -, hfol⟩ :=
      HandleCalculus.Isotopy.exists_isotopy_of_family_of_stationary (I' := 𝓘(ℝ)) (X := ℝ)
        (F := fun p : ℝ × ℝ => F p.1 p.2) (N := univ) (K := Icc (-(|r| + |R|)) (|r| + |R|))
        (K₁ := Icc (-|R|) |R|) (W := Metric.ball 0 r) isOpen_univ
        (contMDiff_prod_iff.2 hF).contMDiffOn
        isCompact_Icc (subset_univ _) (fun u _ => (F u).injective'.injOn)
        (fun u _ t _ => injective_mfderiv ((F u).deriv_ne_zero' t)) isCompact_Icc
        (Icc_subset_Icc (by linarith [abs_nonneg r]) (by linarith [abs_nonneg r]))
        (fun t _ ht u _ => (hst u t ht).trans (hst 0 t ht).symm) Metric.isOpen_ball
        fun u hu t ht => hr ⟨(u, t), ⟨hu, ht⟩, rfl⟩
    refine ⟨Φ, contMDiff_prod_iff.1 hΦ, h0, ⟨r, fun u x hx => hfix u x fun h => ?_⟩, fun t => ?_⟩
    · exact (mem_ball_zero_iff.1 (hCr h)).not_ge hx
    · by_cases ht : t ∈ Icc (-(|r| + |R|)) (|r| + |R|)
      · exact (hfol 1 t ht).trans (by rw [h1])
      · have ht' : |r| + |R| < |t| := not_le.1 fun h => ht (abs_le.1 h)
        have e : ∀ u, F u t = LongKnot.line t := fun u =>
          hR u t (by linarith [le_abs_self R, abs_nonneg r])
        rw [e, e]
        exact hfix 1 _ fun h => (mem_ball_zero_iff.1 (hCr h)).not_ge
          (by linarith [abs_le_norm_line t, le_abs_self r, abs_nonneg R])
  · rintro ⟨Φ, hΦ, h0, ⟨r, hr⟩, h1⟩
    obtain ⟨R, hR⟩ := K.eq_line'
    have hu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u => hΦ.comp (contDiff_const.prodMk contDiff_id)
    have heq : ∀ u t, max R r ≤ |t| → Φ u (K t) = LongKnot.line t := fun u t ht => by
      rw [hR t (le_of_max_le_left ht)]
      exact hr u _ ((le_of_max_le_right ht).trans (abs_le_norm_line t))
    refine ⟨fun u => ⟨fun t => Φ u (K t), (hu u).comp K.contDiff', fun t hd => ?_,
      (Φ u).injective.comp K.injective', max R r, heq u⟩, ?_, ⟨max R r, heq⟩,
      LongKnot.ext fun t => h0 _, LongKnot.ext h1⟩
    · have e : K = (Φ u).symm ∘ fun t => Φ u (K t) :=
        funext fun t => ((Φ u).symm_apply_apply (K t)).symm
      refine K.deriv_ne_zero' t ?_
      have h := fderiv_comp_deriv (f := fun t => Φ u (K t)) t
        ((Φ u).symm.contMDiff.contDiff.differentiable (by simp) _)
        (((hu u).comp K.contDiff').differentiable (by simp) _)
      rw [e, h, hd, map_zero]
    · exact hΦ.comp (contDiff_fst.prodMk (K.contDiff'.comp contDiff_snd))

end Checks.LongKnot
