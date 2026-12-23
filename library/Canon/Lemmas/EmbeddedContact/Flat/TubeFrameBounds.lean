/-
Bounds for frames that differ from a fixed frame only near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeComplement
import Canon.Lemmas.EmbeddedContact.Flat.TubeWeight
import Canon.Lemmas.SeibergWitten.LargeField.ChangedFrames

/-!
# Frames that are changed in narrow tubes

A frame and a unit field that differ from fixed ones only in narrow tubes have bounded derivatives,
in the sense of `SeibergWitten.LargeField.HasFrameBounds`, if their second derivatives are at most
of the size of the inverse of the radius.

## Main results

* `EmbeddedContact.Flat.exists_hasFrameBounds_of_tubes`: the bounds.
-/

open MeasureTheory Set
open SeibergWitten
open scoped ContDiff Manifold Matrix

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {v : M → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Bounds for a frame that differs from a fixed one only in narrow tubes.** -/
theorem exists_hasFrameBounds_of_tubes
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {r : ι → ℝ} (hr : ∀ i, r i < ρ i) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) (C : ℝ) :
    ∃ K, ∀ δ > 0, (∀ i, δ ≤ r i) → ∀ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (v' : M → Fin 3 → ℝ)
      (R : ι → Finset ℝ), (∀ i, (R i).card ≤ C) → (∀ i, ∀ s ∈ R i, 0 < s) →
      LargeField.IsStableField he' v' → ∀ f : M → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ),
      (∀ x, f x = (v' x, fun i j => Manifold.frameMatrix he e' x i j)) →
      (∀ x, 1 / 2 ≤ (Manifold.frameMatrix he e' x).det ∧ ‖f x‖ ≤ C) →
      (∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) → v' x = v x ∧ ∀ k, e' k x = e k x) →
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ∀ k, ‖Manifold.frameDeriv e k f (Ψ i p)‖ ≤ C ∧
        ∀ l, ‖Manifold.frameDeriv e l (Manifold.frameDeriv e k f) (Ψ i p)‖ ≤
          C * (1 + ∑ s ∈ R i with ‖p.2‖ ≤ 2 * s, s⁻¹)) →
      LargeField.HasFrameBounds he' (fun x => ∑ k, n x k • e' k x) v' K := by
  have := Fintype.ofFinite ι
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  choose G hG using fun i => (hΨ i).exists_weight (hT i) he (hr i) C
  let f₀ (x : M) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
    (v x, fun i j => Manifold.frameMatrix he e x i j)
  have hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞ f₀ :=
    hv.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      Manifold.contMDiff_frameMatrix he he i j)
  obtain ⟨B, hB⟩ : ∃ B, ∀ x k, ‖Manifold.frameDeriv e k f₀ x‖ ≤ B ∧
      ∀ l, ‖Manifold.frameDeriv e l (Manifold.frameDeriv e k f₀) x‖ ≤ B := by
    have h1 (k : Fin 3) := Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hf₀
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (f := fun x k => (Manifold.frameDeriv e k f₀ x,
        fun l => Manifold.frameDeriv e l (Manifold.frameDeriv e k f₀) x))
      (continuous_pi fun k => (h1 k).continuous.prodMk (continuous_pi fun l =>
        (Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l))
          (h1 k)).continuous)).continuousOn
    refine ⟨B, fun x k => ?_⟩
    have h2 := norm_prod_le_iff.1 ((norm_le_pi_norm _ k).trans (hB x (mem_univ x)))
    exact ⟨h2.1, fun l => (norm_le_pi_norm _ l).trans h2.2⟩
  obtain ⟨K₀, hKC, hKB, hKG⟩ : ∃ K₀ : ℝ, C ≤ K₀ ∧ B ≤ K₀ ∧
      (Fintype.card ι + 1) * ((Manifold.frameVolume e).real univ + ∑ i, G i) ≤ K₀ :=
    ⟨max C (max B _), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨K, hK⟩ := LargeField.exists_hasFrameBounds he hn hn0 K₀
  refine ⟨K, fun δ hδ hδr e' he' v' R hRC hR hv' f hf hf1 hfN hft => ?_⟩
  obtain rfl := funext hf
  choose g hg0 hgm hgi hgb using fun i => hG i (R i) (hRC i) (hR i)
  have h1 : MemLp (fun x => ∑ i, g i x) 2 (Manifold.frameVolume e) :=
    memLp_finsetSum _ fun i _ => hgm i
  have h2 : MemLp (fun x => 1 + ∑ i, g i x) 2 (Manifold.frameVolume e) :=
    (memLp_const (1 : ℝ)).add h1
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞
      fun x => (v' x, fun i j => Manifold.frameMatrix he e' x i j) :=
    hv'.smooth.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      Manifold.contMDiff_frameMatrix he he' i j)
  have h4 : ∫ x, (1 + ∑ i, g i x) ^ 2 ∂Manifold.frameVolume e ≤ K₀ := by
    refine le_trans ?_ hKG
    calc _ ≤ ∫ x, (Fintype.card ι + 1) * (1 + ∑ i, g i x ^ 2) ∂Manifold.frameVolume e := by
          refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
            (((integrable_const _).add (integrable_finsetSum _ fun i _ =>
              (hgm i).integrable_sq)).const_mul _) (.of_forall fun x => ?_)
          have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option ι)))
            (f := fun i => i.elim 1 fun i => g i x)
          simpa using h5
      _ ≤ _ := by
          rw [integral_const_mul, integral_add (integrable_const _)
            (integrable_finsetSum _ fun i _ => (hgm i).integrable_sq), integral_const,
            integral_finsetSum _ fun i _ => (hgm i).integrable_sq, smul_eq_mul, mul_one]
          gcongr with i
          exact hgi i
  refine hK e' he' v' (fun x => 1 + ∑ i, g i x) hv' h2.integrable_sq h4 fun x =>
    ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg0 i x), (hf1 x).1,
      (hf1 x).2.trans hKC, fun k => ?_⟩
  by_cases hx : x ∈ {x | ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}}
  · have h5 := subset_closure_interior_of_tubes hT hΨ hd hδ fun i => (hδr i).trans_lt (hr i)
    have h6 := frameDeriv_eq_of_eqOn he h3 hf₀ h5 (fun x hx => Prod.ext (hfN x hx).1
      (funext fun i => funext fun j => congrArg (he.coeff j x) ((hfN x hx).2 i)))
    refine ⟨(congrArg norm (h6 k hx)).trans_le ((hB x k).1.trans hKB), fun l => ?_⟩
    have h7 := frameDeriv_eq_of_eqOn he
      (Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) h3)
      (Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hf₀) h5 (h6 k) l hx
    refine (congrArg norm h7).trans_le (((hB x k).2 l).trans (hKB.trans
      (le_mul_of_one_le_right (((norm_nonneg _).trans (hB x k).1).trans hKB)
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg0 i x)))))
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    obtain ⟨p, hp, rfl⟩ := not_not.1 hi
    have h5 := (norm_nonneg _).trans (hft i p hp k).1
    have h6 : 0 ≤ ∑ s ∈ R i with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
      Finset.sum_nonneg fun s hs => (inv_pos.2 (hR i s (Finset.mem_filter.1 hs).1)).le
    refine ⟨(hft i p hp k).1.trans hKC, fun l => ((hft i p hp k).2 l).trans
      (mul_le_mul hKC ?_ (add_nonneg zero_le_one h6) (h5.trans hKC))⟩
    gcongr
    exact (hgb i p (hp.le.trans (hδr i))).trans (Finset.single_le_sum (f := fun j => g j (Ψ i p))
      (fun j _ => hg0 j _) (Finset.mem_univ i))

end EmbeddedContact.Flat
