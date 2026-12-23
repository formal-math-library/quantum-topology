/-
Coordinates near a closed orbit for the ends of the other sign.
-/
import Canon.Lemmas.EmbeddedContact.Ends.ReversedIndex
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding

/-!
# Fibred charts turned about

The height tends to plus infinity in one of the two directions of the line. If the cylinder over a
closed orbit is turned about, the coordinates near it serve for the other direction. The orbit is
run backwards, and its rotation number changes the sign.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.turn`
-/

open Complex Function Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {C : Set M} {σ : ℤˣ} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- The differential of a chart after a change of the coordinates. -/
theorem chartDeriv_comp_map (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    {F : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ} {L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {p : ℝ × ℝ × ℂ}
    (hF : HasFDerivAt F L p) : chartDeriv (fun p => Φ (F p)) p = (chartDeriv Φ (F p)).comp L := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun p => (Φ p).1 := contMDiff_fst.comp hΦ
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) ∞ fun p => (Φ p).2 := contMDiff_snd.comp hΦ
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact congrArg (fun A => A v)
      (((h1.contDiff.differentiable (by simp) _).hasFDerivAt.comp p hF).fderiv)
  · exact congrArg (fun A => A v) ((h2.mdifferentiable (by simp) _).hasMFDerivAt.comp p
      hF.hasMFDerivAt).mfderiv

/-- The differential of a chart after the line and the orbit have been stretched. -/
theorem chartDeriv_comp_stretch (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    (c : ℝ) (p : ℝ × ℝ × ℂ) : chartDeriv (fun p => Φ (stretch c p)) p =
      (chartDeriv Φ (stretch c p)).comp (stretch c) :=
  chartDeriv_comp_map hΦ (stretch c).hasFDerivAt

variable [IsManifold (𝓡 3) ∞ M]

/-- **Fibred charts turned about** serve for the other ends. -/
theorem IsFibredChart.turn (hΦ : IsFibredChart α X σ C K Φ) :
    IsFibredChart α X (-σ) C (pulledBack (-1) K) (fun p => Φ (-p.1, -p.2.1, p.2.2)) ∧
      (∀ θ, HasRotation K θ → HasRotation (pulledBack (-1) K) (-θ)) ∧
      ∀ N, IsNondegenerateTube N K → IsNondegenerateTube N (pulledBack (-1) K) := by
  have hK := hΦ.toIsTubeStructure
  have hK' := isTubeStructure_pulledBack hK (c := -1) (by simp)
  have hd (p : ℝ × ℝ × ℂ) : chartDeriv (fun p => Φ (-p.1, -p.2.1, p.2.2)) p =
      (chartDeriv Φ (-p.1, -p.2.1, p.2.2)).comp (stretch (-1)) := by
    simpa only [stretch_apply, neg_mul, one_mul] using
      chartDeriv_comp_stretch hΦ.contMDiff (-1) p
  refine ⟨⟨⟨hK', fun p h => ?_⟩, ?_, fun p => ?_, ?_, fun p p' h h' e => ?_, fun p h => ?_,
    fun p h => ?_⟩, ?_, ?_⟩
  · simp [pulledBack_apply, stretch_apply, hΦ.apply_fibre]
  · exact hΦ.contMDiff.comp (contDiff_fst.neg.prodMk
      ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd))).contMDiff
  · rw [← hΦ.map_add_one]
    congr 1
    ext <;> simp
  · obtain ⟨γ, T, hγ, hC, h0, hr⟩ := hΦ.exists_isReebOrbit
    refine ⟨γ, T, hγ, hC, fun s t => ?_, fun a p => ?_⟩
    · rw [h0]
      push_cast
      simp only [mul_neg, neg_mul]
    · have h1 := hr (-a) (-p.1, -p.2.1, p.2.2)
      push_cast
      simp only [mul_neg, neg_mul] at h1 ⊢
      rw [← h1]
      congr 1
      ext <;> simp
      ring
  · obtain ⟨k, hk⟩ := hΦ.exists_eq_add (-p.1, -p.2.1, p.2.2) (-p'.1, -p'.2.1, p'.2.2) h h' e
    refine ⟨-k, ?_⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hk ⊢
    push_cast
    exact ⟨by linarith [hk.1], by linarith [hk.2.1], hk.2.2⟩
  · rw [hd]
    exact (hΦ.injective_chartDeriv (-p.1, -p.2.1, p.2.2) h).comp
      (LeftInverse.injective (stretch_inv_stretch (neg_ne_zero.2 one_ne_zero)))
  · rw [hd]
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun A => A (stretch (-1) v))
      (hΦ.chartDeriv_comp (-p.1, -p.2.1, p.2.2) h)
    have h2 := stretch_stretch_inv (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
    simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [← h1, pulledBack_apply]
    push_cast
    rw [h2, neg_one_mul]
  · rintro θ ⟨Ψ, h0, hΨ, h⟩
    refine ⟨fun t => Ψ (-t), by simpa using h0, fun t => ?_, fun k hk => ?_⟩
    · refine ((hΨ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
      rw [normalTerm_pulledBack hK]
      ext
      simp
    · rw [conleyZehnderIndex_neg hK.isSymmetricLoop h0 hΨ, h k hk, mul_neg, Int.floor_neg,
        Int.ceil_neg]
      ring
  · intro N h m hm hN hS
    have h1 := isTubeStructure_pulledBack hK (c := m) (by exact_mod_cast hm.ne')
    refine injective_loopOperator_turned (-1) (fun θ => ?_) _ _ (h m hm hN h1.isSymmetricLoop)
    rw [normalTerm_pulledBack hK', normalTerm_pulledBack hK,
      normalTerm_pulledBack hK, smul_comm]
    push_cast
    rw [mul_left_comm]

end EmbeddedContact.Ends
