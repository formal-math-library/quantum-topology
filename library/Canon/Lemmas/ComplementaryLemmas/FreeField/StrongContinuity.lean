import Canon.Lemmas.ComplementaryLemmas.FreeField.OneParticle

/-!
# Strong continuity of the action on the one-particle space

The translations and the orthochronous Lorentz group act strongly continuously on the one-particle
states of a free scalar field.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.FreeField

/-- A unitary representation is strongly continuous if its diagonal matrix coefficients are
continuous. -/
theorem continuous_apply_of_inner {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : G →* (H ≃ₗᵢ[ℂ] H))
    {ψ : H} (h : Continuous fun g => ⟪ψ, T g ψ⟫_ℂ) : Continuous fun g => T g ψ := by
  refine continuous_iff_continuousAt.2 fun g => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ (k : G) : ‖T k ψ - T g ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 - 2 * (⟪ψ, T (g⁻¹ * k) ψ⟫_ℂ).re := by
    have h₂ : ⟪T g ψ, T k ψ⟫_ℂ = ⟪ψ, T (g⁻¹ * k) ψ⟫_ℂ := by
      rw [← (T g).inner_map_map ψ]
      change _ = ⟪T g ψ, (T g * T (g⁻¹ * k)) ψ⟫_ℂ
      rw [← map_mul, mul_inv_cancel_left]
    rw [norm_sub_rev, @norm_sub_sq ℂ, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      h₂]
    simp only [RCLike.re_eq_complex_re]
    ring
  have h₃ : Filter.Tendsto (fun k => ‖T k ψ - T g ψ‖ ^ 2) (nhds g) (nhds 0) := by
    simp only [h₁]
    have h₄ : Continuous fun k => 2 * ‖ψ‖ ^ 2 - 2 * (⟪ψ, T (g⁻¹ * k) ψ⟫_ℂ).re :=
      continuous_const.sub (continuous_const.mul
        (continuous_re.comp (h.comp (continuous_const_mul g⁻¹))))
    refine (h₄.tendsto g).trans_eq ?_
    rw [inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id, inner_self_eq_norm_sq_to_K]
    simp [← ofReal_pow]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h₃

variable {n : ℕ} {m : ℝ}

/-- The translations act strongly continuously on the one-particle space. -/
theorem continuous_translate (ψ : OneParticle n m) : Continuous fun a => translate n m a ψ := by
  refine continuous_apply_of_inner _ ?_
  have h (a : Multiplicative (Fin n → ℝ)) : ⟪ψ, translate n m a ψ⟫_ℂ =
      ∫ p, planeWave a.toAdd p * ⟪ψ p, ψ p⟫_ℂ ∂shellMeasure n m := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_translate a ψ).mono fun p hp => ?_)
    simp only [hp, RCLike.inner_apply]
    ring
  simp only [h]
  refine continuous_of_dominated (bound := fun p => ‖⟪ψ p, ψ p⟫_ℂ‖) (fun a => ?_)
    (fun a => ae_of_all _ fun p => ?_) (L2.integrable_inner ψ ψ).norm
    (ae_of_all _ fun p => ?_)
  · exact (continuous_planeWave.comp (.prodMk_right a.toAdd)).aestronglyMeasurable.mul
      (L2.integrable_inner ψ ψ).aestronglyMeasurable
  · rw [norm_mul, norm_planeWave, one_mul]
  · exact (continuous_planeWave.comp (.prodMk_left p)).mul continuous_const

/-- The coordinates of `L⁻¹ p` for a Lorentz transformation `L` are pairings of `p` with the images
of the unit vectors. -/
theorem symm_apply_eq_pairing {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
    (hL : L ∈ Lorentz.orthogonalGroup n) (p : Fin n → ℝ) (i : Fin n) :
    L.symm p i = (if (i : ℕ) = 0 then 1 else -1) * Minkowski.pairing n p (L (Pi.single i 1)) := by
  have h : Minkowski.pairing n (L.symm p) (Pi.single i 1) =
      (if (i : ℕ) = 0 then 1 else -1) * L.symm p i := by
    rw [pairing_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [← pairing_map hL, L.apply_symm_apply] at h
  rw [h]
  split_ifs <;> simp

/-- The orthochronous Lorentz group acts strongly continuously on the one-particle space: if the
Lorentz transformations `L x` depend continuously on a parameter `x`, so do the states they give. -/
theorem continuous_lorentz {X : Type*} [TopologicalSpace X] {L : X → Lorentz.orthochronousGroup n}
    (hL : ∀ v, Continuous fun x => (L x).1 v) (ψ : OneParticle n m) :
    Continuous fun x => lorentz n m (L x) ψ := by
  let g (x : X) : C(Fin n → ℝ, Fin n → ℝ) :=
    ⟨(L x).1.symm, (L x).1.symm.toContinuousLinearEquiv.continuous⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun i => ?_)
    have h (x : X × (Fin n → ℝ)) : (L x.1).1.symm x.2 i = (if (i : ℕ) = 0 then 1 else -1) *
        Minkowski.pairing n x.2 ((L x.1).1 (Pi.single i 1)) :=
      symm_apply_eq_pairing (L x.1).2.1 _ _
    refine (continuous_congr h).2 (continuous_const.mul ?_)
    simp only [pairing_apply]
    have h₁ (j : Fin n) : Continuous fun x : X × (Fin n → ℝ) => (L x.1).1 (Pi.single i 1) j :=
      (continuous_apply j).comp ((hL (Pi.single i 1)).comp continuous_fst)
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (((continuous_apply j).comp continuous_snd).mul (h₁ j))
  exact continuous_const.compMeasurePreservingLp hg
    (fun x => measurePreserving_shellMeasure m (L x)⁻¹.2) (by simp)

end ComplementaryLemmas.FreeField
