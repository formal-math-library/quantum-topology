import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

universe u

namespace OrthogonalGSpectrum.CompleteUniverseProbe

open scoped Matrix

/-- The sign representation `ℤˣ →* O(1)`, `±1 ↦ (±1)`. -/
noncomputable def signMatrix : ℤˣ →* Matrix.orthogonalGroup (Fin 1) ℝ :=
  { toFun := fun g => if g = 1 then 1 else -1
    map_one' := if_pos rfl
    map_mul' := fun a b => by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;>
        simp only [mul_one, one_mul, neg_mul_neg, if_true,
          show ((-1 : ℤˣ) = 1) ↔ False from by decide, if_false] }

theorem not_exists_frame_of_universe :
    ¬ ∀ {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
      [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U)) {n : ℕ}
      (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ y : Fin n → ℝ, Continuous fun g => (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) →
      ∃ (v : Fin n → U) (hv : Orthonormal ℝ v) (hρ : ∀ g (y : Fin n → ℝ),
        ∑ i, ((ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • v i = ρU g (∑ i, y i • v i)),
        ∀ (X : OrthogonalGSpectrum.{u} G) (f : OrthogonalGSpectrum.GMap X ρ),
          ∃ x : OrthogonalGSpectrum.stableHomotopyGroupZero U ρU X,
            x = Quot.mk _ ⟨⟨n, v, hv, ρ, hρ⟩, f⟩ := by
  intro h
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  obtain ⟨v, hv, hρ, -⟩ := @h ℤˣ _ ⊥ ℝ _ _ 1 1 signMatrix fun _ => continuous_of_discreteTopology
  have h1 := hρ (-1) fun _ => 1
  have hs : ((signMatrix (-1) : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      -1 := by
    change ((if (-1 : ℤˣ) = 1 then 1 else -1 : Matrix.orthogonalGroup (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ) = -1
    rw [if_neg (by decide)]
    rfl
  simp only [hs, Matrix.neg_mulVec, Matrix.one_mulVec, Fin.sum_univ_one, Pi.neg_apply,
    neg_smul, one_smul, MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq] at h1
  have h0 : v 0 = 0 := by linarith
  have hn := hv.1 0
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

end OrthogonalGSpectrum.CompleteUniverseProbe
