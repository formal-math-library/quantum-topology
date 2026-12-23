/-
The anomaly of the spin theory of quantum sl₂ at levels k ≡ 2 mod 4.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.WeightedTheory
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.SpinPart
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.EmptyPair
import Canon.Lemmas.SpinTQFT.P1.WeightScalar

/-!
# The anomaly of the spin theory of `sl₂`

The spin theory on bordisms with weights multiplies the map of a bordism by one number when its
weight grows by one.  The 3-sphere has a spin part different from zero, so this number is the
constant `η ⟨ω⟩_{U₊}` of the surgery formula.

## Main results

* `WRT.exists_spinExtendedTQFT_isWeightScalar`: the spin theory with the constant of its weights.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT

/-- The constant `η` of the level, the invariant of the 3-sphere, is not zero. -/
theorem eta_ne_zero_of_orderOf {k : ℕ} {A : ℂˣ} (hA : orderOf A = 4 * (k + 2)) :
    eta (2 * (k + 2)) A ≠ 0 := by
  refine div_ne_zero (fun h => ?_) (mul_ne_zero Complex.I_ne_zero ?_)
  · have h1 : (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h4 : (A : ℂ) ^ 4 = 1 := by linear_combination (A : ℂ) ^ 2 * h + h1
    have := Nat.le_of_dvd four_pos (orderOf_dvd_of_pow_eq_one (Units.ext h4))
    omega
  · exact_mod_cast Real.sqrt_ne_zero'.2 (by exact_mod_cast (by omega : 0 < 2 * (k + 2)))

/-- Some spin structure of the 3-sphere has a spin part different from zero. -/
theorem exists_isSpinPartValue_ne_zero {k : ℕ} (hk4 : k % 4 = 2) {A : ℂˣ}
    (hA : orderOf A = 4 * (k + 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.SpinStructureB o p₀) (z : ℂ), z ≠ 0 ∧ IsSpinPartValue (k + 2) A σ z := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  obtain ⟨p₀, -⟩ := Manifold.OrientedFrameBundle.exists_proj_eq (Manifold.sphereOrientation 3)
    (by simp) x
  obtain ⟨-, hex, -, hsum⟩ := spinParts_of_orderOf k hk4 A hA (Manifold.sphereOrientation 3) p₀
  choose τ hτ using fun σ => (hex σ).exists
  have h := (hsum τ hτ _).1 (FurtherTheory.TwistEigenvalue.isPairValue_empty (2 * (k + 2)) A)
  obtain ⟨σ, hσ⟩ : ∃ σ, τ σ ≠ 0 := by
    by_contra! h0
    exact eta_ne_zero_of_orderOf hA (h.trans (by simp [h0]))
  exact ⟨_, _, inferInstance, inferInstance, this, _, inferInstance, _, p₀, σ, τ σ, hσ, hτ σ⟩

/-- **The spin theory with Walker's weights and its anomaly.** -/
theorem exists_spinExtendedTQFT_isWeightScalar (k : ℕ) (hk4 : k % 4 = 2) (A : ℂˣ)
    (hA : orderOf A = 4 * (k + 2)) :
    ∃ (Z : SpinExtendedTQFT) (c : ℂ), c ≠ 0 ∧ Z.IsWeightScalar (kappa (2 * (k + 2)) A) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
        (σ : Manifold.SpinStructureB o p₀),
        (∃ X : SpinBordism SpinSurface.empty SpinSurface.empty, X.IsSpinManifold σ) ∧
        ∀ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (z : ℂ), X.IsSpinManifold σ →
          IsSpinPartValue (k + 2) A σ z → Z.closedValue X 0 = c * z := by
  obtain ⟨Z, c, hc, h⟩ := exists_spinExtendedTQFT k hk4 A hA
  obtain ⟨lam, -, hlam⟩ := Z.exists_isWeightScalar
  obtain ⟨M, _, _, _, _, _, _, o, p₀, σ, z, hz, hσ⟩ := exists_isSpinPartValue_ne_zero hk4 hA
  obtain ⟨⟨X, hX⟩, hv⟩ := h M o p₀ σ
  have h₂ : Z.closedValue X 1 = lam * Z.closedValue X 0 :=
    (congrArg Z.unit (LinearMap.congr_fun (hlam .empty .empty X 1) _)).trans
      (by rw [zpow_one, LinearMap.smul_apply, map_smul]; rfl)
  have e : lam = kappa (2 * (k + 2)) A := by
    rw [hv X 0 z hX hσ, hv X 1 z hX hσ, zpow_one, zpow_zero, one_mul, mul_left_comm] at h₂
    exact (mul_right_cancel₀ (mul_ne_zero hc hz) h₂).symm
  exact ⟨Z, c, hc, e ▸ hlam, fun M _ _ _ _ _ _ o p₀ σ => ⟨(h M o p₀ σ).1, fun X z hX hz => by
    simpa using (h M o p₀ σ).2 X 0 z hX hz⟩⟩

end WRT
