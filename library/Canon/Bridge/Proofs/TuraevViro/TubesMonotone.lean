/-
The SO(3) invariants of exteriors of tubes grow with the tubes.
-/
import Canon.Bridge.Proofs.TuraevViro.ClosedComponents
import Canon.Bridge.Proofs.TuraevViro.ManifoldExteriorValue
import Canon.Bridge.Proofs.TuraevViro.SublinkSum
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.TuraevViro.InvariantSO3

/-!
# Exteriors of more tubes have larger SO(3) invariants

For odd `r ≥ 3` at `A = exp (π i / r)` the SO(3) invariant of the exterior of framed tubes in a
closed manifold is a fixed positive number times a sum over the colourings of the cores of squared
norms, and the colour `0` deletes a tube.

## Main results

* `Canon.IsFramedLinkTubes.exists_invariantSO3_le_of_embedding`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.IsFramedLinkTubes

variable {k n : ℕ} {X : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → X.carrier}

/-- Some of the framed tubes are framed tubes. -/
theorem comp_embedding (h : IsFramedLinkTubes X.orientation t) (f : Fin n ↪ Fin k) :
    IsFramedLinkTubes X.orientation (t ∘ f) :=
  ⟨fun i => h.tube (f i), fun _ _ hij => h.disjoint (f.injective.ne hij), inferInstance⟩

/-- **Exteriors of more tubes have larger invariants.**  The SO(3) invariants of the exterior of
some of the tubes and of the exterior of all of them are non-negative reals in that order. -/
theorem exists_invariantSO3_le_of_embedding (h : IsFramedLinkTubes X.orientation t)
    (f : Fin n ↪ Fin k) {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    (e : M ≃ₜ ↥(⋃ i, (t ∘ f) i '' {p | ‖p.2‖ < 1})ᶜ)
    (e' : M' ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) (T : TuraevViro.GluedTetrahedra M)
    (T' : TuraevViro.GluedTetrahedra M') {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) :
    ∃ x x' : ℝ,
      T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = x ∧
      T'.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = x' ∧
      0 ≤ x ∧ x ≤ x' := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  set a : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) (Complex.exp_ne_zero _)
  have ha : (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)) := rfl
  have hq : ((a ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, ha, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [ha, show (π : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * π * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨huniq, -⟩ := exists_bhmv_tqft_proved (2 * m + 1) hr a hprim
  choose θ hθ using fun W => (huniq W).exists
  obtain ⟨Φ, hΦ⟩ := exists_closedFunctional hr hprim hθ X
  have h' := h.comp_embedding f
  obtain ⟨C, eC, hC, -⟩ := h.exists_straightCores
  obtain ⟨C', eC', hC', -⟩ := h'.exists_straightCores
  set η : ℝ := 2 * Real.sin (2 * π / (2 * m + 1 : ℕ)) / Real.sqrt (2 * m + 1 : ℕ)
  have hη : 0 < η := by
    have h3 : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    have hpos : 0 < Real.sin (2 * π / (2 * m + 1 : ℕ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos])
    positivity
  set s : ℝ := ∑ c : Fin n → Fin m, ‖Φ (SkeinModule.threadEach X.orientation a C'
    fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2
  set s' : ℝ := ∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach X.orientation a C
    fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2
  refine ⟨η ^ (-eulerCharacteristic X.carrier) * s, η ^ (-eulerCharacteristic X.carrier) * s',
    ?_, ?_, mul_nonneg (zpow_nonneg hη.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_le_mul_of_nonneg_left (SkeinModule.sum_norm_sq_threadEach_le hm Φ f C C' eC eC'
      fun j u => (hC' j u).trans (hC (f j) u).symm) (zpow_nonneg hη.le _)⟩
  · rw [Complex.ofReal_mul, Complex.ofReal_zpow, ← h'.eulerCharacteristic_exterior]
    exact (T.turaevViroSO3_eq_other_of_homeomorph e h'.isTopologicalManifoldWithBoundary_exterior.1
      (by omega) a).trans (h'.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C' eC' hC' _)
  · rw [Complex.ofReal_mul, Complex.ofReal_zpow, ← h.eulerCharacteristic_exterior]
    exact (T'.turaevViroSO3_eq_other_of_homeomorph e' h.isTopologicalManifoldWithBoundary_exterior.1
      (by omega) a).trans (h.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C eC hC _)

end Canon.IsFramedLinkTubes

end
