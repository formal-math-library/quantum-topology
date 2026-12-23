import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.PowerSeries.PolarTwist

/-!
# Symmetrising an invariant series of the tensor square of `U(g)`

Let `R` be a series in `U(g)^{⊗ 2}[[ℏ]]` with invariant coefficients and constant term `1` that
the counit applied in either factor sends to `1`.  Then there is an invertible series `G` of the
same kind such that `G₂₁ · R · G⁻¹` is fixed by the exchange of the two factors: `G` is the polar
twist `(R Y⁻¹)^{1/2}` of `R`, with `Y = (R₂₁ R)^{1/2}`.

This is the first step in bringing the universal R-matrix of a quasitriangular twist of
`U(g)[[ℏ]]` to the form `exp(ℏ t / 2)`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

omit [Algebra ℚ k] in
/-- The exchange of the two factors of the tensor square of `U(g)`, followed by the counit in a
factor, is the counit in the other factor. -/
theorem map_counitAt_map_swap (i : Fin 2)
    (x : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (counitAt k g i).toRingHom
        (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom x) =
      PowerSeries.map (counitAt k g (Fin.rev i)).toRingHom x := by
  have h : (fun c : Fin 1 => (some (i.succAbove c)).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = fun c => some ((Fin.rev i).succAbove c) := by
    funext c
    fin_cases i <;> fin_cases c <;> rfl
  rw [counitAt_eq_pull, counitAt_eq_pull, ← pull_fin, map_pull_map_pull, h]

/-- **Symmetrising twist.**  For a series `R` of the tensor square of `U(g)` with invariant
coefficients and constant term `1` that the counit applied in either factor sends to `1`, there
is an invertible series `G` with invariant coefficients and constant term `1`, sent to `1` by the
counit applied in either factor, such that `G₂₁ · R · G⁻¹` is fixed by the exchange of the two
factors. -/
theorem exists_map_swap_twistedAssociator_eq
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hinv : ∀ d, PowerSeries.coeff d R ∈ invariants k g 2) (h0 : PowerSeries.coeff 0 R = 1)
    (hε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom R = 1) :
    ∃ G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ d, PowerSeries.coeff d
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) ∧
      PowerSeries.coeff 0
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (PowerSeries.map
              (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
            ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
        PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
          ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have h2 : ∀ n : ℕ, Invertible (2 : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
    fun n =>
      ⟨algebraMap k _ (algebraMap ℚ k (1 / 2)),
        by
          rw [← map_ofNat (algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) 2,
            ← map_mul, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
          norm_num,
        by
          rw [← map_ofNat (algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) 2,
            ← map_mul, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
          norm_num⟩
  set σ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
    with hσdef
  have hσ : ∀ Z, σ (σ Z) = Z := fun Z => by
    have h : (fun c : Fin 2 => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2))) = some := by
      funext c
      fin_cases c <;> rfl
    rw [hσdef, ← pull_fin, map_pull_map_pull, h, map_pull_some]
  have hconst : ∀ {m n : ℕ} (φ : (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →+*
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)
      (Z : PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)),
      PowerSeries.constantCoeff Z = 1 → PowerSeries.constantCoeff (PowerSeries.map φ Z) = 1 := by
    intro m n φ Z hZ
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ, map_one]
  have hσ1 : ∀ Z : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      PowerSeries.constantCoeff Z = 1 → PowerSeries.constantCoeff (σ Z) = 1 := hconst _
  have hR : PowerSeries.constantCoeff R = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have hGu : IsUnit (PowerSeries.polarTwist σ R) := PowerSeries.isUnit_sqrtSeries _
  have hGinv : ((hGu.unit⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      σ (PowerSeries.polarTwist σ R) :=
    Units.inv_eq_of_mul_eq_one_right (PowerSeries.polarTwist_mul_map hσ hσ1 hR)
  have hinvσ : ∀ d, PowerSeries.coeff d (σ R) ∈ invariants k g 2 := fun d => by
    rw [hσdef, ← pull_fin]
    exact coeff_map_pull_mem_invariantsOn k g _ hinv d
  have hcomm : ∀ {Z : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)},
      (∀ d, PowerSeries.coeff d Z ∈ invariants k g 2) → ∀ z : g,
      Commute (PowerSeries.C (diag k g 2 z)) Z := by
    intro Z hZ z
    refine PowerSeries.commute_C_iff_forall_coeff.mpr fun d => ?_
    have h := hZ d
    rw [invariants, Subalgebra.mem_centralizer_iff] at h
    exact h _ ⟨z, rfl⟩
  refine ⟨hGu.unit, fun d => ?_, ?_, fun i => ?_, ?_⟩
  · rw [invariants, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨z, rfl⟩
    have h := PowerSeries.commute_polarTwist hσ1 hR (hcomm hinv z) (hcomm hinvσ z)
    exact (PowerSeries.commute_C_iff_forall_coeff.mp h d).eq
  · rw [IsUnit.unit_spec, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_polarTwist]
  · rw [IsUnit.unit_spec]
    refine PowerSeries.map_polarTwist_eq_one (PowerSeries.map (counitAt k g i).toRingHom)
      (hconst _) hσ1 hR (hε i) ?_
    rw [hσdef, map_counitAt_map_swap]
    exact hε _
  · rw [IsUnit.unit_spec, hGinv]
    exact PowerSeries.map_twisted_eq hσ hσ1 hR

end UniversalEnvelopingAlgebra
