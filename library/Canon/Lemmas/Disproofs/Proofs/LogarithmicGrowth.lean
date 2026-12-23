/-
A 3-manifold whose quantum SU(2) invariants have no expansion in powers of the level.
-/
import Canon.Bridge.Proofs.QuantumLie.StrongKirbyRoot
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Lemmas.Gauge.ChernSimons.TrivialConnection
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.Disproofs.LogarithmicGrowth.RatioGrowth
import Canon.Lemmas.Disproofs.LogarithmicGrowth.Surgery
import Canon.Lemmas.Disproofs.Proofs.LogarithmicGrowth.Expansion

/-!
# Quantum invariants that grow like a power times a logarithm

Let `M` be the result of surgery on the tree of rings `Disproofs.treeWord`: two joined nodes
with the framing `0`, each with two leaves of framings `2` and `-2`.  The quotient of the quantum
`SU(2)` invariants of `M` and of `S¹ × S²` at the level `r` has the size of a power of `r` times
`log r`, so that it has no expansion in phases and powers of `r`.  The conjecture of the asymptotic
expansion, as we formalise it, fails in Lean, also when it allows half-integral exponents,
half-integral steps and complex amplitudes, zero among them.

## Main results

* `Disproofs.exists_value_not_isBigO_sub_sum_phase`: the manifold.
* `Disproofs.not_forall_exists_half_integral_expansion`: the failure of the conjecture.
-/

namespace Disproofs

open Filter Asymptotics QuantumGroup
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

/-- The root of unity of the level `k` of `SU(2)`. -/
theorem exp_level_typeA_one (k : ℕ) :
    Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
        (CartanDatum.typeA 1).index * (k + (CartanDatum.typeA 1).dualCoxeterNumber))) =
      Complex.exp (2 * π * Complex.I / ((2 * (2 * (k + 2)) : ℕ) : ℂ)) := by
  rw [CartanDatum.rootLengthRatio_of_cartan_eq_A (C := CartanDatum.typeA 1) rfl,
    CartanDatum.typeA_dualCoxeterNumber, QuantumInvariant.index_typeA_one]
  congr 2
  push_cast
  ring

/-- **A closed 3-manifold without an expansion.**  There is a closed connected oriented 3-manifold
`M` and there are quantum `SU(2)` invariants `τ k` of `M` and `τ₀ k` of `S¹ × S²` at all levels,
such that the quotients `τ k / τ₀ k` are not near to any finite sum of phases times powers of the
level: there is an exponent `a` such that the difference is never `O ((k + 2) ^ a)`. -/
theorem exists_value_not_isBigO_sub_sum_phase :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (τ τ₀ : ℕ → ℂ) (a : ℝ),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ k : ℕ, WRT.Lie.IsValue (CartanDatum.typeA 1)
        (Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
          (CartanDatum.typeA 1).index * (k + (CartanDatum.typeA 1).dualCoxeterNumber)))) M o
            (τ k)) ∧
      (∀ k : ℕ, WRT.Lie.IsValue (CartanDatum.typeA 1)
        (Complex.exp (2 * π * Complex.I / (2 * (CartanDatum.typeA 1).rootLengthRatio *
          (CartanDatum.typeA 1).index * (k + (CartanDatum.typeA 1).dualCoxeterNumber)))) N oN
            (τ₀ k)) ∧
      ∀ {ι : Type} [Fintype ι] (co w : ι → ℂ) (ex : ι → ℝ), (∀ i, ‖w i‖ = 1) →
        ¬ (fun k : ℕ => τ k / τ₀ k - ∑ i, co i * w i ^ k * ((((k : ℝ) + 2) ^ ex i : ℝ) : ℂ))
          =O[atTop] fun k : ℕ => ((k : ℝ) + 2) ^ a := by
  obtain ⟨M, _, _, _, o, hT2, hcpt, hconn, hM⟩ := exists_isClosureSurgery_of_word treeWord
  obtain ⟨N, _, _, _, oN, hdiff, hN⟩ := exists_circle_prod_sphere_isClosureSurgery
  set ζ : ℕ → ℂ := fun k => Complex.exp (2 * π * Complex.I / ((2 * (2 * (k + 2)) : ℕ) : ℂ)) with hζ
  have hprim : ∀ k, IsPrimitiveRoot (ζ k) (2 * (2 * (k + 2))) := fun k =>
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hsq : ∀ k, ζ k ^ 2 = Complex.exp (π * Complex.I / ((k + 2 : ℕ) : ℂ)) := fun k => by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hlevel : ∀ k, WRT.Lie.IsStrongKirbyLevel (CartanDatum.typeA 1) (ζ k) := fun k => by
    have h := WRT.Lie.isStrongKirbyLevel_typeA_exp (m := 1) QuantumInvariant.isSimple_typeA_one k
    rwa [exp_level_typeA_one] at h
  choose n ρ col hmod using fun k => WRT.Lie.exists_isColourModule_typeA_one (ζ k)
  have hnorm : ∀ k, ‖WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ k) (ρ k) (col k)
      (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ k) (ρ k) [0]) treeWord /
        WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ k) (ρ k) (col k)
          (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ k) (ρ k) [0])
            ([] : List (Fin (1 - 1) × Bool))‖ =
      ratioNorm (k + 2) (2 * Real.sin (π / (k + 2 : ℕ))) := fun k => by
    rw [norm_div, norm_surgeryValue_treeWord (by omega) (hprim k) (hsq k) (hmod k),
      norm_surgeryValue_nil (by omega) (hprim k) (hmod k), hsq, norm_exp_sub (by omega), ratioNorm]
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, N, inferInstance, inferInstance,
    inferInstance, oN,
    fun k => WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ k) (ρ k) (col k)
      (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ k) (ρ k) [0]) treeWord,
    fun k => WRT.Lie.IsValue.surgeryValue (CartanDatum.typeA 1) (ζ k) (ρ k) (col k)
      (braiding (CartanDatum.typeA 1) WRT.Lie.ratParam (ρ k) (ρ k) [0])
        ([] : List (Fin (1 - 1) × Bool)), ratioExponent, hT2, hcpt, hconn, hdiff, fun k => ?_,
    fun k => ?_, fun co w ex hw => not_isBigO_sub_sum_phase ?_ ?_ co w ex hw⟩
  · rw [exp_level_typeA_one]
    exact ⟨hlevel k, n k, ρ k, col k, [0], 14, treeWord, hmod k, hM, rfl⟩
  · rw [exp_level_typeA_one]
    exact ⟨hlevel k, n k, ρ k, col k, [0], 1, [], hmod k, hN, rfl⟩
  · refine (tendsto_ratioNorm_div.comp (tendsto_add_atTop_nat 2)).congr fun k => ?_
    rw [hnorm, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  · intro ε hε
    refine (((ratioNorm_isLittleO hε).comp_tendsto (tendsto_add_atTop_nat 2)).congr
      (fun k => ?_) fun k => ?_).of_norm_left
    · exact (hnorm k).symm
    · rw [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]

/-- **The conjecture of the asymptotic expansion, as we formalise it, fails in Lean**, also with
half-integral exponents `d_j`, half-integral steps and complex amplitudes `b_j`, which may be zero: there is a closed
oriented 3-manifold without such an expansion for `SU(2)`. -/
theorem not_forall_exists_half_integral_expansion :
    ¬ ∀ {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
      (_ : Gauge.IsCompactSimplyConnectedSimple G) {ι : Type} [Fintype ι] [DecidableEq ι]
      (C : CartanDatum ι) (_ : C.IsSimple) (_ : Gauge.HasCartanType G C.cartan)
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M)
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
      (_ : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
        Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
        Set.range (fun j => (c j : AddCircle (1 : ℝ))) = Gauge.flatChernSimonsValues o G ∧
        ∀ τ τ₀ : ℕ → ℂ,
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o (τ k)) →
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) N oN (τ₀ k)) →
          ∃ (d : Fin (m + 1) → ℤ) (b : Fin (m + 1) → ℂ) (a : Fin (m + 1) → ℕ → ℂ),
            ∀ E : ℕ, ∃ cE : ℝ, ∀ k : ℕ,
              ‖τ k / τ₀ k -
                  ∑ j, Complex.exp (2 * Real.pi * Complex.I * (k + C.dualCoxeterNumber) * c j) *
                    (((k + C.dualCoxeterNumber : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * b j *
                    (1 + ∑ e ∈ Finset.Icc 1 E,
                      a j e * (((k + C.dualCoxeterNumber : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ))‖ ≤
                cE * (k + C.dualCoxeterNumber : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (E + 1) / 2) := by
  intro H
  obtain ⟨M, _, _, _, o, N, _, _, _, oN, τ, τ₀, x, _, _, _, hN, hτ, hτ₀, hno⟩ :=
    exists_value_not_isBigO_sub_sum_phase
  obtain ⟨m, c, -, -, -, hexp⟩ := H (Matrix.specialUnitaryGroup (Fin 2) ℂ)
    Gauge.isCompactSimplyConnectedSimple_su_two (CartanDatum.typeA 1)
    QuantumInvariant.isSimple_typeA_one Gauge.exists_serre_iso_sl2 o oN hN
  obtain ⟨d, b, a, hbound⟩ := hexp τ τ₀ hτ hτ₀
  have hh : (CartanDatum.typeA 1).dualCoxeterNumber = 2 := by
    rw [CartanDatum.typeA_dualCoxeterNumber]
  simp only [hh, Nat.cast_ofNat] at hbound
  -- enough orders, so that the error is below the exponent `x`
  obtain ⟨E, hE⟩ := exists_nat_gt (2 * ((⨆ j, (d j : ℝ) / 2) - x) - 1)
  obtain ⟨cE, hcE⟩ := hbound E
  refine hno (ι := Fin (m + 1) × Fin (E + 1))
    (fun p => Complex.exp (2 * π * Complex.I * 2 * c p.1) * b p.1 *
      if (p.2 : ℕ) = 0 then 1 else a p.1 p.2)
    (fun p => Complex.exp (2 * π * Complex.I * c p.1)) (fun p => (d p.1 : ℝ) / 2 - (p.2 : ℕ) / 2)
    (fun p => by simp [Complex.norm_exp]) ?_
  have hexpand : ∀ k : ℕ, ∀ j : Fin (m + 1),
      Complex.exp (2 * π * Complex.I * (k + 2) * c j) *
        ((((k : ℝ) + 2) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * b j *
        (1 + ∑ e ∈ Finset.Icc 1 E, a j e * ((((k : ℝ) + 2) ^ (-(e : ℝ) / 2) : ℝ) : ℂ)) =
      ∑ e : Fin (E + 1), Complex.exp (2 * π * Complex.I * 2 * c j) * b j *
        (if (e : ℕ) = 0 then 1 else a j e) * Complex.exp (2 * π * Complex.I * c j) ^ k *
          ((((k : ℝ) + 2) ^ ((d j : ℝ) / 2 - (e : ℕ) / 2) : ℝ) : ℂ) := fun k j => by
    have hr : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hexp : Complex.exp (2 * π * Complex.I * (k + 2) * c j) =
        Complex.exp (2 * π * Complex.I * 2 * c j) * Complex.exp (2 * π * Complex.I * c j) ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [Fin.sum_univ_eq_sum_range fun e => Complex.exp (2 * π * Complex.I * 2 * c j) * b j *
        (if e = 0 then 1 else a j e) * Complex.exp (2 * π * Complex.I * c j) ^ k *
          ((((k : ℝ) + 2) ^ ((d j : ℝ) / 2 - e / 2) : ℝ) : ℂ), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot E.succ_pos, ← Finset.Ico_succ_right_eq_Icc, hexp, mul_add,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp; ring) (Finset.sum_congr rfl fun e he => ?_)
    have he0 : e ≠ 0 := by have := (Finset.mem_Ico.1 he).1; omega
    rw [if_neg he0, sub_eq_add_neg, Real.rpow_add hr, neg_div]
    push_cast
    ring
  refine IsBigO.trans (IsBigO.of_bound cE (Eventually.of_forall fun k => ?_))
    (ConjectureProofs.AsymptoticExpansion.isLittleO_level_rpow 2
      (by linarith : (⨆ j, (d j : ℝ) / 2) - (E + 1) / 2 < x)).isBigO
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), Fintype.sum_prod_type,
    ← Finset.sum_congr rfl fun j _ => hexpand k j]
  exact hcE k

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
