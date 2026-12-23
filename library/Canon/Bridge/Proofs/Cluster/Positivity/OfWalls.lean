import Canon.Bridge.Proofs.Cluster.Positivity.Lift

/-!
# Positivity of cluster variables from positivity of walls

If the wall functions of the quantum diagrams of compatible pairs are non-negative at `v = 1`,
then a cluster variable of a seed reached from the indeterminates, with skew-symmetric principal
part, is a Laurent polynomial with natural coefficients in every cluster.

## Main statements

* `Cluster.clusterVariable_eq_sum_monomial_nat_of_walls`.
-/

noncomputable section

open scoped LaurentPolynomial
open Matrix Finset Canon MvPolynomial

namespace Cluster

open SkewSymmetrizableSeed

/-- A cluster variable is a Laurent polynomial with natural coefficients in every cluster, when
the wall functions of the quantum diagrams are non-negative at `v = 1`. -/
theorem clusterVariable_eq_sum_monomial_nat_of_walls
    (hwalls : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ex : Finset ι) (B : Matrix ι ex ℤ)
      (Λ : Matrix ι ι ℤ), IsScalarCompatible B Λ 1 → ∀ v : ℤ[T;T⁻¹]ˣ,
      (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 →
      ∀ 𝔇 : ScatteringDiagram B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram v →
      ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
        ∀ N j : ℕ, j * n.degree ≤ N → 0 ≤ evalOne (PowerSeries.coeff j (𝔇.wallProductAt N y)))
    {m : ℕ} {ex : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} (hB : ∀ i j : ex, B i j = -B j i)
    {S T : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (hS : LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) S)
    (hT : LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) T)
    (j : ex) :
    ∃ P : (Fin m → ℤ) →₀ ℕ, T.1 j = P.sum fun a c => (c : FractionRing (MvPolynomial (Fin m) ℚ)) *
      ∏ i, S.1 i ^ a i := by
  classical
  have hregT := isRegularPair_of_labelledReachable hB hT
  have hregS := isRegularPair_of_labelledReachable hB hS
  have hchain := exists_chain_of_labelledReachable hB hS hT
  set v : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
  obtain ⟨F, _, _, S₀, hcomp, hS₀B⟩ := exists_quantumSeed_principal (v := v) hregT.2
  -- the specialisation at the family of `T`
  set ψ : ℤ[T;T⁻¹] →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
    (Int.castRingHom _).comp evalOne with hψ
  have hψv : ψ v = 1 := by
    rw [hψ, RingHom.comp_apply, hv, evalOne, LaurentPolynomial.eval₂_T]
    simp
  obtain ⟨ρ, hρc, hρM⟩ := S₀.exists_laurentTorus_specialization ψ hψv (familyMonomial T.1)
    (by simp [familyMonomial]) (familyMonomial_add hregT.1)
  have hρv : ∀ e : ℤ, ρ (algebraMap _ _ ((v ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 1 := fun e => by
    rw [hρc]
    change ((Units.map ψ.toMonoidHom (v ^ e) : (FractionRing (MvPolynomial (Fin m) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin m) ℚ)) = 1
    rw [map_zpow, show Units.map ψ.toMonoidHom v = 1 from Units.ext hψv, one_zpow, Units.val_one]
  obtain ⟨U, hU, hUval⟩ := exists_quantumLift ρ hρv hS₀B (fun a _ h => hρM a h) hchain
  -- the expansion of the variable
  set e : Fin m ⊕ ex → ℤ := Pi.single (Sum.inl (j : Fin m)) 1 with he
  have he0 : 0 ≤ e := fun i => by
    rcases eq_or_ne i (Sum.inl (j : Fin m)) with rfl | h <;> simp [e, *]
  obtain ⟨L, hL, hexp⟩ := QuantumSeed.exists_expansion_evalOne_nonneg hv hcomp
    (fun 𝔇 h𝔇 => hwalls _ _ _ _ hcomp v hv 𝔇 h𝔇) hU (m := e) (fun i _ => he0 i)
  -- clearing the denominators
  set β : Fin m ⊕ ex → ℤ := fun i => ∑ a ∈ L.support, |a i| with hβ
  have hβ0 : 0 ≤ β := fun i => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hαβ : ∀ a ∈ L.support, 0 ≤ a + β := fun a ha i => by
    have h1 := Finset.single_le_sum (f := fun a : Fin m ⊕ ex → ℤ => |a i|)
      (fun a _ => abs_nonneg (a i)) ha
    have h2 := neg_abs_le (a i)
    simp only [Pi.zero_apply, Pi.add_apply, hβ]
    omega
  have hequiv := QuantumSeed.mutationEquivalent_of_reflTransGen hU
  have hmem : ∀ {a : Fin m ⊕ ex → ℤ}, 0 ≤ a → U.M a ∈ S₀.laurentTorus := fun {a} ha =>
    S₀.quantumUpperClusterAlgebra_le_laurentTorus <| S₀.quantumClusterAlgebra_le_upper <| by
      rw [QuantumSeed.quantumClusterAlgebra_eq_of_equivalent hequiv]
      exact U.M_mem_quantumClusterAlgebra a fun i _ => ha i
  have hmemS : S₀.M e ∈ S₀.laurentTorus := S₀.M_mem_laurentTorus e
  have key : (⟨S₀.M e, hmemS⟩ : S₀.laurentTorus) * ⟨U.M β, hmem hβ0⟩ =
      ∑ a ∈ L.support.attach, algebraMap _ _ (L a.1 *
        ((v ^ (a.1 ⬝ᵥ (U.Λ *ᵥ β)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
          ⟨U.M (a.1 + β), hmem (hαβ a.1 a.2)⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    change S₀.M e * U.M β = _
    rw [hexp,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    conv_lhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    change L a.1 • U.M a.1 * U.M β = algebraMap _ F _ * U.M (a.1 + β)
    rw [smul_mul_assoc, U.M_mul, smul_smul, Algebra.smul_def]
  have hne : familyMonomial S.1 β ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hregS.1 i)
  have hlhs : familyMonomial T.1 e = T.1 j := by
    rw [familyMonomial, Finset.prod_eq_single (j : Fin m) (fun i _ hi => by simp [e, hi])
      (by simp)]
    simp [e]
  have hmain : T.1 j * familyMonomial S.1 β =
      (∑ a ∈ L.support, ((evalOne (L a)).toNat : FractionRing (MvPolynomial (Fin m) ℚ)) * familyMonomial S.1 a) *
        familyMonomial S.1 β := by
    have h := congrArg ρ key
    rw [map_mul, hρM, hUval β hβ0, hlhs, map_sum] at h
    rw [h, Finset.sum_mul, ← Finset.sum_attach L.support]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul (algebraMap _ _), map_mul ρ, hρv, mul_one, hρc,
      hUval _ (hαβ a.1 a.2), familyMonomial_add hregS.1, ← mul_assoc]
    congr 2
    rw [hψ, RingHom.comp_apply, Int.coe_castRingHom]
    dsimp only
    exact_mod_cast congrArg (Int.cast : ℤ → FractionRing (MvPolynomial (Fin m) ℚ))
      (Int.toNat_of_nonneg (hL a.1)).symm
  refine ⟨∑ a ∈ L.support, Finsupp.single (a ∘ Sum.inl) (evalOne (L a)).toNat, ?_⟩
  rw [mul_right_cancel₀ hne hmain, ← Finsupp.sum_finsetSum_index (fun a => by simp)
    fun a b c => by rw [Nat.cast_add, add_mul]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  rfl

end Cluster
