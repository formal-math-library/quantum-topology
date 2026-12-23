import Canon.AlgebraicTopology.Bordism.CharacteristicSeries
import Mathlib.NumberTheory.Bernoulli

noncomputable section

open PowerSeries Bordism

namespace HT.Witnesses.AlgebraicTopology.Bordism.CharacteristicSeries

/-- The union `μ ∪ ν ⊢ k + l` of partitions `μ ⊢ k`, `ν ⊢ l`. -/
def partitionUnion {k l : ℕ} (μ : Nat.Partition k) (ν : Nat.Partition l) :
    Nat.Partition (k + l) where
  parts := μ.parts + ν.parts
  parts_pos h := by
    rcases Multiset.mem_add.1 h with h | h
    · exact μ.parts_pos h
    · exact ν.parts_pos h
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, ν.parts_sum]

/-- Hirzebruch's coefficient `b_λ = Πᵢ [x^{2λᵢ}] Q`. -/
def weight {A : Type*} [CommRing A] (Q : A⟦X⟧) {k : ℕ} (p : Nat.Partition k) : A :=
  (p.parts.map fun i => coeff (2 * i) Q).prod

theorem weight_union {A : Type*} [CommRing A] (Q : A⟦X⟧) {k l : ℕ} (μ : Nat.Partition k)
    (ν : Nat.Partition l) : weight Q (partitionUnion μ ν) = weight Q μ * weight Q ν := by
  rw [weight, partitionUnion, Multiset.map_add, Multiset.prod_add, weight, weight]

/-- The genus with characteristic series `Q`: `s ↦ Σ_{λ ⊢ k} s_λ b_λ` in degree `4k`. -/
def genusOfSeries {A : Type*} [CommRing A] [Algebra ℚ A] (Q : A⟦X⟧) : HirzebruchGenus A where
  toFun k :=
    { toFun := fun s => ∑ p, s p • weight Q p
      map_add' := fun s t => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r s => by simp [Finset.smul_sum, smul_smul] }
  map_one := by
    show ∑ p : Nat.Partition 0, (1 : ℚ) • weight Q p = 1
    rw [Fintype.sum_subsingleton _ (Nat.Partition.indiscrete 0), one_smul, weight]
    rw [show (Nat.Partition.indiscrete 0).parts = 0 from
      Multiset.eq_zero_of_forall_notMem fun i hi => by
        have := Nat.Partition.le_of_mem_parts hi
        have := (Nat.Partition.indiscrete 0).parts_pos hi
        omega]
    simp
  map_mul k l s t := by
    show ∑ p, sNumbersProd s t p • weight Q p =
      (∑ μ, s μ • weight Q μ) * (∑ ν, t ν • weight Q ν)
    have hfib : ∀ p : Nat.Partition (k + l),
        Finset.univ.filter (fun μν : Nat.Partition k × Nat.Partition l =>
          μν.1.parts + μν.2.parts = p.parts) =
        Finset.univ.filter (fun μν => partitionUnion μν.1 μν.2 = p) := fun p => by
      refine Finset.filter_congr fun μν _ => ⟨fun h => Nat.Partition.ext h, fun h => ?_⟩
      rw [← h]
      rfl
    simp only [sNumbersProd, Finset.sum_smul, hfib]
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.univ_product_univ]
    rw [← Finset.sum_fiberwise (Finset.univ ×ˢ Finset.univ)
      (fun μν : Nat.Partition k × Nat.Partition l => partitionUnion μν.1 μν.2)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μν hμν => ?_
    rw [← (Finset.mem_filter.1 hμν).2, weight_union, smul_mul_smul_comm]

/-- The `Â` series `(x/2)/sinh(x/2) = x/(eˣ - 1) · e^{x/2}` (Bernoulli numbers times `e^{x/2}`). -/
def aHatSeries : ℚ⟦X⟧ :=
  bernoulliPowerSeries ℚ * rescale (2⁻¹ : ℚ) (exp ℚ)

/-- `aHatSeries` is `(x/2)/sinh(x/2)`: `aHatSeries · (e^{x/2} - e^{-x/2}) = x`. -/
theorem aHatSeries_mul_two_sinh :
    aHatSeries * (rescale (2⁻¹ : ℚ) (exp ℚ) - rescale (-2⁻¹ : ℚ) (exp ℚ)) = X := by
  have h1 : rescale (2⁻¹ : ℚ) (exp ℚ) * rescale (2⁻¹ : ℚ) (exp ℚ) = exp ℚ := by
    rw [exp_mul_exp_eq_exp_add]
    norm_num [rescale_one]
  have h2 : rescale (2⁻¹ : ℚ) (exp ℚ) * rescale (-2⁻¹ : ℚ) (exp ℚ) = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero, RingHom.comp_apply,
      constantCoeff_exp, map_one]
  rw [aHatSeries, mul_assoc, mul_sub, h1, h2, bernoulliPowerSeries_mul_exp_sub_one]

/-- `[x²] (x/2)/sinh(x/2) = -1/24`: `Â₁ = -p₁/24`. -/
theorem coeff_two_aHatSeries : coeff 2 aHatSeries = -1 / 24 := by
  rw [aHatSeries, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [bernoulliPowerSeries, coeff_mk, coeff_rescale, coeff_exp, Finset.sum_range_succ,
    Finset.sum_range_zero, Algebra.algebraMap_self, RingHom.id_apply, bernoulli_zero,
    bernoulli_one, bernoulli_two]
  norm_num [Nat.factorial]

/-- **Model.** The `Â`-genus `M ↦ ⟨Πᵢ (xᵢ/2)/sinh(xᵢ/2), [M]⟩`, the rational genus of the
Atiyah–Bott–Shapiro orientation `MSpin → KO` (Hopkins, ICM 2002, §6.2, p. 300): a ring
homomorphism `Ω_* ⊗ ℚ → ℚ` in `s`-number coordinates. -/
def aHatGenus : HirzebruchGenus ℚ :=
  genusOfSeries aHatSeries

/-- `Â[K3] = 2` (`s_{(1)}[K3] = p₁[K3] = -48`). -/
theorem aHatGenus_k3 : aHatGenus.toFun 1 (fun _ => -48) = 2 := by
  show ∑ p : Nat.Partition 1, (-48 : ℚ) • weight aHatSeries p = 2
  rw [Fintype.sum_subsingleton _ (Nat.Partition.indiscrete 1), weight,
    Nat.Partition.indiscrete_parts one_ne_zero]
  simp [coeff_two_aHatSeries]
  norm_num

/-- The characteristic series of `Â` starts `1 - x²/24`: `[x²] K_Â = -1/24`. -/
theorem coeff_two_characteristicSeries_aHatGenus :
    coeff 2 aHatGenus.characteristicSeries = -1 / 24 := by
  rw [HirzebruchGenus.characteristicSeries, coeff_mk, if_pos even_two]
  show ∑ p : Nat.Partition 1,
    (Pi.single (Nat.Partition.indiscrete 1) 1 : Nat.Partition 1 → ℚ) p • weight aHatSeries p = _
  rw [Fintype.sum_subsingleton _ (Nat.Partition.indiscrete 1), Pi.single_eq_same, one_smul,
    weight, Nat.Partition.indiscrete_parts one_ne_zero]
  simp [coeff_two_aHatSeries]

end HT.Witnesses.AlgebraicTopology.Bordism.CharacteristicSeries

