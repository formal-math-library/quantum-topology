/-
The partners of the operators of weighted coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCohomology
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Basic

/-!
# The partners of the operators of weighted coordinates

The partners commute. They raise the filtration by sums of orders and weights, and act on the graded
module through their symbols.

## Main result

* `WeightedCoordinates.IsWeightProjection.isPartner`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)

/-- The partners commute. -/
theorem commute_partner (i j : Fin n) : Commute (W.partner i) (W.partner j) := by
  have h1 {i j : Fin n} (hi : 0 < W.weight i) (hj : ¬0 < W.weight j) :
      Commute (Φ.coeff (W.coord i)) (-Φ.op j) := by
    refine Commute.neg_right (Commute.symm ?_)
    rw [Commute, SemiconjBy, W.op_mul_coord, if_neg (by rintro rfl; exact hj hi), add_zero]
  by_cases hi : 0 < W.weight i <;> by_cases hj : 0 < W.weight j
  · rw [W.partner_of_pos hi, W.partner_of_pos hj]
    exact (Commute.all _ _).map Φ.coeff
  · rw [W.partner_of_pos hi, W.partner_of_nonpos hj]
    exact h1 hi hj
  · rw [W.partner_of_nonpos hi, W.partner_of_pos hj]
    exact (h1 hj hi).symm
  · rw [W.partner_of_nonpos hi, W.partner_of_nonpos hj]
    exact (Φ.op_commute i j).neg_left.neg_right

/-- The symbols of the partners. -/
def signedPartnerSymbol (i : Fin n) : MvPolynomial (Fin n) R :=
  if 0 < W.weight i then W.partnerSymbol i else -W.partnerSymbol i

namespace IsWeightProjection

variable {W} {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}
  (h : W.IsWeightProjection G π)
include h

theorem projection_succ {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) {S : Set ℤ}
    (hS : S ⊆ Set.Ioi m) : π S v = 0 := by
  have h1 := mem_degreeLE.1 hv 0
  rw [G.level_zero, AddSubgroup.mem_bot, Nat.cast_zero, sub_zero] at h1
  rw [← Set.inter_eq_left.2 hS, ← h.inter, h1, map_zero]

theorem partner_smul_mem {m : ℤ} {i : Fin n} {v : M} (hv : v ∈ degreeLE G π m) :
    W.partner i • v ∈ degreeLE G π (m + W.drop i + 1) := by
  refine mem_degreeLE.2 fun p => ?_
  by_cases hi : 0 < W.weight i
  · have h1 : {j | j + W.weight i ∈ Set.Ioi (m + W.drop i + 1 - p)} = Set.Ioi (m - p) := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, W.drop_of_pos hi]
      omega
    rw [W.partner_of_pos hi, h.coord, h1]
    exact G.coeff_smul_mem _ (mem_degreeLE.1 hv p)
  · have h1 : {j | j - W.weight i ∈ Set.Ioi (m + W.drop i + 1 - p)} = Set.Ioi (m + 1 - p) := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, W.drop_of_nonpos hi]
      omega
    rw [W.partner_of_nonpos hi, neg_smul, map_neg, h.op, h1]
    refine neg_mem ?_
    rcases p with _ | p
    · rw [h.projection_succ hv (Set.Ioi_subset_Ioi (by omega)), smul_zero]
      exact zero_mem _
    · refine G.op_smul_mem i ?_
      rw [Nat.cast_add_one, add_sub_add_right_eq_sub]
      exact mem_degreeLE.1 hv p

theorem symbol_partner_smul {σ : ℤ → M → G.Gr}
    (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
      ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩)
    {m : ℤ} {i : Fin n} {v : M} (hv : v ∈ degreeLE G π m) :
    σ (m + W.drop i + 1) (W.partner i • v) = W.signedPartnerSymbol i • σ m v := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ _ _ (h.partner_smul_mem (i := i) hv) p
  rw [h2]
  by_cases hi : 0 < W.weight i
  · obtain ⟨h3, h4⟩ := hσ m v hv p
    have h5 : {j | j + W.weight i ∈ ({m + W.drop i + 1 - p} : Set ℤ)} = {m - (p : ℤ)} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, W.drop_of_pos hi]
      omega
    rw [signedPartnerSymbol, if_pos hi, partnerSymbol, if_pos hi, G.part_C_smul, h4, G.C_smul_cls]
    refine G.cls_congr rfl ?_
    change π _ (W.partner i • v) = _ • π _ v
    rw [W.partner_of_pos hi, h.coord, h5]
  · have h5 : {j | j - W.weight i ∈ ({m + W.drop i + 1 - p} : Set ℤ)} = {m + 1 - (p : ℤ)} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, W.drop_of_nonpos hi]
      omega
    have h6 : π {m + W.drop i + 1 - p} (W.partner i • v) = -(Φ.op i • π {m + 1 - (p : ℤ)} v) := by
      rw [W.partner_of_nonpos hi, neg_smul, map_neg, h.op, h5]
    rw [signedPartnerSymbol, if_neg hi, partnerSymbol, if_neg hi, neg_smul, map_neg]
    rcases p with _ | p
    · rw [G.part_X_smul_zero, neg_zero, G.cls_eq_zero_iff]
      change π _ (W.partner i • v) ∈ _
      rw [h6, h.projection_succ hv (by simp), smul_zero, neg_zero]
      exact zero_mem _
    · obtain ⟨h3, h4⟩ := hσ m v hv p
      rw [G.part_X_smul_succ, h4, G.X_smul_cls, ← map_neg]
      refine G.cls_congr rfl (h6.trans ?_)
      rw [Nat.cast_add_one, add_sub_add_right_eq_sub]
      rfl

/-- **The partners** raise the filtration by sums of orders and weights. -/
theorem isPartner [Module A M] [IsScalarTower A D M] {σ : ℤ → M → G.Gr}
    (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
      ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩) :
    Koszul.IsPartner A (fun i => (Algebra.lsmul A A M (W.partner i)).toAddMonoidHom) W.drop
      W.signedPartnerSymbol (degreeLE G π) σ where
  apply_mem := h.partner_smul_mem
  symbol_apply := h.symbol_partner_smul hσ
  smul_mem r ha := by
    rw [← algebraMap_smul D]
    exact h.algebraMap_smul_mem r ha
  symbol_smul r ha := by
    rw [← algebraMap_smul D]
    exact h.symbol_algebraMap_smul hσ r ha
  apply_smul i r a := map_smul (Algebra.lsmul A A M (W.partner i)) r a

end IsWeightProjection

end DifferentialFrame.WeightedCoordinates

end
