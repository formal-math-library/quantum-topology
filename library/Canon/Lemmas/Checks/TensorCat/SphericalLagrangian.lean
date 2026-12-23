/-
The criterion for Lagrangian algebras fails for spherical dimensions.
-/
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.StrongFrobenius.Fibre
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.CenterEmbedding
import Canon.Lemmas.TensorCat.VecG.ToricCharacterTwist
import Canon.Lemmas.TensorCat.WittGroup.FermionCondensation
import Canon.TensorCat.FusionCenter

/-!
# Lagrangian algebras and spherical dimensions

The toric code has a modular structure in which the particles `e` and `m` have dimension `-1`.  It
is the Drinfeld centre of a fusion category, and has condensable algebras `1 ⊕ e` and `1 ⊕ m`, but
their dimension is `0`.  So the square of the dimension of a condensable algebra is never the
dimension `4` of the category: with the dimensions of a spherical structure in place of the
Frobenius–Perron dimensions, a Drinfeld centre need not have a Lagrangian algebra.

## Main results

* `Checks.SphericalLagrangian.ribbonScalarDim_eq`: condensable algebras have dimension `0` or `1`.
* `Checks.SphericalLagrangian.isModular_and_forall_sq_ne`: no condensable algebra is Lagrangian for
  these dimensions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat TensorCat.VecG
  groupCohomology groupCohomology.mulAbelianCocycles₃

noncomputable section

namespace Checks.SphericalLagrangian

/-- The toric code. -/
abbrev Toric : Type 1 := VecG ℂ (toCocycle (toricCocycle ℂ))

/-- The twist of the toric code for which `e` and `m` have dimension `-1`. -/
abbrev toricTwist : 𝟭 Toric ≅ 𝟭 Toric :=
  twist (toricCocycle ℂ) ≪≫ charAut (toCocycle (toricCocycle ℂ)) (toricSumCharacter ℂ)

/-- The dimension of an object is the sum of the signs `(-1) ^ (a + b)` of its degrees `(a, b)`. -/
theorem ribbonScalarDim_eq_sum (L : Toric) :
    ribbonScalarDim ℂ toricTwist L = ∑ i : L.ι, (toricSumCharacter ℂ (L.deg i) : ℂ) := by
  rw [ribbonScalarDim, ribbonDim, ribbonTrace_twist_trans_charAut,
    endScalar_smul_id ℂ (id_unit_ne_zero _)]
  exact Finset.sum_congr rfl fun i _ => by rw [mat_id_apply_self, _root_.one_mul]

variable {L : Toric} [MonObj L] (hL : IsCondensable ℂ L)

include hL

/-- A condensable algebra of the toric code has dimension at most two. -/
theorem card_le_two : Fintype.card L.ι ≤ 2 := by
  have : IsFusion ℂ Toric := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Toric)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Toric)
  let _ := IsLocallyFinite.toAbelian ℂ Toric
  let _ : RigidCategory Toric := IsMultitensor.rigidCategory ℂ Toric
  have : ∀ X : Toric, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : Toric, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  have := hL.1
  have hC : HasTrivialMugerCenter Toric :=
    VecG.hasTrivialMugerCenter (toricCocycle_nondegenerate two_ne_zero)
  have : IsFusion ℂ (LocalMod L) := LocalMod.isFusion_of_isNondegenerate ℂ hC hL
  have h := LocalMod.FPdimCat_mul_FPdim_sq ℂ hC hL
  rw [VecG.FPdimCat_eq, FPdim_eq_card, Nat.card_eq_fintype_card] at h
  norm_num [Fintype.card_multiplicative, ZMod.card] at h
  have h1 := one_le_FPdimCat_of_isFusion ℂ (LocalMod L)
  by_contra h2
  have h3 : (3 : ℝ) ≤ Fintype.card L.ι := by exact_mod_cast not_le.1 h2
  nlinarith

/-- The basis of a condensable algebra has exactly one vector of degree `1`. -/
theorem existsUnique_deg_eq_one : ∃! i : L.ι, L.deg i = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Toric)
  obtain ⟨i, hi⟩ : ∃ i : L.ι, mat η[L] PUnit.unit i ≠ 0 := by
    by_contra! h
    exact hL.one_ne_zero (hom_ext fun _ j => h j)
  have hone : ∀ j : L.ι, L.deg j = 1 → j = i := fun j hj => by
    let f : 𝟙_ Toric ⟶ L := ofMat (Matrix.of fun _ l => if l = j then 1 else 0) fun u l h => by
      rw [Matrix.of_apply, if_neg]
      rintro rfl
      exact h hj.symm
    obtain ⟨c, hc⟩ := hL.exists_smul_one_eq f
    have hci := congrArg (fun g => mat g PUnit.unit i) hc
    have hcj := congrArg (fun g => mat g PUnit.unit j) hc
    have h1 : c * mat η[L] PUnit.unit i = if i = j then 1 else 0 := hci
    have h2 : c * mat η[L] PUnit.unit j = 1 := hcj.trans (if_pos rfl)
    by_contra hij
    rw [if_neg (Ne.symm hij)] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · rw [h3, zero_mul] at h2
      exact zero_ne_one h2
    · exact hi h3
  exact ⟨i, (deg_eq_of_mat_ne_zero _ hi).symm, hone⟩

/-- A condensable algebra has no fermion: a vector that is alone in its degree does not have the
degree `(1, 1)`. -/
theorem deg_ne_fermion {b : L.ι} (hb : ∀ j, L.deg j = L.deg b → j = b) :
    (L.deg b).toAdd ≠ (1, 1) := by
  intro hdeg
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Toric)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Toric)
  have := hL.1
  let x := incl L b
  have hx : x ≠ 0 := fun h => by
    have h1 : mat x PUnit.unit b = 0 := by rw [h, mat_zero_apply]
    rw [mat_incl, if_pos rfl] at h1
    exact _root_.one_ne_zero h1
  obtain ⟨s, hs⟩ := hL.exists_comp_mul_eq_one hx
  -- the square of the fermion vanishes
  have hsq : (x ⊗ₘ x) ≫ μ[L] = 0 := by
    have h1 : (x ⊗ₘ x) ≫ μ[L] = -((x ⊗ₘ x) ≫ μ[L]) := by
      conv_lhs => rw [← IsCommMonObj.mul_comm L, BraidedCategory.braiding_naturality_assoc,
        braiding_hom_single_self, toricCocycle_braid_self, if_pos hdeg]
      simp
    have h2 : (2 : ℂ) • ((x ⊗ₘ x) ≫ μ[L]) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h1
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  -- the section has its values in the square of the line of the fermion
  have hsum : s = s ≫ single ℂ _ (L.deg b) ◁ proj L b ≫ single ℂ _ (L.deg b) ◁ incl L b := by
    conv_lhs => rw [← Category.comp_id s, ← MonoidalCategory.whiskerLeft_id, ← proj_incl_total L,
      whiskerLeft_sum, Preadditive.comp_sum]
    rw [Finset.sum_eq_single b _ (by simp), MonoidalCategory.whiskerLeft_comp]
    intro j _ hj
    have h0 : s ≫ single ℂ _ (L.deg b) ◁ proj L j = 0 := hom_ext fun u v => by
      refine mat_eq_zero _ fun h => hj (hb j ?_)
      have h1 : L.deg b * L.deg j = 1 := h.symm
      have h2 : ∀ p q : Multiplicative (ZMod 2 × ZMod 2), p * q = 1 → q = p := by decide
      exact h2 _ _ h1
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h0, zero_comp]
  refine hL.one_ne_zero ?_
  rw [← hs, hsum]
  simp only [Category.assoc]
  rw [← tensorHom_def'_assoc, hsq, comp_zero, comp_zero]

/-- The dimension of a condensable algebra of the toric code is `1` or `0`. -/
theorem ribbonScalarDim_eq :
    ribbonScalarDim ℂ toricTwist L = 1 ∨ ribbonScalarDim ℂ toricTwist L = 0 := by
  obtain ⟨a, ha, ha'⟩ := existsUnique_deg_eq_one hL
  rw [ribbonScalarDim_eq_sum]
  by_cases h : ∃ b, b ≠ a
  · obtain ⟨b, hb⟩ := h
    have hu : Finset.univ = {a, b} := (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_pair hb.symm]
      exact card_le_two hL)).symm
    have hdeg : L.deg b ≠ 1 := fun h => hb (ha' b h)
    have hf := deg_ne_fermion hL (b := b) fun j hj => by
      have hj' : j ∈ ({a, b} : Finset L.ι) := hu ▸ Finset.mem_univ j
      rcases Finset.mem_insert.1 hj' with rfl | hj'
      · exact absurd (hj.symm.trans ha) hdeg
      · exact Finset.mem_singleton.1 hj'
    have hs : ∀ p : Multiplicative (ZMod 2 × ZMod 2), p ≠ 1 → p.toAdd ≠ (1, 1) →
        p.toAdd.1 + p.toAdd.2 = 1 := by decide
    right
    rw [hu, Finset.sum_pair hb.symm, ha, map_one, toricSumCharacter_apply, hs _ hdeg hf, zsign_one]
    simp
  · push Not at h
    have : Subsingleton L.ι := ⟨fun b c => (h b).trans (h c).symm⟩
    left
    rw [Fintype.sum_subsingleton _ a, ha, map_one, Units.val_one]

omit hL

/-- The dimension of the toric code is `4`. -/
theorem premodularDim_eq : premodularDim ℂ toricTwist = 4 := by
  rw [premodularDim, if_pos (isPremodular_twist_trans_charAut _ _ (toricSumCharacter_sq ℂ)),
    premodularDimAux, finsum_simpleClass_twist_trans_charAut _ _ fun _ d => d ^ 2]
  have h : ∀ g, (toricSumCharacter ℂ g : ℂ) ^ 2 = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, toricSumCharacter_sq, Units.val_one]
  simp only [h]
  norm_num [Fintype.card_multiplicative, ZMod.card]

/-- **The criterion for Lagrangian algebras fails for spherical dimensions.** The toric code in
which `e` and `m` have dimension `-1` is modular and is the Drinfeld centre of a fusion category,
but the square of the dimension of a condensable algebra is never the dimension of the category. -/
theorem isModular_and_forall_sq_ne : IsModular ℂ toricTwist ∧ IsFusionCenter ℂ Toric ∧
    ∀ (L : Toric) [MonObj L], IsCondensable ℂ L →
      ribbonScalarDim ℂ toricTwist L ^ 2 ≠ premodularDim ℂ toricTwist := by
  refine ⟨isModular_toric_trans_charAut two_ne_zero, ?_, fun L _ hL => ?_⟩
  · have hF : IsFusion ℂ (VecG ℂ (toCocycle (sVecCocycle ℂ))) := VecG.isFusion
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := VecG ℂ (toCocycle (sVecCocycle ℂ)))
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := VecG ℂ (toCocycle (sVecCocycle ℂ)))
    exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hF, toricLift, inferInstance, IsTensorFunctor.of_isEquivalence _,
      inferInstance⟩
  · rw [premodularDim_eq]
    rcases ribbonScalarDim_eq hL with h | h <;> rw [h] <;> norm_num

end Checks.SphericalLagrangian
