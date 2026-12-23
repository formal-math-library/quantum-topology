/-
The modular data of SU(N) at level k in the coordinates of U(N).
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.HopfDet
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.Verlinde.ModularData
import Canon.Lemmas.Verlinde.TypeACoordinates
import Canon.TensorCat.LinearRibbonCat

/-!
# The modular tensor category of `SU(N)` at level `k`

The simple objects of the category of `SU(N)` at level `k` are labelled by the partitions with
smallest part `0` and largest part at most `k`.  In the coordinates of the shifted weights with sum
`0` the twists are exponentials of square norms and the entries of the `S`-matrix are quotients of
determinants of exponentials.

## Main results

* `ChernSimons.exists_modular_specialUnitary`: the category and its modular data.
-/

open CategoryTheory MonoidalCategory TensorCat QuantumGroup QuantumGroup.CartanDatum
open scoped Real

namespace ChernSimons

namespace SpecialUnitaryLabel

/-- The shifted weight of the unit object is `ρ`. -/
theorem shifted_zero (N k : ℕ) : (0 : SpecialUnitaryLabel N k).shifted = weylVector N := by
  have h (j : Fin N) : (0 : SpecialUnitaryLabel N k).1 j = 0 := rfl
  funext i
  simp [shifted, h]

variable {n k : ℕ}

/-- The differences of the parts of a label are a weight of level `k` of type `A`. -/
theorem typeAWeight_mem (hn : 1 ≤ n) (lam : SpecialUnitaryLabel (n + 1) k) :
    typeAWeight n (fun j => (lam.1 j.rev : ℤ)) ∈ Verlinde.levelWeights (typeA n) k := by
  rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq]
  refine (CartanDatum.mem_levelWeights_typeA_iff hn).2 ⟨fun i => ?_, ?_⟩
  · have h := lam.2.1 (Fin.rev_le_rev.2 (Fin.castSucc_le_succ i))
    rw [typeAWeight_apply]
    omega
  · have h1 := Fin.sum_univ_castSucc fun j => (lam.1 j.rev : ℤ)
    rw [Fin.sum_univ_succ] at h1
    have h2 := lam.2.2.1 (Fin.last n).rev (by simp)
    have h3 := lam.2.2.2 (0 : Fin (n + 1)).rev
    simp only [typeAWeight_apply, Finset.sum_sub_distrib]
    omega

/-- The labels are the weights of level `k` of type `A`. -/
noncomputable def equivLevelWeights (hn : 1 ≤ n) :
    SpecialUnitaryLabel (n + 1) k ≃ {x // x ∈ Verlinde.levelWeights (typeA n) k} :=
  Equiv.ofBijective (fun lam => ⟨_, typeAWeight_mem hn lam⟩) ⟨fun lam mu h => by
    have h0 : ∀ j : Fin (n + 1), lam.1 j.rev = mu.1 j.rev := fun j => by
      induction j using Fin.reverseInduction with
      | last => rw [lam.2.2.1 _ (by simp), mu.2.2.1 _ (by simp)]
      | cast i ih =>
        have := congrFun (congrArg Subtype.val h) i
        simp only [typeAWeight_apply] at this
        omega
    exact Subtype.ext (funext fun j => by simpa using h0 j.rev), fun x => by
    have hx := x.2
    rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq,
      CartanDatum.mem_levelWeights_typeA_iff hn] at hx
    obtain ⟨hx0, hxk⟩ := hx
    -- the parts are the sums of the last coordinates
    have hL : ∀ m : ℕ, 0 ≤ ∑ i : Fin n, if n ≤ i + m then x.1 i else 0 := fun m =>
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hx0 i]
    refine ⟨⟨fun j => (∑ i : Fin n, if n ≤ i + j then x.1 i else 0).toNat, fun j j' hj =>
      Int.toNat_le_toNat (Finset.sum_le_sum fun i _ => ?_), fun j hj => ?_, fun j => ?_⟩,
      Subtype.ext (funext fun i => ?_)⟩
    · have := hx0 i
      have : (j : ℕ) ≤ j' := hj
      split_ifs <;> omega
    · exact congrArg Int.toNat (Finset.sum_eq_zero fun i _ => if_neg (by omega))
    · refine Int.toNat_le.2 (le_trans (Finset.sum_le_sum fun i _ => ?_) hxk)
      have := hx0 i
      split_ifs <;> omega
    · simp only [typeAWeight_apply, Int.toNat_of_nonneg (hL _), ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun m _ hm => ?_) (by simp)]
      · rw [if_pos (by simp), if_neg (by simp; omega), sub_zero]
      · have : (m : ℕ) ≠ i := fun h => hm (Fin.ext h)
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega⟩

/-- The shifted weight of a label in decreasing coordinates. -/
def coords (lam : SpecialUnitaryLabel (n + 1) k) (j : Fin (n + 1)) : ℤ :=
  lam.1 j.rev + typeADelta n j

/-- The decreasing coordinates of a shifted weight decrease strictly. -/
theorem strictAnti_coords (lam : SpecialUnitaryLabel (n + 1) k) : StrictAnti lam.coords :=
  fun i j hij => by
    have h := lam.2.1 (Fin.rev_le_rev.2 hij.le)
    have : (i : ℕ) < j := hij
    have := j.isLt
    simp only [coords, typeADelta]
    omega

/-- The weight of the decreasing coordinates is the shifted weight of the label. -/
theorem typeAWeight_coords (hn : 1 ≤ n) (lam : SpecialUnitaryLabel (n + 1) k) :
    typeAWeight n lam.coords = (equivLevelWeights hn lam).1 + (typeA n).rho := by
  rw [← typeAWeight_typeADelta]
  exact map_add (typeAWeight n) (fun j => (lam.1 j.rev : ℤ)) fun j => (typeADelta n j : ℤ)

/-- The coordinates with sum `0`. -/
theorem coords_sub (lam : SpecialUnitaryLabel (n + 1) k) (j : Fin (n + 1)) :
    (lam.coords j : ℂ) - (∑ i, (lam.coords i : ℂ)) / (n + 1 : ℕ) = (lam.shifted j.rev : ℂ) := by
  have hN : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hδ : ∀ i : Fin (n + 1), typeADelta n i = (i.rev : ℕ) := fun i => by
    rw [typeADelta, Fin.val_rev]
    omega
  have hsum : ∑ i : Fin (n + 1), ((i : ℕ) : ℂ) = ((n : ℂ) + 1) * n / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)), eq_div_iff two_ne_zero]
    have h := congrArg (Nat.cast : ℕ → ℂ) (Finset.sum_range_id_mul_two (n + 1))
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    exact h
  have h1 : ∑ i, (lam.coords i : ℂ) = ∑ i, (lam.1 i : ℂ) + ((n : ℂ) + 1) * n / 2 := by
    simp only [coords, hδ, Int.cast_add, Int.cast_natCast, Finset.sum_add_distrib, ← hsum]
    rw [← Equiv.sum_comp Fin.revPerm fun i => (lam.1 i : ℂ),
      ← Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) => ((i : ℕ) : ℂ)]
    rfl
  rw [h1, shifted, coords, hδ, weylVector]
  push_cast
  field_simp
  ring

/-- The shifted weight of the unit object in fundamental coordinates. -/
theorem equivLevelWeights_zero (hn : 1 ≤ n) :
    (equivLevelWeights hn (0 : SpecialUnitaryLabel (n + 1) k)).1 + (typeA n).rho = (typeA n).rho :=
  (congrArg (· + _) (map_zero (typeAWeight n))).trans (zero_add _)

/-- The form of two shifted weights. -/
theorem scaledWeightForm_eq (hn : 1 ≤ n) (lam mu : SpecialUnitaryLabel (n + 1) k) :
    ((typeA n).scaledWeightForm ((equivLevelWeights hn lam).1 + (typeA n).rho)
      ((equivLevelWeights hn mu).1 + (typeA n).rho) : ℂ) =
      (n + 1 : ℕ) * ∑ i, (lam.shifted i : ℂ) * mu.shifted i := by
  rw [← typeAWeight_coords, ← typeAWeight_coords,
    Verlinde.AlcoveComplex.scaledWeightForm_typeAWeight_eq]
  simp only [coords_sub]
  exact congrArg _ (Equiv.sum_comp Fin.revPerm fun i => (lam.shifted i : ℂ) * mu.shifted i)

/-- The alternants as determinants. -/
theorem alternant_eq (hn : 1 ≤ n) (lam mu : SpecialUnitaryLabel (n + 1) k) :
    Verlinde.AlcoveComplex.alternant (typeA n) (k + (n + 1))
      ((equivLevelWeights hn lam).1 + (typeA n).rho) ((equivLevelWeights hn mu).1 + (typeA n).rho) =
      hopfDet k lam.shifted mu.shifted := by
  rw [← typeAWeight_coords, ← typeAWeight_coords,
    Verlinde.AlcoveComplex.alternant_typeAWeight hn _ lam.strictAnti_coords]
  simp only [coords_sub]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm (Matrix.of fun i j : Fin (n + 1) =>
    Complex.exp (2 * π * Complex.I * ((lam.shifted i : ℂ) * mu.shifted j) / ((k + (n + 1) : ℕ) : ℂ)))

end SpecialUnitaryLabel

/-- **The modular tensor category of `SU(N)` at level `k`**, with its twists, its dimensions and its
`S`-matrix in the coordinates of the shifted weights. -/
theorem exists_modular_specialUnitary (N k : ℕ) (hN : 0 < N) :
    ∃ (D : LinearRibbonCat.{1, 0} ℂ) (e : SimpleClass D.Obj ≃ SpecialUnitaryLabel N k),
      IsModularTensorCategory ℂ D.twist ∧
      (∀ c, twistScalar ℂ D.twist c.out = Complex.exp (π * Complex.I *
        ((∑ i, ((e c).shifted i : ℂ) ^ 2) - ∑ i, (weylVector N i : ℂ) ^ 2) / ((k + N : ℕ) : ℂ))) ∧
      (∀ c, ribbonScalarDim ℂ D.twist c.out =
        hopfDet k (e c).shifted (weylVector N) / hopfDet k (weylVector N) (weylVector N)) ∧
      ∀ c d, sMatrix ℂ D.twist c d =
        hopfDet k (e c).shifted (e d).shifted / hopfDet k (weylVector N) (weylVector N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the category of vector spaces
    let _ := fgModuleCatSimpleClassUnique ℂ
    have hu : ∀ lam, lam = (0 : SpecialUnitaryLabel (0 + 1) k) := fun lam =>
      Subtype.ext (funext fun i => lam.2.2.1 i (by omega))
    let _ : Unique (SpecialUnitaryLabel (0 + 1) k) := ⟨⟨_⟩, hu⟩
    have hρ : ∀ i : Fin (0 + 1), weylVector (0 + 1) i = 0 := fun i => by
      simp [weylVector, Fin.fin_one_eq_zero]
    have ho : ∀ (lam : SpecialUnitaryLabel (0 + 1) k) i, lam.shifted i = 0 := fun lam i => by
      rw [hu lam, SpecialUnitaryLabel.shifted_zero, hρ]
    have hS : ∀ c d : SimpleClass (FGModuleCat.{0} ℂ), sMatrix ℂ (Iso.refl _) c d = 1 :=
      fun c d => by
      rw [sMatrix, fgModuleCat_endScalar_sPairing_refl,
        fgModuleCat_finrank_simpleClass_out, fgModuleCat_finrank_simpleClass_out]
      simp
    refine ⟨{ Obj := FGModuleCat.{0} ℂ
              twist := Iso.refl _
              isRibbon := isRibbon_refl_of_symmetric }, Equiv.ofUnique _ _,
      ⟨⟨fgModuleCat_isFusion, isRibbon_refl_of_symmetric⟩, inferInstance, ?_⟩, fun c => ?_,
      fun c => ?_, fun c d => ?_⟩
    · convert isUnit_one
      ext c d
      simp [hS, Matrix.one_apply, eq_iff_true_of_subsingleton]
    · refine (fgModuleCat_endScalar_refl_app ℂ c.out (id_nonzero _)).trans ?_
      simp [ho, hρ]
    · refine (fgModuleCat_endScalar_ribbonDim_refl ℂ c.out).trans ?_
      rw [fgModuleCat_finrank_simpleClass_out]
      simp [hopfDet, ho, hρ]
    · refine (hS c d).trans ?_
      simp [hopfDet, ho, hρ]
  have hC := isSimple_typeA hn
  let s : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / ((typeA n).lacingNumber *
    (k + (typeA n).dualCoxeterNumber) * (typeA n).index))) (Complex.exp_ne_zero _)
  obtain ⟨br, rr, θ, hθ, hrib⟩ :=
    Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isRibbon (typeA n) hC.1 s
  obtain ⟨e, hmod, ht, hd, hS⟩ := Verlinde.exists_equiv_alternant hC k rfl hθ hrib
  let f := SpecialUnitaryLabel.equivLevelWeights (k := k) hn
  have h0 (lam : SpecialUnitaryLabel (n + 1) k) := SpecialUnitaryLabel.alternant_eq hn lam 0
  simp only [SpecialUnitaryLabel.equivLevelWeights_zero, SpecialUnitaryLabel.shifted_zero] at h0
  have h00 := h0 0
  rw [SpecialUnitaryLabel.equivLevelWeights_zero, SpecialUnitaryLabel.shifted_zero] at h00
  refine ⟨{ Obj := (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)).1
            twist := θ
            isRibbon := hrib }, e.symm.trans f.symm, hmod, fun c => ?_, fun c => ?_, fun c d => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective c
    obtain ⟨lam, rfl⟩ := f.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have h3 : (((typeA n).scaledWeightForm (f lam).1 (f lam).1 +
        2 * (typeA n).scaledWeightForm (f lam).1 (typeA n).rho : ℤ) : ℂ) = (n + 1 : ℕ) *
        (∑ i, (lam.shifted i : ℂ) ^ 2 - ∑ i, (weylVector (n + 1) i : ℂ) ^ 2) := by
      have h1 := SpecialUnitaryLabel.scaledWeightForm_eq hn lam lam
      have h2 := SpecialUnitaryLabel.scaledWeightForm_eq hn (k := k) 0 0
      rw [SpecialUnitaryLabel.equivLevelWeights_zero] at h2
      rw [scaledWeightForm_add_left, scaledWeightForm_add_right, scaledWeightForm_add_right,
        scaledWeightForm_comm _ (typeA n).rho (SpecialUnitaryLabel.equivLevelWeights hn lam).1]
        at h1
      simp only [SpecialUnitaryLabel.shifted_zero] at h2
      push_cast at h1 h2 ⊢
      simp only [sq]
      linear_combination h1 - h2
    refine (ht (f lam)).trans ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul, h3,
      typeA_lacingNumber hn, typeA_dualCoxeterNumber, index_typeA]
    congr 1
    have h4 : ((k : ℂ) + (n + 1)) ≠ 0 := by exact_mod_cast (k + n).succ_ne_zero
    have h5 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
  · obtain ⟨x, rfl⟩ := e.surjective c
    obtain ⟨lam, rfl⟩ := f.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hd (f lam)).trans ?_
    rw [typeA_dualCoxeterNumber, h00]
    exact congrArg (· / _) (h0 lam)
  · obtain ⟨x, rfl⟩ := e.surjective c
    obtain ⟨y, rfl⟩ := e.surjective d
    obtain ⟨lam, rfl⟩ := f.surjective x
    obtain ⟨mu, rfl⟩ := f.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hS (f lam) (f mu)).trans ?_
    rw [typeA_dualCoxeterNumber, h00]
    exact congrArg (· / _) (SpecialUnitaryLabel.alternant_eq hn lam mu)

end ChernSimons
