/-
The typical modules, modified dimensions and Kirby colours in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.CGP.KirbyColor
import Canon.Lemmas.CGP.KirbyColor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Typical modules, modified dimensions and Kirby colours

Under the correspondence of weight modules the typical module `V_α` goes to the module of highest
weight `α + r - 1`, the modified dimensions agree, and so do the Kirby colours, the degrees and
the projective objects.

## Main results

* `CGP.Bridge.toOtherObj_typicalModule`: the typical modules correspond.
* `CGP.Bridge.modifiedDim_eq`: the modified dimensions agree.
* `CGP.Bridge.mapDomain_kirbyColor`, `CGP.Bridge.isKirbyColour_mapDomain`: the Kirby colours.
* `CGP.Bridge.deltaPlus_eq`, `CGP.Bridge.deltaMinus_eq`: the two constants agree.
* `CGP.Bridge.weightDegree_toOtherObj`: the degrees correspond.
* `CGP.Bridge.projective_toOtherObj_iff`: the projective objects correspond.
-/

noncomputable section

open CategoryTheory
open QuantumGroup UnrolledSl2

namespace CGP.Bridge

variable {r : ℕ}

/-- The coefficients of `E` on a module of highest weight agree. -/
theorem hwCoeff_eq (α : ℂ) (i : ℕ) :
    UnrolledSl2.hwCoeff r (α + r - 1) i = Canon.UnrolledQuantumGroup.hwCoeff r α i := by
  rw [UnrolledSl2.hwCoeff, Canon.UnrolledQuantumGroup.hwCoeff, div_mul_div_comm, sq,
    show α + (r : ℂ) - 1 + 1 - i = α + r - i by ring]
  rfl

/-- The two raising operators agree. -/
theorem toLin'_hwE (α : ℂ) :
    Matrix.toLin' (UnrolledSl2.hwE r r (α + r - 1)) = Canon.UnrolledQuantumGroup.hwE r α := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, UnrolledSl2.hwE, Matrix.of_apply,
    ite_mul, zero_mul, Fin.sum_ite_val_eq]
  split_ifs with h
  · rw [Canon.UnrolledQuantumGroup.hwE_apply α v i h, hwCoeff_eq]
  · rw [Canon.UnrolledQuantumGroup.hwE_apply_last α v i (not_lt.1 h)]

/-- The two lowering operators agree. -/
theorem toLin'_hwF : Matrix.toLin' (UnrolledSl2.hwF r) = Canon.UnrolledQuantumGroup.hwF r := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, UnrolledSl2.hwF, Matrix.of_apply,
    ite_mul, zero_mul, one_mul]
  obtain ⟨_ | m, hi⟩ := i
  · rw [Canon.UnrolledQuantumGroup.hwF_apply_zero v ⟨0, hi⟩ rfl]
    exact Finset.sum_eq_zero fun j _ => if_neg fun h => Nat.succ_ne_zero _ h.symm
  · rw [Canon.UnrolledQuantumGroup.hwF_apply_succ v m hi]
    simp only [add_left_inj, eq_comm (a := m), Fin.sum_ite_val_eq]
    rw [dif_pos (Nat.lt_of_succ_lt hi)]

/-- The operator of a diagonal matrix is the diagonal operator. -/
theorem toLin'_diagonal (c : Fin r → ℂ) :
    Matrix.toLin' (Matrix.diagonal c) = Canon.UnrolledQuantumGroup.hwDiag r c :=
  LinearMap.ext fun v => funext fun i => by simp [Matrix.mulVec_diagonal]

variable [r.AtLeastTwo]

/-- The typical modules correspond to the modules of highest weight. -/
theorem toOtherObj_typicalModule (α : ℂ) :
    toOtherObj (typicalModule r α) = Canon.UnrolledWeightModule.highestWeightModule r α := by
  refine ObjectProperty.FullSubcategory.ext ?_
  refine congrArg (fun σ => Canon.FinDimModule.mk (FGModuleCat.of ℂ (Fin r → ℂ)) σ) ?_
  ext1 <;> simp only [restrictedAction, Canon.UnrolledQuantumGroup.lift_E,
    Canon.UnrolledQuantumGroup.lift_F, Canon.UnrolledQuantumGroup.lift_H,
    Canon.UnrolledQuantumGroup.lift_K, Canon.UnrolledQuantumGroup.lift_Kinv]
  · exact (highestWeightRep_E _).trans (toLin'_hwE α)
  · exact (highestWeightRep_F _).trans toLin'_hwF
  · exact (highestWeightRep_H _).trans (toLin'_diagonal _)
  · exact (highestWeightRep_K _).trans (toLin'_diagonal _)
  · exact (highestWeightRep_Kinv _).trans (toLin'_diagonal _)

omit [r.AtLeastTwo] in
/-- The modified dimensions agree. -/
theorem modifiedDim_eq (α : ℂ) :
    Canon.UnrolledWeightModule.modifiedDim r α = CGP.modifiedDim r α := by
  rw [Canon.UnrolledWeightModule.modifiedDim, CGP.modifiedDim]
  congr 1
  induction r - 1 with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ih]
    rfl

/-- The Kirby colours correspond. -/
theorem mapDomain_kirbyColor (α : ℂ) :
    (CGP.kirbyColor r α).mapDomain toOtherObj =
      Canon.UnrolledWeightModule.kirbyColour r α := by
  rw [CGP.kirbyColor, Finsupp.mapDomain_finsetSum, CGP.weightSet,
    Finset.sum_image fun i _ j _ h => by simpa using h, Canon.UnrolledWeightModule.kirbyColour,
    ← Finset.sum_range_reflect _ r]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < r := Finset.mem_range.1 hi
  have h : α + ((1 - (r : ℤ) + 2 * ((r - 1 - i : ℕ) : ℤ) : ℤ) : ℂ) = α + r - 1 - 2 * (i : ℂ) := by
    rw [show ((r - 1 - i : ℕ) : ℤ) = (r : ℤ) - 1 - i by omega]
    push_cast
    ring
  rw [Finsupp.mapDomain_single, h, toOtherObj_typicalModule, modifiedDim_eq]

/-- The Kirby colour of a number that is no integer is one of its degree. -/
theorem isKirbyColour_mapDomain {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    Canon.UnrolledWeightModule.IsKirbyColour r (QuotientAddGroup.mk α)
      ((CGP.kirbyColor r α).mapDomain toOtherObj) :=
  ⟨α, hα, rfl, mapDomain_kirbyColor α⟩

/-- A weight module has a degree exactly when its image has it. -/
theorem weightDegree_toOtherObj (X : WeightModuleB r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Canon.UnrolledWeightModule.weightDegree g (toOtherObj X) ↔
      WeightModuleB.hasDegree r g X := by
  have h : ∀ μ, Canon.UnrolledQuantumGroup.weightSpace (toOtherObj X).obj μ =
      Module.End.eigenspace (X.obj.ρ UnrolledSl2.H) μ := fun μ => by
    show Module.End.eigenspace (restrictedAction X Canon.UnrolledQuantumGroup.H) μ = _
    rw [← restrictedMap_H, restrictedAction_restrictedMap]
  exact forall_congr' fun μ => imp_congr (by rw [show _ = _ from h μ]; rfl) Iff.rfl

variable (r) in
instance : (toOtherModule r).EssSurj where
  mem_essImage Y := ⟨ofOtherObj Y, ⟨eqToIso (toOtherObj_ofOtherObj Y)⟩⟩

variable (r) in
instance : (toOtherModule r).IsEquivalence where

/-- A weight module is projective exactly when its image is. -/
theorem projective_toOtherObj_iff (X : WeightModuleB r) :
    Projective (toOtherObj X) ↔ Projective X :=
  (toOtherModule r).asEquivalence.map_projective_iff X

/-- A stabilisation value as a sum over the exponents `2 t n (n + 1)`. -/
theorem stabilisationValue_eq {t : ℤ} (ht : t = 1 ∨ t = -1) :
    Canon.UnrolledWeightModule.stabilisationValue r t =
      -((r : ℂ) * CGP.qPow r (-(t : ℂ)) *
        ∑ n ∈ Finset.range r, CGP.qPow r (2 * (t : ℂ) * n * (n + 1))) := by
  have hsum : Canon.UnrolledWeightModule.stabilisationSum r t =
      ∑ n ∈ Finset.range r, CGP.qPow r (2 * (t : ℂ) * n * (n + 1)) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((Canon.sum_range_periodic_shift
        (Canon.UnrolledWeightModule.periodic_stabilisationTerm (r := r) t) 1).symm.trans
          (Finset.sum_congr rfl fun i _ => ?_))
    · simp [Canon.UnrolledWeightModule.stabilisationTerm]
    · rw [Canon.UnrolledWeightModule.stabilisationTerm]
      refine congrArg (CGP.qPow r) ?_
      push_cast
      ring
  have hk : ((-1 : ℂ) ^ (r - 1)) * (-1 : ℂ) ^ (-t * ((r : ℤ) - 2)) = -1 := by
    have h1 : (-1 : ℂ) ^ ((r : ℤ) - 2) = (-1 : ℂ) ^ r := by
      rw [zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast]
      norm_num
    have h2 : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ r = -1 := by
      rw [← pow_add, Odd.neg_one_pow ⟨r - 1, by have := NeZero.pos r; omega⟩]
    rcases ht with rfl | rfl
    · rw [neg_one_mul, zpow_neg, h1, ← inv_pow, inv_neg_one, h2]
    · rw [neg_neg, one_mul, h1, h2]
  have hq : Canon.qPow r (-((t : ℂ) * ((r : ℂ) - 1) ^ 2)) =
      (-1 : ℂ) ^ (-t * ((r : ℤ) - 2)) * Canon.qPow r (-(t : ℂ)) := by
    rw [← Canon.qPow_self (r := r), ← Canon.qPow_int_mul, ← Canon.qPow_add]
    congr 1
    push_cast
    ring
  rw [Canon.UnrolledWeightModule.stabilisationValue, hsum, hq,
    show Canon.qPow r (-(t : ℂ)) = CGP.qPow r (-(t : ℂ)) from rfl]
  linear_combination ((r : ℂ) * CGP.qPow r (-(t : ℂ)) *
    ∑ n ∈ Finset.range r, CGP.qPow r (2 * (t : ℂ) * n * (n + 1))) * hk

/-- The two constants `Δ₋` agree. -/
theorem deltaMinus_eq : Canon.UnrolledWeightModule.deltaMinus r = CGP.deltaMinus r := by
  rw [Canon.UnrolledWeightModule.deltaMinus_eq, stabilisationValue_eq (Or.inr rfl),
    CGP.deltaMinus_eq_neg_mul_kirbyGauss (NeZero.ne r), CGP.kirbyGauss]
  push_cast
  rw [neg_neg]
  refine congrArg (fun x => -((r : ℂ) * CGP.qPow r 1 * x)) (Finset.sum_congr rfl fun n _ => ?_)
  congr 1
  ring

/-- The two constants `Δ₊` agree. -/
theorem deltaPlus_eq : Canon.UnrolledWeightModule.deltaPlus r = CGP.deltaPlus r := by
  rw [Canon.UnrolledWeightModule.deltaPlus_eq, stabilisationValue_eq (Or.inl rfl),
    CGP.deltaPlus_eq_conj_deltaMinus, CGP.deltaMinus_eq_neg_mul_kirbyGauss (NeZero.ne r),
    CGP.kirbyGauss, map_neg, map_mul, map_mul, map_natCast, map_sum, CGP.QPow.conj]
  push_cast
  rw [map_one]
  refine congrArg (fun x => -((r : ℂ) * CGP.qPow r (-1) * x)) (Finset.sum_congr rfl fun n _ => ?_)
  rw [CGP.QPow.conj]
  simp [map_ofNat]

end CGP.Bridge
