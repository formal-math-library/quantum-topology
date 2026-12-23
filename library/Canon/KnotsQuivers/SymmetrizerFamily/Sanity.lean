import Canon.KnotsQuivers.SymmetrizerFamily
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerFamily
import Canon.Lemmas.Soergel.Symmetrizer.TwoStrands

/-!
# Tests for families of finite symmetrizers

They exist over every ring and are unique up to homotopy equivalence; their members absorb
crossings. The constant family of regular bimodules is none.
-/

noncomputable section

namespace KnotsQuivers.SymmetrizerFamilySanity

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer
open scoped TensorProduct

variable {k : Type} [CommRing k]

/-- Real example: families exist over every commutative ring, of complexes free on the right: a
tower of symmetrizers, moved to the symmetric normalisation. -/
theorem exists_isSymmetrizerFamily (k : Type) [CommRing k] :
    ∃ K : (l : ℕ) → BimoduleComplex k l, IsSymmetrizerFamily K ∧ ∀ l, (K l).RightFree :=
  FoamCat.exists_isSymmetrizerFamily k

/-- The choice of a family is harmless: two families agree up to homotopy equivalence. -/
theorem unique_isSymmetrizerFamily {K K' : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) (hK' : IsSymmetrizerFamily K') (l : ℕ) (hl : 1 ≤ l) :
    HtpyEquiv (K l) (K' l) :=
  FoamCat.htpyEquiv_of_isSymmetrizerFamily hK hK' l hl

/-- The bimodule of a crossing is not contractible. -/
theorem not_contractible_soergel [Nontrivial k] : ¬ Contractible (soergel k 2 0) := by
  rintro ⟨h, -, e⟩
  have e1 := e ((1 : MvPolynomial (Fin 2) k) ⊗ₜ[invariants k 2 0] 1)
  have hd : (soergel k 2 0).d = 0 := rfl
  rw [hd] at e1
  have e2 : ((1 : MvPolynomial (Fin 2) k) ⊗ₜ[invariants k 2 0] (1 : MvPolynomial (Fin 2) k)) =
      0 := e1.trans (((zero_add _).trans (congrArg _ (map_zero h))).trans (smul_zero _))
  have := congrArg (mulMap k 2 0) e2
  rw [mulMap_tmul, one_mul, map_zero] at this
  exact one_ne_zero this

/-- Non-example: the regular bimodules alone are no family of symmetrizers. -/
theorem not_isSymmetrizerFamily_regular [Nontrivial k] :
    ¬ IsSymmetrizerFamily fun l => regular k l := fun h =>
  not_contractible_soergel (Contractible.of_htpyEquiv (HtpyEquiv.rightUnit _) (h.2.1 2 0).1)

/-- In a family the first member is the regular bimodule and the second is not. -/
theorem not_htpyEquiv_two_regular [Nontrivial k] {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) :
    HtpyEquiv (K 1) (regular k 1) ∧ ¬ HtpyEquiv (K 2) (regular k 2) :=
  ⟨hK.1, fun e => not_contractible_soergel (Contractible.of_htpyEquiv
    (((HtpyEquiv.refl _).tensor e).trans (HtpyEquiv.rightUnit _)) (hK.2.1 2 0).1)⟩

/-- Lemma 2.19 of the source: a member of a family absorbs the crossings of its strands, with the
shift of the term `R` of the crossing, and the inverse crossings with the opposite shift. -/
theorem absorb_crossing {K : (l : ℕ) → BimoduleComplex k l} (hK : IsSymmetrizerFamily K) (l : ℕ)
    (i : Fin (l - 1)) :
    HtpyEquiv ((positiveEH k l i).tensor (K l)) ((K l).shift (-1) 1) ∧
      HtpyEquiv ((negativeEH k l i).tensor (K l)) ((K l).shift 1 (-1)) :=
  ⟨htpyEquiv_positiveEH_tensor_of_contractible i (hK.2.1 l i).1,
    htpyEquiv_negativeEH_tensor_of_contractible i (hK.2.1 l i).1⟩

/-- Nothing is asked of the member on no strands: it may be any complex. -/
theorem exists_isSymmetrizerFamily_zero (M : BimoduleComplex k 0) :
    ∃ K : (l : ℕ) → BimoduleComplex k l, IsSymmetrizerFamily K ∧ K 0 = M := by
  obtain ⟨K, ⟨h1, h2, h3⟩, -⟩ := exists_isSymmetrizerFamily k
  refine ⟨fun l => match l with
    | 0 => M
    | m + 1 => K (m + 1), ⟨h1, fun l => ?_, fun l hl => ?_⟩, rfl⟩
  · cases l with
    | zero => exact fun i => i.elim0
    | succ m => exact h2 (m + 1)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact h3 (m + 1) hl

/-- Example 2.21 of the source: the member on two strands is the complex `R → B → B → R`, moved
by `T Q⁻¹`. -/
theorem member_two {K : (l : ℕ) → BimoduleComplex k l} (hK : IsSymmetrizerFamily K) :
    HtpyEquiv (K 2) ((psiZeroCone k 2 0).shift (-1) 1) := by
  have eX : ∀ x : Bool, HtpyEquiv (if x then positiveEH k 2 0 else negativeEH k 2 0)
      ((rouquierEH k 2 (rising 2 0 1 x)).tensor (regular k 1).extend) := fun x => by
    have hw : rising 2 0 1 x = [((0 : Fin 1), x)] := rfl
    rw [hw]
    exact ((((HtpyEquiv.rightUnit (if x then positiveEH k 2 0 else negativeEH k 2 0)).tensor
      (htpyEquiv_extend_regular k 1)).trans (HtpyEquiv.rightUnit _))).symm
  have eY : HtpyEquiv (negativeEH k 2 0) _ := eX false
  have eP : HtpyEquiv (positiveEH k 2 0) _ := eX true
  have hC : IsCone (psiZeroCone k 2 0) ((negativeEH k 2 0).shift 2 0) (positiveEH k 2 0) :=
    isCone_iff_exists_mcone.2 ⟨psiZero k 2 0, psiZero_isChainMap k 2 0, HtpyEquiv.refl _⟩
  have e := FoamCat.htpyEquiv_cone (m := 0) (fun i => (hK.2.1 1 i).1)
    (FoamCat.nullHom_self_of_isSymmetrizerFamily hK 0) hK.1 (fun i => i.elim0)
    (hK.2.2 1 le_rfl) (hC.congr (eY.shift 2 0) eP)
    (fun i => FoamCat.contractible_soergel_tensor_shift (hK.2.1 2 i).1 _ _)
    (fun i => by
      obtain rfl : i = (0 : Fin 1) := Fin.ext (by have := i.isLt; omega)
      exact contractible_soergel_tensor_psiZeroCone k 2 0)
  exact (((HtpyEquiv.shift_shift (K 2) (1 : ℤ) (-1) (-1) 1 (add_neg_cancel _)
    (neg_add_cancel _)).trans (HtpyEquiv.shift_zero _)).symm).trans (e.shift (-1) 1)

end KnotsQuivers.SymmetrizerFamilySanity

end
