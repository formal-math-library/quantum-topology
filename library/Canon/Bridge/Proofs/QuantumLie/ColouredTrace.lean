/-
The state sum of the dual module is a coloured invariant of the other part of the library.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.QuantumLie.Braiding
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.QuantumInvariant.ColourTrace
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.TraceBridge

/-!
# The state sum of the dual module

The operator of a braid word on the tensor power of a dual module is the transpose of the
operator of its braid in the other part of the library: this library lets the first letter act first and the
other one last. Taking traces against the pivot, the state sum with one module on each component
is the coloured number of the closed braid in the other part of the library.

## Main statements

* `QuantumGroup.wordOp_braiding_dualRep`: the operators of a word.
* `QuantumGroup.isColouredInvariant_braidValue`: the state sum is the coloured number.
-/

noncomputable section

open scoped Matrix TensorProduct
open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation
open QuantumInvariant QuantumInvariant.IsLinkValue

namespace Braid

variable {n : ℕ}

/-- The permutation of the braid of a word in the other part of the library is inverse to `strandPerm`. -/
theorem inv_toPerm_ofWord (w : List (Fin (n - 1) × Bool)) :
    (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ = strandPerm w :=
  track_perm_eq_strandPerm w

/-- A function of the component of a closed braid is unchanged along the permutation of the
braid. -/
theorem comp_mk_toPerm_ofWord {α : Type*} (w : List (Fin (n - 1) × Bool))
    (κ : ReshetikhinTuraev.Component w → α) (p : Fin n) :
    κ (ReshetikhinTuraev.Component.mk w
        (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) p)) =
      κ (ReshetikhinTuraev.Component.mk w p) := by
  refine congrArg κ (Quotient.sound ⟨1, ?_⟩)
  rw [zpow_one, ← inv_toPerm_ofWord, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

end Braid

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  [CharZero K] (s : Kˣ) (hs : Function.Injective (evalLaurent (s ^ C.index)))

section Word

variable {W : Type*} [AddCommGroup W] [Module K W]
  [Module (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  [IsScalarTower K (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι K W} {wt : ι → I → ℤ}
  (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))
  {col : ι → I → ℤ} (hcol : IsHighestWeightSum C s (dualRep C s hs b) col)
  {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) {t : Kˣ}
  (ht : t = s ^ (C.index / C.toOther.weightDenominator)) {word : List I}
  {R : W ⊗[K] W →ₗ[K] W ⊗[K] W}
  (hR : IsRMatrixAction C.toOther (s ^ C.index) t word W W R)
  {n : ℕ} {ρ : Canon.BraidGroup n →* (Module.End K (⨂[K] _ : Fin n, W))ˣ}
  (hρ : ∀ i, (ρ (Canon.BraidGroup.σ i) : Module.End K (⨂[K] _ : Fin n, W)) =
    Canon.pairMap ((TensorProduct.comm K W W).toLinearMap ∘ₗ R)
      (Canon.EnhancedYangBaxterOperator.left_ne_right i))

omit [Fintype ι] [CharZero K] in
/-- The operator of a matrix at two neighbouring positions, transposed, in the two parts of the library. -/
theorem siteOp_transpose (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i Xᵀ = (Canon.FormalQuantumGroup.positionMatrix X i)ᵀ := by
  ext f g
  rw [siteOp, Matrix.transpose_apply, Canon.FormalQuantumGroup.positionMatrix, Matrix.of_apply,
    Matrix.of_apply, Matrix.transpose_apply]
  refine if_congr ⟨fun h p h₁ h₂ => (h p (fun e => h₁ (Fin.ext e)) fun e => h₂ (Fin.ext e)).symm,
    fun h p h₁ h₂ => (h p (fun e => h₁ (congrArg Fin.val e))
      fun e => h₂ (congrArg Fin.val e)).symm⟩ rfl rfl

include hb hcol hw₀ hd ht hR hρ in
/-- **The operator of a word.** On the tensor power of the dual module it is the transpose of the
operator of the braid of the word in the other part of the library. -/
theorem wordOp_braiding_dualRep (w : List (Fin (n - 1) × Bool)) :
    wordOp (braiding C s (dualRep C s hs b) (dualRep C s hs b) w₀) w =
      (LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (ρ (Canon.BraidGroup.ofWord w) : Module.End K (⨂[K] _ : Fin n, W)))ᵀ := by
  set B := Basis.piTensorProduct fun _ : Fin n => b
  set c := braiding C s (dualRep C s hs b) (dualRep C s hs b) w₀ with hc
  have hgen : ∀ i, (LinearMap.toMatrix B B
      (ρ (Canon.BraidGroup.σ i) : Module.End K (⨂[K] _ : Fin n, W)))ᵀ = siteOp i c := by
    intro i
    rw [hρ, Canon.FormalQuantumGroup.toMatrix_pairMap, hc,
      braiding_dualRep_eq C s hs hb hcol hw₀ hd ht hR, ← siteOp_transpose]
  induction w with
  | nil => simp [wordOp, Module.End.one_eq_id]
  | cons l w ih =>
    obtain ⟨i, o⟩ := l
    have hl : siteOp i (if o then c else c⁻¹) = (LinearMap.toMatrix B B
        (ρ (cond o (Canon.BraidGroup.σ i) (Canon.BraidGroup.σ i)⁻¹) :
          Module.End K (⨂[K] _ : Fin n, W)))ᵀ := by
      cases o
      · have hu := isUnit_det_braiding C s (dualRep C s hs b)
          (pow_index_pow_ne_one_of_injective C s hs) col hcol w₀ hw₀
        rw [← hc] at hu
        simp only [cond_false, map_inv, Bool.false_eq_true, if_false]
        refine left_inv_eq_right_inv (a := siteOp i c) ?_ ?_
        · rw [← siteOp_mul, Matrix.nonsing_inv_mul _ hu, siteOp_one]
        · rw [← hgen, ← Matrix.transpose_mul, ← LinearMap.toMatrix_mul, Units.inv_mul,
            Module.End.one_eq_id, LinearMap.toMatrix_id, Matrix.transpose_one]
      · simpa using (hgen i).symm
    rw [Canon.BraidGroup.ofWord_cons, map_mul, Units.val_mul, LinearMap.toMatrix_mul,
      Matrix.transpose_mul, ← ih, ← hl, wordOp]

end Word

section Coloured

variable {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module K (V j)] [∀ j, Module (LusztigSpecialisation C.toOther (s ^ C.index)) (V j)]
  [∀ j, IsScalarTower K (LusztigSpecialisation C.toOther (s ^ C.index)) (V j)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι K (∀ j, V j)} {wt : ι → I → ℤ}

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- The pivot of a colour on a weight vector of a summand. -/
theorem colouredPivot_basis (part : ι → J) (hpart : ∀ a l, l ≠ part a → b a l = 0)
    (hb : ∀ a, b a ∈
      Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) (∀ j, V j) (wt a))
    (hs : Function.Injective (evalLaurent (s ^ C.index))) (j : J) (a : ι) :
    colouredPivot C.toOther (s ^ C.index) V j (b a) =
      (if part a = j then
        (((s ^ C.index) ^ C.toOther.weightPairing (wt a) C.toOther.twoRho : Kˣ) : K) else 0) •
        b a := by
  have hK : pivotalElement C.toOther (s ^ C.index) • b a =
      (((s ^ C.index) ^ C.toOther.weightPairing (wt a) C.toOther.twoRho : Kˣ) : K) • b a := by
    rw [← genericAction_K_apply hs (hb a), genericAction_K]
    rfl
  rw [colouredPivot_apply, ← Pi.smul_apply, hK]
  funext l
  rcases eq_or_ne (part a) j with rfl | h
  · rw [if_pos rfl]
    rcases eq_or_ne l (part a) with rfl | hl
    · simp
    · rw [Pi.single_eq_of_ne hl, Pi.smul_apply, hpart a l hl, smul_zero]
  · rw [if_neg h, Pi.smul_apply, hpart a j (Ne.symm h), smul_zero, Pi.single_zero]
    simp

omit [Fintype J] in
/-- **The state sum is the coloured number.** The invariant of the closure of a braid word in the
dual module, the component `c` coloured by the summand `κ c`, is the coloured number of the
closed braid in the other part of the library. -/
theorem isColouredInvariant_braidValue (part : ι → J) (hpart : ∀ a l, l ≠ part a → b a l = 0)
    (hb : ∀ a, b a ∈
      Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) (∀ j, V j) (wt a))
    (hV : ∀ j, Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) (V j))
    {name : J → I → ℤ} (hname : Function.Injective name)
    (hcol : IsHighestWeightSum C s (dualRep C s hs b) (name ∘ part))
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) {t : Kˣ}
    (ht : t = s ^ (C.index / C.toOther.weightDenominator)) {word : List I}
    {R : (∀ j, V j) ⊗[K] (∀ j, V j) →ₗ[K] (∀ j, V j) ⊗[K] (∀ j, V j)}
    (hR : IsRMatrixAction C.toOther (s ^ C.index) t word (∀ j, V j) (∀ j, V j) R)
    {n : ℕ} {ρ : Canon.BraidGroup n →* (Module.End K (⨂[K] _ : Fin n, ∀ j, V j))ˣ}
    (hρ : ∀ i, (ρ (Canon.BraidGroup.σ i) : Module.End K (⨂[K] _ : Fin n, ∀ j, V j)) =
      Canon.pairMap ((TensorProduct.comm K (∀ j, V j) (∀ j, V j)).toLinearMap ∘ₗ R)
        (Canon.EnhancedYangBaxterOperator.left_ne_right i))
    (w : List (Fin (n - 1) × Bool)) (κ : ReshetikhinTuraev.Component w → J) :
    IsColouredInvariant C.toOther (s ^ C.index) t V (Canon.BraidGroup.ofWord w)
      (κ ∘ ReshetikhinTuraev.Component.mk w)
      (braidValue C s (dualRep C s hs b) (name ∘ part)
        (braiding C s (dualRep C s hs b) (dualRep C s hs b) w₀) w
        fun c μ => if name (κ c) = μ then 1 else 0) := by
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hq := pow_index_pow_ne_one_of_injective C s hs
  set G := dualRep C s hs b (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hG
  have hGd : G = Matrix.diagonal fun a =>
      (((s ^ C.index) ^ C.toOther.weightPairing (wt a) C.toOther.twoRho : Kˣ) : K) := by
    rw [hG, dualRep_K_eq_diagonal C s hs hb, C.twoRho_toOther hC]
    simp
  refine .of_trace ⟨C.isFiniteType_toOther hC, Module.Finite.of_basis b, hV,
    Braid.comp_mk_toPerm_ofWord w κ, word, R, ρ, hR, hρ, ?_⟩
  rw [braidValue_eq_trace_colourProj C s _ (fun a c h => ?_)
      (braiding_exchange_and_isUnit C s (dualRep C s hs b) hq hcol w₀ hw₀).1 w fun c => name (κ c),
    LinearMap.trace_eq_matrix_trace K (Basis.piTensorProduct fun _ : Fin n => b),
    LinearMap.toMatrix_mul, wordOp_braiding_dualRep C s hs hb hcol hw₀ hd ht hR hρ w,
    ← Matrix.trace_transpose, ← mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
  · congr 2
    ext f g
    rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      Basis.piTensorProduct_repr_tprod_apply, Matrix.transpose_apply, colourProj,
      Matrix.diagonal_mul]
    simp only [powOp, Matrix.of_apply, ← hG, hGd,
      colouredPivot_basis C s part hpart hb hs, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul,
      Function.comp_apply]
    rcases eq_or_ne f g with rfl | hfg
    · by_cases h : (name ∘ part) ∘ f = (fun c => name (κ c)) ∘ ReshetikhinTuraev.Component.mk w
      · rw [if_pos h, one_mul]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [if_pos (hname (congrFun h p))]
        simp
      · rw [if_neg h, zero_mul]
        obtain ⟨p, hp⟩ := Function.ne_iff.1 h
        exact (Finset.prod_eq_zero (Finset.mem_univ p)
          (by rw [if_neg fun e => hp (congrArg name e), zero_mul])).symm
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hfg
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [if_neg (Ne.symm hp)]), mul_zero,
        Finset.prod_eq_zero (Finset.mem_univ p) (by rw [if_neg (Ne.symm hp), mul_zero])]
  · rw [← hG, hGd, Matrix.diagonal_apply] at h
    by_contra hne
    exact h (if_neg fun e => hne (by rw [e]))

end Coloured

end QuantumGroup
