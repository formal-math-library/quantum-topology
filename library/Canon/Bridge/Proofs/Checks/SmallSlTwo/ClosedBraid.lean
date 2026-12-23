/-
Closed braids for the small quantum group of sl₂ and for the quantum group with divided powers.
-/
import Canon.Bridge.Proofs.Checks.SmallSlTwo.CrossingMatrix
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.Links2.Proofs.QuantumGroup.BracketQInt

/-!
# The quantum trace in `ω` of a closed braid

On simple modules of even highest weights the small quantum group `u_ζ(sl₂)` gives every closed
braid the number that the quantum group with divided powers gives it at `ζ⁻¹`. So the quantum trace
in `ω = ∑ [2i + 1] V_{2i}` gives a closed braid the value of the even colours, each weighted by its
quantum dimension.

## Main results

* `QuantumGroup.SmallSlTwo.isColouredInvariant_trace`
* `QuantumGroup.SmallSlTwo.isColourValue_closedWordValue`
-/

noncomputable section

open Finset
open scoped Matrix
open Matrix (diagonal of_apply submatrix_apply diagonal_mul mul_diagonal transpose_apply diag_apply
  diagonal_apply_ne diagonal_mul_diagonal)

namespace QuantumGroup.SmallSlTwo

open Canon.BraidBeads Canon.FormalQuantumGroup Canon.RankOneBridge
open Canon.BraidGroup (halfTwist toPerm ofWord toPerm_halfTwist)
open Canon.CartanDatum (typeA)
open Canon.LusztigSpecialisation (IsColouredInvariant WeylModule
  exists_isColouredInvariant_weylModule)
open Canon.MelvinMorton (wordMatrix letterMatrix)
open QuantumInvariant.ChargedBraid (trace_blockRep_mul_colourProjection
  commute_blockRep_colourProjection)

section Words

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {ℓ : ℕ} [Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)] {J : Type*} [Fintype J] [DecidableEq J] {g : J → ℕ}
  (hg : ∀ j, g j < ℓ) (he : ∀ j, Even (g j)) {A : kˣ} (hA : A ^ 2 = ζ⁻¹) {N : ℕ}

include he hA in
/-- Transposed and up to factorials, the words of one quantum group are those of the other. -/
theorem tensorMatrix_mul_transpose_prod (w : Canon.BraidWord N) :
    tensorMatrix N (diagonal (labelFactorial (g := g) ζ)) *
        ((w.reverse.map (smallLetter ζ ℓ hg N)).prod)ᵀ =
      (w.map (turnedLetter g A N)).prod * tensorMatrix N (diagonal (labelFactorial ζ)) := by
  rw [Matrix.transpose_list_prod, List.map_map, ← List.map_reverse, List.reverse_reverse]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
      Function.comp_apply, tensorMatrix_mul_transpose_smallLetter hg he hA, mul_assoc, ih,
      mul_assoc]

omit [CharZero k] in
/-- The letters with their positions exchanged are those at the mirrored positions. -/
theorem prod_turnedLetter_apply (w : Canon.BraidWord N) (y x : Fin N → Label g) :
    (w.map (turnedLetter g A N)).prod y x =
      wordMatrix (w.map fun a => (Fin.rev a.1, a.2)) (colouredEntry g A) (y ∘ Fin.rev)
        (x ∘ Fin.rev) := by
  let e : (Fin N → Label g) ≃ (Fin N → Label g) := Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
  suffices h : (w.map (turnedLetter g A N)).prod =
      (wordMatrix (w.map fun a => (Fin.rev a.1, a.2)) (colouredEntry g A)).submatrix e e from
    congrFun (congrFun h y) x
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    rw [wordMatrix] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.map_cons, List.prod_cons,
      ← Matrix.submatrix_mul_equiv _ _ e e e]
    refine congrArg (· * _) (Matrix.ext fun y x => ?_)
    rw [turnedLetter, ← positionMatrix_rev, positionMatrix, of_apply, submatrix_apply,
      letterMatrix_colouredEntry]
    exact if_congr (forall₃_congr fun _ _ _ => eq_comm) rfl rfl

omit [CharZero k] [Fintype J] in
/-- The tensor power of a diagonal matrix. -/
theorem tensorMatrix_diagonal (d : Label g → k) :
    tensorMatrix N (diagonal d) = diagonal fun t => ∏ p, d (t p) := by
  refine Matrix.ext fun y x => ?_
  rw [tensorMatrix, Matrix.of_apply]
  rcases eq_or_ne y x with rfl | h
  · simp
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h]
    exact prod_eq_zero (mem_univ p) (diagonal_apply_ne _ hp)

include he hA in
/-- The diagonal entries of a word. -/
theorem prod_smallLetter_apply_self (w : Canon.BraidWord N) (t : Fin N → Label g) :
    (w.reverse.map (smallLetter ζ ℓ hg N)).prod t t =
      wordMatrix (w.map fun a => (Fin.rev a.1, a.2)) (colouredEntry g A) (t ∘ Fin.rev)
        (t ∘ Fin.rev) := by
  have h := congrFun (congrFun (tensorMatrix_mul_transpose_prod hg he hA w) t) t
  rw [tensorMatrix_diagonal, diagonal_mul, mul_diagonal, mul_comm, transpose_apply,
    prod_turnedLetter_apply] at h
  refine mul_right_cancel₀ (prod_ne_zero_iff.2 fun p _ => ?_) h
  exact qFactorial_ne_zero (lt_of_le_of_lt (Nat.sub_le _ _) (hg _))

omit [CharZero k] in
/-- The inverse of the balanced element. -/
theorem antipode_balancedElement :
    HopfAlgebra.antipode k (Canon.balancedElement (isRibbonElement ζ ℓ).toOther) =
      K ζ ℓ ^ (ℓ - 1) := by
  rw [← Hopf.balancingElement_eq_balancedElement (isRibbonElement ζ ℓ), balancingElement_eq,
    antipode_K]

omit [CharZero k] in
include hA in
/-- The inverse of the balanced element on one of the simple modules. -/
theorem sumMatrix_antipode_balancedElement_mul (j : J) :
    sumMatrix ζ ℓ hg (HopfAlgebra.antipode k
          (Canon.balancedElement (isRibbonElement ζ ℓ).toOther)) * colourProjection k j =
      diagonal fun x => if x.1 = j then ((A ^ (2 * ((g x.1 : ℤ) - 2 * (x.2 : ℕ))) : kˣ) : k)
        else 0 := by
  have hu : IsPrimitiveRoot ζ ℓ := IsPrimitiveRoot.coe_units_iff.1 hζ.out
  rw [antipode_balancedElement, sumMatrix_K_pow, colourProjection, diagonal_mul_diagonal]
  refine congrArg _ (funext fun x => ?_)
  rw [mul_ite, mul_one, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [← Units.val_pow_eq_pow_val]
  refine congrArg Units.val ?_
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_mul, zpow_natCast, hA, inv_zpow, eq_inv_iff_mul_eq_one,
    ← pow_succ, Nat.sub_add_cancel (order_pos ℓ), ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hu.pow_eq_one, one_zpow]

include he hA in
/-- **The trace of a closed braid.** The trace of the letters of a word for `u_ζ(sl₂)` on simple
modules of even highest weights is that for the quantum group with divided powers. -/
theorem trace_prod_smallLetter_mul_piKronecker (w : Canon.BraidWord N) (c : Fin N → J) :
    ((w.reverse.map (smallLetter ζ ℓ hg N)).prod *
        Canon.piKronecker k (fun _ => Label g) (PiTensorProduct.tprod k fun p =>
          sumMatrix ζ ℓ hg (HopfAlgebra.antipode k
            (Canon.balancedElement (isRibbonElement ζ ℓ).toOther)) *
          colourProjection k (c p))).trace =
      wordTrace g A (w.map fun a => (Fin.rev a.1, a.2)) (c ∘ Fin.rev) := by
  have hD : Canon.piKronecker k (fun _ => Label g) (PiTensorProduct.tprod k fun p =>
          sumMatrix ζ ℓ hg (HopfAlgebra.antipode k
            (Canon.balancedElement (isRibbonElement ζ ℓ).toOther)) *
          colourProjection k (c p)) = diagonal (pivotWeight g A c) := by
    refine Matrix.ext fun y x => ?_
    simp only [Canon.piKronecker_tprod, sumMatrix_antipode_balancedElement_mul hg hA]
    rcases eq_or_ne y x with rfl | h
    · simp [pivotWeight]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      rw [diagonal_apply_ne _ h]
      exact prod_eq_zero (mem_univ p) (diagonal_apply_ne _ hp)
  let e : (Fin N → Label g) ≃ (Fin N → Label g) := Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
  rw [hD, wordTrace, Matrix.trace, ← e.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have ht : e t ∘ Fin.rev = t := funext fun p => congrArg t (Fin.rev_rev p)
  have hp : pivotWeight g A c (e t) = pivotWeight g A (c ∘ Fin.rev) t := by
    rw [pivotWeight, pivotWeight, ← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun p _ => ?_
    rw [show e t (Fin.revPerm p) = t p from congrFun ht p]
    rfl
  rw [diag_apply, mul_diagonal, prod_smallLetter_apply_self hg he hA, mul_comm, hp, ht]

include he hA in
/-- **The coloured number of a closed braid.** The trace of the letters of a word for `u_ζ(sl₂)` on
simple modules of even highest weights is the coloured number of its braid for the quantum group
with divided powers. -/
theorem isColouredInvariant_trace (w : Canon.BraidWord N) {c : Fin N → J}
    (hc : ∀ p, c (toPerm (ofWord w) p) = c p) :
    IsColouredInvariant (typeA 1) (A ^ 2) A (fun j => WeylModule (typeA 1) (A ^ 2) fun _ => g j)
      (ofWord w) c
      ((w.reverse.map (smallLetter ζ ℓ hg N)).prod *
        Canon.piKronecker k (fun _ => Label g) (PiTensorProduct.tprod k fun p =>
          sumMatrix ζ ℓ hg (HopfAlgebra.antipode k
            (Canon.balancedElement (isRibbonElement ζ ℓ).toOther)) *
          colourProjection k (c p))).trace := by
  have hw := Canon.FormalQuantumGroup.halfTwist_mul_ofWord w
  set w' : Canon.BraidWord N := w.map fun a => (Fin.rev a.1, a.2)
  have hc' : ∀ p, (c ∘ Fin.rev) (toPerm (ofWord w') p) = (c ∘ Fin.rev) p := fun p => by
    have h := congrArg (fun b => toPerm b (Fin.rev p)) hw
    simp only [map_mul, Equiv.Perm.mul_apply, toPerm_halfTwist, Fin.rev_rev] at h
    rw [← h, Function.comp_apply, Fin.rev_rev, hc, Function.comp_apply]
  rw [trace_prod_smallLetter_mul_piKronecker hg he hA]
  have h := (isColouredInvariant_wordTrace g (s := A) rfl w' hc').conjugate
    Canon.CartanDatum.TypeA.isFiniteType (halfTwist N)⁻¹
  rw [inv_inv, mul_assoc, ← hw, inv_mul_cancel_left] at h
  convert h using 2
  funext p
  simp [Equiv.Perm.inv_def, toPerm_halfTwist]

end Words

/-- The highest weights of `ω`. -/
theorem two_mul_lt {ℓ : ℕ} (i : Fin ((ℓ - 1) / 2)) : 2 * (i : ℕ) < ℓ := by
  have := i.isLt
  omega

section Trace

variable {k : Type*} [Field k] {ζ : kˣ} {ℓ : ℕ} [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The quantum trace in `ω`, its pivot taken off, is the sum of the traces on the simple modules of
even highest weights. -/
theorem omegaTrace_comp_mulLeft :
    omegaTrace ζ ℓ ∘ₗ LinearMap.mulLeft k
        (HopfAlgebra.antipode k (Canon.balancedElement (isRibbonElement ζ ℓ).toOther)) =
      ∑ i : Fin ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) •
        (Matrix.traceLinearMap _ k k ∘ₗ LinearMap.mulRight k (colourProjection k i) ∘ₗ
          (sumMatrix ζ ℓ (two_mul_lt (ℓ := ℓ))).toLinearMap) := by
  refine LinearMap.ext fun x => ?_
  simp only [omegaTrace, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    Matrix.traceLinearMap_apply, sumMatrix, trace_blockRep_mul_colourProjection]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  rw [antipode_balancedElement]
  change LinearMap.trace k _ (simpleRep ζ ℓ _ (two_mul_lt i) (K ζ ℓ * (K ζ ℓ ^ (ℓ - 1) * x))) = _
  rw [← mul_assoc, K_mul_K_pow, one_mul, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k _),
    LinearMap.toMatrix_eq_toMatrix']
  rfl

end Trace

variable {ζ : ℂˣ} {ℓ : ℕ} [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]

/-- The coefficients of `ω`. -/
theorem colorWeight_two_mul {A : ℂˣ} (hA : A ^ 2 = ζ⁻¹) (i : ℕ) :
    Canon.colorWeight (A ^ 2) (2 * i) = balancedInt ζ (2 * (i : ℤ) + 1) := by
  rw [Canon.colorWeight, pow_mul, neg_one_sq, one_pow, one_mul, hA, Canon.qInt_inv,
    Published2.Links.QuantumInteger.qInt_eq_balancedInt]
  push_cast
  rfl

/-- **The value of a closed braid.** The quantum trace in `ω` gives a closed braid the value of the
even colours, each weighted by its dimension, at every square root of `ζ⁻¹`. -/
theorem isColourValue_closedWordValue (hℓ : 1 < ℓ) {C : Type*} [Fintype C] {n : ℕ} [NeZero n]
    (b : Canon.BraidWord n) {l : Fin n → C} (hl : Function.Surjective l)
    (hc : ∀ p q, l p = l q ↔ (toPerm (ofWord b)).SameCycle p q) {A : ℂˣ} (hA : A ^ 2 = ζ⁻¹) :
    (typeA 1).IsColourValue A (ofWord b) l (fun _ => evenColour (ℓ - 2) A)
      (closedWordValue (isRibbonElement ζ ℓ).toOther (omegaTrace ζ ℓ ∘ₗ LinearMap.mulLeft ℂ
        (HopfAlgebra.antipode ℂ (Canon.balancedElement (isRibbonElement ζ ℓ).toOther))) b) := by
  classical
  have hfin : (typeA 1).IsFiniteType := Canon.CartanDatum.TypeA.isFiniteType
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [hfin.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  have hq : (typeA 1).quantumParameter A = A ^ 2 := by rw [Canon.CartanDatum.quantumParameter, hN]
  have hroot : (typeA 1).rMatrixRoot A = A := by
    rw [Canon.CartanDatum.rMatrixRoot, hN, Canon.NaturalModule.weightDenominator_A1,
      Nat.div_self two_pos, pow_one]
  have hcol : ∀ p, l (toPerm (ofWord b) p) = l p := fun p =>
    (hc _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose X hX using fun g : C → Fin 1 → ℕ =>
    exists_isColouredInvariant_weylModule (D := typeA 1) (g := g) hfin (ζ := A ^ 2) (s := A)
      (by rw [Canon.NaturalModule.weightDenominator_A1]) (ofWord b) l hcol
  have hconv : ∀ {q s : ℂˣ} {g : C → Fin 1 → ℕ} {y : ℂ}, q = A ^ 2 → s = A →
      IsColouredInvariant (typeA 1) (A ^ 2) A (fun j => WeylModule (typeA 1) (A ^ 2) (g j))
        (ofWord b) l y →
      IsColouredInvariant (typeA 1) q s (fun j => WeylModule (typeA 1) q (g j)) (ofWord b) l y := by
    rintro _ _ g y rfl rfl h
    exact h
  refine ⟨⟨hl, hc⟩, X, fun g _ => hconv hq hroot (hX g), ?_⟩
  rw [omegaTrace_comp_mulLeft]
  refine (closedWordValue_sum_trace (sumMatrix ζ ℓ two_mul_lt) _ _ (colourProjection_mul_self ℂ)
    (commute_blockRep_colourProjection _) _ b hl fun p q =>
      (hc p q).trans Equiv.Perm.sameCycle_inv.symm).trans ?_
  have hlt : ∀ i : Fin ((ℓ - 1) / 2), (i : ℕ) < (ℓ - 2) / 2 + 1 := fun i => by
    have := i.isLt
    omega
  have hcoeff : ∀ i : Fin ((ℓ - 1) / 2), evenColour (ℓ - 2) A (fun _ => 2 * (i : ℕ)) =
      balancedInt ζ (2 * (i : ℤ) + 1) := fun i =>
    (evenColour_apply _ _ ⟨i, hlt i⟩).trans (colorWeight_two_mul hA i)
  refine sum_of_injOn (fun (κ : C → Fin ((ℓ - 1) / 2)) j _ => 2 * (κ j : ℕ)) ?_ ?_ ?_ ?_
  · exact fun κ _ κ' _ h => funext fun j => Fin.ext (by simpa using congrFun (congrFun h j) 0)
  · refine fun κ _ => mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finsupp.mem_support_iff.2 ?_)
    refine (hcoeff (κ j)).trans_ne ?_
    have := (κ j).isLt
    exact_mod_cast balancedInt_ne_zero ζ ℓ (m := 2 * (κ j : ℕ) + 1) (by omega) (by omega)
  · intro g hg hg'
    refine absurd ?_ hg'
    choose i _ hi using fun j =>
      mem_image.1 (support_evenColour_subset _ _ (Fintype.mem_piFinset.1 hg j))
    have hodd : Odd ℓ := Fact.out
    exact ⟨fun j => ⟨i j, by have := (i j).isLt; obtain ⟨c, hc⟩ := hodd; omega⟩, by simp, funext hi⟩
  · intro κ _
    refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => (hcoeff (κ j)).symm) ?_
    exact (IsColouredInvariant.eq_of_rename (J := Fin ((ℓ - 1) / 2)) (g := fun i _ => 2 * (i : ℕ))
      hfin κ (hX _) (isColouredInvariant_trace two_mul_lt (fun _ => even_two_mul _) hA b
        (c := κ ∘ l) fun p => congrArg κ (hcol p))).symm

end QuantumGroup.SmallSlTwo

end
