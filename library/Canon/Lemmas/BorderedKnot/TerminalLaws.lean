/-
The terminal module and the complex closed up by it.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.HomologyPieces
import Canon.Lemmas.BorderedKnot.ShortInputs
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Tactic.Ring

/-!
# The terminal module and closing up

Closing up a type D structure by the terminal module gives a complex over `F[v]`; where all its
coefficients are even in `v` it restricts to one over `F[v ^ 2]`, and extension of scalars gives a
complex over `F[U, V] / (U V)`.

## Main results

* `BorderedKnot.closeUp_isComplex`: the complex closed up by the terminal module.
* `BorderedKnot.closeUp_coeff_even`: over the middle interval the coefficients are even.
* `BorderedKnot.BigradedVComplex.restrictToSquare_isComplex`,
  `BorderedKnot.BigradedVComplex.extendScalars_isComplex`: the two changes of rings.
-/

namespace BorderedKnot

open SliceState SliceAlgebra Polynomial

attribute [local instance] Classical.propDecidable

set_option maxSynthPendingDepth 3

/-! ### Extending an action to the algebra -/

namespace DifferentialModule

variable {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S)

/-- The action of a basis element. -/
theorem actOn_basisElem (x : T.Gen) (p : PureElement m k S) :
    T.actOn x (basisElem p) = T.act x p :=
  extend_basisElem _ _

/-- Associativity of the action on the algebra. -/
theorem actOn_mul (x : T.Gen) (u v : SliceAlgebra m k S) :
    ((T.actOn x u).sum fun y r => r • T.actOn y v) = T.actOn x (u * v) := by
  induction u using induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, Finsupp.sum_add_index' (h := fun y r => r • T.actOn y v) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _),
      hu, hu', add_mul, map_add]
  | single p r =>
    rcases (by decide +revert : r = 0 ∨ r = 1) with rfl | rfl
    · simp
    rw [one_smul, actOn_basisElem]
    induction v using induction_linear with
    | zero => simp
    | add v v' hv hv' =>
      simp only [map_add, smul_add, Finsupp.sum_add, hv, hv', mul_add]
    | single q r' =>
      rcases (by decide +revert : r' = 0 ∨ r' = 1) with rfl | rfl
      · simp
      simp only [one_smul, actOn_basisElem]
      exact T.assoc x p q

/-- A non-zero coefficient of a product comes from one of the terms of the element. -/
theorem exists_coeff_ne_zero {x y : T.Gen} {u : SliceAlgebra m k S} {n : ℕ}
    (h : (T.actOn x u y).coeff n ≠ 0) :
    ∃ b, coeff u b ≠ 0 ∧ (T.act x b y).coeff n ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ?_
  have e : T.actOn x u = (show PureElement m k S →₀ SliceField from u).sum fun b r =>
      r • T.act x b := Finsupp.linearCombination_apply _ _
  rw [e, Finsupp.sum, Finsupp.finsetSum_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Finsupp.smul_apply, Polynomial.coeff_smul, hne b (Finsupp.mem_support_iff.1 hb), smul_zero]

end DifferentialModule

/-! ### Closing up -/

section CloseUp

variable {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)

/-- A derivative acts by zero on the terminal module. -/
theorem terminalModule_actOn_differential (x : (terminalModule S hS).Gen)
    (u : SliceAlgebra 2 1 S) : (terminalModule S hS).actOn x (differential u) = 0 :=
  LinearMap.congr_fun (f := ((terminalModule S hS).actOn x).comp differential) (g := 0)
    (ext_basisElem fun p => terminalAct_differential hS x p) u

/-- **Closing up a type D structure by the terminal module gives a complex over `F[v]`.** -/
theorem closeUp_isComplex (hX : X.IsDABimodule) : (closeUp hS X).IsComplex := by
  constructor
  · intro p r
    let T := terminalModule S hS
    have hzero : ∀ (t : T.Gen) (g h : X.Gen) (y : T.Gen), T.state y ≠ X.left h →
        T.actOn t (X.op g [] h) y = 0 := by
      intro t g h y hne
      refine Polynomial.ext fun n => ?_
      rw [coeff_zero]
      by_contra hn
      obtain ⟨b, hb, hb'⟩ := T.exists_coeff_ne_zero hn
      exact hne ((T.idempotents t b y fun e => hb' (by rw [e, coeff_zero])).2.symm.trans
        (hX.outgoing g [] h b hb).2)
    refine (Finset.sum_subtype
      (p := fun q : T.Gen × X.Gen => T.state q.1 = X.left q.2)
      (Finset.univ.filter fun q => T.state q.1 = X.left q.2) (fun q => by simp)
      (fun q : T.Gen × X.Gen => T.actOn p.1.1 (X.op p.1.2 [] q.2) q.1 *
        T.actOn q.1 (X.op q.2 [] r.1.2) r.1.1)).symm.trans ?_
    rw [Finset.sum_filter_of_ne fun q _ hne => by
        by_contra hq
        exact hne (by rw [hzero _ _ _ _ hq, zero_mul]),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hm : ∀ h : X.Gen, ∑ y : T.Gen, T.actOn p.1.1 (X.op p.1.2 [] h) y *
        T.actOn y (X.op h [] r.1.2) r.1.1 =
          T.actOn p.1.1 (X.op p.1.2 [] h * X.op h [] r.1.2) r.1.1 := fun h => by
      rw [← T.actOn_mul, Finsupp.sum_fintype _ _ (fun y => by simp), Finsupp.finsetSum_apply]
      simp [smul_eq_mul]
    simp only [hm, ← Finsupp.finsetSum_apply, ← map_sum]
    have he := hX.structure_eq p.1.2 [] r.1.2
    rw [DAOperations.relation_nil] at he
    rw [eq_neg_of_add_eq_zero_right he, map_neg, terminalModule_actOn_differential]
    rw [neg_zero, Finsupp.zero_apply]
  · intro p q n hn
    obtain ⟨b, hb, hb'⟩ := (terminalModule S hS).exists_coeff_ne_zero hn
    obtain ⟨hM, hA⟩ := (terminalModule S hS).graded _ b _ n hb'
    have h1 := hX.maslov_op _ _ _ b hb
    have h2 := hX.alexander_op _ _ _ b hb
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, add_zero] at h1 h2
    constructor
    · change (terminalModule S hS).maslov q.1.1 + X.maslov q.1.2 =
        (terminalModule S hS).maslov p.1.1 + X.maslov p.1.2 - 1
      omega
    · change (terminalModule S hS).alexander q.1.1 + X.alexander q.1.2 + (n : ℚ) * (1 / 2) =
        (terminalModule S hS).alexander p.1.1 + X.alexander p.1.2
      linarith

/-- Over the middle interval every coefficient of the closed up complex is even in `v`. -/
theorem closeUp_coeff_even (hmid : ∀ g, (X.left g).1 = {1}) (p q : (closeUp hS X).Gen) {n : ℕ}
    (hn : ((closeUp hS X).coefficient p q).coeff n ≠ 0) : Even n := by
  obtain ⟨b, -, hb⟩ := (terminalModule S hS).exists_coeff_ne_zero hn
  change (terminalAct S p.1.1 b q.1.1).coeff n ≠ 0 at hb
  unfold terminalAct at hb
  split at hb
  · rename_i hc
    by_cases heq : (⟨b.right, hc.2.1⟩ : {x : IdemState 2 1 // IsTerminalState S x}) = q.1.1
    · rw [show (Finsupp.single (⟨b.right, hc.2.1⟩ : {x : IdemState 2 1 // IsTerminalState S x})
          (Polynomial.X ^ b.weight (terminalDown S) : Polynomial (ZMod 2))) q.1.1 =
        Polynomial.X ^ b.weight (terminalDown S) from heq ▸ Finsupp.single_eq_same,
            coeff_X_pow] at hb
      obtain rfl : n = b.weight (terminalDown S) := by
        by_contra hne
        exact hb (if_neg hne)
      have hl : b.left.1 = {1} :=
        ((congrArg Subtype.val hc.1).trans (congrArg Subtype.val p.2)).trans (hmid _)
      have hr : b.right.1 = {1} :=
        ((congrArg (fun t => t.1.1) heq).trans (congrArg Subtype.val q.2)).trans (hmid _)
      have := b.parity (terminalDown S)
      rw [hl, hr, sub_self, sub_zero] at this
      exact (Int.even_coe_nat _).1 this
    · exact absurd ((congrArg (Polynomial.coeff · n)
        (Finsupp.single_eq_of_ne (Ne.symm heq))).trans (coeff_zero n)) hb
  · exact absurd (coeff_zero n) hb

/-- **The terminal module is adapted to the arc of the marked minimum.** -/
theorem terminalModule_isAdapted : (terminalModule S hS).IsAdapted := by
  refine ⟨inferInstance, ?_, (terminalModule S hS).diff_graded,
    fun x a y n hn => ⟨((terminalModule S hS).graded x a y n hn).1, ?_⟩⟩
  · rcases hS with rfl | rfl <;> simp
  · change (terminalAct S x a y).coeff n ≠ 0 at hn
    unfold terminalAct at hn
    split at hn
    · rename_i hc
      rw [Finsupp.single_apply] at hn
      split at hn
      · rw [coeff_X_pow] at hn
        obtain rfl : n = a.weight (terminalDown S) := by
          by_contra hne
          exact hn (if_neg hne)
        change (0 : ℚ) + (a.weight (terminalDown S) : ℚ) / 2 = 0 + _
        obtain ⟨-, -, hg, hw⟩ := hc
        rcases hS with rfl | rfl <;>
          simp_all [terminalUp, terminalDown, PureElement.totalWeight]
      · exact absurd (coeff_zero n) hn
    · exact absurd (coeff_zero n) hn

/-- The closed up product on a line of two points. -/
theorem PartialProduct.close_eq (corners : X.Gen → List Corner) (d : Prop)
    {hlen : ∀ g h, (corners g).length = (corners h).length} {hd : IsIteratedProduct X corners d} :
    PartialProduct.close ⟨2, 1, S, X, corners, d, hlen, hd⟩ =
      ⟨closeUp hS X, fun p => corners p.1.2⟩ :=
  dif_pos hS

end CloseUp

/-! ### Changing the ring -/

namespace BigradedVComplex

/-- A polynomial without odd coefficients is a polynomial in the square of the variable. -/
theorem expand_contract_of_even {f : Polynomial (ZMod 2)}
    (h : ∀ n, f.coeff n ≠ 0 → Even n) : expand (ZMod 2) 2 (contract 2 f) = f := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_expand (by decide : 0 < 2)]
  split
  · rename_i hn
    rw [coeff_contract (by decide), Nat.div_mul_cancel hn]
  · rename_i hn
    by_contra hne
    exact hn (even_iff_two_dvd.1 (h n (Ne.symm hne)))

variable {C : BigradedVComplex (1 / 2)}

/-- A complex with even coefficients restricts to a complex. -/
theorem restrictToSquare_isComplex (hC : C.IsComplex)
    (he : ∀ g h n, (C.coefficient g h).coeff n ≠ 0 → Even n) :
    C.restrictToSquare.IsComplex := by
  constructor
  · intro g k
    refine Polynomial.expand_injective (R := ZMod 2) (by decide : 0 < 2) ?_
    change expand (ZMod 2) 2 (∑ h : C.Gen, contract 2 (C.coefficient g h) *
      contract 2 (C.coefficient h k)) = expand (ZMod 2) 2 0
    rw [map_sum, map_zero]
    refine (Finset.sum_congr rfl fun h _ => ?_).trans (hC.1 g k)
    rw [map_mul, expand_contract_of_even (he g h), expand_contract_of_even (he h k)]
  · intro g h n hn
    rw [show (C.restrictToSquare.coefficient g h).coeff n = (C.coefficient g h).coeff (n * 2) from
      coeff_contract (by decide) _ _] at hn
    obtain ⟨hM, hA⟩ := hC.2 g h _ hn
    refine ⟨hM, ?_⟩
    change C.alexander h + (n : ℚ) * 1 = C.alexander g
    push_cast at hA
    linarith

/-- The differential of an extension of scalars on a basis element with a coefficient. -/
theorem extendScalars_differential_single (D : BigradedVComplex 1) (g : D.Gen) (c : UVRing) :
    D.extendScalars.differential (Finsupp.single g c) =
      ∑ h : D.Gen, Finsupp.single h (c * UVRing.ofV (D.coefficient g h)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [Finset.smul_sum]
  simp [Finsupp.smul_single]

/-- Extending scalars gives a complex. -/
theorem extendScalars_isComplex {D : BigradedVComplex 1} (hD : D.IsComplex) :
    D.extendScalars.IsComplex := by
  constructor
  · refine Finsupp.lhom_ext fun (g : D.Gen) c => ?_
    change D.extendScalars.differential (D.extendScalars.differential (Finsupp.single g c)) = 0
    rw [extendScalars_differential_single, map_sum]
    refine (Finset.sum_congr rfl fun x _ => extendScalars_differential_single D x _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [← Finsupp.single_finsetSum, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
      hD.1 g k, map_zero, mul_zero, Finsupp.single_zero]
  · intro d s v hv
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul r u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hu
    | mem w hw =>
      obtain ⟨g, a, b, hd, hs, rfl⟩ := hw
      rw [extendScalars_differential_single]
      refine Submodule.sum_mem _ fun h _ => ?_
      rw [UVRing.ofV, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum, Finset.mul_sum,
        Finsupp.single_finsetSum]
      refine Submodule.sum_mem _ fun n hn => ?_
      obtain ⟨hM, hA⟩ := hD.2 g h n (mem_support_iff.1 hn)
      rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) ((D.coefficient g h).coeff n) with e | e
      · exact absurd e (mem_support_iff.1 hn)
      refine Submodule.subset_span ⟨h, a, b + n, ?_, ?_, ?_⟩
      · change D.maslov h - 2 * (a : ℤ) = d - 1
        change D.maslov g - 2 * (a : ℤ) = d at hd
        omega
      · change D.alexander h - (a : ℚ) + ((b + n : ℕ) : ℚ) = s
        change D.alexander g - (a : ℚ) + (b : ℚ) = s at hs
        push_cast
        linarith
      · rw [e, map_one, one_mul, pow_add, mul_assoc]

end BigradedVComplex

end BorderedKnot
