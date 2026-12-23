/-
Proof of the formula for the quasi R-matrix by products along the paths of the `D_n`-quiver.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRDisplay
import Canon.FurtherTheorems.SchraderShapiro.Proofs.Embedding

/-!
# Proof of the ordered product for the quasi R-matrix

## Main results

* `FurtherTheorems.SchraderShapiro.quasiRMatrix_eq_prod_path_products_proved`.
-/

namespace FurtherTheorems.SchraderShapiro

open Cluster QuantumGroup QuantumGroup.ClusterRealisation Skein TensorProduct

/-- A product over a list of lists, taken list by list. -/
theorem prod_flatMap {α M : Type*} [Monoid M] (l : List α) (F : α → List M) :
    (l.flatMap F).prod = (l.map fun a => (F a).prod).prod := by
  rw [List.flatMap_def, List.prod_flatten, List.map_map]
  rfl

/-- The product of two monomials of the tensor factors of `D_n ⊗ D_n`. -/
theorem tensorEmbedding_monomial {k : Type*} [Field k] (v : kˣ) {n : ℕ} (a b : DiscVertex n → ℤ) :
    tensorEmbedding v (AlgHom.id k _) (DiscTorus.monomial v a ⊗ₜ[k] DiscTorus.monomial v b) =
      QuantumTorus.e v (quiverForm (doubleMatrix n)) (Sum.elim a b) := by
  change firstFactor v (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ b) = _
  have h : quiverForm (doubleMatrix n) (firstExponent n a) (secondExponent n b) = 0 := by
    change quiverForm (doubleMatrix n) (Sum.elim a 0) (Sum.elim 0 b) = 0
    rw [form_doubleMatrix, map_zero, map_zero, AddMonoidHom.zero_apply, add_zero]
  rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e, QuantumTorus.e_mul_e, h,
    zpow_zero, Units.val_one, one_smul]
  congr 1
  ext (x | x) <;> simp [firstExponent, secondExponent]

/-- The quasi R-matrix as the ordered product of quantum dilogarithms along the paths of the
`D_n`-quiver.

Route: the library's factorisation of the quasi R-matrix over the pairs of terms of the generators
(`quasiRMatrix_image_eq_rows`, from the factorisation over root vectors and the pentagon, as in the
source) has its factors in the same order; the two lists of pairs are matched, and the Weyl ordered
monomials are written as ordered products. -/
theorem quasiRMatrix_eq_prod_path_products_proved {k : Type*} [Field k] (v : kˣ)
    (hv : ¬ IsOfFinOrder v) (I : k) (hI : I * I = -1) (n : ℕ) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let X (l : List (DiscVertex n)) : DiscTorus k v n :=
      (l.map fun a => DiscTorus.monomial v (Pi.single a 1)).prod
    let w (j : Fin n) (r : ℕ) : DiscTorus k v n :=
      (I * q ^ r) • X ((List.ofFn (pathVertex false j)).take (r + 1))
    let m (j : Fin n) (r : ℕ) : DiscTorus k v n :=
      (I * q ^ r) • X ((List.ofFn (pathVertex true j)).take (r + 1))
    let ψ (x y : DiscTorus k v n) : Completion k v n :=
      dilogSeries v (v ^ 2) (toCompletion v (-tensorEmbedding v (AlgHom.id k _) (x ⊗ₜ[k] y)))
    quasiRMatrix v =
      ((List.finRange n).flatMap fun t : Fin n =>
        ((List.finRange n).filter (· ≤ t.rev)).flatMap fun j : Fin n =>
          (List.range (2 * ((j : ℕ) + 1))).map fun r => ψ (w j r) (m j.rev t)).prod *
      ((List.finRange n).flatMap fun t : Fin n =>
        ((List.finRange n).filter (t.rev ≤ ·)).flatMap fun j : Fin n =>
          (List.range (2 * ((j.rev : ℕ) + 1))).map fun r =>
            ψ (w j.rev r) (m j (2 * j + 1 - t.rev))).prod := by
  intro q X w m ψ
  have hq : QuasiRFactorisation.IsGeneric ((v : k) ^ 2) := isGeneric_sq fun j hj h =>
    hv (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, Units.ext (by simpa using h)⟩)
  let g (c : DiscVertex n ⊕ DiscVertex n → ℤ) : Completion k v n :=
    dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))
  have hψ : ∀ (i i' : Fin n) (r t : ℕ), r < 2 * (i : ℕ) + 3 → t < 2 * (i' : ℕ) + 3 →
      ψ (w i r) (m i' t) =
        g (Sum.elim (pathExponent false i (r + 1)) (pathExponent true i' (t + 1))) := by
    intro i i' r t hr ht
    have hw : w i r = I • DiscTorus.monomial v (pathExponent false i (r + 1)) := by
      rw [← smul_prod_take v false i hr, smul_smul]
    have hm : m i' t = I • DiscTorus.monomial v (pathExponent true i' (t + 1)) := by
      rw [← smul_prod_take v true i' ht, smul_smul]
    refine congrArg (fun x => dilogSeries v (v ^ 2) (toCompletion v x)) ?_
    rw [hw, hm, TensorProduct.smul_tmul_smul, map_smul, hI, neg_one_smul, neg_neg,
      tensorEmbedding_monomial]
  have hrow : ∀ (i : Fin n) (t : ℕ), t ≤ 2 * (i.rev : ℕ) + 1 →
      ((rowExponents (i, t + 1)).map g).prod =
        ((List.range (2 * ((i : ℕ) + 1))).map fun r => ψ (w i r) (m i.rev t)).prod := by
    intro i t ht
    rw [rowExponents, List.range'_eq_map_range, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
    have hr : r < 2 * (i : ℕ) + 2 := List.mem_range.1 hr
    rw [hψ i i.rev r t (by omega) (by omega), Function.comp_apply, Function.comp_apply, add_comm 1]
  rw [quasiRMatrix_image_eq_rows hq, rowPairs, List.map_append, List.prod_append,
    List.map_flatMap, List.map_flatMap, prod_flatMap, prod_flatMap, prod_flatMap, prod_flatMap,
    ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply, List.map_map, prod_flatMap,
      List.filter_congr (q := fun i : Fin n => decide (i ≤ t.rev)) fun i _ =>
        decide_eq_decide.2 (by rw [Fin.le_def, Fin.val_rev]; omega)]
    refine congrArg List.prod (List.map_congr_left fun i hi => hrow i t ?_)
    have hi := of_decide_eq_true (List.mem_filter.1 hi).2
    rw [Fin.le_def, Fin.val_rev] at hi
    rw [Fin.val_rev]
    omega
  · refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply, List.map_map, prod_flatMap, List.finRange_reverse, List.filter_map,
      List.map_map, List.filter_congr (p := (fun i : Fin n => decide ((i : ℕ) ≤ t)) ∘ Fin.rev)
        (q := fun i : Fin n => decide (t.rev ≤ i)) fun i _ =>
          decide_eq_decide.2 (by rw [Fin.le_def, Fin.val_rev, Fin.val_rev]; omega)]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi := of_decide_eq_true (List.mem_filter.1 hi).2
    rw [Fin.le_def, Fin.val_rev] at hi
    have h := hrow i.rev (2 * i + 1 - t.rev) (by rw [Fin.rev_rev]; omega)
    rw [Fin.rev_rev] at h
    refine Eq.trans ?_ h
    simp only [Function.comp_apply, Fin.val_rev]
    congr 4
    omega

end FurtherTheorems.SchraderShapiro
