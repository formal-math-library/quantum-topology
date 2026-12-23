/-
The crossings of two different colours in Rouquier's 2-category `Ā′`.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoody.BarElimination
import Canon.Lemmas.ComplementaryLemmas.KacMoody.ScaledPitchfork
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Crossings of two colours in `Ā′`

Rouquier's 2-category `Ā′` is made from his 2-Kac–Moody algebra `A` by the relations `ε^l = ε̃`,
`η^l = η̂` and `(f^∨)^∨ = f`. Let `i ≠ j`, let `a_ij` be the entry of the Cartan matrix and `t_ij`
the coefficient of `u ^ (-a_ij)` in `Q_ij`. In `A`, with `ε̃` and `η̂` for the second adjunction,
the double dual of the crossing `τ_ij` is `τ_ij` up to the scalar
`(-1)^{a_ij} t_ij / ((-1)^{a_ji} t_ji)`
(`ComplementaryLemmas.BarPrime.smul_doubleDual_cross_sub_mem_rel`). So the last relation forces

* `((-1)^{a_ij} t_ij - (-1)^{a_ji} t_ji) τ_ij = 0`;
* the same scalar times the identity of `F_j E_i 1_λ` is zero, as `F_j E_i` is isomorphic to
  `E_i F_j` by the crossing.

For `a_ij = a_ji = -1` and `Q_ij(u, v) = u - v`, the usual choice for `sl₃`, the scalar is `2` up to
sign: over a field of characteristic zero the crossing and the 1-morphism `F_j E_i 1_λ` are zero.
For `Q_ij(u, v) = u + v` it is zero.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (C : QuantumGroup.CartanDatum I)

/-- The signs change by `(-1)^{a_ij}` along a strand `E_j`. -/
theorem signs_add (hα : ∀ i j, h i (α j) = C.cartan i j) (t : I → I → kˣ) (lam : X) (i j : I) :
    t i j * (-1) ^ C.cartan i j * signs k h (lam + α j) i = t i j * signs k h lam i := by
  have e : ((-1 : kˣ) ^ C.cartan i j) * (-1) ^ C.cartan i j = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  have e1 : h i (lam + α j) + 1 = C.cartan i j + (h i lam + 1) := by
    rw [map_add, hα]
    ring
  rw [signs, signs, e1, zpow_add, mul_assoc, ← mul_assoc ((-1 : kˣ) ^ C.cartan i j), e, one_mul]

/-- The double dual of the crossing `τ_ij` of two different colours, with the candidates `ε̃` and
`η̂` for the second adjunction, in Rouquier's 2-category `A`: it is `τ_ij` up to the scalar
`(-1)^{a_ij} t_ij / ((-1)^{a_ji} t_ji)`. -/
theorem smul_doubleDual_cross_sub_mem_rel
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (lam : X) {i j : I} (hij : i ≠ j) :
    ((t j i * (-1) ^ C.cartan j i : kˣ) : k) • subst (elim k α h)
      (doubleDual h k α lam [(1, i), (1, j)] [(1, j), (1, i)]
        (gen k α lam [] (Gen.cross i j) [])) -
        ((t i j * (-1) ^ C.cartan i j : kˣ) : k) • gen k α lam [] (Gen.cross i j) [] ∈
      A.rel α h k Q lam [(1, i), (1, j)] [(1, j), (1, i)] := by
  have hcross := gen_cross_mem_cells (k := k) (α := α) (regEx := barReg h) (domEx := barDom h)
    (codEx := barCod h) lam [] i j []
  refine A.mem_rel_of_P_rep (sub_mem (Submodule.smul_mem _ _ (subst_mem_cells (elim_mem_cells k α h)
    (doubleDual_mem_cells h (by simp [wordAct, act, add_right_comm]) hcross)))
    (Submodule.smul_mem _ _ (gen_cross_mem_cells lam [] i j []))) fun f => ?_
  · simp only [doubleDual, dualCell, unitCell, counitCell, dualWord, dualLetter,
      map_mul, subst_whisk, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, one_mul, neg_neg, unitOf_E, unitOf_F,
      counitOf_E, counitOf_F,
      whisk_whisk, map_one, subst_elim_gen_cross, subst_elim_gen_unit, subst_elim_gen_counit,
      subst_elim_gen_unitL, subst_elim_gen_counitL]
    simp only [wordAct_cons, wordAct_nil]
    have e0 : wordAct (act α) [(-1, i), (-1, j), (1, i), (1, j)] lam = lam := by
      simp only [wordAct_cons, wordAct_nil, act, Units.val_neg, Units.val_one, neg_smul, one_smul]
      abel
    rw [map_sub, map_smul, map_smul]
    simp only [map_mul]
    rw [rep_whisk_imgUA_lunit k α (signs k h) lam (act α (1, i) (act α (1, j) lam)) [] _ j rfl,
      rep_whisk_imgUA_lunit k α (signs k h) lam (act α (-1, j) (act α (1, i) (act α (1, j) lam)))
        _ _ i rfl,
      rep_whisk_gen k α lam lam _ _ _ _ (Gen.unit j) e0,
      rep_whisk_gen k α lam lam _ _ _ _ (Gen.unit i) e0,
      rep_whisk_gen k α lam lam _ _ _ _ (Gen.cross i j) e0,
      rep_whisk_gen k α lam (act α (-1, j) (act α (1, i) (act α (1, j) lam))) _ _ _ _
        (Gen.counit i) rfl,
      rep_whisk_gen k α lam (act α (1, i) (act α (1, j) lam)) _ _ _ _ (Gen.counit j) rfl,
      rep_whisk_imgUA_lcounit k α (signs k h) lam (act α (1, j) lam) _ _ i rfl,
      rep_whisk_imgUA_lcounit k α (signs k h) lam lam _ _ j rfl]
    have e1 := rep_whisk_gen (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      k α lam lam [] [] [] [] (Gen.cross i j) rfl
    rw [whisk_nil] at e1
    rw [e1]
    simp only [Zgen_unit, Zgen_cross, Zgen_counit, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply]
    have e2 := doubleDual_cross C hα hQ₀ hQsymm hQ t ht (signs k h)
      (fun lam l => by
        rw [signs, signs, map_add, hα, C.cartan_diag, add_right_comm, zpow_add]
        simp)
      (fun l m => t l m * (-1) ^ C.cartan l m)
      (fun mu l m _ => signs_add C hα t mu l m) lam [] hij [] f
    rw [ZcrossF_apply, Zsigma_apply] at e2
    rw [e2, sub_self, map_zero]

end ComplementaryLemmas.BarPrime
