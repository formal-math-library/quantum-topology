/-
The tensor matrices of the straight bimodule and of box products.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Push
import Canon.Lemmas.BorderedKnot.Duality.WordMatrices
import Canon.Lemmas.BorderedKnot.Invariance.Identity

/-!
# Matrices of the straight bimodule and of box products

Tensored with the canonical bimodule, the straight bimodule gives the letters with their
partners, and a box product whose outer factor takes at most two inputs gives the image of the
matrix of the inner factor under the outer one.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.wordMatrix_straight`: the straight bimodule.
* `BorderedKnot.Duality.wordMatrix_box`: box products.
-/

open scoped TensorProduct

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations DD Coefficients

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m k : ℕ} {S₃ S₂ S : Finset ℕ}

/-- The partners of a list of one letter. -/
theorem partnersAt_single {x : IdemState m k} {a : PureElement m k S} (hl : a.left = x) :
    partnersAt x [a] = letterMap a := by
  rw [partnersAt, wordMap_cons, show wordMap ([] : List (PureElement m k S)) = 1 from rfl, mul_one]
  refine idem_mul_of_left fun p hp => ?_
  rw [(PureElement.data_of_partner (coeff_ofOption_eq_one hp).2).2.1, hl]

/-- The products of partners of two lists that fit multiply to that of the joined list. -/
theorem partnersAt_mul {e e' : IdemState m k} {u : List (PureElement m k S)}
    (hu : Composable e u e') (v : List (PureElement m k S)) :
    partnersAt e u * partnersAt e' v = partnersAt e (u ++ v) := by
  simp only [partnersAt, wordMap_append, mul_assoc]
  rcases eq_or_ne u [] with rfl | h
  · obtain rfl : e = e' := hu
    rw [show wordMap ([] : List (PureElement m k S)) = 1 from rfl, one_mul, one_mul, ← mul_assoc,
      idem_mul_of_left (x := e.compl)]
    intro p hp
    rw [coeff_eq, toFinsupp_basisElem] at hp
    obtain rfl : PureElement.idem e.compl = p :=
      by_contra fun hn => hp (Finsupp.single_eq_of_ne (Ne.symm hn))
    rfl
  · rw [← mul_assoc (wordMap u), mul_idem_of_right fun p hp => (ends_of_coeff_wordMap hu h hp).2]

/-- A sum of cutting sums over lists of letters is a sum over pairs of such lists. -/
theorem sum_splitSum_letterLists {M : Type*} [AddCommMonoid M] {n N : ℕ} (hN : 2 * n ≤ N)
    (F : List (PureElement m k S) → List (PureElement m k S) → M)
    (hF : ∀ u v, F u v ≠ 0 → u.length ≤ n ∧ v.length ≤ n) :
    ∑ w ∈ DualBasis.letterLists N, splitSum F w =
      ∑ u ∈ DualBasis.letterLists n, ∑ v ∈ DualBasis.letterLists n, F u v := by
  simp only [splitSum_eq_sum]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun s _ _ => (s.1.take s.2, s.1.drop s.2)) (fun s hs h => ?_)
    (fun s hs _ t ht _ h => ?_) (fun q hq h => ?_) fun _ _ _ => rfl
  · obtain ⟨h1, h2⟩ := hF _ _ h
    have hl := (DualBasis.mem_letterLists.1 (Finset.mem_sigma.1 hs).1).2
    exact Finset.mem_product.2 ⟨DualBasis.mem_letterLists.2
        ⟨h1, fun a ha => hl a (List.mem_of_mem_take ha)⟩,
      DualBasis.mem_letterLists.2 ⟨h2, fun a ha => hl a (List.mem_of_mem_drop ha)⟩⟩
  · obtain ⟨w, j⟩ := s
    obtain ⟨w', j'⟩ := t
    simp only [Prod.mk.injEq, Finset.mem_sigma, Finset.mem_range] at h hs ht
    have hw : w = w' := by
      rw [← List.take_append_drop j w, h.1, h.2, List.take_append_drop]
    subst hw
    have := congrArg List.length h.1
    simp only [List.length_take] at this
    obtain rfl : j = j' := by omega
    rfl
  · obtain ⟨hu, hv⟩ := Finset.mem_product.1 hq
    obtain ⟨hu1, hu2⟩ := DualBasis.mem_letterLists.1 hu
    obtain ⟨hv1, hv2⟩ := DualBasis.mem_letterLists.1 hv
    refine ⟨⟨q.1 ++ q.2, q.1.length⟩, Finset.mem_sigma.2 ⟨DualBasis.mem_letterLists.2 ⟨?_,
      fun a ha => (List.mem_append.1 ha).elim (hu2 a) (hv2 a)⟩, ?_⟩, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · simp only [Finset.mem_range, List.length_append]
      omega
    · simpa using h
    · simp

/-- The straight bimodule gives the letters with their partners. -/
theorem wordMatrix_straight {n : ℕ} (hn : 1 ≤ n) (x y : IdemState m k) :
    wordMatrix (straight m k S) n x y =
      ∑ a ∈ PureElement.letters.filter fun a => a.left = x ∧ a.right = y,
        basisElem a ⊗ₜ[ZMod 2] letterMap a := by
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => [a]) (fun a ha _ => ?_)
    (fun _ _ _ _ _ _ h => (List.cons.inj h).1) (fun w hw h => ?_) fun a ha _ => ?_
  · obtain ⟨ha, -⟩ := Finset.mem_filter.1 ha
    exact DualBasis.mem_letterLists.2 ⟨by simpa using hn, fun b hb => by
      rw [List.mem_singleton.1 hb]
      exact PureElement.mem_letters.1 ha⟩
  · have hop : (straight m k S).op x w y ≠ 0 := fun e => h (by rw [e, TensorProduct.zero_tmul])
    have hlen : w.length = 1 := by_contra fun e => hop (straight_op_of_length e x y)
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
    rw [straight_op_single] at hop h
    by_cases hc : a.left = x ∧ a.right = y
    · rw [if_pos hc, partnersAt_single hc.1] at h
      exact ⟨a, Finset.mem_filter.2 ⟨PureElement.mem_letters.2
        ((DualBasis.mem_letterLists.1 hw).2 a List.mem_cons_self), hc⟩, h, rfl⟩
    · exact absurd (if_neg hc) hop
  · obtain ⟨-, hc⟩ := Finset.mem_filter.1 ha
    rw [straight_op_single, if_pos hc, partnersAt_single hc.1]

variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m k S}

/-- A box product whose outer factor takes at most two inputs gives the image of the matrix of
the inner one. -/
theorem wordMatrix_box (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0)
    (hY : ∀ g as g', Y.op g as g' ≠ 0 → Composable (Y.right g) as (Y.right g')) {n N : ℕ}
    (hYn : ∀ g as g', n < as.length → Y.op g as g' = 0) (hN : 2 * n ≤ N) (p q : (X.box Y).Gen) :
    wordMatrix (X.box Y) N p q =
      pushMatrix X (fun z => basisElem (PureElement.idem (Y.right z).compl)) (wordMatrix Y n)
        p.1 q.1 := by
  have hsub : (DualBasis.letterLists n : Finset (List (PureElement m k S))) ⊆
      DualBasis.letterLists N := fun w hw =>
    DualBasis.mem_letterLists.2 ⟨((DualBasis.mem_letterLists.1 hw).1.trans (by omega)),
      (DualBasis.mem_letterLists.1 hw).2⟩
  have hcomm : ∀ (f : PureElement m₂ k₂ S₂ → PureElement m₂ k₂ S₂ → SliceAlgebra m₃ k₃ S₃)
      (a b : SliceAlgebra m₂ k₂ S₂),
      extend (fun p => extend fun q => f p q) a b = extend (fun p => extend (f p) b) a :=
    fun f a b => by
      induction a using SliceAlgebra.induction_linear with
      | zero => simp
      | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | single p r => simp only [map_smul, LinearMap.smul_apply, extend_basisElem]
  simp only [wordMatrix, box_op_of_length_two hX, TensorProduct.add_tmul, Finset.sum_add_distrib,
    pushMatrix]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.sum_eq_single []]
    · by_cases h : p.1.2 = q.1.2
      · rw [if_pos ⟨rfl, h⟩, if_pos h, partnersAt,
          show wordMap ([] : List (PureElement m k S)) = 1 from rfl, mul_one]
        rfl
      · rw [if_neg fun e => h e.2, if_neg h, TensorProduct.zero_tmul]
    · intro w _ hw
      rw [if_neg fun e => hw e.1, TensorProduct.zero_tmul]
    · exact fun h => absurd (DualBasis.mem_letterLists.2 ⟨Nat.zero_le _, by simp⟩) h
  · rw [map_sum]
    simp only [opOne_tmul]
    refine (Finset.sum_subset hsub fun w hw hw' => ?_).symm
    rw [hYn _ w _ ?_, map_zero, TensorProduct.zero_tmul]
    by_contra hlen
    exact hw' (DualBasis.mem_letterLists.2 ⟨by omega, (DualBasis.mem_letterLists.1 hw).2⟩)
  · have hmap : ∀ w, (splitSum (fun u v => ∑ z : Y.Gen, extend (fun b => extend
          (fun b' => X.op p.1.1 [b, b'] q.1.1) (Y.op z v q.1.2)) (Y.op p.1.2 u z)) w) ⊗ₜ[ZMod 2]
            partnersAt ((X.box Y).right p) w =
        splitSum (fun u v => (∑ z : Y.Gen, extend (fun b => extend
          (fun b' => X.op p.1.1 [b, b'] q.1.1) (Y.op z v q.1.2)) (Y.op p.1.2 u z)) ⊗ₜ[ZMod 2]
            partnersAt (Y.right p.1.2) (u ++ v)) w := fun w => by
      refine (map_splitSum ((TensorProduct.mk (ZMod 2) (SliceAlgebra m₃ k₃ S₃)
        (DualAlgebra m k S)).flip (partnersAt ((X.box Y).right p) w)).toAddMonoidHom _ w).trans ?_
      exact splitSum_congr_of_append w fun u v huv => by subst huv; rfl
    rw [Finset.sum_congr rfl fun w _ => hmap w,
      sum_splitSum_letterLists hN _ fun u v h => ?_]
    · simp only [map_sum, LinearMap.sum_apply, opTwo_tmul, TensorProduct.sum_tmul]
      refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [hcomm]
      by_cases hu : Y.op p.1.2 u z = 0
      · simp [hu]
      · rw [partnersAt_mul (hY _ u z hu)]
    · by_contra hlen
      refine h ?_
      rw [Finset.sum_eq_zero fun z _ => ?_, TensorProduct.zero_tmul]
      rcases not_and_or.1 hlen with hl | hl
      · rw [hYn _ u z (by omega), map_zero]
      · rw [hYn z v _ (by omega)]
        simp only [map_zero]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by simp) _

end BorderedKnot.Duality
