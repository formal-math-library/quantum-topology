/-
The algebras of Stendhal diagrams of the two parts of the library are isomorphic.
-/
import Canon.Bridge.Proofs.Stendhal.LocalRelations
import Canon.Bridge.Proofs.Stendhal.ToOther
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous

/-!
# The algebras of Stendhal diagrams of the two parts of the library are isomorphic

The map `KLR.StendhalAlgebra.toOther` is an isomorphism: its inverse sends a dot or crossing at a
position to the sum of those of this library at that position. The isomorphism descends to the
tensor product algebras and preserves degrees.

## Main definitions

* `KLR.StendhalAlgebra.otherEquiv`: the isomorphism of the algebras of Stendhal diagrams.
* `KLR.TensorProductAlgebra.otherEquiv`: the isomorphism of the tensor product algebras.

## Main statements

* `KLR.TensorProductAlgebra.otherEquiv_mem_degreePiece`,
  `KLR.TensorProductAlgebra.otherEquiv_symm_mem_grading`: degrees are preserved.
-/

noncomputable section

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)
open StendhalTriple

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

namespace StendhalTriple

/-- The triples that correspond under an exchange of two letters. -/
theorem tripleEquiv_symm_swap (w : Canon.Stendhal.Triple μ l) (p : ℕ) :
    (tripleEquiv (lam := lam) hν).symm (w.swap p) =
      ((tripleEquiv (lam := lam) hν).symm w).swapPos p :=
  word_injective (by
    rw [word_swapPos, word_tripleEquiv_symm, word_tripleEquiv_symm]
    rfl)

/-- The triple of a word reads back as the triple. -/
@[simp]
theorem tripleEquiv_symm_toTriple (s : StendhalTriple lam ν) :
    (tripleEquiv (lam := lam) hν).symm (s.toTriple hν) = s :=
  (tripleEquiv (lam := lam) hν).symm_apply_apply s

/-- The letters of the triple that corresponds to a split word. -/
theorem getElem?_of_split {w : Canon.Stendhal.Triple μ l} {l₁ l₂ : List (Option I)}
    (hw : w.1 = l₁ ++ l₂) (r : ℕ) :
    ((tripleEquiv (lam := lam) hν).symm w).word[l₁.length + r]? = l₂[r]? := by
  rw [word_tripleEquiv_symm, hw, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The first letter after a split of the word of the corresponding triple. -/
theorem getElem?_of_split_zero {w : Canon.Stendhal.Triple μ l} {l₁ l₂ : List (Option I)}
    (hw : w.1 = l₁ ++ l₂) :
    ((tripleEquiv (lam := lam) hν).symm w).word[l₁.length]? = l₂[0]? := by
  simpa using getElem?_of_split (lam := lam) hν hw 0

include hν in
/-- The number of strands is the number of letters. -/
theorem size_add_eq : Canon.KLR.size μ + l = Multiset.card ν + l := by
  rw [Canon.KLR.size, hν]

/-- A red letter with as many red ones on its left as the number of a red strand is that
strand. -/
theorem redPos_eq_of_redCount (s : StendhalTriple lam ν) {p : ℕ} {m : Fin l}
    (h : s.word[p]? = some none) (hm : Canon.Stendhal.redCount (s.word.take p) = m) :
    redPos s.kappa m = p := by
  obtain ⟨m', rfl⟩ := exists_of_getElem?_eq_none h
  rw [redCount_take_redPos] at hm
  rw [Fin.ext hm]

end StendhalTriple

namespace StendhalAlgebra

/-- The idempotents of two triples multiply to that of the triple if they are the same. -/
theorem idem_mul_idem_ite [DecidableEq (StendhalTriple lam ν)] (s t : StendhalTriple lam ν) :
    idem Q lam s * idem Q lam t = if s = t then idem Q lam s else 0 := by
  split_ifs with h
  · rw [h, idem_mul_idem]
  · exact idem_mul_idem_of_ne Q lam h

/-- The crossings in a position, cut by the idempotent of the upper triple. -/
theorem idem_swapPos_mul_tauPos (s : StendhalTriple lam ν) (p : ℕ) :
    idem Q lam (s.swapPos p) * tauPos Q lam ν p = tauAt Q s p := by
  rw [tauPos, mul_finsetSum, Finset.sum_eq_single s]
  · exact idem_mul_tauAt Q s p
  · intro t _ ht
    rw [← idem_mul_tauAt Q t p, ← mul_assoc, idem_mul_idem_of_ne Q lam, zero_mul]
    intro he
    exact ht (by simpa using congrArg (StendhalTriple.swapPos · p) he.symm)
  · simp

variable (lam) in
/-- The values of the generators of the other part of the library. -/
def ofOtherGen : Canon.Stendhal.Gen μ l → StendhalAlgebra Q lam ν
  | .e w => idem Q lam ((tripleEquiv (lam := lam) hν).symm w)
  | .x a => xPos Q lam ν a
  | .tau a => tauPos Q lam ν a

/-- The values respect the relations of the other part of the library. -/
theorem ofOtherGen_rel ⦃a b : FreeAlgebra k (Canon.Stendhal.Gen μ l)⦄
    (h : Canon.Stendhal.Rel hQ.toOther lam μ a b) :
    FreeAlgebra.lift k (ofOtherGen (Q := Q) lam hν) a =
      FreeAlgebra.lift k (ofOtherGen (Q := Q) lam hν) b := by
  classical
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite (FreeAlgebra.lift k _), map_zero, FreeAlgebra.lift_ι_apply,
      ofOtherGen, idem_mul_idem_ite, EmbeddingLike.apply_eq_iff_eq]
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, ofOtherGen]
    rw [← sum_idem Q lam (ν := ν)]
    exact (tripleEquiv (lam := lam) hν).symm.sum_comp (fun s => idem Q lam s)
  | x_out a ha =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine Finset.sum_eq_zero fun s _ => xAt_eq_zero Q s fun c hc => ?_
    have := blackPos_lt s.kappa c
    rw [size_add_eq hν] at ha
    omega
  | tau_out a ha =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    rw [size_add_eq hν] at ha
    exact Finset.sum_eq_zero fun s _ => tauAt_eq_zero_of_le Q s ha
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen, xPos_mul_idem_comm]
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen, tripleEquiv_symm_swap,
      tauPos_mul_idem, idem_swapPos_mul_tauPos]
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen, xPos_mul_idem]
    exact xAt_eq_zero_of_red Q _ (getElem?_of_split_zero hν hw)
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen, tauPos_mul_idem]
    exact tauAt_eq_zero_of_red Q _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1)
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine eq_of_mul_idem Q lam fun s => ?_
    rw [mul_assoc, mul_assoc, xPos_mul_idem, xPos_mul_idem, xPos_mul_xAt, xPos_mul_xAt,
      xAt_mul_xAt_comm]
  | tau_mul_tau a b hab =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine eq_of_mul_idem Q lam fun s => ?_
    rw [tauPos_mul_tauPos_mul_idem, tauPos_mul_tauPos_mul_idem,
      tauAt_mul_tauAt_far Q s (Or.inl hab)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine eq_of_mul_idem Q lam fun s => ?_
    rw [mul_assoc, mul_assoc, xPos_mul_idem, tauPos_mul_idem, tauPos_mul_xAt, xPos_mul_tauAt,
      tauAt_mul_xAt_far Q s h h']
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k _), map_zero,
      FreeAlgebra.lift_ι_apply, ofOtherGen]
    convert tau_x_left Q _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1) using 2
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k _), map_zero,
      FreeAlgebra.lift_ι_apply, ofOtherGen]
    convert x_tau_left Q _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1) using 2
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, Canon.KLR.map_evalPair, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact tau_sq_black Q hQ.diag _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1)
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine tau_sq_black_red Q _ (getElem?_of_split_zero hν hw)
      (redPos_eq_of_redCount _ (getElem?_of_split hν hw 1) ?_)
    rw [word_tripleEquiv_symm, hw, List.take_append, List.take_of_length_le (by omega)]
    simpa [Canon.Stendhal.redCount] using hm
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine tau_sq_red_black Q _
      (redPos_eq_of_redCount _ (getElem?_of_split_zero hν hw) ?_) (getElem?_of_split hν hw 1)
    simp [hw, hm]
  | braid_black w l₁ l₂ i j n hw =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k _), map_zero,
      Canon.KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact tau_braid_black Q hQ.diag _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1)
      (getElem?_of_split hν hw 2)
  | braid_red_middle w l₁ l₂ i n m hw hm =>
    simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k _), map_zero, map_sum, map_pow,
      FreeAlgebra.lift_ι_apply, ofOtherGen]
    refine tau_braid_red_middle Q _ (getElem?_of_split_zero hν hw)
      (redPos_eq_of_redCount _ (getElem?_of_split hν hw 1) ?_) (getElem?_of_split hν hw 2)
    rw [word_tripleEquiv_symm, hw, List.take_append, List.take_of_length_le (by omega)]
    simpa [Canon.Stendhal.redCount] using hm
  | braid_red_outer w l₁ l₂ p q r hw hpr =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact tau_braid_red_outer Q _ (getElem?_of_split_zero hν hw) (getElem?_of_split hν hw 1)
      (getElem?_of_split hν hw 2) hpr

variable (lam) in
/-- The map from the algebra of Stendhal diagrams of the other part of the library. -/
def ofOther : Canon.StendhalAlgebra hQ.toOther lam μ →ₐ[k] StendhalAlgebra Q lam ν :=
  Canon.StendhalAlgebra.lift (ofOtherGen lam hν) (ofOtherGen_rel hQ hν)

/-- The image of an idempotent of the other part of the library. -/
@[simp]
theorem ofOther_e (w : Canon.Stendhal.Triple μ l) :
    ofOther hQ lam hν (Canon.StendhalAlgebra.e _ lam w) =
      idem Q lam ((tripleEquiv (lam := lam) hν).symm w) :=
  Canon.StendhalAlgebra.lift_mk _ _ _

/-- The image of a dot of the other part of the library. -/
@[simp]
theorem ofOther_x (a : ℕ) :
    ofOther hQ lam hν (Canon.StendhalAlgebra.x _ lam μ a) = xPos Q lam ν a :=
  Canon.StendhalAlgebra.lift_mk _ _ _

/-- The image of a crossing of the other part of the library. -/
@[simp]
theorem ofOther_tau (a : ℕ) :
    ofOther hQ lam hν (Canon.StendhalAlgebra.tau _ lam μ a) = tauPos Q lam ν a :=
  Canon.StendhalAlgebra.lift_mk _ _ _

/-- The maps compose to the identity of this library's algebra. -/
theorem ofOther_comp_toOther :
    (ofOther hQ lam hν).comp (toOther hQ lam hν) = AlgHom.id k (StendhalAlgebra Q lam ν) := by
  refine hom_ext Q lam (fun s => ?_) (fun a s => ?_) (fun a s h => ?_) (fun m s t h => ?_)
    (fun m s t h => ?_)
  · simp
  · simp [xPos_mul_idem, xAt_blackPos Q s rfl]
  · simp [tauPos_mul_idem, tauAt_cross Q h rfl]
  · simp [tauPos_mul_idem, tauAt_up Q h rfl]
  · simp [tauPos_mul_idem, tauAt_down Q h rfl]

/-- The image of a dot at a position of a triple. -/
theorem toOther_xAt (s : StendhalTriple lam ν) (a : ℕ) :
    toOther hQ lam hν (xAt Q s a) =
      Canon.StendhalAlgebra.x _ lam μ a * Canon.StendhalAlgebra.e _ lam (s.toTriple hν) := by
  by_cases h : a < Multiset.card ν + l
  · rcases exists_pos s.kappa h with ⟨c, rfl⟩ | ⟨m, rfl⟩
    · rw [xAt_blackPos Q s rfl, toOther_dot]
    · rw [xAt_eq_zero_of_red Q s (getElem?_redPos s m), map_zero]
      obtain ⟨h1, he⟩ := List.getElem?_eq_some_iff.1 (getElem?_redPos s m)
      refine (Canon.StendhalAlgebra.x_red _ lam (l₁ := s.word.take (redPos s.kappa m))
        (l₂ := s.word.drop (redPos s.kappa m + 1)) ?_ (by simp; omega)).symm
      rw [toTriple_val, ← he, ← List.drop_eq_getElem_cons h1, List.take_append_drop]
  · rw [xAt_eq_zero Q s fun c hc => by have := blackPos_lt s.kappa c; omega, map_zero,
      Canon.StendhalAlgebra.x_out _ lam (by rw [size_add_eq hν]; omega), zero_mul]

/-- The image of a crossing at a position of a triple. -/
theorem toOther_tauAt (s : StendhalTriple lam ν) (a : ℕ) :
    toOther hQ lam hν (tauAt Q s a) =
      Canon.StendhalAlgebra.tau _ lam μ a * Canon.StendhalAlgebra.e _ lam (s.toTriple hν) :=
  tauAt_induction Q s a (P := fun y => toOther hQ lam hν y =
      Canon.StendhalAlgebra.tau _ lam μ a * Canon.StendhalAlgebra.e _ lam (s.toTriple hν))
    (fun c h hc => by rw [toOther_cross, hc]) (fun m t h hm => by rw [toOther_up, hm])
    (fun m r h hm => by rw [toOther_down, hm])
    fun h => by
      rcases h with h | ⟨h1, h2⟩
      · rw [map_zero, Canon.StendhalAlgebra.tau_out _ lam (by rw [size_add_eq hν]; exact h),
          zero_mul]
      · obtain ⟨l₁, l₂, hw, ha, -⟩ := exists_split_pair h1 h2
        rw [map_zero, Canon.StendhalAlgebra.tau_red _ lam (w := s.toTriple hν) hw ha]

/-- The maps compose to the identity of the other part of the library's algebra. -/
theorem toOther_comp_ofOther :
    (toOther hQ lam hν).comp (ofOther hQ lam hν) =
      AlgHom.id k (Canon.StendhalAlgebra hQ.toOther lam μ) := by
  refine Canon.StendhalAlgebra.algHom_ext (fun w => ?_) (fun a => ?_) (fun a => ?_)
  · simp only [AlgHom.comp_apply, ofOther_e, toOther_idem, AlgHom.id_apply]
    exact congrArg _ ((tripleEquiv (lam := lam) hν).apply_symm_apply w)
  · simp only [AlgHom.comp_apply, ofOther_x, AlgHom.id_apply, xPos, map_sum, toOther_xAt]
    rw [← Finset.mul_sum]
    rw [show ∑ s : StendhalTriple lam ν, Canon.StendhalAlgebra.e hQ.toOther lam (s.toTriple hν) =
        1 from ((tripleEquiv (lam := lam) hν).sum_comp
          (fun w => Canon.StendhalAlgebra.e hQ.toOther lam w)).trans
          (Canon.StendhalAlgebra.sum_e _ lam), mul_one]
  · simp only [AlgHom.comp_apply, ofOther_tau, AlgHom.id_apply, tauPos, map_sum, toOther_tauAt]
    rw [← Finset.mul_sum]
    rw [show ∑ s : StendhalTriple lam ν, Canon.StendhalAlgebra.e hQ.toOther lam (s.toTriple hν) =
        1 from ((tripleEquiv (lam := lam) hν).sum_comp
          (fun w => Canon.StendhalAlgebra.e hQ.toOther lam w)).trans
          (Canon.StendhalAlgebra.sum_e _ lam), mul_one]

variable (lam) in
/-- The algebras of Stendhal diagrams of the two parts of the library are isomorphic. -/
def otherEquiv : StendhalAlgebra Q lam ν ≃ₐ[k] Canon.StendhalAlgebra hQ.toOther lam μ :=
  AlgEquiv.ofAlgHom (toOther hQ lam hν) (ofOther hQ lam hν) (toOther_comp_ofOther hQ hν)
    (ofOther_comp_toOther hQ hν)

section Degree

/-- A dot at a position of a triple is homogeneous of the degree read off the word. -/
theorem xAt_mem_grading (s : StendhalTriple lam ν) (a : ℕ) :
    xAt Q s a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν
      (Canon.Stendhal.dotDegree C.toOther s.word a) := by
  by_cases h : ∃ c, blackPos s.kappa c = a
  · obtain ⟨c, rfl⟩ := h
    rw [xAt_blackPos Q s rfl, Canon.Stendhal.dotDegree, getElem?_blackPos]
    simp only [Canon.CartanDatum.dot_self, QuantumGroup.CartanDatum.toOther_d]
    exact dot_mem_grading Q lam _ _ c s
  · rw [xAt_eq_zero Q s fun c hc => h ⟨c, hc⟩]
    exact zero_mem _

/-- A crossing at a position of a triple is homogeneous of the degree read off the word. -/
theorem tauAt_mem_grading (s : StendhalTriple lam ν) (a : ℕ) :
    tauAt Q s a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν
      (Canon.Stendhal.crossingDegree C.toOther lam s.word a) :=
  tauAt_induction Q s a
    (P := fun y => y ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν
      (Canon.Stendhal.crossingDegree C.toOther lam s.word a))
    (fun c h hc => by
      rw [← hc, Canon.Stendhal.crossingDegree, ← h.blackPos_hi, getElem?_blackPos,
        getElem?_blackPos]
      exact cross_mem_grading Q lam _ _ c s h)
    (fun m t h hm => by
      rw [← hm, Canon.Stendhal.crossingDegree, ← h.blackPos_strand, getElem?_blackPos,
        getElem?_redPos]
      simp only [redCount_take_redPos, Canon.Stendhal.redValue, Fin.is_lt, dite_true]
      exact up_mem_grading Q lam _ _ h)
    (fun m r h hm => by
      have hr : Canon.Stendhal.redCount (s.word.take (redPos r.kappa m)) = m := by
        rw [redCount_take_word, show (Finset.univ.filter fun m' =>
          redPos s.kappa m' < redPos r.kappa m) = Finset.Iio m from ?_, Fin.card_Iio]
        ext m'
        have := blackPos_ne_redPos s.kappa h.strand m'
        rw [h.blackPos_strand_target] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        rw [← (redPos_strictMono s.kappa).lt_iff_lt, h.redPos_target]
        omega
      rw [← hm, Canon.Stendhal.crossingDegree]
      nth_rw 1 [← h.blackPos_strand_target]
      rw [getElem?_blackPos, ← h.redPos_target, getElem?_redPos, h.seq_eq]
      simp only [hr, Canon.Stendhal.redValue, Fin.is_lt, dite_true]
      exact down_mem_grading Q lam _ _ h)
    (fun _ => zero_mem _)

/-- The isomorphism preserves degrees. -/
theorem toOther_mem_degreePiece {n : ℤ} {y : StendhalAlgebra Q lam ν}
    (hy : y ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n) :
    toOther hQ lam hν y ∈ Canon.StendhalAlgebra.degreePiece hQ.toOther lam μ n := by
  refine map_mem_of_mem_grading Q lam _ _ (toOther hQ lam hν)
    (Canon.StendhalAlgebra.degreePiece hQ.toOther lam μ)
    SetLike.GradedOne.one_mem (fun _ _ _ _ h h' => SetLike.GradedMul.mul_mem h h') (fun g => ?_) hy
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show toOther hQ lam hν (idem Q lam s) ∈ _
    rw [toOther_idem]
    exact Submodule.subset_span (.e _)
  · show toOther hQ lam hν (dot Q lam a s) ∈ _
    rw [toOther_dot]
    have hd : genDegree C.pairing (fun i => (C.d i : ℤ)) lam (.inr (.inl (a, s))) =
        Canon.Stendhal.dotDegree C.toOther (s.toTriple hν).1 (blackPos s.kappa a) := by
      simp [genDegree, Canon.Stendhal.dotDegree, getElem?_blackPos]
    rw [hd]
    exact Submodule.subset_span (.x _ _)
  · show toOther hQ lam hν (cross Q lam a s h) ∈ _
    rw [toOther_cross]
    have hd : genDegree C.pairing (fun i => (C.d i : ℤ)) lam (.inr (.inr (.inl ⟨(a, s), h⟩))) =
        Canon.Stendhal.crossingDegree C.toOther lam (s.toTriple hν).1
          (blackPos s.kappa (lo a)) := by
      rw [toTriple_val, Canon.Stendhal.crossingDegree, ← Adjacent.blackPos_hi h,
        getElem?_blackPos, getElem?_blackPos]
      rfl
    rw [hd]
    exact Submodule.subset_span (.tau _ _)
  · show toOther hQ lam hν (up Q lam h) ∈ _
    rw [toOther_up]
    have hd : genDegree C.pairing (fun i => (C.d i : ℤ)) lam (ν := ν)
        (.inr (.inr (.inr (.inl ⟨(m, s, t), h⟩)))) =
        Canon.Stendhal.crossingDegree C.toOther lam (s.toTriple hν).1 (redPos s.kappa m) := by
      rw [toTriple_val, Canon.Stendhal.crossingDegree, ← Step.blackPos_strand h, getElem?_blackPos,
        getElem?_redPos]
      simp [genDegree, redCount_take_redPos, Canon.Stendhal.redValue]
    rw [hd]
    exact Submodule.subset_span (.tau _ _)
  · show toOther hQ lam hν (down Q lam h) ∈ _
    rw [toOther_down]
    have hd : genDegree C.pairing (fun i => (C.d i : ℤ)) lam (ν := ν)
        (.inr (.inr (.inr (.inr ⟨(m, s, t), h⟩)))) =
        Canon.Stendhal.crossingDegree C.toOther lam (t.toTriple hν).1 (redPos s.kappa m) := by
      obtain ⟨l₁, l₂, hw, hr, hl⟩ := Step.exists_split' hν h
      dsimp only at hw hr hl
      rw [Canon.Stendhal.crossingDegree, hw, hl]
      simp [genDegree, hr, Canon.Stendhal.redValue]
    rw [hd]
    exact Submodule.subset_span (.tau _ _)

/-- The inverse isomorphism preserves degrees. -/
theorem ofOther_mem_grading {n : ℤ} {y : Canon.StendhalAlgebra hQ.toOther lam μ}
    (hy : y ∈ Canon.StendhalAlgebra.degreePiece hQ.toOther lam μ n) :
    ofOther hQ lam hν y ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n := by
  suffices h : (Canon.StendhalAlgebra.degreePiece hQ.toOther lam μ n).map
      (ofOther hQ lam hν).toLinearMap ≤ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n from
    h ⟨y, hy, rfl⟩
  refine (Submodule.map_span_le (ofOther hQ lam hν).toLinearMap _ _).2 fun r hr => ?_
  clear hy
  induction hr with
  | e w =>
    show ofOther hQ lam hν (Canon.StendhalAlgebra.e _ lam w) ∈ _
    rw [ofOther_e]
    exact idem_mem_grading Q lam _ _ _
  | x a w =>
    show ofOther hQ lam hν
      (Canon.StendhalAlgebra.x _ lam μ a * Canon.StendhalAlgebra.e _ lam w) ∈ _
    rw [map_mul, ofOther_x, ofOther_e, xPos_mul_idem, ← word_tripleEquiv_symm (lam := lam) hν w]
    exact xAt_mem_grading _ _
  | tau a w =>
    show ofOther hQ lam hν
      (Canon.StendhalAlgebra.tau _ lam μ a * Canon.StendhalAlgebra.e _ lam w) ∈ _
    rw [map_mul, ofOther_tau, ofOther_e, tauPos_mul_idem, ← word_tripleEquiv_symm (lam := lam) hν w]
    exact tauAt_mem_grading _ _
  | mul _ _ h h' =>
    rw [AlgHom.toLinearMap_apply] at h h' ⊢
    rw [map_mul]
    exact mul_mem_grading Q lam _ _ h h'

end Degree

end StendhalAlgebra

namespace TensorProductAlgebra

/-- A triple is violated in both senses at once. -/
theorem isViolated_toTriple (s : StendhalTriple lam ν) :
    (s.toTriple hν).IsViolated ↔ s.IsViolated := by
  rw [isViolated_iff_word, Canon.Stendhal.Triple.IsViolated]
  constructor
  · rintro ⟨i, L, h⟩
    rw [toTriple_val] at h
    exact ⟨i, by rw [h]; rfl⟩
  · rintro ⟨i, h⟩
    obtain ⟨h0, he⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨i, s.word.drop 1, by rw [toTriple_val, ← he, ← List.drop_eq_getElem_cons h0]; rfl⟩

variable (lam) in
/-- The map from the tensor product algebra of this library to that of the other one. -/
def toOther : TensorProductAlgebra Q lam ν →ₐ[k] Canon.TensorProductAlgebra hQ.toOther lam μ :=
  lift Q lam ((Canon.TensorProductAlgebra.ofStendhal _ lam μ).comp
    (StendhalAlgebra.toOther hQ lam hν)) fun s hs => by
    rw [AlgHom.comp_apply, StendhalAlgebra.toOther_idem]
    exact Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ lam
      ((isViolated_toTriple hν s).2 hs)

variable (lam) in
/-- The map from the tensor product algebra of the other part of the library. -/
def ofOther : Canon.TensorProductAlgebra hQ.toOther lam μ →ₐ[k] TensorProductAlgebra Q lam ν :=
  Canon.TensorProductAlgebra.descend ((mk Q lam).comp (StendhalAlgebra.ofOther hQ lam hν))
    fun w hw => by
      rw [AlgHom.comp_apply, StendhalAlgebra.ofOther_e, mk_idem]
      refine idem_eq_zero_of_isViolated Q lam ((isViolated_toTriple hν _).1 ?_)
      rwa [← tripleEquiv_apply, Equiv.apply_symm_apply]

/-- The map on a class of a diagram. -/
@[simp]
theorem toOther_mk (y : StendhalAlgebra Q lam ν) :
    toOther hQ lam hν (mk Q lam y) =
      Canon.TensorProductAlgebra.ofStendhal _ lam μ (StendhalAlgebra.toOther hQ lam hν y) :=
  lift_mk _ _ _ _ y

/-- The inverse map on a class of a diagram. -/
@[simp]
theorem ofOther_ofStendhal (y : Canon.StendhalAlgebra hQ.toOther lam μ) :
    ofOther hQ lam hν (Canon.TensorProductAlgebra.ofStendhal _ lam μ y) =
      mk Q lam (StendhalAlgebra.ofOther hQ lam hν y) :=
  Canon.TensorProductAlgebra.descend_ofStendhal _ _ y

variable (lam) in
/-- Webster's tensor product algebras of the two parts of the library are isomorphic. -/
def otherEquiv :
    TensorProductAlgebra Q lam ν ≃ₐ[k] Canon.TensorProductAlgebra hQ.toOther lam μ :=
  AlgEquiv.ofAlgHom (toOther hQ lam hν) (ofOther hQ lam hν)
    (AlgHom.ext fun z => by
      obtain ⟨y, rfl⟩ := Canon.TensorProductAlgebra.ofStendhal_surjective hQ.toOther lam z
      simp only [AlgHom.comp_apply, ofOther_ofStendhal, toOther_mk, AlgHom.id_apply]
      exact congrArg _ (DFunLike.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ hν) y))
    (AlgHom.ext fun z => by
      obtain ⟨y, rfl⟩ := mk_surjective Q lam z
      simp only [AlgHom.comp_apply, ofOther_ofStendhal, toOther_mk, AlgHom.id_apply]
      exact congrArg _ (DFunLike.congr_fun (StendhalAlgebra.ofOther_comp_toOther hQ hν) y))

/-- The isomorphism on an idempotent. -/
@[simp]
theorem otherEquiv_idem (s : StendhalTriple lam ν) :
    otherEquiv hQ lam hν (idem Q lam s) =
      Canon.TensorProductAlgebra.e hQ.toOther lam (s.toTriple hν) := by
  show toOther hQ lam hν (idem Q lam s) = _
  rw [← mk_idem, toOther_mk, StendhalAlgebra.toOther_idem]
  rfl

/-- The isomorphism preserves degrees. -/
theorem otherEquiv_mem_degreePiece {n : ℤ} {z : TensorProductAlgebra Q lam ν}
    (hz : z ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n) :
    otherEquiv hQ lam hν z ∈ Canon.TensorProductAlgebra.degreePiece hQ.toOther lam μ n := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨_, StendhalAlgebra.toOther_mem_degreePiece hQ hν hy, (toOther_mk hQ hν y).symm⟩

/-- The inverse isomorphism preserves degrees. -/
theorem otherEquiv_symm_mem_grading {n : ℤ} {z : Canon.TensorProductAlgebra hQ.toOther lam μ}
    (hz : z ∈ Canon.TensorProductAlgebra.degreePiece hQ.toOther lam μ n) :
    (otherEquiv hQ lam hν).symm z ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨_, StendhalAlgebra.ofOther_mem_grading hQ hν hy, (ofOther_ofStendhal hQ hν y).symm⟩

end TensorProductAlgebra

end KLR

end
