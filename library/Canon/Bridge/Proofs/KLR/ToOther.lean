/-
The KLR algebras of the two parts of the library are isomorphic.
-/
import Canon.Bridge.Proofs.KLR.Parameters
import Canon.Lemmas.KacMoody.HalfKLR
import Canon.Lemmas.KLR.Spanning
import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading

/-!
# The KLR algebras of the two parts of the library

For parameter polynomials `Q` of a Cartan datum and a multiset `ν`, given as `μ : I →₀ ℕ`, the
algebra `R(ν)` of this library is the KLR algebra of the other part of the library with the parameters `Q`:
a dot or crossing at given strands of a sequence is the dot or crossing at the same positions,
times the idempotent of the sequence.

## Main definitions

* `KLRAlgebra.seqEquivOther`: a sequence of content `ν` as a list.
* `KLRAlgebra.otherEquiv`: the isomorphism of algebras.

## Main statements

* `KLRAlgebra.otherEquiv_idem`, `KLRAlgebra.otherEquiv_dot`, `KLRAlgebra.otherEquiv_cross`:
  the images of the generators.
* `KLRAlgebra.otherEquiv_mem_degreePiece`: the degrees agree.
-/

noncomputable section

universe u v

open Finset

namespace KLRAlgebra

section Eval

variable {k : Type v} [CommRing k] {A : Type*} [Semiring A] [Algebra k A] {e x y z : A}

/-- A polynomial with `e` in the place of `1` is the polynomial times `e`, if `e` commutes with the
arguments. -/
theorem evalTwo_eq_evalPair_mul (p : MvPolynomial (Fin 2) k) (hx : Commute e x)
    (hy : Commute e y) : evalTwo p e x y = Canon.KLR.evalPair p x y * e := by
  rw [evalTwo, Canon.KLR.evalPair, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, mul_assoc e, ((hx.pow_right _).mul_right (hy.pow_right _)).eq]

/-- A divided difference with `e` in the place of `1` is the divided difference times `e`, if `e`
commutes with the arguments. -/
theorem divDiff_eq_dividedDiff_mul (p : MvPolynomial (Fin 2) k) (hx : Commute e x)
    (hy : Commute e y) (hz : Commute e z) :
    divDiff p e x y z = Canon.KLR.dividedDiff p x y z * e := by
  rw [divDiff, Canon.KLR.dividedDiff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc e, mul_assoc e,
    (((hx.pow_right _).mul_right (hz.pow_right _)).mul_right (hy.pow_right _)).eq]

end Eval

variable {I : Type u} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

include hν in
/-- The numbers of strands agree. -/
theorem size_eq_card : Canon.KLR.size μ = Multiset.card ν := by
  rw [Canon.KLR.size, hν]

/-- A sequence of content `ν` as a list with the multiplicities `μ`. -/
def seqEquivOther : Seq ν ≃ Canon.KLR.Seq μ where
  toFun i := ⟨List.ofFn i.1, i.coe_ofFn.trans hν.symm⟩
  invFun s := Seq.ofWord s.1 (s.2.trans hν)
  left_inv i := Seq.ofWord_ofFn i
  right_inv s := Canon.KLR.Seq.ext <| List.ext_getElem
    (by rw [List.length_ofFn, card_of_word (s.2.trans hν)]) fun n h₁ h₂ => by
      rw [List.getElem_ofFn]; rfl

/-- The letter in a position of a sequence, read in the list. -/
theorem Seq.ofFn_getElem? (i : Seq ν) (b : Fin (Multiset.card ν)) :
    (List.ofFn i.1)[b.1]? = some (i b) := by
  rw [List.getElem?_ofFn, dif_pos b.2]

/-- A sequence split at two neighbouring strands. -/
theorem Seq.exists_split_pair (i : Seq ν) (a : Fin (Multiset.card ν - 1)) :
    ∃ l₁ l₂, List.ofFn i.1 = l₁ ++ i (lo a) :: i (hi a) :: l₂ ∧ a.1 = l₁.length := by
  have ha : a.1 + 1 < (List.ofFn i.1).length := by rw [List.length_ofFn]; omega
  refine ⟨(List.ofFn i.1).take a, (List.ofFn i.1).drop (a + 2), ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop a.1 (List.ofFn i.1),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons ha]
  simp only [List.getElem_ofFn]
  rfl

/-- A sequence split at three neighbouring strands. -/
theorem Seq.exists_split_three (i : Seq ν) {a b : Fin (Multiset.card ν - 1)}
    (hab : b.1 = a.1 + 1) :
    ∃ l₁ l₂, List.ofFn i.1 = l₁ ++ i (lo a) :: i (hi a) :: i (hi b) :: l₂ ∧
      a.1 = l₁.length := by
  obtain ⟨l₁, l₂, h, hl⟩ := i.exists_split_pair a
  have hb := i.ofFn_getElem? (hi b)
  rw [h, hi_val, hab, hl, List.getElem?_append_right (by omega),
    show l₁.length + 1 + 1 - l₁.length = 2 by omega] at hb
  cases l₂ with
  | nil => simp at hb
  | cons x l₂ =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
    exact ⟨l₁, l₂, hb ▸ h, hl⟩

/-- Exchanging neighbouring strands exchanges the entries of the list. -/
theorem seqEquivOther_swap (i : Seq ν) (a : Fin (Multiset.card ν - 1)) :
    seqEquivOther hν (i.swap a) = (seqEquivOther hν i).swap a := by
  obtain ⟨l₁, l₂, h, hl⟩ := i.exists_split_pair a
  have hs : ((seqEquivOther hν i).swap a).1 = l₁ ++ i (hi a) :: i (lo a) :: l₂ :=
    Canon.KLR.Seq.swap_val_append h hl
  have hc := ((seqEquivOther hν i).swap a).2.trans hν
  rw [hs] at hc
  have hi' := Seq.ofWord_swap i.coe_ofFn hc h.symm rfl a hl
  rw [Seq.ofWord_ofFn] at hi'
  refine (seqEquivOther hν).eq_symm_apply.1 (hi'.trans ?_)
  exact Subtype.ext (funext fun b => List.getElem_of_eq hs.symm _)

variable {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLR.IsParameterPolynomials C Q)

open Canon.KLR (e x)

/-- The idempotents of the other part of the library, indexed by the sequences of this one, add up to one. -/
theorem sum_e_seqEquivOther :
    ∑ i : Seq ν, e hQ.toOther (seqEquivOther hν i) = 1 :=
  ((seqEquivOther hν).sum_comp fun s => e hQ.toOther s).trans (Canon.KLR.sum_e _)

/-- The values of the generators in the other part of the library respect the relations. -/
theorem otherGen_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (fun i : Seq ν => e hQ.toOther (seqEquivOther hν i))
        (fun a => x hQ.toOther μ a.1) (fun a => Canon.KLR.tau hQ.toOther μ a.1)) p =
      FreeAlgebra.lift k (genMap (fun i : Seq ν => e hQ.toOther (seqEquivOther hν i))
        (fun a => x hQ.toOther μ a.1) (fun a => Canon.KLR.tau hQ.toOther μ a.1)) q := by
  have hc : ∀ (a : ℕ) (i : Seq ν),
      Commute (e hQ.toOther (seqEquivOther hν i)) (x hQ.toOther μ a) :=
    fun a i => (Canon.KLR.x_mul_e _ a _).symm
  simpa only [mul_one] using genMap_rel Q (A := Canon.KLR.KLRAlgebra hQ.toOther μ)
    (fun i => e hQ.toOther (seqEquivOther hν i))
    (fun a => x hQ.toOther μ a.1) (fun a => Canon.KLR.tau hQ.toOther μ a.1) 1
    (fun i => Canon.KLR.e_mul_self _ _)
    (fun i j hij => Canon.KLR.e_mul_of_ne _ ((seqEquivOther hν).injective.ne hij))
    (sum_e_seqEquivOther hν hQ)
    (fun a i => Canon.KLR.x_mul_e _ _ _)
    (fun a i => by rw [seqEquivOther_swap, Canon.KLR.tau_mul_e])
    (fun a b i => by rw [Canon.KLR.x_mul_x])
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      rw [Canon.KLR.tau_sq _ (s := seqEquivOther hν i) hs hl, h, hQ.toOther.Q_self,
        Canon.KLR.evalPair_zero, zero_mul])
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      rw [Canon.KLR.tau_sq _ (s := seqEquivOther hν i) hs hl, lo_val, hi_val,
        evalTwo_eq_evalPair_mul _ (hc _ _) (hc _ _)]
      rfl)
    (fun a b i h => by rw [Canon.KLR.tau_mul_tau _ h])
    (fun a b i h1 h2 => by
      rw [Canon.KLR.tau_mul_x _ (a := a.1) (b := b.1) (fun h => h1 (Fin.ext h))
        fun h => h2 (Fin.ext h)])
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      have := Canon.KLR.tau_mul_x_left hQ.toOther (s := seqEquivOther hν i) hs hl
      rwa [if_neg h, sub_mul, sub_eq_zero] at this)
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      have := Canon.KLR.x_mul_tau_left hQ.toOther (s := seqEquivOther hν i) hs hl
      rw [if_neg h, sub_mul, sub_eq_zero] at this
      exact this.symm)
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      have := Canon.KLR.tau_mul_x_left hQ.toOther (s := seqEquivOther hν i) hs hl
      rwa [if_pos h, sub_mul, sub_eq_iff_eq_add'] at this)
    (fun a i h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_pair a
      have := Canon.KLR.x_mul_tau_left hQ.toOther (s := seqEquivOther hν i) hs hl
      rw [if_pos h, sub_mul, sub_eq_iff_eq_add'] at this
      exact this.symm)
    (fun a b i hab h => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_three hab
      have := Canon.KLR.braid hQ.toOther (s := seqEquivOther hν i) hs hl
      rw [hab]
      by_cases h1 : i (lo a) = i (hi b)
      · have h2 : i (lo a) = i (hi a) := by_contra fun h2 => h ⟨h1, h2⟩
        rw [if_pos h1, ← h2, hQ.toOther.Q_self, Canon.KLR.dividedDiff_zero, zero_mul, sub_mul,
          sub_eq_zero] at this
        exact this
      · rwa [if_neg h1, sub_mul, sub_eq_zero] at this)
    (fun a b i hab h1 h2 => by
      obtain ⟨l₁, l₂, hs, hl⟩ := i.exists_split_three hab
      have := Canon.KLR.braid hQ.toOther (s := seqEquivOther hν i) hs hl
      rw [if_pos h1, sub_mul, sub_eq_iff_eq_add'] at this
      rw [lo_val, hi_val, hi_val, hab, divDiff_eq_dividedDiff_mul _ (hc _ _) (hc _ _) (hc _ _)]
      exact this)
    h

/-- The map from the KLR algebra of this library to that of the other one. -/
def toOther : KLRAlgebra Q ν →ₐ[k] Canon.KLR.KLRAlgebra hQ.toOther μ :=
  lift Q _ (otherGen_rel hν hQ)

/-- A dot in the position `a`, and zero if there is no strand there. -/
def xNat (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I) (a : ℕ) : KLRAlgebra Q ν :=
  if h : a < Multiset.card ν then dotSum Q ⟨a, h⟩ else 0

/-- A dot on the left strand of a pair. -/
theorem xNat_lo (a : Fin (Multiset.card ν - 1)) : xNat Q ν a.1 = dotSum Q (lo a) :=
  dif_pos (lo a).2

/-- A dot on the right strand of a pair. -/
theorem xNat_hi (a : Fin (Multiset.card ν - 1)) : xNat Q ν (a.1 + 1) = dotSum Q (hi a) :=
  dif_pos (hi a).2

/-- The dots commute with the idempotents. -/
theorem xNat_mul_idem_comm (a : ℕ) (i : Seq ν) :
    xNat Q ν a * idem Q i = idem Q i * xNat Q ν a := by
  rw [xNat]
  split_ifs with h
  · exact dotSum_mul_idem_comm Q _ i
  · rw [zero_mul, mul_zero]

/-- The values of the generators of the other part of the library. -/
def ofOtherGen : Canon.KLR.Gen μ → KLRAlgebra Q ν
  | .e s => idem Q ((seqEquivOther hν).symm s)
  | .x a => xNat Q ν a
  | .tau a => tau Q ν a

include hν in
/-- Two colours at the given positions of a sequence of the other part of the library. -/
theorem exists_pos_pair {s : Canon.KLR.Seq μ} {l₁ l₂ : List I} {i j : I}
    (hs : s.1 = l₁ ++ i :: j :: l₂) :
    ∃ a : Fin (Multiset.card ν - 1), a.1 = l₁.length ∧
      (seqEquivOther hν).symm s (lo a) = i ∧ (seqEquivOther hν).symm s (hi a) = j := by
  have hc : ((l₁ ++ i :: j :: l₂ : List I) : Multiset I) = ν := hs ▸ s.2.trans hν
  refine ⟨⟨l₁.length, length_lt_card_sub_one hc⟩, rfl, ?_, ?_⟩
  · exact Seq.ofWord_apply (s.2.trans hν) (u := l₁) hs.symm _ rfl
  · exact Seq.ofWord_apply (s.2.trans hν) (u := l₁ ++ [i]) (v := l₂) (by simp [hs]) _ (by simp)

/-- The values of the generators of the other part of the library respect the relations. -/
theorem ofOtherGen_rel ⦃p q : FreeAlgebra k (Canon.KLR.Gen μ)⦄
    (h : Canon.KLR.Rel hQ.toOther μ p q) :
    FreeAlgebra.lift k (ofOtherGen (Q := Q) hν) p =
      FreeAlgebra.lift k (ofOtherGen (Q := Q) hν) q := by
  have hc : ∀ (a : ℕ) (i : Seq ν), Commute (idem Q i) (xNat Q ν a) :=
    fun a i => (xNat_mul_idem_comm a i).symm
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    split_ifs with hst
    · rw [hst, idem_mul_idem]
    · rw [idem_mul_idem_of_ne Q ((seqEquivOther hν).symm.injective.ne hst)]
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact ((seqEquivOther hν).symm.sum_comp fun i => idem Q i).trans (sum_idem Q)
  | x_out a h =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact dif_neg (by rw [← size_eq_card hν]; omega)
  | tau_out a h =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact tau_of_not_lt Q (by rw [← size_eq_card hν]; omega)
  | x_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact xNat_mul_idem_comm _ _
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    by_cases ha : a < Multiset.card ν - 1
    · rw [tau_of_lt Q ha, crossSum_mul_idem_comm]
      have hsw : ((seqEquivOther hν).symm s).swap ⟨a, ha⟩ =
          (seqEquivOther hν).symm (s.swap a) :=
        (Equiv.eq_symm_apply _).2 (by rw [seqEquivOther_swap, Equiv.apply_symm_apply])
      rw [hsw]
    · rw [tau_of_not_lt Q ha, zero_mul, mul_zero]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen, xNat]
    split_ifs with ha hb
    · exact dotSum_comm Q _ _
    all_goals simp
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    exact tau_comm_far Q h
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofOtherGen]
    by_cases ha : a < Multiset.card ν - 1
    · rw [tau_of_lt Q ha, xNat]
      split_ifs with hb
      · exact crossSum_mul_dotSum_far Q (fun e => h (congrArg Fin.val e))
          fun e => h' (congrArg Fin.val e)
      · rw [mul_zero, zero_mul]
    · rw [tau_of_not_lt Q ha, zero_mul, mul_zero]
  | tau_mul_x_left s l₁ l₂ i j hs =>
    obtain ⟨a, ha, rfl, rfl⟩ := exists_pos_pair hν hs
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen, ← ha,
      tau_of_lt Q a.2, xNat_lo, xNat_hi, sub_mul]
    split_ifs with hij
    · exact sub_eq_iff_eq_add'.2 (crossSum_mul_dotSum_lo_of_eq Q hij)
    · exact sub_eq_zero.2 (crossSum_mul_dotSum_lo_of_ne Q hij)
  | x_mul_tau_left s l₁ l₂ i j hs =>
    obtain ⟨a, ha, rfl, rfl⟩ := exists_pos_pair hν hs
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ofOtherGen, ← ha,
      tau_of_lt Q a.2, xNat_lo, xNat_hi, sub_mul]
    split_ifs with hij
    · exact sub_eq_iff_eq_add'.2 (crossSum_mul_dotSum_hi_of_eq Q hij).symm
    · exact sub_eq_zero.2 (crossSum_mul_dotSum_hi_of_ne Q hij).symm
  | tau_sq s l₁ l₂ i j hs =>
    obtain ⟨a, ha, rfl, rfl⟩ := exists_pos_pair hν hs
    simp only [map_mul, Canon.KLR.map_evalPair, FreeAlgebra.lift_ι_apply, ofOtherGen, ← ha,
      tau_of_lt Q a.2, KLR.IsParameterPolynomials.toOther_Q]
    rw [← evalTwo_eq_evalPair_mul _ (hc _ _) (hc _ _), xNat_lo, xNat_hi]
    by_cases hij : (seqEquivOther hν).symm s (lo a) = (seqEquivOther hν).symm s (hi a)
    · rw [crossSum_sq_mul_idem_of_eq Q hij, hij, hQ.diag, evalTwo_zero]
    · exact crossSum_sq_mul_idem_of_ne Q hij
  | braid s l₁ l₂ i j l hs =>
    obtain ⟨a, ha, rfl, rfl⟩ := exists_pos_pair hν hs
    obtain ⟨b, hb, -, rfl⟩ := exists_pos_pair hν (hs.trans (List.append_cons l₁ _ _))
    have hab : b.1 = a.1 + 1 := by rw [hb, ha, List.length_append, List.length_singleton]
    have hx2 : xNat Q ν (a.1 + 2) = dotSum Q (hi b) :=
      (congrArg (xNat Q ν) (by rw [hab])).trans (xNat_hi b)
    have hx1 : xNat Q ν b.1 = dotSum Q (hi a) := (congrArg _ hab).trans (xNat_hi a)
    simp only [map_mul, map_sub, apply_ite, map_zero, Canon.KLR.map_dividedDiff,
      FreeAlgebra.lift_ι_apply, ofOtherGen, ← ha, ← hab, tau_of_lt Q a.2, tau_of_lt Q b.2,
      sub_mul, KLR.IsParameterPolynomials.toOther_Q]
    rw [← divDiff_eq_dividedDiff_mul _ (hc _ _) (hc _ _) (hc _ _), xNat_lo, hx1, hx2]
    split_ifs with hil
    · by_cases hij : (seqEquivOther hν).symm s (lo a) = (seqEquivOther hν).symm s (hi a)
      · rw [← hij, hQ.diag, sub_eq_iff_eq_add',
          crossSum_braid Q _ hab fun h => h.2 hij]
        simp [divDiff]
      · exact sub_eq_iff_eq_add'.2 (crossSum_braid_of_eq Q hab hil hij)
    · exact sub_eq_zero.2 (crossSum_braid Q _ hab fun h => hil h.1)

/-- The map from the KLR algebra of the other part of the library to that of this one. -/
def ofOther : Canon.KLR.KLRAlgebra hQ.toOther μ →ₐ[k] KLRAlgebra Q ν :=
  Canon.KLR.lift (ofOtherGen hν) (ofOtherGen_rel hν hQ)

/-- The value of an idempotent of this library. -/
@[simp]
theorem toOther_idem (i : Seq ν) :
    toOther hν hQ (idem Q i) = e hQ.toOther (seqEquivOther hν i) :=
  lift_idem Q _ _ i

/-- The value of a dot of this library. -/
@[simp]
theorem toOther_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    toOther hν hQ (dot Q a i) = x hQ.toOther μ a.1 * e hQ.toOther (seqEquivOther hν i) :=
  lift_dot Q _ _ a i

/-- The value of a crossing of this library. -/
@[simp]
theorem toOther_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    toOther hν hQ (cross Q a i) =
      Canon.KLR.tau hQ.toOther μ a.1 * e hQ.toOther (seqEquivOther hν i) :=
  lift_cross Q _ _ a i

/-- The value of an idempotent of the other part of the library. -/
@[simp]
theorem ofOther_e (s : Canon.KLR.Seq μ) :
    ofOther hν hQ (e hQ.toOther s) = idem Q ((seqEquivOther hν).symm s) :=
  Canon.KLR.lift_mk _ _ _

/-- The value of a dot of the other part of the library. -/
@[simp]
theorem ofOther_x (a : ℕ) : ofOther hν hQ (x hQ.toOther μ a) = xNat Q ν a :=
  Canon.KLR.lift_mk _ _ _

/-- The value of a crossing of the other part of the library. -/
@[simp]
theorem ofOther_tau (a : ℕ) :
    ofOther hν hQ (Canon.KLR.tau hQ.toOther μ a) = KLRAlgebra.tau Q ν a :=
  Canon.KLR.lift_mk _ _ _

/-- The value of the sum of the dots on a strand. -/
theorem toOther_dotSum (a : Fin (Multiset.card ν)) :
    toOther hν hQ (dotSum Q a) = x hQ.toOther μ a.1 := by
  rw [dotSum, map_sum]
  simp only [toOther_dot, ← Finset.mul_sum, sum_e_seqEquivOther, mul_one]

/-- The value of the sum of the crossings of two neighbouring strands. -/
theorem toOther_crossSum (a : Fin (Multiset.card ν - 1)) :
    toOther hν hQ (crossSum Q a) = Canon.KLR.tau hQ.toOther μ a.1 := by
  rw [crossSum, map_sum]
  simp only [toOther_cross, ← Finset.mul_sum, sum_e_seqEquivOther, mul_one]

/-- Going to this library and back changes nothing. -/
theorem toOther_comp_ofOther :
    (toOther hν hQ).comp (ofOther hν hQ) = AlgHom.id k (Canon.KLR.KLRAlgebra hQ.toOther μ) := by
  refine Canon.KLR.algHom_ext (fun s => ?_) (fun a => ?_) fun a => ?_
  · simp
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ofOther_x, xNat]
    split_ifs with h
    · exact toOther_dotSum hν hQ _
    · rw [map_zero, Canon.KLR.x_out _ (by rw [size_eq_card hν]; omega)]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ofOther_tau]
    by_cases h : a < Multiset.card ν - 1
    · rw [tau_of_lt Q h, toOther_crossSum]
    · rw [tau_of_not_lt Q h, map_zero, Canon.KLR.tau_out _ (by rw [size_eq_card hν]; omega)]

/-- Going to the other part of the library and back changes nothing. -/
theorem ofOther_comp_toOther :
    (ofOther hν hQ).comp (toOther hν hQ) = AlgHom.id k (KLRAlgebra Q ν) := by
  refine hom_ext Q (fun i => ?_) (fun a i => ?_) fun a i => ?_
  · simp
  · simp [xNat, a.2]
  · simp [tau_of_lt Q a.2]

/-- **The KLR algebras of the two parts of the library are isomorphic.** -/
def otherEquiv : KLRAlgebra Q ν ≃ₐ[k] Canon.KLR.KLRAlgebra hQ.toOther μ :=
  AlgEquiv.ofAlgHom (toOther hν hQ) (ofOther hν hQ) (toOther_comp_ofOther hν hQ)
    (ofOther_comp_toOther hν hQ)

/-- The image of an idempotent. -/
theorem otherEquiv_idem (i : Seq ν) :
    otherEquiv hν hQ (idem Q i) = e hQ.toOther (seqEquivOther hν i) :=
  toOther_idem hν hQ i

/-- The image of a dot. -/
theorem otherEquiv_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    otherEquiv hν hQ (dot Q a i) = x hQ.toOther μ a.1 * e hQ.toOther (seqEquivOther hν i) :=
  toOther_dot hν hQ a i

/-- The image of a crossing. -/
theorem otherEquiv_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    otherEquiv hν hQ (cross Q a i) =
      Canon.KLR.tau hQ.toOther μ a.1 * e hQ.toOther (seqEquivOther hν i) :=
  toOther_cross hν hQ a i

open Canon.KLR (degreePiece)

/-- The degree of a dot is the one of the other part of the library. -/
theorem dotDegree_ofFn (a : Fin (Multiset.card ν)) (i : Seq ν) :
    Canon.KLR.dotDegree C.toOther (List.ofFn i.1) a.1 = C.pairing (i a) (i a) := by
  simp [Canon.KLR.dotDegree, Canon.CartanDatum.dot, QuantumGroup.CartanDatum.pairing]

/-- The degree of a crossing is the one of the other part of the library. -/
theorem crossingDegree_ofFn (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    Canon.KLR.crossingDegree C.toOther (List.ofFn i.1) a.1 =
      -C.pairing (i (lo a)) (i (hi a)) := by
  have h1 := i.ofFn_getElem? (lo a)
  have h2 := i.ofFn_getElem? (hi a)
  rw [lo_val] at h1
  rw [hi_val] at h2
  simp [Canon.KLR.crossingDegree, h1, h2, Canon.CartanDatum.dot,
    QuantumGroup.CartanDatum.pairing]

/-- The image of a generator has the degree of the generator. -/
theorem otherEquiv_gen_mem_degreePiece (g : Gen ν) :
    otherEquiv hν hQ (mk Q (FreeAlgebra.ι k g)) ∈
      degreePiece hQ.toOther μ (genDegree C.pairing g) := by
  rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
  · exact (otherEquiv_idem hν hQ i).symm ▸ Canon.KLR.e_mem_degreePiece _ _
  · change otherEquiv hν hQ (dot Q a i) ∈ degreePiece _ _ (C.pairing (i a) (i a))
    rw [otherEquiv_dot, ← dotDegree_ofFn]
    exact Canon.KLR.x_mul_e_mem_degreePiece _ _ (seqEquivOther hν i)
  · change otherEquiv hν hQ (cross Q a i) ∈ degreePiece _ _ (-C.pairing (i (lo a)) (i (hi a)))
    rw [otherEquiv_cross, ← crossingDegree_ofFn]
    exact Canon.KLR.tau_mul_e_mem_degreePiece _ _ (seqEquivOther hν i)

/-- The isomorphism keeps the degree. -/
theorem otherEquiv_mem_degreePiece {n : ℤ} {r : KLRAlgebra Q ν}
    (hr : r ∈ grading C.pairing Q ν n) : otherEquiv hν hQ r ∈ degreePiece hQ.toOther μ n := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨l, rfl, rfl⟩ := hr
    rw [map_list_prod, List.map_map]
    exact SetLike.list_prod_map_mem_graded l _ _ fun g _ =>
      otherEquiv_gen_mem_degreePiece hν hQ g
  | zero => rw [map_zero]; exact zero_mem _
  | add r s _ _ hr hs => rw [map_add]; exact add_mem hr hs
  | smul c r _ hr => rw [map_smul]; exact Submodule.smul_mem _ c hr

/-- The algebra is the sum of its homogeneous parts. -/
theorem iSup_grading_eq_top (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (ν : Multiset I) : ⨆ n, grading c Q ν n = ⊤ := by
  rw [eq_top_iff]
  rintro r -
  obtain ⟨p, rfl⟩ := mk_surjective Q r
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 (one_mem_grading c Q ν))
  | grade1 g => exact Submodule.mem_iSup_of_mem _ (mem_grading_gen c Q ν g)
  | mul a b ha hb =>
    rw [map_mul]
    refine Submodule.iSup_induction _ (motive := (· * mk Q b ∈ ⨆ n, grading c Q ν n)) ha
      (fun m y hy => ?_) (by simp) fun y z hy hz => by simpa [add_mul] using add_mem hy hz
    refine Submodule.iSup_induction _ (motive := (y * · ∈ ⨆ n, grading c Q ν n)) hb
      (fun n z hz => Submodule.mem_iSup_of_mem _ (mul_mem_grading c Q ν hy hz)) (by simp)
      fun z w hz hw => by simpa [mul_add] using add_mem hz hw
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end KLRAlgebra
