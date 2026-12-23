import Canon.Lemmas.ComplementaryLemmas.NilHecke.SignedStaircase
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke

/-!
# Neighbouring strands of one colour in a quiver Hecke algebra

Let `ν` be a sequence of colours. On neighbouring strands of one colour `s` with `Q_ss = 0`, the
dots and the crossings of the quiver Hecke algebra `H_n(Q)` satisfy the relations of a nil affine
Hecke algebra with the unit `1_ν`. So these strands carry its idempotent
(`ComplementaryLemmas.isIdempotentElem_colourBlock`). The dots and crossings of two such sets of strands
commute if there is a strand between the two sets (`ComplementaryLemmas.commute_blockLetter`).
-/

noncomputable section

open Equiv QuiverHecke

namespace ComplementaryLemmas

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ} {Q : Matrix I I (MvPolynomial (Fin 2) k)}

/-- A relation between words in the generators holds between their classes in `H_n(Q)` with a
unit. -/
theorem hull_eq_of_rel {a b : FreeAlgebra k (Gen I n)} (h : Rel Q a b) :
    RingQuot.mkAlgHom k (fun a b => Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra k (Gen I n))) ∧ b = 0) a =
      RingQuot.mkAlgHom k _ b :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

variable (Q) in
/-- `1_ν` is an idempotent. -/
theorem isIdempotentElem_idem (ν : Fin n → I) : IsIdempotentElem (Hull.gen Q n ∅ (.idem ν)) := by
  have h := hull_eq_of_rel (Q := Q) (Rel.idem ν ν)
  rw [if_pos rfl, map_mul] at h
  exact h

variable (Q) in
/-- `1_ν x_{a,ν} = x_{a,ν} = x_{a,ν} 1_ν`. -/
theorem idem_mul_dot (ν : Fin n → I) (a : Fin n) :
    Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.dot a ν) = Hull.gen Q n ∅ (.dot a ν) ∧
      Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.idem ν) = Hull.gen Q n ∅ (.dot a ν) := by
  have h : Hull.gen Q n ∅ (.dot a ν) = Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.dot a ν) *
      Hull.gen Q n ∅ (.idem ν) := by
    have h := hull_eq_of_rel (Q := Q) (Rel.dot a ν)
    simp only [map_mul] at h
    exact h
  have he := (isIdempotentElem_idem Q ν).eq
  constructor
  · rw [h, ← mul_assoc, ← mul_assoc, he]
  · rw [h, mul_assoc, he]

/-- Exchanging two strands of one colour does not change the sequence of colours. -/
theorem comp_sw_eq {ν : Fin n → I} {j : Fin (n - 1)} (h : ν (lft j) = ν (rgt j)) :
    ν ∘ ⇑(sw j) = ν := by
  funext a
  rw [Function.comp_apply, sw, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

variable (Q) in
/-- `1_ν τ_{j,ν} = τ_{j,ν} = τ_{j,ν} 1_ν` for a crossing of two strands of one colour. -/
theorem idem_mul_cross {ν : Fin n → I} {j : Fin (n - 1)} (hj : ν (lft j) = ν (rgt j)) :
    Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.cross j ν) = Hull.gen Q n ∅ (.cross j ν) ∧
      Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.idem ν) = Hull.gen Q n ∅ (.cross j ν) := by
  have h : Hull.gen Q n ∅ (.cross j ν) = Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.cross j ν) *
      Hull.gen Q n ∅ (.idem ν) := by
    have h := hull_eq_of_rel (Q := Q) (Rel.cross j ν)
    simp only [map_mul] at h
    rw [comp_sw_eq hj] at h
    exact h
  have he := (isIdempotentElem_idem Q ν).eq
  constructor
  · rw [h, ← mul_assoc, ← mul_assoc, he]
  · rw [h, mul_assoc, he]

variable (Q) in
/-- Dots at one sequence of colours commute. -/
theorem dot_mul_dot (ν : Fin n → I) (a b : Fin n) :
    Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.dot b ν) =
      Hull.gen Q n ∅ (.dot b ν) * Hull.gen Q n ∅ (.dot a ν) := by
  have h := hull_eq_of_rel (Q := Q) (Rel.dot_comm a b ν)
  simp only [map_mul] at h
  exact h

/-- Distant crossings of strands of one colour commute. -/
theorem cross_mul_cross {ν : Fin n → I} {i j : Fin (n - 1)} (hi : ν (lft i) = ν (rgt i))
    (hj : ν (lft j) = ν (rgt j)) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.cross j ν) =
      Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.cross i ν) := by
  have h := hull_eq_of_rel (Q := Q) (Rel.far i j ν hij)
  simp only [map_mul] at h
  rw [comp_sw_eq hi, comp_sw_eq hj] at h
  exact h

/-- `τ_{j,ν} x_{a,ν} - x_{s_j(a),ν} τ_{j,ν}` for a crossing of two strands of one colour. -/
theorem cross_mul_dot_sub {ν : Fin n → I} {j : Fin (n - 1)} (hj : ν (lft j) = ν (rgt j))
    (a : Fin n) : Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.dot a ν) -
        Hull.gen Q n ∅ (.dot (sw j a) ν) * Hull.gen Q n ∅ (.cross j ν) =
      if a = lft j then -Hull.gen Q n ∅ (.idem ν) else
        if a = rgt j then Hull.gen Q n ∅ (.idem ν) else 0 := by
  classical
  have h := hull_eq_of_rel (Q := Q) (Rel.mixed j a ν)
  rw [if_pos hj] at h
  simp only [map_sub, map_mul] at h
  rw [comp_sw_eq hj] at h
  refine h.trans ?_
  split_ifs
  · rw [map_neg]; rfl
  · rfl
  · rw [map_zero]

variable (Q) in
/-- A crossing of two strands of one colour commutes with the dots of the other strands. -/
theorem commute_cross_dot {ν : Fin n → I} {j : Fin (n - 1)} (hj : ν (lft j) = ν (rgt j))
    {a : Fin n} (h1 : a ≠ lft j) (h2 : a ≠ rgt j) :
    Commute (Hull.gen Q n ∅ (.cross j ν)) (Hull.gen Q n ∅ (.dot a ν)) := by
  have h := cross_mul_dot_sub (Q := Q) hj a
  rw [if_neg h1, if_neg h2, sw, Equiv.swap_apply_of_ne_of_ne h1 h2] at h
  exact sub_eq_zero.mp h

/-- The square of a crossing of two strands of a colour `s` with `Q_ss = 0` is zero. -/
theorem cross_mul_self {ν : Fin n → I} {j : Fin (n - 1)} (hj : ν (lft j) = ν (rgt j))
    (hQ : Q (ν (lft j)) (ν (lft j)) = 0) :
    Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.cross j ν) = 0 := by
  have h := hull_eq_of_rel (Q := Q) (Rel.quad j ν)
  rw [← hj, hQ, evalMul, MvPolynomial.support_zero, Finset.sum_empty, map_zero, map_mul,
    comp_sw_eq hj] at h
  exact h

/-- The braid relation for three neighbouring strands of a colour `s` with `Q_ss = 0`. -/
theorem cross_braid {ν : Fin n → I} {i j : Fin (n - 1)} (hij : j.1 = i.1 + 1)
    (hi : ν (lft i) = ν (rgt i)) (hj : ν (lft j) = ν (rgt j))
    (hQ : Q (ν (lft i)) (ν (lft i)) = 0) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.cross j ν) * Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.cross j ν) := by
  have h := hull_eq_of_rel (Q := Q) (Rel.braid i j ν hij)
  rw [← hi, hQ, braidRHS, MvPolynomial.support_zero, Finset.sum_empty, ite_self, map_zero, map_sub]
    at h
  simp only [map_mul] at h
  rw [show ν ∘ ⇑(sw j) ∘ ⇑(sw i) = ν by rw [← Function.comp_assoc, comp_sw_eq hj, comp_sw_eq hi],
    show ν ∘ ⇑(sw i) ∘ ⇑(sw j) = ν by rw [← Function.comp_assoc, comp_sw_eq hi, comp_sw_eq hj],
    comp_sw_eq hi, comp_sw_eq hj] at h
  exact (sub_eq_zero.mp h).symm

variable (Q) in
/-- The dots of the strands `o, …, o + m` and the crossings between them, at the sequence of
colours `ν`; `0` in place of a dot or crossing that does not exist. -/
def blockLetter (ν : Fin n → I) (o m : ℕ) : Fin (m + 1) ⊕ Fin m → Hull Q n ∅ :=
  Sum.elim (fun a => if h : o + a.1 < n then Hull.gen Q n ∅ (.dot ⟨o + a.1, h⟩ ν) else 0)
    (fun j => if h : o + j.1 < n - 1 then Hull.gen Q n ∅ (.cross ⟨o + j.1, h⟩ ν) else 0)

variable (Q) in
/-- On the strands `o, …, o + m`, all of a colour `s` with `Q_ss = 0`, the quiver Hecke algebra
carries the idempotent of the nil affine Hecke algebra of rank `m + 1`. -/
theorem isIdempotentElem_colourBlock {ν : Fin n → I} {s : I} (hQ : Q s s = 0) {o m : ℕ}
    (hom : o + m < n) (hs : ∀ a : Fin n, o ≤ a → (a : ℕ) ≤ o + m → ν a = s) :
    IsIdempotentElem ((-1) ^ (m * (m + 1) / 2) * FreeAlgebra.lift k (blockLetter Q ν o m)
      (_root_.NilAffineHecke.bElement k m) * Hull.gen Q n ∅ (.idem ν)) := by
  have ha (a : Fin (m + 1)) : o + a.1 < n := by omega
  have hj (j : Fin m) : o + j.1 < n - 1 := by omega
  have hl (j : Fin m) : ν (lft ⟨o + j.1, hj j⟩) = s :=
    hs _ (by simp only [lft]; omega) (by simp only [lft]; omega)
  have hr (j : Fin m) : ν (rgt ⟨o + j.1, hj j⟩) = s :=
    hs _ (by simp only [rgt]; omega) (by simp only [rgt]; omega)
  have hlr (j : Fin m) : ν (lft ⟨o + j.1, hj j⟩) = ν (rgt ⟨o + j.1, hj j⟩) :=
    (hl j).trans (hr j).symm
  have h := isIdempotentElem_signed_staircase_mul (isIdempotentElem_idem Q ν)
    (fun a : Fin (m + 1) => Hull.gen Q n ∅ (.dot ⟨o + a.1, ha a⟩ ν))
    (fun j : Fin m => Hull.gen Q n ∅ (.cross ⟨o + j.1, hj j⟩ ν))
    (fun a => idem_mul_dot Q ν _) (fun j => idem_mul_cross Q (hlr j))
    (fun a b => dot_mul_dot Q ν _ _)
    (fun j => cross_mul_self (hlr j) (by rw [hl, hQ]))
    (fun i j hij => cross_mul_cross (hlr i) (hlr j) (Or.inl (by simp only; omega)))
    (fun i j hij => cross_braid (by simp only; omega) (hlr i) (hlr j) (by rw [hl, hQ]))
    (fun j a h1 h2 => ?_) (fun j => ?_) (fun j => ?_)
  · rw [_root_.NilAffineHecke.bElement, map_mul, map_list_prod, map_list_prod, List.map_map,
      List.map_ofFn]
    have e1 : FreeAlgebra.lift k (blockLetter Q ν o m) ∘
        (fun j : Fin m => FreeAlgebra.ι k (Sum.inr j : Fin (m + 1) ⊕ Fin m)) =
        fun j : Fin m => Hull.gen Q n ∅ (.cross ⟨o + j.1, hj j⟩ ν) := by
      funext j
      rw [Function.comp_apply, FreeAlgebra.lift_ι_apply, blockLetter, Sum.elim_inr, dif_pos (hj j)]
    have e2 : FreeAlgebra.lift k (blockLetter Q ν o m) ∘
        (fun a : Fin (m + 1) =>
          FreeAlgebra.ι k (Sum.inl a : Fin (m + 1) ⊕ Fin m) ^ (m - (a : ℕ))) =
        fun a : Fin (m + 1) => Hull.gen Q n ∅ (.dot ⟨o + a.1, ha a⟩ ν) ^ (m - (a : ℕ)) := by
      funext a
      rw [Function.comp_apply, map_pow, FreeAlgebra.lift_ι_apply, blockLetter, Sum.elim_inl,
        dif_pos (ha a)]
    rw [e1, e2]
    exact h
  · exact commute_cross_dot Q (hlr j) (fun h => h1 (Fin.ext (by
      have := congrArg Fin.val h; simp only [lft] at this; simp only [Fin.val_castSucc]; omega)))
      (fun h => h2 (Fin.ext (by
      have := congrArg Fin.val h; simp only [rgt] at this; simp only [Fin.val_succ]; omega)))
  · have h1 : (⟨o + j.castSucc.1, ha j.castSucc⟩ : Fin n) = lft ⟨o + j.1, hj j⟩ := rfl
    have h2 : (⟨o + j.succ.1, ha j.succ⟩ : Fin n) = rgt ⟨o + j.1, hj j⟩ := rfl
    have h := cross_mul_dot_sub (Q := Q) (hlr j) (lft ⟨o + j.1, hj j⟩)
    rw [if_pos rfl, sw, Equiv.swap_apply_left] at h
    rw [h1, h2]
    exact (sub_eq_iff_eq_add'.mp h).trans (sub_eq_add_neg _ _).symm
  · have h1 : (⟨o + j.castSucc.1, ha j.castSucc⟩ : Fin n) = lft ⟨o + j.1, hj j⟩ := rfl
    have h2 : (⟨o + j.succ.1, ha j.succ⟩ : Fin n) = rgt ⟨o + j.1, hj j⟩ := rfl
    have h3 : rgt ⟨o + j.1, hj j⟩ ≠ lft ⟨o + j.1, hj j⟩ := fun h => by
      have := congrArg Fin.val h; simp only [lft, rgt] at this; omega
    have h := cross_mul_dot_sub (Q := Q) (hlr j) (rgt ⟨o + j.1, hj j⟩)
    rw [if_neg h3, if_pos rfl, sw, Equiv.swap_apply_right] at h
    rw [h1, h2]
    exact sub_eq_iff_eq_add'.mp h

/-- If an element of an algebra commutes with the images of the letters, it commutes with the
image of every element of the free algebra. -/
theorem commute_lift {X A : Type*} [Ring A] [Algebra k A] {f : X → A} {a : A}
    (h : ∀ x, Commute (f x) a) (p : FreeAlgebra k X) : Commute (FreeAlgebra.lift k f p) a := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r a
  | grade1 x => rw [FreeAlgebra.lift_ι_apply]; exact h x
  | mul p q hp hq => rw [map_mul]; exact hp.mul_left hq
  | add p q hp hq => rw [map_add]; exact hp.add_left hq

variable (Q) in
/-- The dots and crossings of neighbouring strands of one colour commute with `1_ν`. -/
theorem commute_blockLetter_idem {ν : Fin n → I} {s : I} {o m : ℕ}
    (hs : ∀ a : Fin n, o ≤ a → (a : ℕ) ≤ o + m → ν a = s) (x : Fin (m + 1) ⊕ Fin m) :
    Commute (blockLetter Q ν o m x) (Hull.gen Q n ∅ (.idem ν)) := by
  rcases x with a | j
  · simp only [blockLetter, Sum.elim_inl]
    split_ifs with h
    · exact (idem_mul_dot Q ν _).2.trans (idem_mul_dot Q ν _).1.symm
    · exact Commute.zero_left _
  · simp only [blockLetter, Sum.elim_inr]
    split_ifs with h
    · have hj : ν (lft ⟨o + j.1, h⟩) = ν (rgt ⟨o + j.1, h⟩) :=
        (hs _ (by simp only [lft]; omega) (by simp only [lft]; omega)).trans
          (hs _ (by simp only [rgt]; omega) (by simp only [rgt]; omega)).symm
      exact (idem_mul_cross Q hj).2.trans (idem_mul_cross Q hj).1.symm
    · exact Commute.zero_left _

variable (Q) in
/-- The dots and crossings of two sets of neighbouring strands of one colour commute, if there is
a strand between the two sets. -/
theorem commute_blockLetter {ν : Fin n → I} {s s' : I} {o m o' m' : ℕ} (hoo : o + m + 1 < o')
    (hs : ∀ a : Fin n, o ≤ a → (a : ℕ) ≤ o + m → ν a = s)
    (hs' : ∀ a : Fin n, o' ≤ a → (a : ℕ) ≤ o' + m' → ν a = s') (x : Fin (m + 1) ⊕ Fin m)
    (y : Fin (m' + 1) ⊕ Fin m') :
    Commute (blockLetter Q ν o m x) (blockLetter Q ν o' m' y) := by
  have hc (j : Fin m) (h : o + j.1 < n - 1) : ν (lft ⟨o + j.1, h⟩) = ν (rgt ⟨o + j.1, h⟩) :=
    (hs _ (by simp only [lft]; omega) (by simp only [lft]; omega)).trans
      (hs _ (by simp only [rgt]; omega) (by simp only [rgt]; omega)).symm
  have hc' (j : Fin m') (h : o' + j.1 < n - 1) : ν (lft ⟨o' + j.1, h⟩) = ν (rgt ⟨o' + j.1, h⟩) :=
    (hs' _ (by simp only [lft]; omega) (by simp only [lft]; omega)).trans
      (hs' _ (by simp only [rgt]; omega) (by simp only [rgt]; omega)).symm
  rcases x with a | j <;> rcases y with b | i <;>
    simp only [blockLetter, Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h h'
  all_goals first
    | exact Commute.zero_left _
    | exact Commute.zero_right _
    | skip
  · exact dot_mul_dot Q ν _ _
  · exact (commute_cross_dot Q (hc' i h') (fun e => by
      have := congrArg Fin.val e; simp only [lft] at this; omega) (fun e => by
      have := congrArg Fin.val e; simp only [rgt] at this; omega)).symm
  · exact commute_cross_dot Q (hc j h) (fun e => by
      have := congrArg Fin.val e; simp only [lft] at this; omega) (fun e => by
      have := congrArg Fin.val e; simp only [rgt] at this; omega)
  · exact cross_mul_cross (hc j h) (hc' i h') (Or.inl (by simp only; omega))

end ComplementaryLemmas
