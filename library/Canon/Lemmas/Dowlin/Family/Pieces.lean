/-
The vertex pieces of the resolution of a family.
-/
import Canon.Lemmas.Dowlin.Family.Equivalence
import Canon.Lemmas.Dowlin.Family.Triangular

/-!
# Vertex pieces of the resolution

The indices of the resolution of the first `k` blocks with one vector of bits form a family,
`Dowlin.Family.pieceFamily`; at all blocks its constant terms are the diagonal piece of
`Dowlin.Family.total` at that vertex.  One more block turns a piece into its value at one choice
when the bit is the crossing, and into the cone at the block, up to signs, otherwise.  Both
operations commute with the extension by a pair of scalars.

## Main declarations

* `Dowlin.Family.pieceFamily`, `Dowlin.Family.total_submatrix_piece`.
* `Dowlin.Family.pieceFamily_succ_evalAt`,
  `Dowlin.Family.pieceFamily_succ_cone`, `Dowlin.Family.pieceFamily_succ_negFamily_cone`.
* `Dowlin.Family.evalAt_pair`, `Dowlin.Family.cone_pair`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two families with the same data are equal. -/
theorem eq_of_data {F G : Family R m ι}
    (hm : ∀ c x y, F.mat c x y = G.mat c x y) (hω : F.omega = G.omega) (hs : F.slope = G.slope)
    (hg : ∀ i x, F.gauge i x = G.gauge i x) : F = G := by
  cases F
  cases G
  obtain rfl := hω
  obtain rfl := hs
  obtain rfl := funext fun i => funext (hg i)
  obtain rfl := funext fun c => Matrix.ext (hm c)
  rfl

variable (F : Family R m ι) (κ : R) (crossing : Fin m → Bool)

/-- The indices of the first `k` resolutions at the vertex `v`. -/
abbrev Piece (k : ℕ) (hk : k ≤ m) (v : Fin k → Bool) : Type :=
  {x : (Fin k → Fin 3) × ι // cubeVertex crossing k hk x = v}

/-- The piece of the resolution of the first `k` blocks at the vertex `v`. -/
noncomputable def pieceFamily (k : ℕ) (hk : k ≤ m) (v : Fin k → Bool) :
    Family R m (Piece (ι := ι) crossing k hk v) :=
  (F.resUpTo κ crossing k hk).restrict Subtype.val Subtype.val_injective (v := v)
    (F.isTriangular_cubeVertex κ crossing k hk) fun x => by simp

/-- At all blocks the constant terms of a piece are the diagonal piece of the resolution. -/
theorem total_submatrix_piece (v : Fin m → Bool) :
    (F.total κ crossing).submatrix Subtype.val Subtype.val =
      ((F.pieceFamily κ crossing m le_rfl v).mat crossing).map constantCoeff :=
  rfl

section Succ

variable {k : ℕ} (hk : k + 1 ≤ m) (v : Fin (k + 1) → Bool)

/-- An index of the earlier piece with a slot of the bit of `v` chosen at the block `k`. -/
def extendPiece (a : Fin 3) (ha : slotBit (crossing ⟨k, hk⟩) a = v (Fin.last k))
    (x : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    Piece (ι := ι) crossing (k + 1) hk v :=
  ⟨slotsEquiv k ι (a, x.1), funext fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hk' : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
      show slotBit _ _ = _
      rw [hk', ← ha]
      simp [slotsEquiv, Fin.snocEquiv]
    · show slotBit _ _ = _
      refine Eq.trans ?_ (congrFun x.2 i)
      simp [cubeVertex, slotsEquiv, Fin.snocEquiv]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The slot and the earlier index are determined. -/
theorem extendPiece_inj {a b : Fin 3} {ha : slotBit (crossing ⟨k, hk⟩) a = v (Fin.last k)}
    {hb : slotBit (crossing ⟨k, hk⟩) b = v (Fin.last k)}
    {x y : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)}
    (h : extendPiece crossing hk v a ha x = extendPiece crossing hk v b hb y) :
    a = b ∧ x = y := by
  have h' := (slotsEquiv k ι).injective (congrArg Subtype.val h)
  exact ⟨congrArg Prod.fst h', Subtype.ext (congrArg Prod.snd h')⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Every index of a piece arises by a choice of slot. -/
theorem exists_extendPiece (z : Piece (ι := ι) crossing (k + 1) hk v) :
    ∃ a ha x, extendPiece crossing hk v a ha x = z := by
  refine ⟨((slotsEquiv k ι).symm z.1).1, ?_, ⟨((slotsEquiv k ι).symm z.1).2, ?_⟩,
    Subtype.ext ((slotsEquiv k ι).apply_symm_apply z.1)⟩
  · exact congrFun z.2 (Fin.last k)
  · exact funext fun i => congrFun z.2 i.castSucc

/-- The entries of a piece are entries of the blocks of the resolution of the earlier piece. -/
theorem mat_pieceFamily_succ (c : Fin m → Bool) (a b : Fin 3)
    (ha : slotBit (crossing ⟨k, hk⟩) a = v (Fin.last k))
    (hb : slotBit (crossing ⟨k, hk⟩) b = v (Fin.last k))
    (x y : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    (F.pieceFamily κ crossing (k + 1) hk v).mat c (extendPiece crossing hk v a ha x)
        (extendPiece crossing hk v b hb y) =
      (F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).slotMatrix κ ⟨k, hk⟩ c
        (crossing ⟨k, hk⟩) a b x y := by
  rw [pieceFamily, pieceFamily, slotMatrix_restrict]
  simp only [Family.restrict, resUpTo, Family.reindex, extendPiece, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The intertwiners of a piece are those of the resolution of the earlier piece. -/
theorem gauge_pieceFamily_succ (i : Fin m) (a : Fin 3)
    (ha : slotBit (crossing ⟨k, hk⟩) a = v (Fin.last k))
    (x : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    (F.pieceFamily κ crossing (k + 1) hk v).gauge i (extendPiece crossing hk v a ha x) =
      if i = ⟨k, hk⟩ then 1
      else (F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).gauge i x := by
  simp only [pieceFamily, Family.restrict, resUpTo, Family.reindex, Family.res, extendPiece,
    Function.comp_apply, Equiv.symm_apply_apply]
  split_ifs <;> rfl

/-- The slot of the bit equal to the crossing. -/
noncomputable def oneEquiv (a : Fin 3)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a) :
    Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc) ≃
      Piece (ι := ι) crossing (k + 1) hk v :=
  Equiv.ofBijective (extendPiece crossing hk v a ((key a).2 rfl))
    ⟨fun x y h => (extendPiece_inj crossing hk v h).2, fun z => by
      obtain ⟨d, hd, x, rfl⟩ := exists_extendPiece crossing hk v z
      obtain rfl := (key d).1 hd
      exact ⟨x, rfl⟩⟩

/-- The two slots of a bit differing from the crossing. -/
noncomputable def coneEquiv (a b : Fin 3) (hab : a ≠ b)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a ∨ d = b) :
    Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc) ⊕
        Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc) ≃
      Piece (ι := ι) crossing (k + 1) hk v :=
  Equiv.ofBijective
    (Sum.elim (extendPiece crossing hk v a ((key a).2 (.inl rfl)))
      (extendPiece crossing hk v b ((key b).2 (.inr rfl))))
    ⟨Injective.sumElim (fun x y h => (extendPiece_inj crossing hk v h).2)
      (fun x y h => (extendPiece_inj crossing hk v h).2)
      fun x y h => hab (extendPiece_inj crossing hk v h).1, fun z => by
      obtain ⟨d, hd, x, rfl⟩ := exists_extendPiece crossing hk v z
      rcases (key d).1 hd with rfl | rfl
      · exact ⟨.inl x, rfl⟩
      · exact ⟨.inr x, rfl⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The one slot of the bit equal to the crossing. -/
theorem oneEquiv_apply (a : Fin 3)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a)
    (x : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    oneEquiv crossing hk v a key x = extendPiece crossing hk v a ((key a).2 rfl) x :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The two slots of a bit differing from the crossing. -/
theorem coneEquiv_apply (a b : Fin 3) (hab : a ≠ b)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a ∨ d = b)
    (x : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc) ⊕
      Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    coneEquiv crossing hk v a b hab key x = Sum.elim
      (extendPiece crossing hk v a ((key a).2 (.inl rfl)))
      (extendPiece crossing hk v b ((key b).2 (.inr rfl))) x :=
  rfl

/-- **A block with the bit of its crossing turns a piece into its value at one choice.** -/
theorem pieceFamily_succ_evalAt (a : Fin 3) (hv : v (Fin.last k) = crossing ⟨k, hk⟩)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a) :
    F.pieceFamily κ crossing (k + 1) hk v =
      ((F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).evalAt κ ⟨k, hk⟩
        (!crossing ⟨k, hk⟩)).reindex (oneEquiv crossing hk v a key) := by
  have hslot : ∀ c, (F.pieceFamily κ crossing k (Nat.le_of_succ_le hk)
        (v ∘ Fin.castSucc)).slotMatrix κ ⟨k, hk⟩ c (crossing ⟨k, hk⟩) a a =
      (F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).evalMat κ
        ⟨k, hk⟩ c (!crossing ⟨k, hk⟩) := by
    intro c
    have ha := ((key a).2 rfl).trans hv
    revert ha
    cases crossing ⟨k, hk⟩ <;> fin_cases a <;> simp [slotBit, Family.slotMatrix]
  refine eq_of_data (fun c z w => ?_) rfl rfl fun i z => ?_
  · obtain ⟨x, rfl⟩ := (oneEquiv crossing hk v a key).surjective z
    obtain ⟨y, rfl⟩ := (oneEquiv crossing hk v a key).surjective w
    simp only [Family.reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [oneEquiv_apply, oneEquiv_apply, mat_pieceFamily_succ, hslot]
    rfl
  · obtain ⟨x, rfl⟩ := (oneEquiv crossing hk v a key).surjective z
    simp only [Family.reindex, Function.comp_apply, Equiv.symm_apply_apply]
    rw [oneEquiv_apply, gauge_pieceFamily_succ]
    by_cases hi : i = ⟨k, hk⟩ <;> simp [Family.evalAt, hi]

/-- **A negative block with the bit zero turns a piece into the cone at the block.** -/
theorem pieceFamily_succ_cone (hs : crossing ⟨k, hk⟩ = true)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 0 ∨ d = 1) :
    F.pieceFamily κ crossing (k + 1) hk v =
      ((F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).cone
        κ ⟨k, hk⟩).reindex (coneEquiv crossing hk v 0 1 (by decide) key) := by
  refine eq_of_data (fun c z w => ?_) rfl rfl fun i z => ?_
  · obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 0 1 (by decide) key).surjective z
    obtain ⟨y, rfl⟩ := (coneEquiv crossing hk v 0 1 (by decide) key).surjective w
    simp only [Family.reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [coneEquiv_apply, Sum.elim_inl, Sum.elim_inr,
        mat_pieceFamily_succ, hs] <;>
      simp [Family.slotMatrix, Family.cone]
  · obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 0 1 (by decide) key).surjective z
    simp only [Family.reindex, Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;>
      simp only [coneEquiv_apply, Sum.elim_inl, Sum.elim_inr,
        gauge_pieceFamily_succ] <;>
      by_cases hi : i = ⟨k, hk⟩ <;> simp [Family.cone, hi]

omit [Fintype ι] [DecidableEq ι] in
/-- The signs between the two halves of a cone. -/
theorem halfSign_mul_self {ι' : Type} (x : ι ⊕ ι') :
    (Sum.elim (fun _ => 1) (fun _ => -1) x : R) * Sum.elim (fun _ => 1) (fun _ => -1) x = 1 := by
  cases x <;> simp

/-- **A positive block with the bit one turns a piece into the cone at the block, with signs.** -/
theorem pieceFamily_succ_negFamily_cone (hs : crossing ⟨k, hk⟩ = false)
    (key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 2 ∨ d = 1) :
    F.pieceFamily κ crossing (k + 1) hk v =
      (((F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)).cone κ ⟨k, hk⟩).twist
        (Sum.elim (fun _ => 1) fun _ => -1) halfSign_mul_self).negFamily.reindex
          (coneEquiv crossing hk v 2 1 (by decide) key) := by
  refine eq_of_data (fun c z w => ?_) rfl rfl fun i z => ?_
  · obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 2 1 (by decide) key).surjective z
    obtain ⟨y, rfl⟩ := (coneEquiv crossing hk v 2 1 (by decide) key).surjective w
    simp only [Family.reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [coneEquiv_apply, Sum.elim_inl, Sum.elim_inr,
        mat_pieceFamily_succ, hs] <;>
      simp only [Family.negFamily, Family.twist, Family.cone, diagonal_mul, mul_diagonal,
        Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr, map_one, map_neg]
    all_goals simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.neg_apply, neg_neg, one_mul, mul_one, neg_mul, mul_neg,
      Matrix.zero_apply, neg_zero]
    all_goals rfl
  · obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 2 1 (by decide) key).surjective z
    simp only [Family.reindex, Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;>
      simp only [coneEquiv_apply, Sum.elim_inl, Sum.elim_inr,
        gauge_pieceFamily_succ] <;>
      by_cases hi : i = ⟨k, hk⟩ <;> simp [Family.cone, Family.twist, Family.negFamily, hi]

end Succ

section Pair

variable (j : Fin m) (f g : R)

/-- The values of the extension by a pair. -/
theorem evalMat_pair (c : Fin m → Bool) (b : Bool) :
    (F.pair f g).evalMat κ j c b = fromBlocks (F.evalMat κ j c b)
      ((C f : MvPolynomial (Fin m) R) • 1) ((C g : MvPolynomial (Fin m) R) • 1)
      (-F.evalMat κ j c b) := by
  refine Matrix.ext fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Family.evalMat, Family.pair, Matrix.one_apply, apply_ite (substVar j _)]

/-- Evaluation commutes with the extension by a pair. -/
theorem evalAt_pair (b : Bool) : (F.pair f g).evalAt κ j b = (F.evalAt κ j b).pair f g := by
  refine eq_of_data (fun c x y => ?_) (add_right_comm F.omega _ _) rfl fun i x => ?_
  · show (F.pair f g).evalMat κ j c b x y = _
    rw [evalMat_pair]
    rfl
  · by_cases hi : i = j <;> cases x <;> simp [Family.evalAt, Family.pair, hi]

/-- The map between the choices of the extension by a pair. -/
theorem edgeMap_pair (c : Fin m → Bool) :
    (F.pair f g).edgeMap κ j c = fromBlocks (F.edgeMap κ j c) 0 0 (F.edgeMap κ j c) := by
  have hneg : ∀ p : MvPolynomial (Fin m) R, divDiff j (-p) = -divDiff j p := fun p =>
    eq_of_X_mul_eq (j := j) (by rw [X_mul_divDiff, mul_neg, X_mul_divDiff, map_neg]; ring)
  have hd : ∀ b, (F.pair f g).evalDiff κ j c b =
      fromBlocks (F.evalDiff κ j c b) 0 0 (-F.evalDiff κ j c b) := fun b => by
    refine Matrix.ext fun x y => ?_
    have h0 : ∀ r : R, divDiff j (C r : MvPolynomial (Fin m) R) = 0 := fun r =>
      divDiff_of_substVar_eq (substVar_C j 0 r)
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Family.evalDiff, Family.pair, Matrix.one_apply, apply_ite (divDiff j), hneg, h0,
        divDiff_of_substVar_eq (map_zero (substVar j 0))]
  have hg : diagonal (fun x => (C ((F.pair f g).gauge j x) : MvPolynomial (Fin m) R)) =
      fromBlocks (diagonal fun x => C (F.gauge j x)) 0 0 (diagonal fun x => C (F.gauge j x)) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  rw [Family.edgeMap, hd, hd, hg]
  simp only [Family.edgeMap, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    neg_zero, smul_zero]

/-- The signs relating the cone of a pair with the pair of a cone. -/
def pairSign : (ι ⊕ ι) ⊕ (ι ⊕ ι) → R :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => 1)

omit [Fintype ι] [DecidableEq ι] in
/-- The signs square to one. -/
theorem pairSign_mul_self (x : (ι ⊕ ι) ⊕ (ι ⊕ ι)) : (pairSign x : R) * pairSign x = 1 := by
  rcases x with x | x | x <;> simp [pairSign]

/-- **The cone of a pair is the pair of the cone**, up to signs and order. -/
theorem cone_pair :
    (((F.pair f g).cone κ j).reindex (Equiv.sumSumSumComm ι ι ι ι)).twist pairSign
      pairSign_mul_self = (F.cone κ j).pair f g := by
  refine eq_of_data (fun c x y => ?_) (add_right_comm F.omega _ _) rfl fun i x => ?_
  · rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
      simp only [Family.twist, Family.reindex, Family.cone, diagonal_mul, mul_diagonal,
        Matrix.submatrix_apply, evalMat_pair, edgeMap_pair] <;>
      simp [Family.pair, pairSign, Matrix.one_apply,
        apply_ite (fun p : MvPolynomial (Fin m) R => -p)]
  · rcases x with (x | x) | (x | x) <;> by_cases hi : i = j <;>
      simp [Family.twist, Family.reindex, Family.cone, Family.pair, hi]

end Pair

end Family

end Dowlin
