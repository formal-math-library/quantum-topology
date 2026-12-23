import Canon.ChainFactorization.SurfaceCells
import Canon.ChainFactorization.CellularChains.Sanity
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Lemmas.ChainFactorization.Cellular.FormPerm
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.OneMarkedPoint
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.Cellular.StableRepresentatives
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots
import Canon.Lemmas.ChainFactorization.CellularUnion.Classes
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.FurtherTheory.Costello.StableBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Tests for cells of open–closed surfaces

* The degree of a cell is its dimension plus `d` times the degree `χ(Σ) - O₋` of the determinant
  line, the cohomology being computed by the coboundary of the graph.
* The identity strip, discs with incoming points, the pairings, an annulus and the cap are
  surfaces of the degrees of the source; wrong branes, a node used twice, a missing boundary, an
  unmarked circle and a circle with two marked points are none.
* Stability: a unit or a pairing glued to another disc leaves a small disc at a node, which is a
  nodal surface but no cell, while small discs as whole components, the annulus between two free
  boundaries and a unit at the marked point of an annulus are cells.  From a stable surface no
  relation absorbs anything, and the chains on stable surfaces are those on nodal surfaces modulo
  the relations.
* The unit glued to a square, or to an annulus away from the marked point, is zero; each
  component of a surface has a free boundary or an incoming closed one.
* A surface as in figure 5: two discs on an annulus, seven open boundaries.
* The three kinds of cells of figure 6, with their degrees.
* The first relation, figure 8: two pairings glued at a node are the identity strip, and glued at
  two nodes the annulus without marked points; the square rotates with the sign `-1`.
* The sign of the cyclic symmetry of a disc is that of the permutation of its points.
* A disc without marked points has a brane, and without incoming circles every corner has one; an
  incoming circle carries none.  A disc with one interval is a surface when both ends of the
  interval lie on its brane.
* A surface consists of its discs, nodes, annuli and boundaries, each boundary once; without branes
  only the empty surface has no boundary.
* Cells of positive dimension survive: the square, and the annulus with a unit at its marked point
  (the cell of figure 9), while with the unit at another point the latter is zero.
* The relations are not trivial: a cell of dimension zero is nonzero for even `d`, and modulo two
  for every `d`; for odd `d` the signs of the relations are those of the determinant of the
  coboundary, so that the strip is not zero over `ℚ`, while the annulus with two free boundaries
  of one brane is zero.
-/

noncomputable section

open Module

namespace ChainFactorization.SurfaceCellsSanity

variable {L : Type*} {W CI OI OO : Type}

/-- The slots of a component, `none` for nodes and boundaries. -/
def componentSlots : CellItem L W CI OI OO → Option (List ℕ)
  | .freeDisc _ => some []
  | .disc w => some (w.map Prod.fst)
  | .annulus _ w => some (w.map Prod.fst)
  | _ => none

/-- The two branches of a node. -/
def nodeEnds : CellItem L W CI OI OO → Option (ℕ × ℕ)
  | .edge a b => some (a, b)
  | _ => none

variable (K : Type*) [Field K]

/-- The coboundary of the graph of a cell: a function on components goes to its differences over
the nodes. -/
def coboundary (l : List (CellItem L W CI OI OO)) :
    (Fin (l.filterMap componentSlots).length → K) →ₗ[K]
      (Fin (l.filterMap nodeEnds).length → K) :=
  Matrix.mulVecLin fun e v =>
    (if (l.filterMap nodeEnds)[e].2 ∈ (l.filterMap componentSlots)[v] then 1 else 0) -
      (if (l.filterMap nodeEnds)[e].1 ∈ (l.filterMap componentSlots)[v] then 1 else 0)

/-- The degree of a list is the sum of dimensions plus `d` times discs less nodes and outgoing
open boundaries. -/
theorem sum_degree (d : ℤ) (l : List (CellItem L W CI OI OO)) :
    (l.map (CellItem.degree d)).sum = (l.map CellItem.cellDim).sum +
      d * (((l.filterMap componentSlots).length : ℤ) -
        ((l.filterMap CellItem.annulusIndex).length : ℤ) - ((l.filterMap nodeEnds).length : ℤ) -
        ((l.filterMap CellItem.openOutIndex).length : ℤ)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x <;> simp [List.filterMap_cons, CellItem.degree, CellItem.cellDim, CellItem.detCount,
        componentSlots, nodeEnds, CellItem.annulusIndex,
      CellItem.openOutIndex, ih] <;> ring

/-- A cell has degree `dim + d (χ - O₋)`: the twist is the degree of `det^d`, with
`H⁰ = ker δ` and `H¹` the sum of `coker δ` and the circles of the annuli. -/
theorem degree_eq_dim_add_determinantDegree {α β : OpenClosedBoundary L} (d : ℤ)
    (l : CellList α β) (hl : l.IsNodal) :
    l.degree d = (l.map CellItem.cellDim).sum + d * determinantDegree K
      (LinearMap.ker (coboundary K l))
      (((Fin (l.filterMap nodeEnds).length → K) ⧸ LinearMap.range (coboundary K l)) ×
        (Fin β.numClosed → K))
      β.numOpen := by
  have hA : (l.filterMap CellItem.annulusIndex).length = β.numClosed := by
    simpa using hl.annulus_perm.length_eq
  have hO : (l.filterMap CellItem.openOutIndex).length = β.numOpen := by
    simpa using hl.openOut_perm.length_eq
  have h1 := (coboundary K l).finrank_range_add_finrank_ker
  have h2 := (LinearMap.range (coboundary K l)).finrank_quotient_add_finrank
  simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2
  rw [CellList.degree, sum_degree, hA, hO, determinantDegree, finrank_prod, Module.finrank_pi,
    Fintype.card_fin]
  congr 2
  omega

/-- The coboundary of two discs joined by one node: constants are closed, and nothing else. -/
theorem coboundary_two_discs (f : Fin 2 → ℚ) :
    coboundary ℚ ([.disc [(0, none)], .disc [(1, none)], .edge 0 1] :
      List (CellItem Unit (Fin 0) (Fin 0) (Fin 0) (Fin 0))) f = fun _ => f 1 - f 0 := by
  funext e
  fin_cases e
  refine (congrFun (Matrix.mulVecLin_apply _ f) _).trans ?_
  simp [componentSlots, nodeEnds, List.filterMap_cons, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- The boundary with the given open intervals and no circles. -/
def openObj {n : ℕ} (s t : Fin n → L) : OpenClosedBoundary L := ⟨0, n, s, t⟩

/-- The identity strip of an interval is a surface of degree zero. -/
theorem strip_isSurface (d : ℤ) (s t : L) :
    let α := openObj (fun _ : Fin 1 => s) (fun _ => t)
    let l : CellList α α :=
      [.disc [(0, some t), (1, some s)], .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0]
    l.IsSurface ∧ l.degree d = 0 := by
  intro α l
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [l, CellList.IsStable]⟩, ?_⟩
  all_goals intros
  all_goals try (rename_i h; simp [l] at h)
  all_goals try (injection h with h h'; subst h h')
  all_goals simp_all [l, α, List.mem_cons, openObj, CellList.slots, CellItem.word, CellItem.ends,
        CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
        CellList.labelAfter, CellList.labelBefore, CellList.next, List.formPerm, List.lookup,
        List.filterMap_cons, List.finRange_succ, Fin.eq_zero, CellList.closedInSlots,
        CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, CellItem.nextSlot, List.Perm.swap]
  all_goals (rename_i z ha; rcases ha with rfl | rfl <;> simp at h)

/-- A disc with three incoming points has degree `d`, with four `d + 1`, and an annulus with
three points degree two. -/
theorem item_degrees (d : ℤ) (c : W) (x : Option L) :
    (CellItem.disc [(0, x), (1, x), (2, x)] : CellItem L W CI OI OO).degree d = d ∧
      (CellItem.disc [(0, x), (1, x), (2, x), (3, x)] : CellItem L W CI OI OO).degree d = 1 + d ∧
      (CellItem.disc [(0, x)] : CellItem L W CI OI OO).degree d = d ∧
      (CellItem.annulus c [(0, x), (1, x), (2, x)] : CellItem L W CI OI OO).degree d = 2 := by
  simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- The sign of the cyclic symmetry of a disc with at least three points is the sign of the
cyclic permutation of these points. -/
theorem rotate_sign (n : ℕ) (h : 3 ≤ n) :
    (((n - 3 : ℕ) : ℤ).negOnePow : ℤˣ) = Equiv.Perm.sign (finRotate n) ∧
      ∀ w : List (ℕ × Option L), w.length = n →
        CellItem.rotationSign w = (Equiv.Perm.sign (finRotate n) : ℤ) := by
  refine and_iff_left_of_imp (fun e w hw => ?_) |>.2 ?_
  · rw [CellItem.rotationSign, hw, e]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sign_finRotate, show 3 + k - 1 = k + 2 by omega, show 3 + k - 3 = k by omega]
  simp [Int.negOnePow, pow_succ, zpow_natCast]

section DetValue

/-- The slots of a disc, the column of an item in the coboundary restricted to discs. -/
def discColumn : CellItem L W CI OI OO → Option (List ℕ)
  | .freeDisc _ => some []
  | .disc w => some (w.map Prod.fst)
  | _ => none

/-- A node or an outgoing open boundary with its ends, the row of an item: a node takes the
difference of the values at its ends, an outgoing boundary the value at its slot. -/
def endsRow : CellItem L W CI OI OO → Option (Option ℕ × ℕ)
  | .edge a b => some (some a, b)
  | .openOut _ a => some (none, a)
  | _ => none

/-- The entry of the coboundary at a row and a disc. -/
def endsEntry (r : Option ℕ × ℕ) (v : List ℕ) : ℚ :=
  (if r.2 ∈ v then 1 else 0) - (match r.1 with | some a => if a ∈ v then 1 else 0 | none => 0)

/-- The determinant of the square matrix of a function on two lists, `0` if it is not square. -/
def detPair {A B : Type*} (f : A → B → ℚ) (R : List A) (C : List B) : ℚ :=
  if h : R.length = C.length then
    Matrix.det (Matrix.of fun i j : Fin R.length => f R[i] C[j.1]) else 0

/-- The number of pairs of a row before a disc. -/
def crossings : List (CellItem L W CI OI OO) → ℕ
  | [] => 0
  | x :: l => (if (endsRow x).isSome then (l.filterMap discColumn).length else 0) + crossings l

/-- The generator of the line of a cell of points, the discs paired with the nodes and outgoing
boundaries, in terms of that of the coboundary: the determinant with the Koszul sign of
reordering. -/
def detValue (l : List (CellItem L W CI OI OO)) : ℚ :=
  (-1) ^ (crossings l + (l.filterMap discColumn).length.choose 2) *
    detPair endsEntry (l.filterMap endsRow) (l.filterMap discColumn)

variable {A A' B B' : Type*}

/-- Transposition. -/
theorem detPair_flip (f : A → B → ℚ) (R : List A) (C : List B) :
    detPair f R C = detPair (fun c r => f r c) C R := by
  unfold detPair
  by_cases h : R.length = C.length
  · rw [dif_pos h, dif_pos h.symm, ← Matrix.det_transpose,
      ← Matrix.det_submatrix_equiv_self (finCongr h)]
    rfl
  · rw [dif_neg h, dif_neg (Ne.symm h)]

/-- The determinant depends only on the entries. -/
theorem detPair_congr {f g : A → B → ℚ} {R : List A} {C : List B}
    (h : ∀ r ∈ R, ∀ c ∈ C, f r c = g r c) : detPair f R C = detPair g R C := by
  unfold detPair
  split
  · exact congrArg Matrix.det (Matrix.ext fun i j => h _ (List.getElem_mem _) _ (List.getElem_mem
      _))
  · rfl

/-- Renaming rows and columns. -/
theorem detPair_map (f : A' → B' → ℚ) (g : A → A') (k : B → B') (R : List A) (C : List B) :
    detPair f (R.map g) (C.map k) = detPair (fun r c => f (g r) (k c)) R C := by
  unfold detPair
  by_cases h : R.length = C.length
  · rw [dif_pos (by simpa using h), dif_pos h,
      ← Matrix.det_submatrix_equiv_self (finCongr (List.length_map g).symm)]
    exact congrArg Matrix.det (Matrix.ext fun i j => by simp)
  · rw [dif_neg (by simpa using h), dif_neg h]

/-- Exchanging two neighbouring rows changes the sign. -/
theorem detPair_swap_row (f : A → B → ℚ) (R₁ R₂ : List A) (x y : A) (C : List B) :
    detPair f (R₁ ++ y :: x :: R₂) C = -detPair f (R₁ ++ x :: y :: R₂) C := by
  unfold detPair
  have hlen : (R₁ ++ y :: x :: R₂).length = (R₁ ++ x :: y :: R₂).length := by simp
  by_cases h : (R₁ ++ x :: y :: R₂).length = C.length
  · rw [dif_pos (hlen.trans h), dif_pos h,
      ← Matrix.det_submatrix_equiv_self (finCongr hlen.symm)]
    let p : Fin (R₁ ++ x :: y :: R₂).length := ⟨R₁.length, by simp⟩
    let q : Fin (R₁ ++ x :: y :: R₂).length := ⟨R₁.length + 1, by simp⟩
    have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
    have hperm := Matrix.det_permute (Equiv.swap p q)
      (Matrix.of fun i j : Fin (R₁ ++ x :: y :: R₂).length =>
        f (R₁ ++ x :: y :: R₂)[i] C[j.1])
    rw [Equiv.Perm.sign_swap hpq] at hperm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
    rw [← hperm]
    refine congrArg Matrix.det (Matrix.ext fun i j => congrArg (f · _) ?_)
    show (R₁ ++ y :: x :: R₂)[i.1]'(by have := i.2; omega) = _
    simp only [Fin.getElem_fin]
    rcases lt_trichotomy i.1 R₁.length with hi | hi | hi
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [p, Fin.ext_iff]; omega)
        (by simp [q, Fin.ext_iff]; omega), List.getElem_append_left hi,
        List.getElem_append_left hi]
    · obtain rfl : i = p := Fin.ext hi
      rw [Equiv.swap_apply_left]
      simp [p, q]
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [p, Fin.ext_iff]; omega)
          (by simp [q, Fin.ext_iff]; omega), List.getElem_append_right hi.le,
          List.getElem_append_right hi.le]
        obtain ⟨k, hk⟩ : ∃ k, i.1 - R₁.length = k + 2 := ⟨i.1 - R₁.length - 2, by omega⟩
        simp [hk]
      · obtain rfl : i = q := Fin.ext hi'.symm
        rw [Equiv.swap_apply_right]
        simp [p, q]
  · rw [dif_neg fun e => h (hlen ▸ e), dif_neg h, neg_zero]

/-- Exchanging two neighbouring columns changes the sign. -/
theorem detPair_swap_col (f : A → B → ℚ) (R : List A) (C₁ C₂ : List B) (x y : B) :
    detPair f R (C₁ ++ y :: x :: C₂) = -detPair f R (C₁ ++ x :: y :: C₂) := by
  rw [detPair_flip, detPair_swap_row, ← detPair_flip]

/-- Negating a row changes the sign. -/
theorem detPair_neg_row (f : A → B → ℚ) (R₁ R₂ : List A) (x y : A) (C : List B)
    (h : ∀ c ∈ C, f y c = -f x c) :
    detPair f (R₁ ++ y :: R₂) C = -detPair f (R₁ ++ x :: R₂) C := by
  unfold detPair
  have hlen : (R₁ ++ y :: R₂).length = (R₁ ++ x :: R₂).length := by simp
  by_cases hl : (R₁ ++ x :: R₂).length = C.length
  · rw [dif_pos (hlen.trans hl), dif_pos hl,
      ← Matrix.det_submatrix_equiv_self (finCongr hlen.symm)]
    let p : Fin (R₁ ++ x :: R₂).length := ⟨R₁.length, by simp⟩
    have hv := Matrix.det_mul_column (fun i => if i = p then (-1 : ℚ) else 1)
      (Matrix.of fun i j : Fin (R₁ ++ x :: R₂).length => f (R₁ ++ x :: R₂)[i] C[j.1])
    rw [Finset.prod_ite_eq' Finset.univ p (fun _ => (-1 : ℚ)), if_pos (Finset.mem_univ p),
      neg_one_mul] at hv
    rw [← hv]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.submatrix_apply, Matrix.of_apply, finCongr_apply, Fin.getElem_fin,
      Fin.val_cast]
    rcases lt_trichotomy i.1 R₁.length with hi | hi | hi
    · rw [if_neg (by simp [p, Fin.ext_iff]; omega), one_mul, List.getElem_append_left hi,
        List.getElem_append_left hi]
    · obtain rfl : i = p := Fin.ext hi
      simp [p, h _ (List.getElem_mem _)]
    · rw [if_neg (by simp [p, Fin.ext_iff]; omega), one_mul, List.getElem_append_right hi.le,
        List.getElem_append_right hi.le]
      obtain ⟨k, hk⟩ : ∃ k, i.1 - R₁.length = k + 1 := ⟨i.1 - R₁.length - 1, by omega⟩
      simp [hk]
  · rw [dif_neg fun e => hl (hlen ▸ e), dif_neg hl, neg_zero]

/-- Expansion at a first column with one entry. -/
theorem detPair_cons {f : A → B → ℚ} {r : A} {R : List A} {c : B} {C : List B}
    (h : ∀ r' ∈ R, f r' c = 0) : detPair f (r :: R) (c :: C) = f r c * detPair f R C := by
  unfold detPair
  by_cases hl : R.length = C.length
  · rw [dif_pos (by simpa using hl), dif_pos hl]
    refine (Matrix.det_succ_column_zero _).trans ?_
    rw [Finset.sum_eq_single 0]
    · simp [Matrix.submatrix]
    · intro i _ hi
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      simp [h _ (List.getElem_mem _)]
    · simp
  · rw [dif_neg (by simpa using hl), dif_neg hl, mul_zero]

/-- Expansion at a first row with one entry. -/
theorem detPair_cons_row {f : A → B → ℚ} {r : A} {R : List A} {c : B} {C : List B}
    (h : ∀ c' ∈ C, f r c' = 0) : detPair f (r :: R) (c :: C) = f r c * detPair f R C := by
  rw [detPair_flip, detPair_cons h, ← detPair_flip]

/-- A zero column kills the determinant. -/
theorem detPair_zero_col {f : A → B → ℚ} {R : List A} {C : List B} {c : B} (hc : c ∈ C)
    (h : ∀ r ∈ R, f r c = 0) : detPair f R C = 0 := by
  unfold detPair
  split
  · rename_i hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hl ▸ hj⟩ fun i => h _ (List.getElem_mem _)
  · rfl

/-- Adding multiples of the first column to the others keeps the determinant. -/
theorem detPair_add_col (f : A → B → ℚ) (k : B → ℚ) (R : List A) (c : B) (C : List B)
    (hk : k c = 0) : detPair (fun r v => f r v + k v * f r c) R (c :: C) = detPair f R (c :: C)
        := by
  unfold detPair
  split
  · rename_i hl
    have hpos : 0 < R.length := by simp [hl]
    rw [← Matrix.det_transpose, ← Matrix.det_transpose
      (Matrix.of fun i j : Fin R.length => f R[i] (c :: C)[j.1])]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j : Fin R.length => k (c :: C)[j.1]) ⟨0, hpos⟩ hk fun i j => rfl
  · rfl

variable {α β : OpenClosedBoundary L}

/-- Exchanging two neighbouring items gives the Koszul sign of their degrees for odd `d`. -/
theorem detValue_exchange (pre post : List (CellItem L W CI OI OO)) (x y : CellItem L W CI OI OO) :
    detValue (pre ++ y :: x :: post) =
      (if ((discColumn x).isSome || (endsRow x).isSome) &&
          ((discColumn y).isSome || (endsRow y).isSome) then -1 else 1) *
        detValue (pre ++ x :: y :: post) := by
  have hC : ∀ (p : List (CellItem L W CI OI OO)) u v,
      ((p ++ u :: v :: post).filterMap discColumn).length =
        ((p ++ v :: u :: post).filterMap discColumn).length := fun p u v =>
    (((List.Perm.swap _ _ _).append_left p).filterMap _).length_eq
  have hX : (-1 : ℚ) ^ crossings (pre ++ y :: x :: post) =
      (if ((discColumn x).isSome && (endsRow y).isSome) ||
          ((endsRow x).isSome && (discColumn y).isSome) then -1 else 1) *
        (-1) ^ crossings (pre ++ x :: y :: post) := by
    induction pre with
    | nil => cases x <;> cases y <;>
        simp [crossings, discColumn, endsRow, List.filterMap_cons, pow_add, pow_succ]
    | cons z pre ih =>
      rw [List.cons_append, List.cons_append, crossings, crossings, pow_add, pow_add, ih, hC]
      ring
  have hD : detPair endsEntry ((pre ++ y :: x :: post).filterMap endsRow)
      ((pre ++ y :: x :: post).filterMap discColumn) =
      (if ((discColumn x).isSome && (discColumn y).isSome) ||
          ((endsRow x).isSome && (endsRow y).isSome) then -1 else 1) *
        detPair endsEntry ((pre ++ x :: y :: post).filterMap endsRow)
          ((pre ++ x :: y :: post).filterMap discColumn) := by
    cases x <;> cases y <;>
      simp only [discColumn, endsRow, List.filterMap_append, List.filterMap_cons,
          Option.isSome_some,
        Option.isSome_none, Bool.and_self, Bool.or_self, Bool.and_false,
        Bool.and_true, Bool.or_false, Bool.false_or, Bool.false_eq_true, if_true,
        if_false, one_mul, neg_mul] <;>
      first | rfl | exact detPair_swap_row _ _ _ _ _ _ | exact detPair_swap_col _ _ _ _ _ _
  rw [detValue, detValue, pow_add, pow_add, hX, hD, hC pre x y]
  cases x <;> cases y <;> simp [discColumn, endsRow]

/-- Two items of degrees `d` and `-d` may be moved to the front. -/
theorem detValue_pair_front (pre post : List (CellItem L W CI OI OO)) (x y : CellItem L W CI OI OO)
    (hx : (discColumn x).isSome) (hy : (endsRow y).isSome) :
    detValue (pre ++ x :: y :: post) = detValue (x :: y :: (pre ++ post)) := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => rfl
  | append_singleton pre z ih =>
    rw [List.append_assoc, List.append_assoc]
    refine Eq.trans ?_ (ih (z :: post))
    have h1 := detValue_exchange pre (y :: post) x z
    have h2 := detValue_exchange (pre ++ [x]) post y z
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [h1, h2, ← mul_assoc]
    simp only [hx, hy, Bool.true_or, Bool.or_true, Bool.true_and]
    split <;> simp

/-- A disc and a node in front whose row and column reduce to one entry: they pair off. -/
theorem detValue_pair {l : List (CellItem L W CI OI OO)} {x y : CellItem L W CI OI OO}
    {v : List ℕ} {r : Option ℕ × ℕ} {t u : ℚ} (hx : discColumn x = some v)
    (hy : endsRow y = some r)
    (hD : detPair endsEntry (r :: l.filterMap endsRow) (v :: l.filterMap discColumn) = t * u) :
    detValue (x :: y :: l) =
      t * ((-1) ^ (crossings l + (l.filterMap discColumn).length.choose 2) * u) := by
  have hx' : endsRow x = none := by cases x <;> simp_all [discColumn, endsRow]
  have hy' : discColumn y = none := by cases y <;> simp_all [discColumn, endsRow]
  simp only [detValue, crossings, List.filterMap_cons, hx, hy, hx', hy', Option.isSome_some,
    Option.isSome_none, if_true, Bool.false_eq_true, if_false, zero_add, List.length_cons, hD,
    Nat.choose_succ_succ, Nat.choose_one_right]
  rw [show ((l.filterMap discColumn).length + crossings l +
      ((l.filterMap discColumn).length + (l.filterMap discColumn).length.choose 2)) =
      2 * (l.filterMap discColumn).length + (crossings l + (l.filterMap discColumn).length.choose 2)
    by ring, pow_add, pow_mul]
  simp
  ring

/-- The ends in a row are ends of its item. -/
theorem endsRow_subset {x : CellItem L W CI OI OO} {r : Option ℕ × ℕ} (h : endsRow x = some r) :
    r.2 ∈ x.ends ∧ ∀ p ∈ r.1, p ∈ x.ends := by
  cases x <;> simp [endsRow] at h <;> subst h <;> simp [CellItem.ends]

/-- The disc columns are the words of the items. -/
theorem discColumn_word {x : CellItem L W CI OI OO} {v : List ℕ} (h : discColumn x = some v) :
    v = x.word.map Prod.fst := by
  cases x <;> simp [discColumn] at h <;> subst h <;> simp [CellItem.word]

/-- Only the set of slots of a column matters. -/
theorem detPair_toFinset (R : List (Option ℕ × ℕ)) (C : List (List ℕ)) :
    detPair endsEntry R C = detPair (fun (r : Option ℕ × ℕ) (v : Finset ℕ) =>
      (if r.2 ∈ v then (1 : ℚ) else 0) -
        (match r.1 with | some a => if a ∈ v then 1 else 0 | none => 0)) R
      (C.map List.toFinset) := by
  conv_rhs => rw [← List.map_id R, detPair_map]
  exact detPair_congr fun r _ c _ => by obtain ⟨_ | a, b⟩ := r <;> simp [endsEntry]

/-- Renaming keeps the crossings. -/
theorem crossings_map (g : CellItem L W CI OI OO → CellItem L W CI OI OO)
    (hc : ∀ x, (discColumn (g x)).isSome = (discColumn x).isSome)
    (hr : ∀ x, (endsRow (g x)).isSome = (endsRow x).isSome) :
    ∀ l, crossings (l.map g) = crossings l ∧
      ((l.map g).filterMap discColumn).length = (l.filterMap discColumn).length
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := crossings_map g hc hr l
    refine ⟨by rw [List.map_cons, crossings, crossings, hr, h1, h2], ?_⟩
    have := hc x
    rcases h : discColumn (g x) with _ | v <;> rcases h' : discColumn x with _ | w <;>
      simp_all

/-- For odd `d` the value changes by the sign of each relation between cells of points. -/
theorem detValue_relation {d : ℤ} (hd : Odd d) {l l' : CellList α β} {c : ℤ}
    (h : CellRelation d l c l') (hl : l.IsNodal) (hp : ∀ x ∈ l, x.cellDim = 0) :
    detValue l = (c : ℚ) * detValue l' := by
  cases h with
  | rename =>
    rename_i f
    obtain ⟨h1, h2⟩ := crossings_map (CellItem.mapSlots f)
      (fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) =>
        by cases x <;> rfl) (fun x => by cases x <;> rfl) l
    have hR : (l.map (CellItem.mapSlots f)).filterMap endsRow =
        (l.filterMap endsRow).map fun r => (r.1.map f, f r.2) := by
      rw [List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun x _ => by cases x <;> rfl
    have hC : (l.map (CellItem.mapSlots f)).filterMap discColumn =
        (l.filterMap discColumn).map (List.map f) := by
      rw [List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun x _ => by
        cases x <;> simp [discColumn, CellItem.mapSlots]
    rw [detValue, detValue, h1, h2, hR, hC, detPair_map, Int.cast_one, one_mul]
    refine congrArg (_ * ·) (detPair_congr fun r _ v _ => ?_)
    obtain ⟨_ | a, b⟩ := r <;> simp [endsEntry]
  | exchange pre post x y =>
    rw [detValue_exchange pre post x y, ← mul_assoc]
    have hx := hp x (by simp)
    have hy := hp y (by simp)
    cases x <;> cases y <;>
      simp_all [CellItem.degree, CellItem.detCount, discColumn, endsRow, Int.negOnePow_odd]
  | rotate pre post q t =>
    have hq := hp (.disc (q :: t)) (by simp)
    have hlen : (q :: t).length - 3 = 0 := by simpa [CellItem.cellDim] using hq
    have e : CellItem.rotationSign (q :: t) = 1 := by
      have : t.length - 2 = 0 := by simpa using hlen
      simp [CellItem.rotationSign, this]
    rw [e, Int.cast_one, one_mul, detValue, detValue, detPair_toFinset, detPair_toFinset]
    have hx : ∀ p : CellList α β, crossings (p ++ .disc (q :: t) :: post) =
        crossings (p ++ .disc (t ++ [q]) :: post) := by
      intro p
      induction p with
      | nil => simp [crossings, endsRow]
      | cons z p ih => simp [crossings, discColumn, ih]
    have hq' : (q.1 :: t.map Prod.fst).toFinset = (t.map Prod.fst ++ [q.1]).toFinset := by
      ext; simp
    rw [hx]
    simp [List.filterMap_cons, discColumn, endsRow, -List.toFinset_cons, -List.toFinset_append, hq']
  | reverse pre post a b =>
    have hx : ∀ p : CellList α β, crossings (p ++ .edge a b :: post) =
        crossings (p ++ .edge b a :: post) := by
      intro p
      induction p with
      | nil => simp [crossings, endsRow]
      | cons z p ih => simp [crossings, List.filterMap_cons, discColumn, ih]
    rw [detValue, detValue, hx, Int.negOnePow_odd _ hd]
    simp only [List.filterMap_append, List.filterMap_cons, discColumn, endsRow]
    rw [detPair_neg_row endsEntry _ _ (some b, a) (some a, b) _
      (fun v _ => by simp [endsEntry])]
    simp
  | absorbBivalent pre post a b y la lb hyb =>
    set rest := pre ++ post with hrest
    have hsurf : CellList.IsNodal (CellItem.disc [(a, la), (b,
        lb)] :: CellItem.edge y a :: rest) :=
      hl.of_perm (List.perm_middle.trans ((List.perm_middle (l₁ := pre)).cons _))
    have hn := hsurf.nodup_ends
    simp only [List.map_cons, CellItem.ends, List.flatten_cons, List.nil_append,
      List.cons_append, List.nodup_cons, List.mem_cons, List.mem_flatten, List.mem_map,
      not_or, not_exists, not_and, forall_exists_index] at hn
    have hs := hsurf.nodup_slots
    simp only [CellList.slots, List.flatMap_cons, CellItem.word, List.nil_append, List.cons_append,
      List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hs
    have hslot : ∀ x ∈ rest, ∀ v, discColumn x = some v → a ∉ v ∧ b ∉ v := fun x hx v hv => by
      rw [discColumn_word hv]
      constructor <;> intro hm <;>
        [refine hs.1.2 ?_; refine hs.2.1 ?_] <;>
        obtain ⟨p, hp', hpe⟩ := List.mem_map.1 hm <;>
        exact List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨x, hx, hp'⟩, hpe⟩
    rw [detValue_pair_front pre post _ _ rfl rfl,
      detValue_pair (t := 1) (u := detPair endsEntry ((rest.map (CellItem.mapEnds fun x =>
        if x = b then y else x)).filterMap endsRow) ((rest.map (CellItem.mapEnds fun x =>
          if x = b then y else x)).filterMap discColumn)) rfl rfl ?_, Int.cast_one]
    · obtain ⟨h1, h2⟩ := crossings_map (CellItem.mapEnds fun x => if x = b then y else x)
        (fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) =>
          by cases x <;> rfl) (fun x => by cases x <;> rfl) rest
      rw [detValue, h1, h2]
    · let k : List ℕ → ℚ := fun v => if y ∈ v then 1 else 0
      have hk : k [a, b] = 0 := by simp [k, hn.1.1, hyb]
      show detPair endsEntry ((some y, a) :: _) ([a, b] :: _) = _
      rw [← detPair_add_col endsEntry k _ _ _ hk, detPair_cons_row fun v hv => ?_]
      · rw [one_mul,
          show endsEntry (some y, a) [a, b] + k [a, b] * endsEntry (some y, a) [a, b] = 1 by
            simp [endsEntry, k, hn.1.1, hyb], one_mul]
        have hR : (rest.map (CellItem.mapEnds fun x => if x = b then y else x)).filterMap endsRow =
            (rest.filterMap endsRow).map fun r =>
              (r.1.map (fun x => if x = b then y else x), if r.2 = b then y else r.2) := by
          rw [List.filterMap_map, List.map_filterMap]
          exact List.filterMap_congr fun x _ => by cases x <;> rfl
        have hC : (rest.map (CellItem.mapEnds fun x => if x = b then y else x)).filterMap
            discColumn =
            (rest.filterMap discColumn).map id := by
          rw [List.map_id, List.filterMap_map]
          exact List.filterMap_congr fun x _ => by cases x <;> rfl
        rw [hR, hC, detPair_map]
        refine detPair_congr fun r hr v hv => ?_
        obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.1 hr
        obtain ⟨z, hz, hzv⟩ := List.mem_filterMap.1 hv
        obtain ⟨hav, hbv⟩ := hslot z hz v hzv
        obtain ⟨hr2, hr1⟩ := endsRow_subset hxr
        have hne : ∀ e ∈ x.ends, e ≠ a ∧ e ≠ y := fun e he =>
          ⟨fun e' => hn.2.1 _ x ⟨hx, rfl⟩ (e' ▸ he), fun e' => hn.1.2 _ x ⟨hx, rfl⟩ (e' ▸ he)⟩
        obtain ⟨_ | p, q⟩ := r
        · obtain ⟨hqa, hqy⟩ := hne q hr2
          by_cases hq : q = b <;> simp [endsEntry, k, hq, hqa, hbv,
            Ne.symm hs.1.1]
        · obtain ⟨hqa, hqy⟩ := hne q hr2
          obtain ⟨hpa, hpy⟩ := hne p (hr1 p rfl)
          by_cases hq : q = b <;> by_cases hp' : p = b <;>
            simp [endsEntry, k, hq, hp', hqa, hpa, hbv,
              Ne.symm hs.1.1] <;> split <;> ring
      · obtain ⟨z, hz, hzv⟩ := List.mem_filterMap.1 hv
        obtain ⟨hav, hbv⟩ := hslot z hz v hzv
        simp [endsEntry, k, hav, hn.1.1, hyb]
  | absorbUnit pre post a b la lb q r hla hlast =>
    have hsurf : CellList.IsNodal (CellItem.disc [(b, lb)] :: CellItem.edge a b ::
        (pre ++ CellItem.disc [(a, la), q, r] :: post)) :=
      hl.of_perm (List.perm_middle.trans ((List.perm_middle (l₁ := pre)).cons _))
    set rest := pre ++ CellItem.disc [(a, la), q, r] :: post with hrest
    have hn := hsurf.nodup_ends
    simp only [List.map_cons, CellItem.ends, List.flatten_cons, List.nil_append,
      List.cons_append, List.nodup_cons, List.mem_cons, List.mem_flatten, List.mem_map,
      not_or, not_exists, not_and, forall_exists_index] at hn
    rw [detValue_pair_front pre (CellItem.disc [(a, la), q, r] :: post) _ _ rfl rfl,
      detValue_pair (t := 1) (u := detPair endsEntry (rest.filterMap endsRow)
        (rest.filterMap discColumn)) rfl rfl ?_, Int.cast_one]
    · have hx : ∀ p : CellList α β, crossings (p ++ .disc [(a, la), q, r] :: post) =
          crossings (p ++ .disc [q, r] :: post) := by
        intro p
        induction p with
        | nil => simp [crossings, endsRow]
        | cons z p ih => simp [crossings, discColumn, ih]
      rw [detValue, hrest, hx, detPair_toFinset, detPair_toFinset]
      simp only [List.filterMap_append, List.filterMap_cons, discColumn, endsRow, List.map_cons,
        List.map_nil, List.map_append, List.length_append, List.length_cons, one_mul]
      refine congrArg (_ * ·) ?_
      have hs := hsurf.nodup_slots
      simp only [hrest, CellList.slots, List.flatMap_cons, List.flatMap_append, CellItem.word,
        List.nil_append, List.cons_append, List.map_cons, List.map_append, List.nodup_cons] at hs
      have haS := hs.2
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons,
        not_or] at haS
      have key : ∀ p : List (List ℕ), (∀ v ∈ p, a ∉ v) →
          p.map List.toFinset = p.map fun v => v.toFinset.erase a := fun p hp' =>
        List.map_congr_left fun v hv => by simp [hp' v hv]
      have hcol : ∀ p : CellList α β, (∀ x ∈ p, a ∉ x.word.map Prod.fst) →
          ∀ v ∈ p.filterMap discColumn, a ∉ v := fun p hp' v hv => by
        obtain ⟨x, hx, hxv⟩ := List.mem_filterMap.1 hv
        rw [discColumn_word hxv]
        exact hp' x hx
      have hpre : ∀ x ∈ pre, a ∉ x.word.map Prod.fst := fun x hx hm => by
        obtain ⟨u, hu, hua⟩ := List.mem_map.1 hm
        exact haS.2.2 _ (List.mem_map.2 ⟨u, List.mem_flatMap.2 ⟨x, hx, hu⟩, hua⟩) _ (Or.inl rfl) rfl
      have hpost : ∀ x ∈ post, a ∉ x.word.map Prod.fst := fun x hx hm => by
        obtain ⟨u, hu, hua⟩ := List.mem_map.1 hm
        exact haS.2.1.1.2.2 (List.mem_map.2 ⟨u, List.mem_flatMap.2 ⟨x, hx, hu⟩, hua⟩)
      have e3 : ([a, q.1, r.1].toFinset).erase a = [q.1, r.1].toFinset := by
        have h' := haS.2.1.1
        simp [h'.1, h'.2.1]
      have hC : (pre.filterMap discColumn).map List.toFinset ++
          [q.1, r.1].toFinset :: (post.filterMap discColumn).map List.toFinset =
          ((pre.filterMap discColumn).map List.toFinset ++
          [a, q.1, r.1].toFinset :: (post.filterMap discColumn).map List.toFinset).map
            fun v => v.erase a := by
        rw [List.map_append, List.map_cons, e3, List.map_map, List.map_map, key _ (hcol pre hpre),
          key _ (hcol post hpost)]
        simp [Function.comp_def]
      rw [hC]
      conv_rhs => rw [← List.map_id (pre.filterMap endsRow ++ post.filterMap endsRow), detPair_map]
      refine detPair_congr fun u hu v _ => ?_
      obtain ⟨x, hx, hxu⟩ : ∃ x ∈ rest, endsRow x = some u := by
        rcases List.mem_append.1 hu with h | h <;> obtain ⟨x, hx, hxu⟩ := List.mem_filterMap.1 h <;>
          exact ⟨x, by simp [hrest, hx], hxu⟩
      obtain ⟨hu2, hu1⟩ := endsRow_subset hxu
      have hna : ∀ e ∈ x.ends, e ≠ a := fun e he e' => hn.1.2 _ x ⟨hx, rfl⟩ (e' ▸ he)
      obtain ⟨_ | p, w⟩ := u
      · simp [Finset.mem_erase, hna _ hu2]
      · simp [Finset.mem_erase, hna _ hu2, hna _ (hu1 p rfl)]
    · rw [detPair_cons fun r' hr' => ?_]
      · simp [endsEntry, hn.1.1, hrest]
      · obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.1 hr'
        obtain ⟨hr2, hr1⟩ := endsRow_subset hxr
        have hnb : ∀ e ∈ x.ends, e ≠ b := fun e he e' => hn.2.1 _ x ⟨hx, rfl⟩ (e' ▸ he)
        obtain ⟨_ | p, w⟩ := r'
        · simp [endsEntry, hnb _ hr2]
        · simp [endsEntry, hnb _ hr2, hnb _ (hr1 p rfl)]
  | absorbUnitPair pre post a b v lb hlb =>
    have hsurf : CellList.IsNodal (CellItem.disc [(b, lb)] :: CellItem.edge a b ::
        (pre ++ CellItem.disc [(a, some v)] :: post)) :=
      hl.of_perm (List.perm_middle.trans ((List.perm_middle (l₁ := pre)).cons _))
    set rest := pre ++ CellItem.disc [(a, some v)] :: post with hrest
    have hn := hsurf.nodup_ends
    simp only [List.map_cons, CellItem.ends, List.flatten_cons, List.nil_append,
      List.cons_append, List.nodup_cons, List.mem_cons, List.mem_flatten, List.mem_map,
      not_or, not_exists, not_and, forall_exists_index] at hn
    have hne : ∀ r ∈ rest.filterMap endsRow, r.2 ≠ a ∧ r.2 ≠ b ∧ ∀ p ∈ r.1, p ≠ a ∧ p ≠ b :=
      fun r hr => by
        obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.1 hr
        obtain ⟨hr2, hr1⟩ := endsRow_subset hxr
        have hna : ∀ e ∈ x.ends, e ≠ a ∧ e ≠ b := fun e he =>
          ⟨fun e' => hn.1.2 _ x ⟨hx, rfl⟩ (e' ▸ he), fun e' => hn.2.1 _ x ⟨hx, rfl⟩ (e' ▸ he)⟩
        exact ⟨(hna _ hr2).1, (hna _ hr2).2, fun p hp' => hna p (hr1 p hp')⟩
    have hnew : detValue (pre ++ .freeDisc v :: post) = 0 := by
      refine mul_eq_zero_of_right _ (detPair_zero_col (c := []) (by simp [discColumn]) fun r _ =>
          ?_)
      obtain ⟨_ | p, w⟩ := r <;> simp [endsEntry]
    rw [hnew, mul_zero, detValue_pair_front pre (CellItem.disc [(a, some v)] :: post) _ _ rfl rfl,
      detValue_pair (t := 1) (u := 0) rfl rfl ?_, mul_zero, mul_zero]
    rw [detPair_cons fun r hr => ?_, detPair_zero_col (c := [a]) (by simp [discColumn])
      fun r hr => ?_, mul_zero, mul_zero]
    · obtain ⟨h2, -, h1⟩ := hne r hr
      obtain ⟨_ | p, w⟩ := r
      · simp [endsEntry, h2]
      · simp [endsEntry, h2, (h1 p rfl).1]
    · obtain ⟨-, h2, h1⟩ := hne r hr
      obtain ⟨_ | p, w⟩ := r
      · simp [endsEntry, h2]
      · simp [endsEntry, h2, (h1 p rfl).2]
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    have := hp (.disc ((a, la) :: w)) (by simp)
    simp [CellItem.cellDim] at this
    omega
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    have := hp (.annulus c (v ++ (a, la) :: w)) (by simp)
    have := List.length_pos_iff.2 hv
    simp [CellItem.cellDim] at *
    omega

end DetValue

section Chains

variable {R : Type*} [CommRing R] {α β : OpenClosedBoundary L} {d m : ℤ}

/-- Whether all components of a list are points in their spaces of configurations. -/
def IsPointCell (l : List (CellItem L W CI OI OO)) : Prop :=
  ∀ x ∈ l, CellItem.cellDim x = 0

open Classical in
/-- The functional with the weight `w` on the cells of dimension zero and `0` on the others. -/
def pointValue (w : CellList α β → R) (d m : ℤ) : (NodalCell d α β m →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun s => if IsPointCell s.1 then w s.1 else 0

open Classical in
/-- The functional on a list that is a surface. -/
theorem pointValue_freeCell (w : CellList α β → R) {l : CellList α β} (hl : l.IsNodal)
    (hm : l.degree d = m) :
    pointValue w d m (freeCell R d α β m l) = if IsPointCell l then w l else 0 := by
  rw [freeCell, dif_pos ⟨hl, hm⟩]
  exact (Finsupp.linearCombination_single R _ _).trans (one_smul R _)

/-- Moving the ends does not change dimensions. -/
theorem cellDim_mapEnds (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    CellItem.cellDim (x.mapEnds f) = CellItem.cellDim x := by
  cases x <;> rfl

/-- Renaming slots does not change dimensions. -/
theorem cellDim_mapSlots (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    CellItem.cellDim (x.mapSlots f) = CellItem.cellDim x := by
  cases x <;> simp [CellItem.mapSlots, CellItem.cellDim]

/-- For a component of dimension zero the degree is a multiple of `d`. -/
theorem degree_dvd {x : CellItem L W CI OI OO} (h : CellItem.cellDim x = 0) : d ∣ x.degree d := by
  cases x <;> simp_all [CellItem.cellDim, CellItem.degree, CellItem.detCount]

/-- The relations with nonzero sign keep the dimension zero and dimensions above zero. -/
theorem relation_pointCell {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l') :
    (IsPointCell l → IsPointCell l') ∧ (¬ IsPointCell l → c = 0 ∨ ¬ IsPointCell l') := by
  cases h with
  | rename f =>
    refine ⟨fun hl => ?_, fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact (cellDim_mapSlots _ x).trans (hl x hx)
    · exact (cellDim_mapSlots _ z).symm.trans (hl' _ (List.mem_map_of_mem hz))
  | exchange pre post x y =>
    refine ⟨fun hl z hz => hl z ?_,
      fun hl => Or.inr fun hl' => hl fun z hz => hl' z ?_⟩ <;> simp at hz ⊢ <;> tauto
  | rotate pre post a t =>
    refine ⟨fun hl z hz => ?_, fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · have := hl (.disc (a :: t)) (by simp)
      simp at hz
      rcases hz with hz | rfl | hz
      · exact hl z (by simp [hz])
      · simpa [CellItem.cellDim] using this
      · exact hl z (by simp [hz])
    · have := hl' (.disc (t ++ [a])) (by simp)
      simp at hz
      rcases hz with hz | rfl | hz
      · exact hl' z (by simp [hz])
      · simpa [CellItem.cellDim] using this
      · exact hl' z (by simp [hz])
  | reverse pre post a b =>
    refine ⟨fun hl z hz => ?_,
      fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · simp at hz
      rcases hz with hz | rfl | hz
      · exact hl z (by simp [hz])
      · rfl
      · exact hl z (by simp [hz])
    · simp at hz
      rcases hz with hz | rfl | hz
      · exact hl' z (by simp [hz])
      · rfl
      · exact hl' z (by simp [hz])
  | absorbBivalent pre post a b y la lb h =>
    refine ⟨fun hl z hz => ?_, fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      refine (cellDim_mapEnds _ z').trans (hl z' ?_)
      simp at hz' ⊢
      tauto
    · have hz' : z ∈ pre ++ post ∨ z = .disc [(a, la), (b, lb)] ∨ z = .edge y a := by
        simp at hz ⊢
        tauto
      rcases hz' with hz' | rfl | rfl
      · exact (cellDim_mapEnds _ z).symm.trans (hl' _ (List.mem_map_of_mem hz'))
      · rfl
      · rfl
  | absorbUnit pre post a b la lb q r hla hlast =>
    refine ⟨fun hl z hz => ?_, fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · simp at hz
      rcases hz with hz | rfl | hz
      · exact hl z (by simp [hz])
      · rfl
      · exact hl z (by simp [hz])
    · simp at hz
      rcases hz with hz | rfl | rfl | rfl | hz
      · exact hl' z (by simp [hz])
      · rfl
      · rfl
      · rfl
      · exact hl' z (by simp [hz])
  | absorbUnitPair pre post a b x lb hlb =>
    refine ⟨fun hl z hz => ?_, fun hl => Or.inr fun hl' => hl fun z hz => ?_⟩
    · simp at hz
      rcases hz with hz | rfl | hz
      · exact hl z (by simp [hz])
      · rfl
      · exact hl z (by simp [hz])
    · simp at hz
      rcases hz with hz | rfl | rfl | rfl | hz
      · exact hl' z (by simp [hz])
      · rfl
      · rfl
      · rfl
      · exact hl' z (by simp [hz])
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    refine ⟨fun hl => absurd (hl (.disc ((a, la) :: w)) (by simp)) ?_, fun _ => Or.inl rfl⟩
    simp [CellItem.cellDim]
    omega
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    refine ⟨fun hl => absurd (hl (.annulus c (v ++ (a, la) :: w)) (by simp)) ?_,
      fun _ => Or.inl rfl⟩
    have := List.length_pos_iff.2 hv
    simp [CellItem.cellDim]
    omega

/-- A weight changing by the sign of each relation between cells of dimension zero gives a
functional on the chains. -/
theorem cellRelations_le_ker {w : CellList α β → R}
    (hw : ∀ {l l' : CellList α β} {c : ℤ}, CellRelation d l c l' → l.IsNodal → IsPointCell l →
      w l = (c : R) * w l') :
    cellRelations R d α β m ≤ LinearMap.ker (pointValue w d m) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro x ⟨l, c, l', ⟨hl, hm⟩, hrel, rfl⟩
  obtain ⟨h1, h2⟩ := relation_pointCell hrel
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, pointValue_freeCell w hl hm,
    smul_eq_mul, sub_eq_zero]
  by_cases hc : c = 0
  · subst hc
    by_cases hp : IsPointCell l
    · simp [hp, hw hrel hl hp]
    · simp [hp]
  · rw [pointValue_freeCell w (hrel.isNodal hl hc) ((hrel.degree_eq hc).trans hm)]
    by_cases hp : IsPointCell l
    · simp [hp, h1 hp, hw hrel hl hp]
    · rcases h2 hp with h | h
      · exact absurd h hc
      · simp [hp, h]

/-- A cell of dimension zero on which such a weight does not vanish is not zero. -/
theorem nodalClass_ne_zero {w : CellList α β → R}
    (hw : ∀ {l l' : CellList α β} {c : ℤ}, CellRelation d l c l' → l.IsNodal → IsPointCell l →
      w l = (c : R) * w l')
    {l : CellList α β} (hl : l.IsNodal) (hm : l.degree d = m) (hp : IsPointCell l)
    (h0 : w l ≠ 0) : nodalClass R d m l ≠ 0 := fun h => by
  have := cellRelations_le_ker hw ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, pointValue_freeCell w hl hm, if_pos hp] at this
  exact h0 this

/-- The signs of the relations between cells of dimension zero are powers of `(-1)^d`. -/
theorem relation_sign (hR : ∀ k : ℤ, d ∣ k → ((k.negOnePow : ℤ) : R) = 1)
    {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l') (hp : IsPointCell l) :
    (1 : R) = (c : R) * 1 := by
  rw [mul_one]
  cases h with
  | exchange pre post x y => exact (hR _ ((degree_dvd (hp x (by simp))).mul_right _)).symm
  | rotate pre post a t =>
    have := hp (.disc (a :: t)) (by simp)
    simp only [CellItem.cellDim] at this
    rw [CellItem.rotationSign, this]
    exact (hR 0 (dvd_zero d)).symm
  | reverse pre post a b => exact (hR d (dvd_refl d)).symm
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    have := hp (.disc ((a, la) :: w)) (by simp)
    simp [CellItem.cellDim] at this
    omega
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    have := hp (.annulus c (v ++ (a, la) :: w)) (by simp)
    have := List.length_pos_iff.2 hv
    simp [CellItem.cellDim] at *
    omega
  | _ => simp

/-- For even `d` the signs of `det^d` are invisible. -/
theorem signs_even (hd : Even d) (k : ℤ) (hk : d ∣ k) : ((k.negOnePow : ℤ) : R) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  simp [Int.negOnePow_even _ (hd.mul_right r)]

/-- Modulo two every sign is invisible. -/
theorem signs_modTwo (k : ℤ) : ((k.negOnePow : ℤ) : ZMod 2) = 1 := by
  rcases Int.even_or_odd k with h | h
  · simp [Int.negOnePow_even _ h]
  · simp [Int.negOnePow_odd _ h]

/-- Equal lists up to sign have proportional classes. -/
theorem nodalClass_relation {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l')
    (hl : l.IsNodal) (hm : l.degree d = m) :
    nodalClass R d m l = (c : R) • nodalClass R d m l' := by
  rw [nodalClass, nodalClass, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨l, c, l', ⟨hl, hm⟩, h, rfl⟩

/-- Every cell of dimension zero survives modulo two: the relations of such cells are changes of
representative, so these cells generate freely. -/
theorem pointCell_ne_zero {l : CellList α β} (hl : l.IsNodal) (hp : IsPointCell l) :
    nodalClass (ZMod 2) d (l.degree d) l ≠ 0 :=
  nodalClass_ne_zero (w := fun _ => 1)
    (fun h _ hp => relation_sign (fun k _ => signs_modTwo k) h hp)
    hl rfl hp one_ne_zero

/-- Relations between cells of dimension zero keep the Euler characteristic less the outgoing open
boundaries. -/
theorem relation_detCount {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l')
    (hp : IsPointCell l) :
    (l.map CellItem.detCount).sum = (l'.map CellItem.detCount).sum := by
  have hm : ∀ (f : ℕ → ℕ) (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), (x.mapEnds f).detCount = x.detCount ∧
        (x.mapSlots f).detCount = x.detCount := fun f x => by
    cases x <;> simp [CellItem.mapEnds, CellItem.mapSlots, CellItem.detCount]
  cases h with
  | rename f => simp [Function.comp_def, hm]
  | exchange pre post x y => simp; omega
  | rotate pre post a t => simp [CellItem.detCount]
  | reverse pre post a b => simp [CellItem.detCount]
  | absorbBivalent pre post a b y la lb h =>
    simp only [List.map_map, Function.comp_def, hm, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    show (pre.map CellItem.detCount).sum + (1 + (-1 + (post.map CellItem.detCount).sum)) = _
    exact (add_assoc _ _ _).symm.trans (by simp)
  | absorbUnit pre post a b la lb q r hla hlast => simp [CellItem.detCount]
  | absorbUnitPair pre post a b x lb hlb => simp [CellItem.detCount]
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    have := hp (.disc ((a, la) :: w)) (by simp)
    simp [CellItem.cellDim] at this
    omega
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    have := hp (.annulus c (v ++ (a, la) :: w)) (by simp)
    have := List.length_pos_iff.2 hv
    simp [CellItem.cellDim] at *
    omega

/-- Cells of dimension zero of different Euler characteristic are independent: no relation
identifies them. -/
theorem pointCells_independent (hd : Even d) {l l' : CellList α β} (hl : l.IsNodal)
    (hl' : l'.IsNodal) (hm : l.degree d = m) (hm' : l'.degree d = m) (hp : IsPointCell l)
    (hp' : IsPointCell l')
    (hne : (l.map CellItem.detCount).sum ≠ (l'.map CellItem.detCount).sum) {a b : R}
    (h : a • nodalClass R d m l + b • nodalClass R d m l' = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ k : ℤ,
      a * (if (l.map CellItem.detCount).sum = k then 1 else 0) +
        b * (if (l'.map CellItem.detCount).sum = k then 1 else 0) = 0 := fun k => by
    let w : CellList α β → R := fun x => if (x.map CellItem.detCount).sum = k then 1 else 0
    have hw : cellRelations R d α β m ≤ LinearMap.ker (pointValue w d m) :=
      cellRelations_le_ker fun {x x' c} hr _ hpx => by
        have hc := relation_sign (R := R) (signs_even hd) hr hpx
        rw [mul_one] at hc
        simp only [w, relation_detCount hr hpx, ← hc, one_mul]
    rw [nodalClass, nodalClass, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero] at h
    have := LinearMap.mem_ker.1 (hw h)
    rwa [map_add, map_smul, map_smul, pointValue_freeCell w hl hm, pointValue_freeCell w hl' hm',
      if_pos hp, if_pos hp', smul_eq_mul, smul_eq_mul] at this
  have h₁ := key (l.map CellItem.detCount).sum
  have h₂ := key (l'.map CellItem.detCount).sum
  simp [hne, hne.symm] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Chains

/-- The closed object with no intervals. -/
def emptyObj (L : Type*) : OpenClosedBoundary L := openObj (Fin.elim0 : Fin 0 → L) Fin.elim0

/-- The annulus with two free boundaries of the branes `x` and `y`. -/
def freeAnnulus (x y : L) (a b : ℕ) : CellList (emptyObj L) (emptyObj L) :=
  [.disc [(0, some x), (1, some y)], .edge a b]

/-- The annulus with two free boundaries is a surface of degree zero. -/
theorem freeAnnulus_isSurface (d : ℤ) (x y : L) (a b : ℕ)
    (h : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) :
    (freeAnnulus x y a b).IsSurface ∧ (freeAnnulus x y a b).degree d = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp [freeAnnulus, CellList.IsStable]; grind⟩, ?_⟩
    all_goals intros
    all_goals try (rename_i h; simp [freeAnnulus] at h)
    all_goals simp_all [List.mem_cons, freeAnnulus, emptyObj, openObj, CellList.slots,
        CellItem.word, CellItem.ends,
        CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
        CellList.labelAfter, CellList.labelBefore, CellList.next, List.formPerm, List.lookup,
        List.filterMap_cons, CellList.closedInSlots,
        CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, CellItem.nextSlot, List.Perm.swap]
    all_goals (rename_i z ha; rcases ha with rfl | rfl <;> simp at h)

/-- For odd `d` the annulus with two free boundaries of one brane is zero: exchanging them
changes the sign of the determinant. -/
theorem freeAnnulus_odd (x : L) :
    nodalClass ℚ 1 0 (freeAnnulus x x 0 1) = 0 := by
  have e : (freeAnnulus x x 0 1).map (CellItem.mapSlots (Equiv.swap 0 1)) =
      ([.disc [(1, some x), (0, some x)], .edge 1 0] : CellList (emptyObj L) (emptyObj L)) := by
    simp [freeAnnulus, CellItem.mapSlots]
  have h1 := freeAnnulus_isSurface 1 x x 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h2 := freeAnnulus_isSurface 1 x x 1 0 (Or.inr ⟨rfl, rfl⟩)
  have hs : CellList.IsNodal
      ([.disc [(1, some x), (0, some x)], .edge 1 0] : CellList (emptyObj L) (emptyObj L)) ∧
      CellList.degree ([.disc [(1, some x), (0, some x)], .edge 1 0] :
        CellList (emptyObj L) (emptyObj L)) 1 = 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals intros
    all_goals try (rename_i h; simp at h)
    all_goals simp_all [List.mem_cons, emptyObj, openObj, CellList.slots, CellItem.word,
        CellItem.ends,
        CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
        CellList.labelAfter, CellList.labelBefore, CellList.next, List.formPerm, List.lookup,
        List.filterMap_cons, CellList.closedInSlots,
        CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, CellItem.nextSlot]
    all_goals (rename_i z ha hb; rcases ha with rfl | rfl <;> simp at hb)
  have r1 := nodalClass_relation (R := ℚ) (m := 0)
    (CellRelation.rename (d := 1) (freeAnnulus x x 0 1) (Equiv.swap 0 1)) h1.1.toIsNodal h1.2
  rw [e] at r1
  have r2 := nodalClass_relation (R := ℚ) (m := 0)
    (CellRelation.rotate (d := 1) [] [.edge 1 0] (1, some x) [(0, some x)]) hs.1 hs.2
  have r3 := nodalClass_relation (R := ℚ) (m := 0)
    (CellRelation.reverse (d := 1) [.disc [(0, some x), (1, some x)]] [] 1 0) h2.1.toIsNodal h2.2
  simp only [freeAnnulus, List.nil_append, List.cons_append] at r1 r2 r3 ⊢
  rw [r2, r3] at r1
  have : (2 : ℚ) • nodalClass ℚ 1 0 (freeAnnulus x x 0 1) = 0 := by
    rw [two_smul]
    show nodalClass ℚ 1 0 ([.disc [(0, some x), (1, some x)], .edge 0 1] :
        CellList (emptyObj L) (emptyObj L)) + _ = 0
    nth_rewrite 1 [r1]
    simp [freeAnnulus, CellItem.rotationSign, Int.negOnePow_one]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- For even `d` it is not zero, and neither is it modulo two. -/
theorem freeAnnulus_ne_zero (x y : L) :
    nodalClass ℚ 2 0 (freeAnnulus x y 0 1) ≠ 0 ∧ nodalClass (ZMod 2) 1 0 (freeAnnulus x y 0 1) ≠ 0
        := by
  have hp : IsPointCell (freeAnnulus x y 0 1) := by simp [IsPointCell, freeAnnulus,
      CellItem.cellDim]
  exact ⟨nodalClass_ne_zero (fun h _ hq => relation_sign (signs_even even_two) h hq)
      (freeAnnulus_isSurface 2 x y 0 1 (Or.inl ⟨rfl, rfl⟩)).1.toIsNodal
      (freeAnnulus_isSurface 2 x y 0 1 (Or.inl ⟨rfl, rfl⟩)).2 hp one_ne_zero,
    nodalClass_ne_zero (fun h _ hq => relation_sign (fun k _ => signs_modTwo k) h hq)
      (freeAnnulus_isSurface 1 x y 0 1 (Or.inl ⟨rfl, rfl⟩)).1.toIsNodal
      (freeAnnulus_isSurface 1 x y 0 1 (Or.inl ⟨rfl, rfl⟩)).2 hp one_ne_zero⟩

/-- For odd `d` the identity strip is not zero over `ℚ`: the signs of the relations agree with
the action on the determinant, which does not kill the strip. -/
theorem strip_ne_zero {d : ℤ} (hd : Odd d) (s t : L) :
    nodalClass ℚ d 0 ([.disc [(0, some t), (1, some s)], .openOut (0 : Fin 1) 1,
      .openIn (0 : Fin 1) 0] :
        CellList (openObj (fun _ : Fin 1 => s) fun _ => t) (openObj (fun _ :
            Fin 1 => s) fun _ => t))
      ≠ 0 := by
  refine nodalClass_ne_zero (w := detValue) (fun h hl hp => detValue_relation hd h hl hp)
    (strip_isSurface d s t).1.toIsNodal (strip_isSurface d s t).2
    (by simp [IsPointCell, CellItem.cellDim]) ?_
  simp [detValue, detPair, crossings, discColumn, endsRow, endsEntry, List.filterMap_cons]
  exact one_ne_zero

/-- The identity strip with a further point, filled by the unit. -/
def unitStrip (s t : L) :
    CellList (openObj (fun _ : Fin 1 => s) fun _ => t) (openObj (fun _ : Fin 1 => s) fun _ => t) :=
  [.disc [(3, some s)], .edge 2 3, .disc [(2, some s), (0, some t), (1, some s)],
    .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0]

/-- It is a surface of degree zero. -/
theorem unitStrip_isNodal (d : ℤ) (s t : L) :
    (unitStrip s t).IsNodal ∧ (unitStrip s t).degree d = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals intros
  all_goals try (rename_i h; simp [unitStrip] at h)
  all_goals try (injection h with h h'; subst h h')
  all_goals simp_all [unitStrip, List.mem_cons, openObj, CellList.slots, CellItem.word,
    CellItem.ends, CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex,
    CellItem.openOutIndex, CellList.labelAfter, CellList.labelBefore, CellList.next,
    List.formPerm, List.lookup, List.filterMap_cons, List.finRange_succ, Fin.eq_zero,
    CellList.closedInSlots, CellList.degree, CellItem.degree, CellItem.cellDim,
    CellItem.detCount, CellItem.nextSlot, Equiv.swap_apply_def,
    Equiv.Perm.mul_def, Equiv.symm_swap]
  · exact List.perm_iff_count.2 fun x => by simp [List.count_cons]; ring
  · rcases ‹_ ∨ _› with rfl | rfl <;> simp
  · rename_i z hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp at h

/-- Gluing the unit to the product gives the identity, which is not zero. -/
theorem unit_glued_ne_zero {d : ℤ} (hd : Odd d) (s t : L) :
    nodalClass ℚ d 0 (unitStrip s t) ≠ 0 := by
  have h := nodalClass_relation (R := ℚ) (m := 0) (CellRelation.absorbUnit (d := d)
    (α := openObj (fun _ : Fin 1 => s) fun _ => t) (β := openObj (fun _ : Fin 1 => s) fun _ => t)
    [] [.openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0] 2 3 (some s) (some s) (0, some t)
    (1, some s) rfl rfl) (unitStrip_isNodal d s t).1 (unitStrip_isNodal d s t).2
  rw [Int.cast_one, one_smul] at h
  exact h ▸ strip_ne_zero hd s t

/-- Moving the first point of a square to the end is odd, of a triangle even. -/
theorem rotationSign_four :
    CellItem.rotationSign [(0, some true), (1, some true), (2, some true), (3, some true)] = -1 ∧
      CellItem.rotationSign [(0, some true), (1, some true), (2, some true)] = 1 := by
  simp [CellItem.rotationSign]

/-- For odd `d` discs anticommute: their lines have degree `d`. -/
theorem exchange_discs :
    CellRelation 1 ([CellItem.freeDisc true, CellItem.freeDisc false] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      (-1) [CellItem.freeDisc false, CellItem.freeDisc true] := by
  simpa [CellItem.degree, CellItem.cellDim, CellItem.detCount] using
    CellRelation.exchange (d := 1) ([] : CellList (⟨0, 0, Fin.elim0,
        Fin.elim0⟩ : OpenClosedBoundary Bool)
      (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) [] (.freeDisc true) (.freeDisc
          false)

/-- For odd `d` turning a node round changes the sign, as it negates a row of the coboundary. -/
theorem reverse_node :
    CellRelation 1 ([CellItem.edge 0 1] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      (-1) [CellItem.edge 1 0] := by
  simpa using
    CellRelation.reverse (d := 1) ([] : CellList (⟨0, 0, Fin.elim0,
        Fin.elim0⟩ : OpenClosedBoundary Bool)
      (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) [] 0 1

/-- A disc with two points and the node into it are absorbed with sign `+1`: the entry of the
coboundary is `1`. -/
theorem absorb_bivalent :
    CellRelation 3 ([CellItem.disc [(0, some true), (1, some false)], CellItem.edge 2 0,
      CellItem.edge 1 3] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      1 [CellItem.edge 2 3] := by
  simpa [CellItem.mapEnds] using
    CellRelation.absorbBivalent (d := 3) ([] : CellList (⟨0, 0, Fin.elim0,
        Fin.elim0⟩ : OpenClosedBoundary Bool)
      (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) [.edge 1 3] 0 1 2 (some true)
      (some false) (by decide)

/-- The unit glued to a triangle is not set to zero: that is for larger discs. -/
theorem unit_triangle_not_zero :
    ¬ CellRelation 1 ([CellItem.disc [(1, some true)], CellItem.edge 0 1,
      CellItem.disc [(0, some true), (2, some true), (3, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      0 [] := by
  intro h
  generalize hl : ([CellItem.disc [(1, some true)], CellItem.edge 0 1,
    CellItem.disc [(0, some true), (2, some true), (3, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) = l at h
  generalize hl' : ([] : CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
    (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) = l' at h
  generalize hc : (0 : ℤ) = c at h
  cases h <;> simp_all
  grind

/-- The unit glued to an annulus at the marked point is not set to zero: the marked point then
faces a free boundary, as in figure 9 of the source. -/
theorem unit_marked_point_not_zero :
    ¬ CellRelation 1 ([CellItem.disc [(1, some true)], CellItem.edge 0 1,
      CellItem.annulus 0 [(0, some true), (2, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      0 [] := by
  intro h
  generalize hl : ([CellItem.disc [(1, some true)], CellItem.edge 0 1,
    CellItem.annulus 0 [(0, some true), (2, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) = l at h
  generalize hl' : ([] : CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
    (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) = l' at h
  generalize hc : (0 : ℤ) = c at h
  cases h <;> simp_all
  rename_i v w hv _ _
  obtain ⟨-, ⟨ha, -⟩, -, e⟩ := hl
  rcases v with _ | ⟨p, _ | ⟨q, v⟩⟩ <;> simp_all
  omega

/-- A circle without brane and without marked point is none. -/
theorem unmarked_circle_not_isSurface :
    ¬ CellList.IsSurface ([CellItem.disc [(0, none), (1, none)], CellItem.edge 0 1] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) := fun h => by
  obtain ⟨b, hb, -⟩ := h.toIsNodal.closed_face 0 (by decide) rfl
  simp [CellList.closedInSlots, CellItem.closedInIndex] at hb

/-- For `d = 1` the identity strip of one interval is not zero over `ℚ`. -/
theorem strip_class_ne_zero :
    nodalClass ℚ 1 0 ([CellItem.disc [(0, some true), (1, some false)], CellItem.openOut 0 1,
      CellItem.openIn 0 0] :
      CellList (⟨0, 1, fun _ => false, fun _ => true⟩ : OpenClosedBoundary Bool)
        (⟨0, 1, fun _ => false, fun _ => true⟩ : OpenClosedBoundary Bool)) ≠ 0 :=
  strip_ne_zero (d := 1) odd_one false true

/-- The pairing has degree `d`, the copairing `-d`, and an annulus with two points one. -/
theorem degree_values :
    CellList.degree ([CellItem.disc [(0, some true), (1, some false)], CellItem.openIn 0 0,
      CellItem.openIn 1 1] :
      CellList (⟨0, 2, ![false, true], ![true, false]⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) 5 = 5 ∧
    CellList.degree ([CellItem.disc [(0, some false), (1, some true)], CellItem.openOut 0 0,
      CellItem.openOut 1 1] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 2, ![false, true], ![true, false]⟩ : OpenClosedBoundary Bool)) 5 = -5 ∧
    CellList.degree ([CellItem.annulus 0 [(0, some true), (1, some false)], CellItem.openIn 0 0,
      CellItem.openIn 1 1] :
      CellList (⟨0, 2, ![false, true], ![true, false]⟩ : OpenClosedBoundary Bool)
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) 5 = 1 := by
  simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- A circle with two marked points is none. -/
theorem two_marks_not_isSurface :
    ¬ CellList.IsSurface ([CellItem.disc [(0, none), (1, none)], CellItem.closedIn 0 0,
      CellItem.closedIn 1 1] :
      CellList (⟨2, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) := fun h =>
  absurd (h.toIsNodal.closed_face_unique 0 (by decide) 1 (by decide) ⟨1, rfl⟩) (by decide)

/-- The annulus between free boundaries on two different branes: the branes cross at the node. -/
theorem two_branes_isSurface :
    CellList.IsSurface ([CellItem.disc [(0, some true), (1, some false)], CellItem.edge 0 1] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) :=
  (freeAnnulus_isSurface 1 true false 0 1 (Or.inl ⟨rfl, rfl⟩)).1

/-- A disc whose node joins two different branes on the same side is no surface. -/
theorem wrong_labels_not_isSurface :
    ¬ CellList.IsSurface ([.disc [(0, some true), (1, some true)], .disc [(2, some false),
      (3, some false)], .edge 0 2, .edge 1 3] : CellList (emptyObj Bool) (emptyObj Bool)) :=
  fun h => by
    have := (h.toIsNodal.edge_labels 0 2 (by simp)).1
    simp [CellList.labelAfter, CellList.labelBefore, CellList.next, CellItem.word,
        CellItem.nextSlot, List.formPerm,
      List.lookup, Equiv.Perm.mul_apply, mul_inv_rev, Equiv.swap_apply_def,
          ← Equiv.Perm.inv_def] at this

/-- A slot met by two nodes is no surface. -/
theorem double_node_not_isSurface :
    ¬ CellList.IsSurface ([.disc [(0, some true), (1, some true)], .edge 0 1, .edge 0 1] :
      CellList (emptyObj Bool) (emptyObj Bool)) := fun h => by
  simpa [CellList.slots, CellItem.word, CellItem.ends] using h.toIsNodal.ends_perm.length_eq

section Circles

open CellList CellItem

/-- One closed boundary. -/
abbrev circle : OpenClosedBoundary Bool := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- No boundary. -/
abbrev nothing : OpenClosedBoundary Bool := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- One open boundary from `false` to `true`. -/
abbrev chord : OpenClosedBoundary Bool := ⟨0, 1, fun _ => false, fun _ => true⟩

/-- Two open boundaries, from `false` to `true` and back. -/
abbrev loops : OpenClosedBoundary Bool := ⟨0, 2, ![false, true], ![true, false]⟩

/-- The disc with two outgoing boundaries, the copairing. -/
abbrev copairing : CellList nothing loops :=
  [.disc [(0, some false), (1, some true)], .openOut 0 0, .openOut 1 1]

/-- The thin annulus, the identity of a closed boundary. -/
abbrev thinAnnulus : CellList circle circle := [.annulus 0 [(0, none)], .closedIn 0 0]

/-- The disc bounded by an incoming closed boundary. -/
abbrev cap : CellList circle nothing := [.disc [(0, none)], .closedIn 0 0]

/-- The annulus between an incoming closed boundary and a free boundary on the brane `true`. -/
abbrev rim : CellList circle nothing :=
  [.disc [(0, none), (1, some true), (2, none)], .edge 1 2, .closedIn 0 0]

/-- The thin annulus is a surface. -/
theorem isSurface_thinAnnulus : IsSurface thinAnnulus :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, fun c a h => by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩, fun a ha _ => ⟨0, by decide, by
    simp [slots, word] at ha
    subst ha
    exact .refl _ _⟩, fun a ha b hb _ => by
    simp [closedInSlots, closedInIndex] at ha hb
    omega⟩, by simp [IsStable]⟩

/-- The disc on an incoming closed boundary is a surface. -/
theorem isSurface_cap : IsSurface cap :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, fun c a h => by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩, fun a ha _ => ⟨0, by decide, by
    simp [slots, word] at ha
    subst ha
    exact .refl _ _⟩, fun a ha b hb _ => by
    simp [closedInSlots, closedInIndex] at ha hb
    omega⟩, by simp [IsStable]⟩

/-- The annulus with a free rim is a surface: around a node the branes cross over, and the
closed circle passes the node and has one marked point. -/
theorem isSurface_rim : IsSurface rim :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    fun a b h => by
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by simpa using h
    exact ⟨rfl, rfl⟩, by simp, by simp, fun c a h => by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩, fun a ha h => by
    refine ⟨0, by decide, ?_⟩
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl
    · exact .refl _ _
    · exact absurd h (by decide)
    · exact ⟨1, rfl⟩, fun a ha b hb _ => by
    simp [closedInSlots, closedInIndex] at ha hb
    omega⟩, by simp [IsStable]⟩

/-- Two closed boundaries. -/
abbrev twoCircles : OpenClosedBoundary Bool := ⟨2, 0, Fin.elim0, Fin.elim0⟩

/-- The surface from two circles to one, an annulus pinched at a node: each incoming circle meets
the node, and has one marked point. -/
abbrev pants : CellList twoCircles circle :=
  [.annulus 0 [(0, none), (1, none), (2, none), (3, none)], .edge 0 2, .closedIn 0 1, .closedIn 1 3]

/-- Incoming circles may meet nodes, as in the pair of pants. -/
theorem isSurface_pants : IsSurface pants :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    fun a b h => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 2 := by simpa using h
    exact ⟨rfl, rfl⟩, by simp, by simp, fun c a h => by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : c = 0 ∧ a = 1 ∨ c = 1 ∧ a = 3 := by simpa using h
    all_goals exact ⟨rfl, rfl⟩, fun a ha _ => by
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [⟨1, by decide, 1, rfl⟩, ⟨1, by decide, 0, rfl⟩, ⟨3, by decide, 1, rfl⟩,
      ⟨3, by decide, 0, rfl⟩], fun a ha b hb h => by
    obtain ⟨i, rfl⟩ := h
    have hf : pants.faceStep * pants.faceStep = 1 :=
      Equiv.ext fun n => by
        rcases n with _ | _ | _ | _ | n
        iterate 4 rfl
        have h : pants.faceStep (n + 4) = n + 4 := rfl
        rw [Equiv.Perm.mul_apply, h, h, Equiv.Perm.one_apply]
    have h2 (k : ℤ) : pants.faceStep ^ (2 * k) = 1 := by rw [zpow_mul, zpow_two, hf, one_zpow]
    obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
    · rw [h2, Equiv.Perm.one_apply]
    · rw [zpow_add_one, h2, one_mul] at hb
      simp [closedInSlots, closedInIndex] at ha
      rcases ha with rfl | rfl
      exacts [absurd hb (by decide), absurd hb (by decide)]⟩, by simp [IsStable]⟩

/-- The strip with its branes exchanged is no surface on the same boundaries. -/
theorem not_isSurface_wrongBrane :
    ¬ IsSurface ([.disc [(0, some false), (1, some true)], .openOut 0 1, .openIn 0 0] :
      CellList chord chord) := fun h => by
  simpa [labelAfter, word] using (h.toIsNodal.openIn_labels 0 0 (by simp)).2

/-- A boundary cannot be left out. -/
theorem not_isSurface_nil : ¬ IsSurface ([] : CellList circle nothing) := fun h => by
  simpa using h.toIsNodal.closedIn_perm

/-- Every slot carries a node or a boundary. -/
theorem not_isSurface_bareSlot :
    ¬ IsSurface ([.disc [(0, some true)]] : CellList nothing nothing) := fun h => by
  simpa [slots, word, ends] using h.toIsNodal.ends_perm

/-- A disc without marked points is `freeDisc`, with its brane; a disc with no slots and no
brane is no surface. -/
theorem not_isSurface_emptyDisc :
    ¬ CellList.IsSurface ([CellItem.disc []] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) := fun h =>
  h.toIsNodal.disc_ne_nil [] (by simp) rfl

/-- An annulus has at least the slot facing the marked point. -/
theorem not_isSurface_emptyAnnulus :
    ¬ CellList.IsSurface ([CellItem.annulus 0 []] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)) := fun h =>
  h.toIsNodal.annulus_ne_nil 0 [] (by simp) rfl

/-- The thin annulus has degree `0`, the cap `d`, the copairing `-d`. -/
theorem degree_circles (d : ℤ) :
    CellList.degree thinAnnulus d = 0 ∧ CellList.degree cap d = d ∧
      CellList.degree rim d = 0 ∧ CellList.degree copairing d = -d := by
  simp [CellList.degree, CellItem.degree, cellDim, detCount]

/-- The disc without marked points is a surface, of degree `d`. -/
theorem isSurface_freeDisc (d : ℤ) :
    IsSurface ([.freeDisc true] : CellList nothing nothing) ∧
      CellList.degree ([.freeDisc true] : CellList nothing nothing) d = d := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp [slots, word],
    by simp [closedInSlots, closedInIndex]⟩, by simp [IsStable]⟩, ?_⟩
  simp [CellList.degree, CellItem.degree, cellDim, detCount]

/-- With `d = 0` the degree is the dimension, so no surface has negative degree. -/
theorem cellChains_subsingleton {B : Type*} (K : Type*) [CommRing K] (α β : OpenClosedBoundary B)
    {m : ℤ} (hm : m < 0) : Subsingleton (CellGroup K 0 α β m) := by
  have : IsEmpty (SurfaceCell 0 α β m) := ⟨fun z => by
    have h0 : ∀ x ∈ z.1, 0 ≤ CellItem.degree 0 x := fun x hx => by
      cases x with
      | annulus c w =>
        have := List.length_pos_iff.2 (z.2.1.toIsNodal.annulus_ne_nil c w hx)
        simp [CellItem.degree, cellDim, detCount]
        omega
      | _ => simp [CellItem.degree, cellDim, detCount]
    have h1 : 0 ≤ CellList.degree z.1 0 := List.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact h0 x hx
    have := z.2.2
    omega⟩
  infer_instance

end Circles

section ZeroLaws

open CellList CellItem

/-- One open boundary from `true` to itself. -/
abbrev oneLoop : OpenClosedBoundary Bool := ⟨0, 1, fun _ => true, fun _ => true⟩

/-- Three open boundaries from `true` to itself. -/
abbrev threeLoops : OpenClosedBoundary Bool := ⟨0, 3, fun _ => true, fun _ => true⟩

/-- The unit glued to a square, whose three other points are incoming. -/
abbrev unitSquare : CellList threeLoops nothing :=
  [.disc [(4, some true)], .edge 0 4,
    .disc [(0, some true), (1, some true), (2, some true), (3, some true)],
    .openIn 0 1, .openIn 1 2, .openIn 2 3]

/-- The unit glued to an annulus away from the marked point, where an incoming point sits. -/
abbrev unitAnnulus : CellList oneLoop circle :=
  [.disc [(2, some true)], .edge 1 2, .annulus 0 [(0, some true), (1, some true)], .openIn 0 0]

/-- The unit glued to a square is a surface, of degree `1 + d`. -/
theorem unitSquare_isNodal (d : ℤ) :
    IsNodal unitSquare ∧ CellList.degree unitSquare d = 1 + d := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    ?_, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩, ?_⟩
  · intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 4 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro o a h
    have : o = 0 ∧ a = 1 ∨ o = 1 ∧ a = 2 ∨ o = 2 ∧ a = 3 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp [CellList.degree, CellItem.degree, cellDim, detCount]
    ring

/-- The unit glued to an annulus away from the marked point is a surface, of degree one. -/
theorem unitAnnulus_isNodal (d : ℤ) :
    IsNodal unitAnnulus ∧ CellList.degree unitAnnulus d = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    ?_, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩, ?_⟩
  · intro a b h
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp [CellList.degree, CellItem.degree, cellDim, detCount]

/-- The unit glued to a square is zero in the chains, over every ring and for every `d`. -/
theorem nodalClass_unitSquare (R : Type) [CommRing R] (d : ℤ) :
    nodalClass R d (1 + d) unitSquare = 0 := by
  refine (nodalClass_relation (R := R) (CellRelation.unitAtDisc (d := d) (α := threeLoops)
    (β := nothing) [] [.openIn 0 1, .openIn 1 2, .openIn 2 3] 0 4 (some true) (some true)
    [(1, some true), (2, some true), (3, some true)] (by decide) rfl rfl)
    (unitSquare_isNodal d).1 (unitSquare_isNodal d).2).trans ?_
  simp

/-- The unit glued to an annulus away from the marked point is zero in the chains. -/
theorem nodalClass_unitAnnulus (R : Type) [CommRing R] (d : ℤ) :
    nodalClass R d 1 unitAnnulus = 0 := by
  refine (nodalClass_relation (R := R) (CellRelation.unitAtAnnulus (d := d) (α := oneLoop)
    (β := circle) [] [.openIn 0 0] 1 2 (some true) (some true) 0 [(0, some true)] []
    (by decide) rfl rfl) (unitAnnulus_isNodal d).1 (unitAnnulus_isNodal d).2).trans ?_
  simp

/-- The two zero laws: a unit on a square, and on an annulus away from the marked point. -/
theorem unit_zero_laws :
    CellRelation 1 ([CellItem.disc [(4, some true)], CellItem.edge 0 4,
      CellItem.disc [(0, some true), (1, some true), (2, some true), (3, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      0 [] ∧
    CellRelation 1 ([CellItem.disc [(2, some true)], CellItem.edge 1 2,
      CellItem.annulus 0 [(0, some true), (1, some true)]] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool))
      0 [] :=
  ⟨CellRelation.unitAtDisc [] [] 0 4 (some true) (some true)
    [(1, some true), (2, some true), (3, some true)] (by decide) rfl rfl,
  CellRelation.unitAtAnnulus [] [] 1 2 (some true) (some true) 0 [(0, some true)] [] (by decide)
    rfl rfl⟩

end ZeroLaws

/-- Every component of a surface has a free boundary or meets an incoming closed boundary: it is
a disc without marked points, or one of its slots is followed by a brane or lies on the circle of
an incoming closed boundary. -/
theorem component_boundary {α β : OpenClosedBoundary L} {l : CellList α β} (h : l.IsSurface)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ l) {v : List ℕ} (hv : componentSlots x = some v) :
    (∃ y, x = .freeDisc y) ∨ ∃ a ∈ v, (∃ y, l.labelAfter a = some y) ∨
      ∃ b ∈ l.closedInSlots, l.faceStep.SameCycle a b := by
  have key : x.word ≠ [] → v = x.word.map Prod.fst → ∃ a ∈ v, (∃ y, l.labelAfter a = some y) ∨
      ∃ b ∈ l.closedInSlots, l.faceStep.SameCycle a b := fun hne e => by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨z.1, e ▸ List.mem_map_of_mem hz, ?_⟩
    cases hlab : l.labelAfter z.1 with
    | some y => exact Or.inl ⟨y, rfl⟩
    | none => exact Or.inr (h.toIsNodal.closed_face z.1
        (List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, hx, hz⟩)) hlab)
  cases x with
  | freeDisc y => exact Or.inl ⟨y, rfl⟩
  | disc w =>
    simp [componentSlots] at hv
    exact Or.inr (key (h.toIsNodal.disc_ne_nil w hx) hv.symm)
  | annulus c w =>
    simp [componentSlots] at hv
    exact Or.inr (key (h.toIsNodal.annulus_ne_nil c w hx) hv.symm)
  | _ => simp [componentSlots] at hv

/-- Without branes there is no disc without marked points: the only discs are those with slots. -/
theorem disc_of_no_brane (x : CellItem Empty Unit Unit Unit Unit) (h : x.detCount = 1) :
    ∃ w, x = .disc w := by
  cases x with
  | freeDisc l => exact l.elim
  | disc w => exact ⟨w, rfl⟩
  | _ => simp [CellItem.detCount] at h

/-- Between objects without incoming circles, the setting of the source, every corner of a surface
carries a brane. -/
theorem corner_brane {α β : OpenClosedBoundary L} (hα : α.numClosed = 0) {l : CellList α β}
    (h : l.IsSurface) {a : ℕ} (ha : a ∈ l.slots) : ∃ y, l.labelAfter a = some y :=
  Option.ne_none_iff_exists'.1 fun e => by
    obtain ⟨b, hb, -⟩ := h.toIsNodal.closed_face a ha e
    obtain ⟨c, -, -⟩ := List.mem_map.1 hb
    exact (Fin.cast hα c.1).elim0

section Positive

open CellList CellItem

/-- An incoming circle carries no brane: with a labelled corner on it there is no surface. -/
theorem labelled_circle_not_isSurface :
    ¬ IsSurface ([.disc [(0, some true)], .closedIn 0 0] :
      CellList (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        ⟨0, 0, Fin.elim0, Fin.elim0⟩) := fun h => by
  simpa [labelAfter, word] using (h.toIsNodal.closedIn_labels 0 0 (by simp)).2

/-- Two open boundaries, from `true` to `false` and back. -/
abbrev backAndForth : OpenClosedBoundary Bool := ⟨0, 2, ![true, false], ![false, true]⟩

/-- The annulus with two open boundaries and a unit at its marked point, as in figure 9. -/
abbrev markedUnit : CellList backAndForth circle :=
  [.disc [(3, some true)], .edge 0 3, .annulus 0 [(0, some true), (1, some false), (2, some true)],
    .openIn 0 1, .openIn 1 2]

/-- The same with the unit after the first open boundary. -/
abbrev shiftedUnit : CellList backAndForth circle :=
  [.disc [(3, some true)], .edge 0 3, .annulus 0 [(2, some true), (0, some true), (1, some false)],
    .openIn 0 1, .openIn 1 2]

/-- A unit at the marked point of an annulus is stable, at another point it is not. -/
theorem markedUnit_isSurface :
    IsSurface markedUnit ∧ IsNodal shiftedUnit ∧ ¬ IsSurface shiftedUnit := by
  suffices h : IsNodal markedUnit ∧ IsNodal shiftedUnit from
    ⟨h.1.isSurface (by simp [IsStable]; grind), h.2, fun h' => by
      have := h'.stable [(3, some true)] (by simp) (by simp) 0 3 (.inl (by simp)) (by simp)
      simp at this⟩
  constructor
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      ?_, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 3 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro o a h
      have : o = 0 ∧ a = 1 ∨ o = 1 ∧ a = 2 := by simpa using h
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

/-- An annulus with three corners on the branes `true, false, true` after its points: only the
first point lies between equal branes. -/
def firstBetweenEqual {W CI OI OO : Type} : CellItem Bool W CI OI OO → Bool
  | .annulus _ [(_, some true), (_, some false), (_, some true)] => true
  | _ => false

theorem firstBetweenEqual_mapSlots {W CI OI OO : Type} (f : ℕ → ℕ)
    (x : CellItem Bool W CI OI OO) :
    firstBetweenEqual (x.mapSlots f) = firstBetweenEqual x := by
  rcases x with _ | _ | ⟨c, w⟩ | _ | _ | _ | _ <;> try rfl
  rcases w with _ | ⟨⟨i, _ | _ | _⟩, _ | ⟨⟨j, _ | _ | _⟩, _ | ⟨⟨k, _ | _ | _⟩, _ | q⟩⟩⟩ <;> rfl

theorem firstBetweenEqual_mapEnds {W CI OI OO : Type} (f : ℕ → ℕ)
    (x : CellItem Bool W CI OI OO) :
    firstBetweenEqual (x.mapEnds f) = firstBetweenEqual x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem firstBetweenEqual_eq_true {W CI OI OO : Type} {x : CellItem Bool W CI OI OO}
    (h : firstBetweenEqual x = true) :
    ∃ c i j k, x = .annulus c [(i, some true), (j, some false), (k, some true)] := by
  rcases x with _ | _ | ⟨c, w⟩ | _ | _ | _ | _ <;> try simp [firstBetweenEqual] at h
  rcases w with _ | ⟨⟨i, _ | _ | _⟩, _ | ⟨⟨j, _ | _ | _⟩, _ | ⟨⟨k, _ | _ | _⟩, _ | q⟩⟩⟩ <;>
    simp at h
  exact ⟨c, i, j, k, rfl⟩

/-- A unit at an annulus lies between equal branes. -/
theorem unit_annulus_brane {α β : OpenClosedBoundary L} {pre post : CellList α β} {a b p : ℕ}
    {la lb lp : Option L} {c : Fin β.numClosed} {v w : List (ℕ × Option L)}
    (hl : IsNodal (pre ++ .disc [(b, lb)] :: .edge a b ::
      .annulus c (v ++ (p, lp) :: (a, la) :: w) :: post)) : la = lp := by
  set l := pre ++ .disc [(b, lb)] :: .edge a b ::
      .annulus c (v ++ (p, lp) :: (a, la) :: w) :: post with hdef
  have hnw : (l.map fun x => x.word.map Prod.fst).flatten.Nodup :=
    slots_eq_flatten l ▸ hl.nodup_slots
  have hafter : ∀ q ∈ [(b, lb), (p, lp), (a, la)], l.labelAfter q.1 = q.2 := fun q hq => by
    have hm : q ∈ l.flatMap CellItem.word := by
      simp at hq
      rcases hq with rfl | rfl | rfl <;> simp [hdef, word]
    rw [labelAfter, lookup_eq_some_of_mem hl.nodup_slots hm]
    rfl
  have hb : l.next b = b := by
    rw [next_eq, prod_formPerm_apply_of_mem hnw (w := [b]) (by simp [hdef, word]) (by simp),
      List.formPerm_singleton, Equiv.Perm.one_apply]
  have hp : l.next p = a := by
    have hn : (v.map Prod.fst ++ p :: a :: w.map Prod.fst).Nodup :=
      (List.nodup_flatten.1 hnw).1 _ (by simp [hdef, word])
    rw [next_eq, prod_formPerm_apply_of_mem hnw (w := v.map Prod.fst ++ p :: a :: w.map Prod.fst)
      (by simp [hdef, word]) (by simp)]
    have := List.formPerm_apply_lt_getElem _ hn v.length (by simp)
    simpa [List.getElem_append] using this
  obtain ⟨h₁, h₂⟩ := hl.edge_labels a b (by simp [hdef])
  have h₃ := labelBefore_next (l := l) b
  have h₄ := labelBefore_next (l := l) p
  rw [hb] at h₃
  rw [hp] at h₄
  rw [h₃, hafter (b, lb) (by simp), hafter (a, la) (by simp)] at h₁
  rw [h₄, hafter (b, lb) (by simp), hafter (p, lp) (by simp)] at h₂
  exact h₁.trans h₂

open Classical in
/-- One on the cells of dimension two with such an annulus. -/
def markedValue (l : CellList backAndForth circle) : ℚ :=
  if l.degree 0 = 2 ∧ l.any firstBetweenEqual then 1 else 0

/-- The value changes by the sign of every relation. -/
theorem markedValue_relation {l l' : CellList backAndForth circle} {c : ℤ}
    (h : CellRelation 0 l c l') (hl : l.IsNodal) :
    (c = 0 → markedValue l = 0) ∧ (c ≠ 0 → markedValue l = c * markedValue l') := by
  have hpos := hl.degree_zero_nonneg
  have hsplit : ∀ p q x y, l = p ++ x :: y :: q → l.degree 0 = 2 → l.any firstBetweenEqual →
      x.degree 0 * y.degree 0 = 0 := fun p q x y e h2 hm => by
    obtain ⟨z, hz, hz'⟩ := List.any_eq_true.1 hm
    obtain ⟨i, a₁, a₂, a₃, rfl⟩ := firstBetweenEqual_eq_true hz'
    have hsum : ∀ u ∈ l, u ≠ .annulus i [(a₁, some true), (a₂, some false), (a₃, some true)] →
        CellItem.degree 0 u = 0 := fun u hu hne => by
      obtain ⟨r, s, hrs⟩ := List.append_of_mem hz
      have hle : ∀ t : CellList backAndForth circle, (∀ v ∈ t, v ∈ l) →
          ∀ v ∈ t, CellItem.degree 0 v ≤ (t.map (CellItem.degree 0)).sum := fun t ht v hv =>
        List.single_le_sum (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
          exact hpos w (ht w hw)) _ (List.mem_map_of_mem hv)
      have hu' : u ∈ r ++ s := by simp [hrs] at hu ⊢; tauto
      have h₁ := hle (r ++ s) (fun v hv => by simp [hrs] at hv ⊢; tauto) u hu'
      have h₂ := hpos u hu
      rw [CellList.degree, hrs, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons] at h2
      rw [List.map_append, List.sum_append] at h₁
      have : CellItem.degree 0 (CellItem.annulus i [(a₁, some true), (a₂, some false),
          (a₃, some true)] : CellItem Bool (Fin circle.numClosed) (Fin backAndForth.numClosed)
          (Fin backAndForth.numOpen) (Fin circle.numOpen)) = 2 := rfl
      omega
    by_cases hx : CellItem.degree 0 x = 0
    · simp [hx]
    by_cases hy : CellItem.degree 0 y = 0
    · simp [hy]
    have hxe := not_imp_comm.1 (hsum x (by simp [e])) hx
    have hye := not_imp_comm.1 (hsum y (by simp [e])) hy
    have hn := hl.nodup_slots
    rw [e, hxe, hye] at hn
    simp [slots, word, List.nodup_append] at hn
  have key : l.degree 0 = 2 → l.any firstBetweenEqual → c = 1 := fun h2 hm => by
    cases h with
    | exchange pre post x y => simp [hsplit pre post x y rfl h2 hm]
    | rotate pre post a t =>
      obtain ⟨z, hz, hz'⟩ := List.any_eq_true.1 hm
      obtain ⟨i, a₁, a₂, a₃, rfl⟩ := firstBetweenEqual_eq_true hz'
      have hpre : 0 ≤ (pre.map (CellItem.degree 0)).sum := List.sum_nonneg fun y hy => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        exact hpos w (by simp [hw])
      have hpost : 0 ≤ (post.map (CellItem.degree 0)).sum := List.sum_nonneg fun y hy => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        exact hpos w (by simp [hw])
      have h2' : (2 : ℤ) ≤ (pre.map (CellItem.degree 0)).sum +
          (post.map (CellItem.degree 0)).sum := by
        have hz₂ : CellItem.annulus i [(a₁, some true), (a₂, some false), (a₃, some true)] ∈
            pre ++ post := by
          simp at hz ⊢
          tauto
        have := List.single_le_sum (l := (pre ++ post).map (CellItem.degree 0)) (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
          exact hpos w (by simp at hw ⊢; tauto)) _ (List.mem_map_of_mem hz₂)
        simp [CellItem.degree, cellDim, detCount] at this ⊢
        omega
      simp [CellList.degree, CellItem.degree, cellDim, detCount] at h2
      simp [rotationSign, show (t.length + 1 - 3 : ℕ) = 0 by omega]
    | reverse => simp
    | rename => rfl
    | absorbBivalent => rfl
    | absorbUnit => rfl
    | absorbUnitPair => rfl
    | unitAtDisc pre post a b la lb w hw hla hlast =>
      exfalso
      obtain ⟨z, hz, hz'⟩ := List.any_eq_true.1 hm
      obtain ⟨i, a₁, a₂, a₃, rfl⟩ := firstBetweenEqual_eq_true hz'
      have hz₂ : CellItem.annulus i [(a₁, some true), (a₂, some false), (a₃, some true)] ∈
          pre ++ post := by
        simp at hz ⊢
        tauto
      have := List.single_le_sum (l := (pre ++ post).map (CellItem.degree 0)) (fun y hy => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        exact hpos w (by simp at hw ⊢; tauto)) _ (List.mem_map_of_mem hz₂)
      simp [CellList.degree, CellItem.degree, cellDim, detCount] at h2 this
      omega
    | unitAtAnnulus pre post a b la lb e v w hv hla hlast =>
      exfalso
      obtain ⟨z, hz, hz'⟩ := List.any_eq_true.1 hm
      obtain ⟨i, a₁, a₂, a₃, rfl⟩ := firstBetweenEqual_eq_true hz'
      have he : i = e := Subsingleton.elim _ _
      by_cases hann : (CellItem.annulus i [(a₁, some true), (a₂, some false), (a₃, some true)] :
          CellItem Bool (Fin circle.numClosed) (Fin backAndForth.numClosed)
            (Fin backAndForth.numOpen) (Fin circle.numOpen)) = .annulus e (v ++ (a, la) :: w)
      · simp only [CellItem.annulus.injEq] at hann
        rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨r, v⟩⟩⟩
        · exact hv rfl
        · obtain ⟨p, lp⟩ := p
          have := unit_annulus_brane (v := []) hl
          simp at hann
          obtain ⟨-, ⟨-, rfl⟩, ⟨-, rfl⟩, -⟩ := hann
          simp at this
        · obtain ⟨q, lq⟩ := q
          have := unit_annulus_brane (v := [p]) hl
          simp at hann
          obtain ⟨-, -, ⟨-, rfl⟩, ⟨-, rfl⟩, -⟩ := hann
          simp at this
        · simp at hann
      · have hp := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
        have hz₂ : CellItem.annulus i [(a₁, some true), (a₂, some false), (a₃, some true)] ∈
            pre ++ post := by
          simp at hz hann ⊢
          tauto
        have : i ∈ (pre ++ post).filterMap CellItem.annulusIndex :=
          List.mem_filterMap.2 ⟨_, hz₂, rfl⟩
        rw [List.filterMap_append, List.filterMap_cons_none (by rfl),
          List.filterMap_cons_none (by rfl), List.filterMap_cons_some (b := e) (by rfl)] at hp
        refine (List.nodup_cons.1 (List.nodup_middle.1 hp)).1 ?_
        rwa [← List.filterMap_append, ← he]
  have hany : c ≠ 0 → l'.any firstBetweenEqual = l.any firstBetweenEqual := fun hc => by
    cases h with
    | rename l f => simp [Function.comp_def, firstBetweenEqual_mapSlots]
    | exchange pre post x y => simp [Bool.or_left_comm]
    | rotate pre post a t => simp [firstBetweenEqual]
    | reverse pre post a b => simp [firstBetweenEqual]
    | absorbBivalent pre post a b y la lb hy =>
      simp [Function.comp_def, firstBetweenEqual_mapEnds]
      rfl
    | absorbUnit pre post a b la lb q r hla hlast => simp [firstBetweenEqual]
    | absorbUnitPair pre post a b x lb hlb => simp [firstBetweenEqual]
    | unitAtDisc => exact absurd rfl hc
    | unitAtAnnulus => exact absurd rfl hc
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [markedValue, if_neg]
    rintro ⟨h2, hm⟩
    exact one_ne_zero ((key h2 hm).symm.trans hc)
  · simp only [markedValue, h.degree_eq hc, hany hc]
    split_ifs with hif
    · rw [key hif.1 hif.2]; simp
    · simp

/-- A unit at the marked point of an annulus does not kill it, while at any other point it does:
figure 9 of the source. -/
theorem markedUnit_ne_zero :
    nodalClass ℚ 0 2 markedUnit ≠ 0 ∧ nodalClass ℚ 0 2 shiftedUnit = 0 := by
  classical
  obtain ⟨hs, hs', -⟩ := markedUnit_isSurface
  have hd : CellList.degree markedUnit 0 = 2 ∧ CellList.degree shiftedUnit 0 = 2 := ⟨rfl, rfl⟩
  refine ⟨fun h => ?_, ?_⟩
  · let F : (NodalCell 0 backAndForth circle 2 →₀ ℚ) →ₗ[ℚ] ℚ :=
      Finsupp.linearCombination ℚ fun s => markedValue s.1
    have hF : ∀ l, l.IsNodal → l.degree 0 = 2 →
        F (freeCell ℚ 0 backAndForth circle 2 l) = markedValue l := fun l hl hm => by
      rw [freeCell, dif_pos ⟨hl, hm⟩]
      exact (Finsupp.linearCombination_single ℚ _ _).trans (one_smul ℚ _)
    have hker : cellRelations ℚ 0 backAndForth circle 2 ≤ LinearMap.ker F := by
      refine Submodule.span_le.2 ?_
      rintro x ⟨l, c, l', ⟨hl, hm⟩, hrel, rfl⟩
      obtain ⟨h0, h1⟩ := markedValue_relation hrel hl
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hF l hl hm, smul_eq_mul,
        sub_eq_zero]
      by_cases hc : c = 0
      · simp [hc, h0 hc]
      · rw [hF l' (hrel.isNodal hl hc) ((hrel.degree_eq hc).trans hm), h1 hc]
    have h' : F (freeCell ℚ 0 backAndForth circle 2 markedUnit) = 0 :=
      LinearMap.mem_ker.1 (hker ((Submodule.Quotient.mk_eq_zero _).1 h))
    rw [hF _ hs.toIsNodal hd.1] at h'
    simp [markedValue, hd.1, firstBetweenEqual] at h'
  · refine (nodalClass_relation (R := ℚ) (CellRelation.unitAtAnnulus (d := 0) (α := backAndForth)
      (β := circle) [] [.openIn 0 1, .openIn 1 2] 0 3 (some true) (some true) 0 [(2, some true)]
      [(1, some false)] (by decide) rfl rfl) hs' hd.2).trans ?_
    simp

/-- The square `D(λ₀, …, λ₃)` is not zero: free generation keeps cells of positive dimension. -/
theorem square_ne_zero : nodalClass ℚ 0 1 CellularChainsTests.squareDisc ≠ 0 := fun h =>
  CellularChainsTests.chainClass_squareDisc_ne_zero.1 <| by
    rw [chainClass_eq_lof (m := 1) (by simp [CellList.degree, CellItem.degree, cellDim]), cellClass,
      h, map_zero, map_zero]

end Positive

section Stable

open CellList CellItem FurtherTheory.Costello

/-- Gluing the unit to a triangle or to a square, or two pairings along a node, leaves a disc with
at most two special points at a node: such a nodal surface is not stable, so it is no cell. -/
theorem glued_not_isSurface (s t : L) :
    ¬ (unitStrip s t).IsSurface ∧ ¬ IsSurface unitSquare ∧ ¬ IsSurface unitAnnulus := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.stable [(3, some s)] (by simp [unitStrip]) (by simp) 2 3
      (.inl (by simp [unitStrip])) (by simp)
    simp [unitStrip] at this
  · have := h.stable [(4, some true)] (by simp) (by simp) 0 4 (.inl (by simp)) (by simp)
    simp at this
  · have := h.stable [(2, some true)] (by simp) (by simp) 1 2 (.inl (by simp)) (by simp)
    simp at this

/-- Discs with one or two points and annuli without marked points are allowed as whole components:
the unit, the counit, the pairing and the annulus between two free boundaries are cells. -/
theorem exceptional_isSurface :
    IsSurface ([.disc [(0, some true)], .openOut 0 0] : CellList nothing oneLoop) ∧
      IsSurface ([.disc [(0, some true)], .openIn 0 0] : CellList oneLoop nothing) ∧
      IsSurface copairing ∧ (freeAnnulus true false 0 1).IsSurface := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      by simp, by simp, ?_, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
      by simp [IsStable]⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      by simp, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
      by simp [IsStable]⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      by simp, by simp, ?_, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
      by simp [IsStable]⟩,
    (freeAnnulus_isSurface 0 true false 0 1 (.inl ⟨rfl, rfl⟩)).1⟩
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    subst ha
    exact absurd h (by decide)
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    subst ha
    exact absurd h (by decide)
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    rcases ha with rfl | rfl <;> exact absurd h (by decide)

/-- On a stable surface there is nothing to absorb: the relations that start from it rename the
slots, exchange two items, turn a disc or reverse an edge. -/
theorem relation_iff_of_isSurface {L : Type*} {α β : OpenClosedBoundary L} {d c : ℤ}
    {l l' : CellList α β} (hl : l.IsSurface) : CellRelation d l c l' ↔
      (∃ f : Equiv.Perm ℕ, c = 1 ∧ l' = l.map (mapSlots f)) ∨
      (∃ pre post x y, l = pre ++ x :: y :: post ∧ l' = pre ++ y :: x :: post ∧
        c = (x.degree d * y.degree d).negOnePow) ∨
      (∃ pre post h t, l = pre ++ disc (h :: t) :: post ∧ l' = pre ++ disc (t ++ [h]) :: post ∧
        c = rotationSign (h :: t)) ∨
      ∃ pre post a b, l = pre ++ edge a b :: post ∧ l' = pre ++ edge b a :: post ∧
        c = d.negOnePow := by
  constructor
  · intro h
    have hs := hl.stable
    replace hl := hl.toIsNodal
    rw [isStable_iff hl] at hs
    cases h with
    | rename l f => exact .inl ⟨f, rfl, rfl⟩
    | exchange pre post x y => exact .inr (.inl ⟨pre, post, x, y, rfl, rfl, rfl⟩)
    | rotate pre post h t => exact .inr (.inr (.inl ⟨pre, post, h, t, rfl, rfl, rfl⟩))
    | reverse pre post a b => exact .inr (.inr (.inr ⟨pre, post, a, b, rfl, rfl, rfl⟩))
    | absorbBivalent pre post a b y la lb h =>
      exact absurd ⟨a, [b], y, by simp, ⟨[(a, la), (b, lb)], by simp, by simp⟩, by simp,
        by simpa using h, by simp⟩ hs
    | absorbUnit => exact absurd ⟨_, _, _, (isLoose_unit hl (by simp [word]) (by simp)).1⟩ hs
    | absorbUnitPair => exact absurd ⟨_, _, _, (isLoose_unit hl (by simp [word]) (by simp)).1⟩ hs
    | unitAtDisc => exact absurd ⟨_, _, _, (isLoose_unit hl (by simp [word]) (by simp)).1⟩ hs
    | unitAtAnnulus pre post a b la lb c v w h =>
      refine absurd ⟨_, _, _, (isLoose_unit hl (by simp [word]) ?_).1⟩ hs
      have hn := nodup_word hl (x := annulus c (v ++ (a, la) :: w)) (by simp)
      rintro _ q u hq rfl
      match v with
      | r :: v =>
        simp only [List.cons_append, annulus.injEq, List.cons.injEq] at hq
        simp [word, hq.2.1] at hn
  · rintro (⟨f, rfl, rfl⟩ | ⟨pre, post, x, y, rfl, rfl, rfl⟩ | ⟨pre, post, h, t, rfl, rfl, rfl⟩ |
      ⟨pre, post, a, b, rfl, rfl, rfl⟩)
    · exact .rename _ _
    · exact .exchange _ _ _ _
    · exact .rotate _ _ _ _
    · exact .reverse _ _ _ _

/-- Every combination of nodal surfaces is, modulo the relations, one of stable surfaces. -/
theorem stable_cells_span {L : Type*} (R : Type*) [CommRing R] {α β : OpenClosedBoundary L}
    (d m : ℤ) :
    Submodule.span R (nodalClass R d m '' {l : CellList α β | l.IsSurface ∧ l.degree d = m}) =
      ⊤ := by
  rw [← span_nodalClass_isStable]
  refine congrArg (fun S => Submodule.span R (nodalClass R d m '' S)) (Set.ext fun l => ?_)
  exact ⟨fun h => ⟨⟨h.1.toIsNodal, h.2⟩, h.1.stable⟩, fun h => ⟨h.1.1.isSurface h.2, h.1.2⟩⟩

/-- The chains are the cellular chains of `G(α, β)`: the free module on its cells, the stable ones,
modulo changes of representative.  The discs that gluing leaves at nodes, and the relations that
absorb them, add nothing. -/
theorem exists_equiv_nodalGroup {L : Type*} (R : Type*) [CommRing R] (α β : OpenClosedBoundary L)
    (d m : ℤ) : ∃ e : CellGroup R d α β m ≃ₗ[R] NodalGroup R d α β m,
      ∀ l : SurfaceCell d α β m,
        e (Submodule.Quotient.mk (Finsupp.single l 1)) = nodalClass R d m l.1 :=
  ⟨.ofBijective _ (FurtherTheory.Costello.bijective_ofStable R d α β m),
    FurtherTheory.Costello.ofStable_single R⟩

/-- An incoming closed boundary is a circle without free boundary: no corner on its boundary circle
carries a brane. -/
theorem incoming_circle_no_brane {L : Type*} {α β : OpenClosedBoundary L} {l : CellList α β}
    (hl : l.IsSurface) {a b : ℕ} (hb : b ∈ l.closedInSlots)
    (h : l.faceStep.SameCycle b a) : l.labelAfter a = none := by
  let S : Set ℕ := {z | z ∈ l.slots ∧ l.labelAfter z = none}
  have hfin : S.Finite := (List.finite_toSet l.slots).subset fun z hz => hz.1
  have hmaps : Set.MapsTo l.faceStep S S := fun z hz =>
    (hl.toIsNodal.faceStep_mem_of_labelAfter_eq_none hz.1 hz.2).1
  have himg : l.faceStep '' S = S :=
    ((hfin.injOn_iff_bijOn_of_mapsTo hmaps).1 l.faceStep.injective.injOn).image_eq
  obtain ⟨c, hc⟩ := mem_closedInSlots.1 hb
  have hbS : b ∈ S := ⟨hl.toIsNodal.end_mem_slots hc (by simp [ends]),
    (hl.toIsNodal.closedIn_labels c b hc).2⟩
  obtain ⟨i, rfl⟩ := h
  suffices ∀ i : ℤ, (l.faceStep ^ i) b ∈ S from (this i).2
  intro i
  induction i using Int.induction_on with
  | zero => simpa using hbS
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hmaps ih
  | pred i ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rw [← himg] at ih
    obtain ⟨z, hz, e⟩ := ih
    rw [← e, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact hz

/-- Without incoming circles, as in the source, every disc and annulus has a free boundary. -/
theorem free_boundary_of_noCircles {L : Type*} {α β : OpenClosedBoundary L} (hα : α.numClosed = 0)
    {l : CellList α β} (hl : l.IsSurface)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ l) {v : List ℕ} (hv : componentSlots x = some v) :
    (∃ y, x = .freeDisc y) ∨ ∃ a ∈ v, ∃ y, l.labelAfter a = some y := by
  rcases component_boundary hl hx hv with h | ⟨a, ha, h | ⟨b, hb, -⟩⟩
  · exact .inl h
  · exact .inr ⟨a, ha, h⟩
  · obtain ⟨c, -, -⟩ := List.mem_map.1 hb
    exact (Fin.cast hα c.1).elim0

/-- Every component with special points is a disc, counting one, or an annulus at an outgoing
closed boundary: there are no other irreducible components. -/
theorem component_is_disc_or_annulus {L : Type*} {W CI OI OO : Type} (x : CellItem L W CI OI OO)
    (h : x.word ≠ []) : x.detCount = 1 ∨ x.annulusIndex.isSome := by
  cases x <;> simp_all [word, detCount, annulusIndex]

/-- A unit of brane `x` at a node between corners of branes `y` and `z` is forgotten by a triangle,
and kills a square or an annulus away from the marked point, only if all three branes agree. -/
theorem unit_between_branes_iff (d : ℤ) (x y z : Bool) :
    (CellRelation d ([disc [(3, some x)], edge 0 3, disc [(0, some y), (1, some x), (2, some z)]] :
        CellList nothing nothing) 1 [disc [(1, some x), (2, some z)]] ↔ y = x ∧ z = x) ∧
      (CellRelation d ([disc [(4, some x)], edge 0 4,
        disc [(0, some y), (1, some x), (2, some x), (3, some z)]] :
          CellList nothing nothing) 0 [] ↔ y = x ∧ z = x) ∧
      (CellRelation d ([disc [(2, some x)], edge 1 2, annulus 0 [(0, some z), (1, some y)]] :
        CellList nothing circle) 0 [] ↔ y = x ∧ z = x) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · generalize hl : ([disc [(3, some x)], edge 0 3, disc [(0, some y), (1, some x), (2, some z)]] :
        CellList nothing nothing) = l at h
    generalize hl' : ([disc [(1, some x), (2, some z)]] : CellList nothing nothing) = l' at h
    generalize hc : (1 : ℤ) = c at h
    have h₁ := congrArg List.length hl
    have h₂ := congrArg List.length hl'
    cases h with
    | absorbBivalent pre | absorbUnit pre | absorbUnitPair pre =>
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp_all <;> grind
    | _ =>
      simp at h₁ h₂
      omega
  · rintro ⟨rfl, rfl⟩
    exact .absorbUnit [] [] 0 3 _ _ _ _ rfl rfl
  · generalize hl : ([disc [(4, some x)], edge 0 4,
        disc [(0, some y), (1, some x), (2, some x), (3, some z)]] :
          CellList nothing nothing) = l at h
    generalize hl' : ([] : CellList nothing nothing) = l' at h
    generalize hc : (0 : ℤ) = c at h
    cases h <;> simp_all
    all_goals grind
  · rintro ⟨rfl, rfl⟩
    exact .unitAtDisc [] [] 0 4 _ _ _ (by simp) rfl rfl
  · generalize hl : ([disc [(2, some x)], edge 1 2, annulus 0 [(0, some z), (1, some y)]] :
        CellList nothing circle) = l at h
    generalize hl' : ([] : CellList nothing circle) = l' at h
    generalize hc : (0 : ℤ) = c at h
    cases h with
    | unitAtAnnulus pre post a b la lb c v =>
      rcases v with _ | ⟨p, _ | ⟨q, v⟩⟩ <;> simp_all
      grind
    | _ => simp_all
  · rintro ⟨rfl, rfl⟩
    exact .unitAtAnnulus [] [] 1 2 _ _ 0 [(0, some _)] [] (by simp) rfl rfl

/-- Two units on one node give the disc without marked points, which is not zero for even `d`. -/
theorem unit_pair_eq_freeDisc {d : ℤ} (hd : Even d) :
    nodalClass ℚ d d ([disc [(1, some true)], edge 0 1, disc [(0, some true)]] :
        CellList nothing nothing) =
      nodalClass ℚ d d ([freeDisc true] : CellList nothing nothing) ∧
    nodalClass ℚ d d ([freeDisc true] : CellList nothing nothing) ≠ 0 := by
  have hs : IsNodal ([disc [(1, some true)], edge 0 1, disc [(0, some true)]] :
      CellList nothing nothing) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      ?_, by simp, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      rcases ha with rfl | rfl <;> exact absurd h (by decide)
  refine ⟨?_, nodalClass_ne_zero (w := fun _ => 1)
    (fun h _ hp => relation_sign (signs_even hd) h hp) (isSurface_freeDisc d).1.toIsNodal
    (isSurface_freeDisc d).2 (fun x hx => by simp at hx; subst hx; rfl) one_ne_zero⟩
  refine (nodalClass_relation (R := ℚ) (CellRelation.absorbUnitPair (d := d) (α := nothing)
    (β := nothing) [] [] 0 1 true (some true) rfl) hs
    (by simp [CellList.degree, CellItem.degree, cellDim, detCount])).trans ?_
  simp

end Stable

section FigureFive

open CellList CellItem

/-- The four incoming boundaries. -/
abbrev figureIn : OpenClosedBoundary (Fin 7) := ⟨0, 4, ![6, 0, 1, 2], ![0, 1, 2, 3]⟩

/-- The three outgoing open boundaries and the closed one. -/
abbrev figureOut : OpenClosedBoundary (Fin 7) := ⟨1, 3, ![4, 5, 6], ![3, 4, 5]⟩

/-- A surface as in figure 5: an annulus with two open boundaries and two nodes, one to a disc
with three open boundaries and one to a disc with two; seven branes run along the free
boundaries. -/
abbrev figureFive : CellList figureIn figureOut :=
  [.annulus 0 [(0, some 0), (1, some 1), (2, some 4), (3, some 6)], .edge 2 4,
    .disc [(4, some 1), (5, some 2), (6, some 3), (7, some 4)], .edge 3 8,
    .disc [(8, some 4), (9, some 5), (10, some 6)],
    .openIn 0 0, .openIn 1 1, .openIn 2 5, .openIn 3 6,
    .openOut 0 7, .openOut 1 9, .openOut 2 10]

/-- It is a stable surface with seven open boundaries and one closed; its cell moves in four
dimensions, and its line has degree `χ - O₋ = -3`. -/
theorem figureFive_isSurface (d : ℤ) :
    figureFive.IsSurface ∧ figureFive.degree d = 4 + d * -3 ∧
      (∀ w, disc w ∈ figureFive → 3 ≤ w.length) ∧ figureIn.numOpen + figureOut.numOpen = 7 := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    ?_, ?_, ?_, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
    by simp [IsStable]⟩, ?_, by simp, rfl⟩
  · intro a b h
    have : a = 2 ∧ b = 4 ∨ a = 3 ∧ b = 8 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 ∨ o = 2 ∧ a = 5 ∨ o = 3 ∧ a = 6 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro o a h
    have : o = 0 ∧ a = 7 ∨ o = 1 ∧ a = 9 ∨ o = 2 ∧ a = 10 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd h (by decide)
  · simp [CellList.degree, CellItem.degree, cellDim, detCount]
    ring

/-- Read against the orientation of the boundary, the branes of figure 5 do not fit. -/
theorem figureFive_not_isSurface_reversed :
    ¬ IsSurface ([.annulus 0 [(0, some 0), (1, some 1), (2, some 4), (3, some 6)], .edge 2 4,
      .disc [(7, some 4), (6, some 3), (5, some 2), (4, some 1)], .edge 3 8,
      .disc [(8, some 4), (9, some 5), (10, some 6)],
      .openIn 0 0, .openIn 1 1, .openIn 2 5, .openIn 3 6,
      .openOut 0 7, .openOut 1 9, .openOut 2 10] : CellList figureIn figureOut) := fun h => by
  have h' := (h.toIsNodal.openIn_labels 2 5 (by simp)).1
  revert h'
  decide

end FigureFive

section Items

/-- The disc with one incoming interval is a surface exactly when both ends of the interval lie on
the brane of the disc. -/
theorem isSurface_disc_openIn (l s t : L) :
    CellList.IsSurface ([.disc [(0, some l)], .openIn 0 0] :
      CellList (⟨0, 1, fun _ => s, fun _ => t⟩ : OpenClosedBoundary L)
        ⟨0, 0, Fin.elim0, Fin.elim0⟩) ↔ s = l ∧ t = l :=
  ⟨fun h => (isNodal_openIn_iff l s t).1 h.toIsNodal, fun h =>
    ((isNodal_openIn_iff l s t).2 h).isSurface (by simp [CellList.IsStable])⟩

/-- The same for an outgoing interval. -/
theorem isSurface_disc_openOut (l s t : L) :
    CellList.IsSurface ([.disc [(0, some l)], .openOut 0 0] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
        ⟨0, 1, fun _ => s, fun _ => t⟩) ↔ s = l ∧ t = l :=
  ⟨fun h => (isNodal_openOut_iff l s t).1 h.toIsNodal, fun h =>
    ((isNodal_openOut_iff l s t).2 h).isSurface (by simp [CellList.IsStable])⟩

/-- Every component of a surface without circles has a brane on its boundary: without branes the
only surface between empty boundary types is the empty one. -/
theorem isSurface_of_no_brane
    (l : CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Empty)
      ⟨0, 0, Fin.elim0, Fin.elim0⟩) : l.IsSurface ↔ l = [] := by
  refine ⟨fun hl => List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, ?_⟩
  · have hs (a : ℕ) (ha : a ∈ l.slots) : False :=
      (corner_brane rfl hl ha).elim fun y _ => y.elim
    have he (a : ℕ) (ha : a ∈ x.ends) : False :=
      hs a (hl.toIsNodal.ends_perm.subset (List.mem_flatMap.2 ⟨x, hx, ha⟩))
    cases x with
    | freeDisc l => exact l.elim
    | disc w =>
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil w (hl.toIsNodal.disc_ne_nil w hx)
      exact hs p.1 (List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨_, hx, hp⟩, rfl⟩)
    | annulus c w => exact c.elim0
    | edge a b => exact he a (by simp [CellItem.ends])
    | closedIn c a => exact c.elim0
    | openIn o a => exact o.elim0
    | openOut o a => exact o.elim0
  · rintro rfl
    exact ⟨by simp [CellList.IsNodal, CellList.slots, CellList.closedInSlots],
      by simp [CellList.IsStable]⟩

/-- A surface consists of its discs, its nodes, one annulus for each outgoing circle, and its
incoming circles and its intervals, once each. -/
theorem length_of_isSurface {α β : OpenClosedBoundary L} {l : CellList α β} (hl : l.IsSurface) :
    l.length = (l.filter fun x => x.detCount = 1).length +
      (l.filter fun x => x.ends.length = 2).length +
        (β.numClosed + α.numClosed + α.numOpen + β.numOpen) := by
  have h (l : CellList α β) : l.length = (l.filter fun x => x.detCount = 1).length +
      (l.filter fun x => x.ends.length = 2).length + ((l.filterMap CellItem.annulusIndex).length +
        ((l.filterMap CellItem.closedInIndex).map Prod.fst).length +
          ((l.filterMap CellItem.openInIndex).map Prod.fst).length +
            ((l.filterMap CellItem.openOutIndex).map Prod.fst).length) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases x <;> simp [List.filterMap_cons, CellItem.detCount, CellItem.ends,
        CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
        ih] <;> omega
  have hn := hl.toIsNodal
  rw [h l, hn.annulus_perm.length_eq, hn.closedIn_perm.length_eq, hn.openIn_perm.length_eq,
    hn.openOut_perm.length_eq]
  simp only [List.length_finRange]

end Items

section FigureSix

open CellList CellItem

/-- The disc `D(λ₀, …, λₙ₋₁)` has degree `n - 3 + d` for `n ≥ 3` points and `d` for one or two, and
the annulus `A(λ₀, …, λₙ₋₁)` is an `n - 1` chain, as the source says of its generators. -/
theorem figureSix_degree {L : Type*} {W CI OI OO : Type} (d : ℤ) (w : List (ℕ × Option L))
    (c : W) :
    (3 ≤ w.length → (disc w : CellItem L W CI OI OO).degree d = (w.length : ℤ) - 3 + d) ∧
    (w.length ≤ 2 → (disc w : CellItem L W CI OI OO).degree d = d) ∧
      (annulus c w : CellItem L W CI OI OO).degree d = (w.length : ℤ) - 1 := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩ <;>
    simp only [CellItem.degree, cellDim, detCount] <;> omega

/-- Special points lie on the boundary: an item without slots and without ends is a disc without
marked points, or a component of which nothing is recorded. -/
theorem special_points_on_boundary {L : Type*} {W CI OI OO : Type} (x : CellItem L W CI OI OO)
    (hw : x.word = []) (he : x.ends = []) :
    (∃ l, x = .freeDisc l) ∨ x = .disc [] ∨ ∃ c, x = .annulus c [] := by
  cases x <;> simp_all [word, ends]

/-- The annulus of figure 6(b): the closed marked point faces the one open boundary. -/
abbrev openFaced : CellList oneLoop circle := [.annulus 0 [(0, some true)], .openIn 0 0]

/-- The annulus of figure 6(c): a unit at the first slot puts the closed marked point on a free
boundary. -/
abbrev freeFaced : CellList oneLoop circle :=
  [.disc [(2, some true)], .edge 0 2, .annulus 0 [(0, some true), (1, some true)], .openIn 0 1]

/-- Both annuli of figure 6 are cells: the first of dimension zero, not zero in the chains, and
the second of dimension one, its marked point moving between two visits of the open one. -/
theorem figureSix_annuli {d : ℤ} (hd : Even d) :
    (IsSurface openFaced ∧ CellList.degree openFaced d = 0 ∧ nodalClass ℚ d 0 openFaced ≠ 0) ∧
      IsSurface freeFaced ∧ CellList.degree freeFaced d = 1 := by
  have hs : IsSurface openFaced := by
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      by simp, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
      by simp [IsStable]⟩
    · intro o a h
      obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      subst ha
      exact absurd h (by decide)
  have hm : CellList.degree openFaced d = 0 := by
    simp [CellList.degree, CellItem.degree, cellDim, detCount]
  refine ⟨⟨hs, hm, nodalClass_ne_zero (w := fun _ => 1)
    (fun h _ hp => relation_sign (signs_even hd) h hp) hs.toIsNodal hm
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl) one_ne_zero⟩, ?_, ?_⟩
  · refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      ?_, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩,
      by simp [IsStable]; omega⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 2 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro o a h
      obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 1 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      rcases ha with rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp [CellList.degree, CellItem.degree, cellDim, detCount]

end FigureSix

section Glued

variable {R : Type*} [CommRing R]

open CellList CellItem

/-- Figure 8: a disc with an outgoing point glued along a node to a disc with an incoming point. -/
def zigzag (s t : L) :
    CellList (openObj (fun _ : Fin 1 => s) fun _ => t) (openObj (fun _ : Fin 1 => s) fun _ => t) :=
  [.disc [(2, some t), (1, some s)], .edge 3 2, .disc [(0, some t), (3, some s)],
    .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0]

/-- The zigzag is a surface of degree zero. -/
theorem zigzag_isNodal (d : ℤ) (s t : L) :
    (zigzag s t).IsNodal ∧ (zigzag s t).degree d = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals intros
  all_goals try (rename_i h; simp [zigzag] at h)
  all_goals try (injection h with h h'; subst h h')
  all_goals simp_all [zigzag, List.mem_cons, openObj, CellList.slots, CellItem.word,
    CellItem.ends, CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex,
    CellItem.openOutIndex, CellList.labelAfter, CellList.labelBefore, CellList.next,
    List.formPerm, List.lookup, List.filterMap_cons, List.finRange_succ, Fin.eq_zero,
    CellList.closedInSlots, CellList.degree, CellItem.degree, CellItem.cellDim,
    CellItem.detCount, CellItem.nextSlot, Equiv.swap_apply_def,
    Equiv.Perm.mul_def, Equiv.symm_swap]
  · exact List.perm_iff_count.2 fun x => by simp [List.count_cons]; ring
  · rcases ‹_ ∨ _› with rfl | rfl <;> simp
  · rename_i z hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp at h

/-- A strip glued to a strip leaves discs with two special points at the node, so it is a nodal
surface and no cell; neither is a unit glued to a square. -/
theorem isNodal_and_not_isSurface (s t : L) :
    ((zigzag s t).IsNodal ∧ ¬ (zigzag s t).IsSurface) ∧
      IsNodal unitSquare ∧ ¬ IsSurface unitSquare := by
  refine ⟨⟨(zigzag_isNodal 0 s t).1, fun h => ?_⟩, (unitSquare_isNodal 0).1,
    (glued_not_isSurface s t).2.1⟩
  have := h.stable [(2, some t), (1, some s)] (by simp [zigzag]) (by simp) 3 2
    (.inl (by simp [zigzag])) (by simp)
  simp at this

/-- The first relation of the source, figure 8: the zigzag is the identity strip. -/
theorem zigzag_eq_strip (d : ℤ) (s t : L) :
    nodalClass R d 0 (zigzag s t) = nodalClass R d 0 ([.disc [(0, some t), (1, some s)],
      .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0] : CellList (openObj (fun _ : Fin 1 => s)
        fun _ => t) (openObj (fun _ : Fin 1 => s) fun _ => t)) := by
  have h := nodalClass_relation (R := R) (m := 0) (CellRelation.absorbBivalent (d := d)
    (α := openObj (fun _ : Fin 1 => s) fun _ => t) (β := openObj (fun _ : Fin 1 => s) fun _ => t)
    [] [.disc [(0, some t), (3, some s)], .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0]
    2 1 3 (some t) (some s) (by decide)) (zigzag_isNodal d s t).1 (zigzag_isNodal d s t).2
  have hs : CellList.IsNodal ([.disc [(0, some t), (3, some s)], .openOut (0 : Fin 1) 3,
      .openIn (0 : Fin 1) 0] : CellList (openObj (fun _ : Fin 1 => s) fun _ => t)
        (openObj (fun _ : Fin 1 => s) fun _ => t)) ∧ CellList.degree
      ([.disc [(0, some t), (3, some s)], .openOut (0 : Fin 1) 3, .openIn (0 : Fin 1) 0] :
        CellList (openObj (fun _ : Fin 1 => s) fun _ => t)
          (openObj (fun _ : Fin 1 => s) fun _ => t)) d = 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals intros
    all_goals try (rename_i h; simp at h)
    all_goals try (injection h with h h'; subst h h')
    all_goals simp_all [List.mem_cons, openObj, CellList.slots, CellItem.word, CellItem.ends,
      CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
      CellList.labelAfter, CellList.labelBefore, CellList.next, List.formPerm, List.lookup,
      List.filterMap_cons, List.finRange_succ, Fin.eq_zero, CellList.closedInSlots,
      CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.nextSlot,
      List.Perm.swap]
    rcases ‹_ ∨ _› with rfl | rfl <;> simp at *
  have r := nodalClass_relation (R := R) (m := 0) (CellRelation.rename (d := d) _
    (Equiv.swap 1 3)) hs.1 hs.2
  simp only [Int.cast_one, one_smul, List.nil_append, List.map_cons, List.map_nil,
    CellItem.mapEnds, CellItem.mapSlots, Prod.map, id, ite_true, Nat.zero_ne_one, ite_false,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true] at h r
  exact h.trans r

/-- A disc with two outgoing points glued to one with two incoming points: two discs, two
nodes. -/
def gluedPairings (x y : L) : CellList (emptyObj L) (emptyObj L) :=
  [.disc [(2, some x), (1, some y)], .edge 3 2, .disc [(0, some x), (3, some y)], .edge 1 0]

/-- It is a surface of degree zero. -/
theorem gluedPairings_isNodal (d : ℤ) (x y : L) :
    (gluedPairings x y).IsNodal ∧ (gluedPairings x y).degree d = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals intros
  all_goals try (rename_i h; simp [gluedPairings] at h)
  all_goals simp_all [gluedPairings, List.mem_cons, emptyObj, openObj, CellList.slots,
    CellItem.word, CellItem.ends, CellItem.annulusIndex, CellItem.closedInIndex,
    CellItem.openInIndex, CellItem.openOutIndex, CellList.labelAfter, CellList.labelBefore,
    CellList.next, List.formPerm, List.lookup, List.filterMap_cons, CellList.closedInSlots,
    CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.nextSlot,
    Equiv.swap_apply_def, Equiv.Perm.mul_def, Equiv.symm_swap]
  · exact List.perm_iff_count.2 fun z => by simp [List.count_cons]; ring
  · rcases ‹_ ∨ _› with rfl | rfl <;> simp
  · rcases ‹_ ∨ _› with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rename_i z hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp at h

/-- The annulus without marked points is given by gluing two pairings, as in the source. -/
theorem gluedPairings_eq_freeAnnulus (d : ℤ) (x y : L) :
    nodalClass R d 0 (gluedPairings x y) = nodalClass R d 0 (freeAnnulus x y 1 0) := by
  have h := nodalClass_relation (R := R) (m := 0) (CellRelation.absorbBivalent (d := d)
    (α := emptyObj L) (β := emptyObj L) [] [.disc [(0, some x), (3, some y)], .edge 1 0]
    2 1 3 (some x) (some y) (by decide)) (gluedPairings_isNodal d x y).1
    (gluedPairings_isNodal d x y).2
  have hs : CellList.IsNodal ([.disc [(0, some x), (3, some y)], .edge 3 0] :
      CellList (emptyObj L) (emptyObj L)) ∧ CellList.degree
      ([.disc [(0, some x), (3, some y)], .edge 3 0] :
        CellList (emptyObj L) (emptyObj L)) d = 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals intros
    all_goals try (rename_i h; simp at h)
    all_goals simp_all [List.mem_cons, emptyObj, openObj, CellList.slots, CellItem.word,
      CellItem.ends, CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex,
      CellItem.openOutIndex, CellList.labelAfter, CellList.labelBefore, CellList.next,
      List.formPerm, List.lookup, List.filterMap_cons, CellList.closedInSlots, CellList.degree,
      CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.nextSlot, List.Perm.swap]
    rcases ‹_ ∨ _› with rfl | rfl <;> simp at *
  have r := nodalClass_relation (R := R) (m := 0) (CellRelation.rename (d := d) _
    (Equiv.swap 1 3)) hs.1 hs.2
  simp only [Int.cast_one, one_smul, List.nil_append, List.map_cons, List.map_nil,
    CellItem.mapEnds, CellItem.mapSlots, Prod.map, id, ite_true, Nat.zero_ne_one, ite_false,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true] at h r
  exact h.trans r

/-- The unit law for three points: the disc with one point forgets its point, leaving the
strip. -/
theorem unit_law (d : ℤ) (s t : L) :
    CellRelation d (unitStrip s t) 1 [.disc [(0, some t), (1, some s)], .openOut (0 : Fin 1) 1,
      .openIn (0 : Fin 1) 0] :=
  CellRelation.absorbUnit (α := openObj (fun _ : Fin 1 => s) fun _ => t)
    (β := openObj (fun _ : Fin 1 => s) fun _ => t) [] [.openOut (0 : Fin 1) 1,
      .openIn (0 : Fin 1) 0] 2 3 (some s) (some s) (0, some t) (1, some s) rfl rfl

/-- So gluing the unit to a triangle gives the identity strip in the chains. -/
theorem unit_glued_eq_strip (d : ℤ) (s t : L) :
    nodalClass R d 0 (unitStrip s t) = nodalClass R d 0 ([.disc [(0, some t), (1, some s)],
      .openOut (0 : Fin 1) 1, .openIn (0 : Fin 1) 0] : CellList (openObj (fun _ : Fin 1 => s)
        fun _ => t) (openObj (fun _ : Fin 1 => s) fun _ => t)) := by
  rw [nodalClass_relation (unit_law d s t) (unitStrip_isNodal d s t).1
    (unitStrip_isNodal d s t).2, Int.cast_one, one_smul]

/-- The square is cyclically symmetric up to the sign `-1`. -/
theorem square_rotated (d : ℤ) :
    nodalClass R d (1 + d) CellularChainsTests.squareDisc = -nodalClass R d (1 + d)
      ([.disc [(1, some 1), (2, some 2), (3, some 3), (0, some 0)],
        .openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3] :
        CellList CellularChainsTests.fourBranes CellularChainsTests.noBranes) := by
  have h := nodalClass_relation (R := R) (m := 1 + d) (CellRelation.rotate (d := d)
    (α := CellularChainsTests.fourBranes) (β := CellularChainsTests.noBranes)
    [] [.openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3] (0, some 0)
    [(1, some 1), (2, some 2), (3, some 3)]) CellularChainsTests.isNodal_squareDisc
    (by simp [CellList.degree, CellItem.degree, cellDim, detCount])
  simpa [rotationSign] using h

end Glued

end ChainFactorization.SurfaceCellsSanity

end
