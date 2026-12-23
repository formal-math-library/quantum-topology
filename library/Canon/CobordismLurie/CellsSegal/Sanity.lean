import Canon.CobordismLurie.CellsSegal
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.HigherCat.InvertibleTheory
import Canon.Lemmas.CobordismLurie.CellsSegal.Index
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.HigherCat.Contractible
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for the bisimplicial space of cells and for rows and columns

* The levels: with two directions the level `(p, q)` is `X_{p, q}`, with four directions and
  `j = 2` it is `X_{1, p, q, 0}`, and with three directions and `j = 1` it is `X_{p, q, 0}`; for
  two directions and `j = 1` nothing is changed.
* The link to the library: the columns are the simplicial spaces `X.cells j` at a first index,
  and the row at `0` is the simplicial space of `j`-morphisms.
* An example with a proper first direction: for the natural numbers with their order, regarded as
  a 2-category with identity 2-morphisms, every row is the nerve, a complete Segal space, and
  every column is constant; the levels `(1, 0)` and `(0, 1)` are different.  Its cells form a
  complete 2-fold Segal space, as the cells of an interval of paths do not.
* An example with a proper second direction: with the order in the second index every column is
  the nerve.
* On three directions the order placed in one of them is read in the expected place: in the
  leading index, the two varying ones or the trailing index, maps included.
* A 2-category with proper cells in both directions: its cells are complete, and its columns are
  complete and not constant.
* A complete 3-fold Segal space with proper 1- and 2-morphisms, whose cells in either pair of
  consecutive directions are computed.
* With other indices in front the levels follow them, in their order.
* At a fixed cartesian space and finite pointed set the value of a smooth multisimplicial presheaf
  is such a multisimplicial space, and its cells are read in the presheaf.
* The space of cells is determined by a recursion: in dimension one it is the 2-truncation, and
  one dimension higher it is read in `X_{a, •, …, •}`, `a` the leading index; its levels at
  `(0, 0)`, `(1, 0)` and `(1, 1)` are the spaces of morphisms of three consecutive dimensions.
* Rows and columns of a bisimplicial set: for discrete levels they are its rows and columns, the
  columns of a Segal space are Kan complexes and the row at `0` of a category is its nerve.
* The columns assemble to a simplicial object whose flip is that of the rows.
* As a whole, maps included, the bisimplicial space is the library's `X.cells j`, and for two
  directions it is `X`.
-/

namespace CobordismLurie

namespace CellsSegalSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

variable {n : ℕ}

/-- With two directions and `j = 1` the level `(p, q)` is the level `(p, q)` of `X`. -/
theorem cellsSpace_obj_two (X : NUpleSimplicialSpace.{u} 2) (p q : SimplexCategory) :
    (cellsSpace 1 X).obj (op ![p, q]) = X.obj (op ![p, q]) :=
  congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)

/-- With four directions and `j = 2` the level `(p, q)` is the level `(1, p, q, 0)` of `X`. -/
theorem cellsSpace_obj_four (X : NUpleSimplicialSpace.{u} 4) (p q : SimplexCategory) :
    (cellsSpace 2 X).obj (op ![p, q]) = X.obj (op ![⦋1⦌, p, q, ⦋0⦌]) :=
  congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)

/-- With three directions and `j = 1` the level `(p, q)` is the level `(p, q, 0)` of `X`. -/
theorem cellsSpace_obj_three (X : NUpleSimplicialSpace.{u} 3) (p q : SimplexCategory) :
    (cellsSpace 1 X).obj (op ![p, q]) = X.obj (op ![p, q, ⦋0⦌]) :=
  congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)

/-- A row reads the first index and a column the second. -/
theorem row_column_obj (Y : NUpleSimplicialSpace.{u} 2) (p q : SimplexCategory) :
    (bisimplicialRow Y q).obj (op p) = Y.obj (op ![p, q]) ∧
      (bisimplicialColumn Y p).obj (op q) = Y.obj (op ![p, q]) :=
  ⟨congrArg (fun k => Y.obj (op k)) (funext fun i => by fin_cases i <;> rfl),
    congrArg (fun k => Y.obj (op k)) (funext fun i => by fin_cases i <;> rfl)⟩

/-- Every row and every column of a 2-uple Segal space is a Segal space, and in a complete 2-fold
one the row at `0` and every column are complete. -/
theorem row_column_segal (Y : NUpleSimplicialSpace.{u} 2) :
    (IsNUpleSegal Y → (∀ q, IsSegalSpace (bisimplicialRow Y q)) ∧
        ∀ p, IsSegalSpace (bisimplicialColumn Y p)) ∧
      (IsCompleteNFoldSegal Y → IsCompleteSegalSpace (bisimplicialRow Y ⦋0⦌) ∧
        ∀ p, IsCompleteSegalSpace (bisimplicialColumn Y p)) :=
  ⟨fun h => ⟨fun _ => h 0 _, fun _ => h 1 _⟩, fun h => ⟨by
    have e : zeroAfter (0 : Fin 2) (fun _ => ⦋0⦌) = fun _ => ⦋0⦌ := funext fun j => ite_self _
    have h0 := h.2.2 0 fun _ => ⦋0⦌
    rwa [e] at h0,
    fun p => by
    have e : zeroAfter (1 : Fin 2) (fun _ => p) = fun _ => p :=
      funext fun j => if_neg (not_lt.2 (Fin.le_last j))
    have h1 := h.2.2 1 fun _ => p
    rwa [e] at h1⟩⟩

/-- The columns are the simplicial spaces of the library's `X.cells j` at a fixed first index. -/
theorem column_cellsSpace (j : ℕ) (X : NUpleSimplicialSpace.{u} n) (p : SimplexCategory) :
    bisimplicialColumn (cellsSpace j X) p = (X.cells j).obj (op p) := by
  rw [cellsSpace_eq_comp]
  rfl

/-- The row at `0` is the simplicial space in which the `j`-morphisms are composed. -/
theorem row_zero_cellsSpace (j : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    bisimplicialRow (cellsSpace j X) ⦋0⦌ = X.cellLine j := by
  rw [cellsSpace_eq_comp]
  rfl

/-- The natural numbers with their order as a 2-category with identity 2-morphisms. -/
abbrev natTwo : NUpleSimplicialSpace.{0} 2 :=
  (ofSimplicial.obj (orderSpace ℕ)).extension

/-- Every row of the bisimplicial space of cells of the natural numbers with identity
2-morphisms is their nerve. -/
theorem row_cellsSpace_natTwo (q : SimplexCategory) :
    bisimplicialRow (cellsSpace 1 natTwo) q = orderSpace ℕ :=
  rfl

/-- These rows are complete Segal spaces. -/
theorem isCompleteSegalSpace_row_cellsSpace_natTwo (q : SimplexCategory) :
    IsCompleteSegalSpace (bisimplicialRow (cellsSpace 1 natTwo) q) :=
  isCompleteSegalSpace_orderSpace ℕ

/-- The columns are constant: all levels in the second direction are the chains of one length. -/
theorem column_obj_cellsSpace_natTwo (p q : SimplexCategory) :
    (bisimplicialColumn (cellsSpace 1 natTwo) p).obj (op q) = (orderSpace ℕ).obj (op p) :=
  rfl

/-- The two indices are not interchangeable: in the order `0 < 1` the level `(1, 0)` has three
points and the level `(0, 1)` has two. -/
theorem card_cellsSpace_orderSpace_bool :
    Nat.card (((cellsSpace 1 (ofSimplicial.obj (orderSpace Bool)).extension).obj
        (op ![⦋1⦌, ⦋0⦌])).obj (op ⦋0⦌)) = 3 ∧
      Nat.card (((cellsSpace 1 (ofSimplicial.obj (orderSpace Bool)).extension).obj
        (op ![⦋0⦌, ⦋1⦌])).obj (op ⦋0⦌)) = 2 := by
  constructor
  · show Nat.card (Fin 2 →o Bool) = 3
    rw [Nat.card_congr
      (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Fin 2 →o Bool) ≃ {f : Fin 2 → Bool // Monotone f})]
    rw [Nat.card_eq_fintype_card]
    decide
  · show Nat.card (Fin 1 →o Bool) = 2
    rw [Nat.card_congr (⟨fun f => f 0, fun b => ⟨fun _ => b, monotone_const⟩,
      fun f => OrderHom.ext _ _ (funext fun i => congrArg f (Subsingleton.elim _ _)),
      fun _ => rfl⟩ : (Fin 1 →o Bool) ≃ Bool)]
    simp

/-- With both indices paired up, the bisimplicial space of cells is the library's `X.cells j`,
simplicial maps in both directions included. -/
theorem curry_cellsSpace (j : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
        (Functor.pi' (C := fun _ : Fin 2 => SimplexCategory)
          ![CategoryTheory.Prod.fst SimplexCategory SimplexCategory,
            CategoryTheory.Prod.snd SimplexCategory SimplexCategory]).op ⋙ cellsSpace j X) =
      X.cells j := by
  rw [cellsSpace_eq_comp]
  rfl

/-- For two directions the bisimplicial space of cells is the given one, maps included. -/
theorem cellsSpace_one_eq (X : NUpleSimplicialSpace.{u} 2) : cellsSpace 1 X = X := by
  have e : ∀ {x y : Fin 2 → SimplexCategory} (h : x = y) (i : Fin 2),
      eqToHom h i = eqToHom (congrFun h i) := by
    rintro x _ rfl i
    rfl
  have h : ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).prod'
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1) ⋙ cellIndexFunctor 1 2) = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun a => funext fun i => by fin_cases i <;> rfl)
      (fun a b f => funext fun i => by
        fin_cases i <;> simp [cellIndexFunctor] <;>
          erw [e, e] <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [cellsSpace_eq_comp, h]
  rfl

/-- The cells of the natural numbers with identity 2-morphisms form a complete 2-fold Segal
space. -/
theorem isCompleteNFoldSegal_cellsSpace_natTwo : IsCompleteNFoldSegal (cellsSpace 1 natTwo) :=
  isCompleteNFoldSegal_extension_orderSpace ℕ

/-- The cells of a constant space with a non-degenerate edge of paths are no complete 2-fold
Segal space, the interval being no Kan complex. -/
theorem not_isCompleteNFoldSegal_cellsSpace_const (n j : ℕ) :
    ¬ IsCompleteNFoldSegal (cellsSpace j (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u}))) :=
  not_isCompleteNFoldSegal_const_stdSimplex_one 2

/-- With the order read in the second index every column is the nerve, a complete Segal space. -/
theorem column_cellsSpace_orderSpace (p : SimplexCategory) :
    bisimplicialColumn (cellsSpace 1
        ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ orderSpace ℕ)) p = orderSpace ℕ ∧
      IsCompleteSegalSpace (bisimplicialColumn (cellsSpace 1
        ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ orderSpace ℕ)) p) :=
  ⟨rfl, isCompleteSegalSpace_orderSpace ℕ⟩

/-- The nerve of the order `0 < 1` placed in the direction `i` of three. -/
abbrev orderInDirection (i : Fin 3) : NUpleSimplicialSpace.{0} 3 :=
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) i).op ⋙ orderSpace Bool

/-- In dimension two the first index is fixed at `1`, the second is `p` and the third is `q`,
maps included. -/
theorem cellsSpace_two_orderInDirection (p q : SimplexCategory) :
    ((cellsSpace 2 (orderInDirection 0)).obj (op ![p, q]) = (orderSpace Bool).obj (op ⦋1⦌)) ∧
      bisimplicialRow (cellsSpace 2 (orderInDirection 1)) q = orderSpace Bool ∧
      bisimplicialColumn (cellsSpace 2 (orderInDirection 2)) p = orderSpace Bool :=
  ⟨rfl, rfl, rfl⟩

/-- In dimension one of three the last index is fixed at `0`. -/
theorem cellsSpace_one_orderInDirection (p q : SimplexCategory) :
    (cellsSpace 1 (orderInDirection 2)).obj (op ![p, q]) = (orderSpace Bool).obj (op ⦋0⦌) :=
  rfl

/-- A 2-category with proper 1-morphisms and 2-morphisms gives a complete 2-fold Segal space of
cells, with every column complete, and a column that is not constant. -/
theorem cellsSpace_zeroSquareSpace :
    IsCompleteNFoldSegal (cellsSpace 1 (zeroSquareSpace 1)) ∧
      (∀ p, IsCompleteSegalSpace (bisimplicialColumn (cellsSpace 1 (zeroSquareSpace 1)) p)) ∧
      ¬ IsWeakEquivalence ((bisimplicialColumn (cellsSpace 1 (zeroSquareSpace 1)) ⦋1⦌).map
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op) := by
  have h := isCompleteNFoldSegal_zeroSquareSpace 1
  rw [cellsSpace_one_eq]
  refine ⟨h, fun p => h.2.2 1 fun _ => p, fun hw => ?_⟩
  let s : ZeroLineSquare 1 1 := ZeroLineSquare.ofChains
    (fun u => ZeroLineChain.alternating 1 true true (u == 0)) (by decide)
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 hw).2 (MonoidChain.ofList [s] 1)
  have h00 := congrArg
    (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 0 0) hx
  have h01 := congrArg
    (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 0 1) hx
  exact absurd (h00.symm.trans h01) (by decide)

/-- Composing with a functor and then restricting is restricting along the composite. -/
theorem op_comp_op_comp {A B C : Type*} [Category A] [Category B] [Category C] {F : A ⥤ B}
    {G : B ⥤ C} {H : A ⥤ C} (h : F ⋙ G = H) (X : Cᵒᵖ ⥤ SSet.{u}) :
    F.op ⋙ G.op ⋙ X = H.op ⋙ X := by
  subst h
  rfl

/-- Regarded with three directions, a 2-uple simplicial space is its own bisimplicial space of
`1`- and `2`-morphisms. -/
theorem cellsSpace_one_extension (X : NUpleSimplicialSpace.{u} 2) :
    cellsSpace 1 X.extension = X := by
  refine Eq.trans ?_ (cellsSpace_one_eq X)
  refine op_comp_op_comp ?_ X
  exact Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl

/-- Its bisimplicial space of `2`- and `3`-morphisms has in every row the column at `1`. -/
theorem row_cellsSpace_two_extension (X : NUpleSimplicialSpace.{u} 2) (q : SimplexCategory) :
    bisimplicialRow (cellsSpace 2 X.extension) q = bisimplicialColumn X ⦋1⦌ := by
  refine (op_comp_op_comp rfl ((initFunctor 2).op ⋙ X)).trans ?_
  refine op_comp_op_comp ?_ X
  exact Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl

/-- A 3-category with proper 1- and 2-morphisms: a complete 3-fold Segal space whose cells in
the first two directions are the 2-category, and whose cells in the last two have complete rows
that are not constant. -/
theorem cellsSpace_zeroSquareSpace_extension :
    IsCompleteNFoldSegal (zeroSquareSpace 1).extension ∧
      IsCompleteNFoldSegal (cellsSpace 1 (zeroSquareSpace 1).extension) ∧
      (∀ q, IsCompleteSegalSpace
        (bisimplicialRow (cellsSpace 2 (zeroSquareSpace 1).extension) q)) ∧
      ∀ q, ¬ IsWeakEquivalence ((bisimplicialRow (cellsSpace 2 (zeroSquareSpace 1).extension) q).map
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op) := by
  obtain ⟨h, hcol, hw⟩ := cellsSpace_zeroSquareSpace
  rw [cellsSpace_one_eq] at h hcol hw
  refine ⟨isCompleteNFoldSegal_extension h, ?_, fun q => ?_, fun q => ?_⟩
  · rw [cellsSpace_one_extension]
    exact h
  · rw [row_cellsSpace_two_extension]
    exact hcol _
  · rw [row_cellsSpace_two_extension]
    exact hw

/-- Outside the range `0 < j < n` a missing direction is not used: with two directions, for
`j = 0` the level `(p, q)` is `X_{q, 0}` and for `j = 2` it is `X_{1, p}`. -/
theorem cellsSpace_obj_out_of_range (X : NUpleSimplicialSpace.{u} 2) (p q : SimplexCategory) :
    (cellsSpace 0 X).obj (op ![p, q]) = X.obj (op ![q, ⦋0⦌]) ∧
      (cellsSpace 2 X).obj (op ![p, q]) = X.obj (op ![⦋1⦌, p]) := by
  constructor <;> exact congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)

/-! ### The recursion that determines the space of cells -/

/-- In the first dimension the space of cells is the 2-truncation. -/
theorem cellsSpace_one_truncation (m : ℕ) (X : NUpleSimplicialSpace.{u} (2 + m)) :
    cellsSpace 1 X = (truncation 2 m).obj X := by
  refine congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (2 + m) → SimplexCategory) =>
    F.op ⋙ X) (Functor.pi_ext _ _ fun i => ?_)
  induction i using Fin.addCases with
  | left l =>
    rw [appendZeroFunctor_comp_eval_castAdd, Functor.pi'_eval]
    fin_cases l <;> simp
  | right l =>
    rw [appendZeroFunctor_comp_eval_natAdd, Functor.pi'_eval]
    simp
    omega

/-- The multi-index with `k` entries `1` followed by entries `0`, at which the
`k`-morphisms lie. -/
abbrev morphismIndexOf (k : ℕ) : Fin n → SimplexCategory :=
  fun i => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌

/-- The level `(0, 0)` holds the `(j - 1)`-morphisms, the level `(1, 0)` the `j`-morphisms and the
level `(1, 1)` the `(j + 1)`-morphisms. -/
theorem cellsSpace_obj_morphisms (j : ℕ) (hj : 0 < j) (X : NUpleSimplicialSpace.{u} n) :
    (cellsSpace j X).obj (op ![⦋0⦌, ⦋0⦌]) = X.obj (op (morphismIndexOf (j - 1))) ∧
      (cellsSpace j X).obj (op ![⦋1⦌, ⦋0⦌]) = X.obj (op (morphismIndexOf j)) ∧
      (cellsSpace j X).obj (op ![⦋1⦌, ⦋1⦌]) = X.obj (op (morphismIndexOf (j + 1))) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg (fun k => X.obj (op k)) (funext fun i => ?_) <;>
    simp only [Functor.pi'_obj, morphismIndexOf] <;> split_ifs <;> first | rfl | omega

/-- Over a multi-index starting with `a` the space of cells is that of `X_{a, •, …, •}` over the
rest of the multi-index. With dimension one this determines it over every multi-index. -/
theorem cellsSpace_succ_cons (j : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (m : Fin j → SimplexCategory) :
    cellsSpace (j + 2) X (Fin.cons a m) = cellsSpace (j + 1) (X.curry.obj (op a)) m := by
  refine Eq.trans ?_ (op_comp_op_comp
    (G := Prod.sectR a (Fin n → SimplexCategory) ⋙ consFunctor n) rfl X).symm
  refine congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) =>
    F.op ⋙ X) (Functor.pi_ext _ _ fun i => ?_)
  induction i using Fin.cases with
  | zero =>
    rw [Functor.pi'_eval, dif_pos (by simp)]
    rfl
  | succ l =>
    rw [Functor.pi'_eval]
    refine Eq.trans ?_ (Functor.pi'_eval (fun i : Fin n =>
      if h : (i : ℕ) + 1 < j + 1 then
        (Functor.const (Fin 2 → SimplexCategory)).obj (m ⟨i, by omega⟩)
      else if (i : ℕ) + 1 = j + 1 then Pi.eval (fun _ : Fin 2 => SimplexCategory) 0
      else if (i : ℕ) = j + 1 then Pi.eval (fun _ : Fin 2 => SimplexCategory) 1
      else (Functor.const _).obj ⦋0⦌) l).symm
    simp only [Fin.val_succ]
    split_ifs <;> first | rfl | omega

/-- For `j > 0` the cells of dimension `j + 1` are the cells of dimension `j` of the n-uple
simplicial space `X_{1, •, …, •}` of 1-morphisms. -/
theorem cellsSpace_succ (j : ℕ) (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (n + 1)) :
    cellsSpace (j + 1) X = cellsSpace j (X.curry.obj (op ⦋1⦌)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  refine (congrArg (fun m => cellsSpace (k + 2) X m) (funext fun i => ?_)).trans
    (cellsSpace_succ_cons k X ⦋1⦌ fun _ => ⦋1⦌)
  induction i using Fin.cases <;> rfl

/-- With other indices in front the levels follow them in their order: with four directions and
`j = 3` the level `(p, q)` is the level `(a, b, p, q)`. -/
theorem cellsSpace_obj_front (X : NUpleSimplicialSpace.{u} 4) (a b p q : SimplexCategory) :
    (cellsSpace 3 X ![a, b]).obj (op ![p, q]) = X.obj (op ![a, b, p, q]) :=
  congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)

/-- For a presheaf `C` on cartesian spaces, finite pointed sets and four simplicial directions
the cells of its value at a fixed pair `a` over an index `r` in front are the values of `C` at
`(a, (r, p, q, 0))`: the other two arguments are only carried along. -/
theorem cellsSpace_smoothValue (C : SmoothMultisimplicialPresheaf (Fin 4))
    (a : CartesianSpaceᵒᵖ × FinPointed) (r p q : SimplexCategory) :
    (cellsSpace 2 (Prod.sectR a _ ⋙ C : NUpleSimplicialSpace.{0} 4) ![r]).obj (op ![p, q]) =
      C.obj (a, op ![r, p, q, ⦋0⦌]) :=
  congrArg (fun k => C.obj (a, op k)) (funext fun i => by fin_cases i <;> rfl)

/-- In dimension two of three the index in front is read: at `2` the order gives its chains of
length two. -/
theorem cellsSpace_front_orderInDirection (p q : SimplexCategory) :
    (cellsSpace 2 (orderInDirection 0) ![⦋2⦌]).obj (op ![p, q]) =
      (orderSpace Bool).obj (op ⦋2⦌) :=
  rfl

/-- Over every multi-index in front the cells of a complete n-fold Segal space form a complete
2-fold Segal space, for every dimension in range. -/
theorem isCompleteNFoldSegal_cellsSpace_front :
    ∀ (j : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} n), IsCompleteNFoldSegal X → j + 1 < n →
      ∀ m : Fin j → SimplexCategory, IsCompleteNFoldSegal (cellsSpace (j + 1) X m)
  | 0, _, X, hX, hn, m => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain rfl : m = fun _ => ⦋1⦌ := funext fun i => i.elim0
    rw [cellsSpace_one_truncation]
    exact isCompleteNFoldSegal_truncation_obj_add 2 k hX
  | j + 1, 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | j + 1, n + 1, X, hX, hn, m => by
    rw [← Fin.cons_self_tail m, cellsSpace_succ_cons]
    exact isCompleteNFoldSegal_cellsSpace_front j _
      ⟨hX.1.curry_obj (m 0), fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj (m 0)⟩
      (Nat.lt_of_succ_lt_succ hn) _

/-! ### Rows and columns of a bisimplicial set -/

/-- A bisimplicial set, given as a simplicial object `Z` in simplicial sets, regarded as a
bisimplicial space with discrete levels: at `(m, n)` it is the set `(Z_m)_n`. -/
abbrev discreteBisimplicial (Z : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  (Functor.prod' (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ Functor.uncurry.obj Z) ⋙ discrete

/-- The simplicial set of the points of a simplicial space. -/
abbrev pointsOf (Z : SimplicialObject SSet.{u}) : SSet.{u} :=
  Z ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

/-- For a bisimplicial set `Z` the column at `p` is the simplicial set `Z_p` and the row at `q`
is the simplicial set `m ↦ (Z_m)_q`, both with discrete levels. -/
theorem row_column_discreteBisimplicial (Z : SimplicialObject SSet.{u}) (p q : SimplexCategory) :
    bisimplicialColumn (discreteBisimplicial Z) p = Z.obj (op p) ⋙ discrete ∧
      bisimplicialRow (discreteBisimplicial Z) q = Z.flip.obj (op q) ⋙ discrete := by
  let P : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
    Functor.prod' (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op
  have hc : (sliceFunctor 1 fun _ : Fin 2 => p).op ⋙ P = Prod.sectR (op p) SimplexCategoryᵒᵖ :=
    Functor.hext (fun _ => rfl) fun a b f => heq_of_eq rfl
  have hr : (sliceFunctor 0 fun _ : Fin 2 => q).op ⋙ P = Prod.sectL SimplexCategoryᵒᵖ (op q) :=
    Functor.hext (fun _ => rfl) fun a b f => heq_of_eq rfl
  refine ⟨Eq.trans (congrArg (fun F : SimplexCategoryᵒᵖ ⥤ _ => (F ⋙ Functor.uncurry.obj Z) ⋙
    discrete) hc) ?_, Eq.trans (congrArg
      (fun F : SimplexCategoryᵒᵖ ⥤ _ => (F ⋙ Functor.uncurry.obj Z) ⋙ discrete) hr) ?_⟩
  · exact congrArg (fun F : SSet.{u} => F ⋙ discrete) (Functor.hext (fun _ => rfl)
      fun a b f => heq_of_eq ((congrArg (fun g : Z.obj (op p) ⟶ Z.obj (op p) =>
        g.app a ≫ (Z.obj (op p)).map f) (Z.map_id (op p))).trans (Category.id_comp _)))
  · exact congrArg (fun F : SSet.{u} => F ⋙ discrete) (Functor.hext (fun _ => rfl)
      fun a b f => heq_of_eq ((congrArg (fun g => (Z.map f).app (op q) ≫ g)
        ((Z.obj b).map_id (op q))).trans (Category.comp_id _)))

/-- On points the rows and columns are those of the bisimplicial set, as simplicial sets. -/
theorem pointsOf_row_column (Z : SimplicialObject SSet.{u}) (p q : SimplexCategory) :
    pointsOf (bisimplicialColumn (discreteBisimplicial Z) p) = Z.obj (op p) ∧
      pointsOf (bisimplicialRow (discreteBisimplicial Z) q) = Z.flip.obj (op q) := by
  obtain ⟨hc, hr⟩ := row_column_discreteBisimplicial Z p q
  rw [hc, hr]
  exact ⟨rfl, rfl⟩

/-- In a Segal space, read as a bisimplicial set, every column is a Kan complex. -/
theorem kanComplex_column_of_isSegalSpace (Z : SimplicialObject SSet.{u}) (hZ : IsSegalSpace Z)
    (p : SimplexCategory) :
    SSet.KanComplex (pointsOf (bisimplicialColumn (discreteBisimplicial Z) p)) := by
  rw [(pointsOf_row_column Z p p).1]
  exact hZ.1 p.len

/-- For the Segal space of a category the row at `0` is its nerve, a quasi-category, and the
columns are the sets of its chains. -/
theorem row_zero_nerve (C : Type u) [Category.{u} C] (p : SimplexCategory) :
    IsSegalSpace (nerve C ⋙ discrete) ∧
      pointsOf (bisimplicialRow (discreteBisimplicial (nerve C ⋙ discrete)) ⦋0⦌) = nerve C ∧
      SSet.Quasicategory
        (pointsOf (bisimplicialRow (discreteBisimplicial (nerve C ⋙ discrete)) ⦋0⦌)) ∧
      pointsOf (bisimplicialColumn (discreteBisimplicial (nerve C ⋙ discrete)) p) =
        discrete.obj ((nerve C).obj (op p)) := by
  obtain ⟨hc, hr⟩ := pointsOf_row_column (nerve C ⋙ discrete) p ⦋0⦌
  rw [hr, hc]
  exact ⟨isSegalSpace_comp_discrete_of_isStrictSegal _, rfl,
    inferInstanceAs (SSet.Quasicategory (nerve C)), rfl⟩

/-- Rows and columns differ: for the order `0 < 1` read as a bisimplicial set the row at `0` has
three edges and the column at `0` has two. -/
theorem card_row_column_bool :
    Nat.card ((pointsOf (bisimplicialRow (discreteBisimplicial (orderSpace Bool)) ⦋0⦌)).obj
        (op ⦋1⦌)) = 3 ∧
      Nat.card ((pointsOf (bisimplicialColumn (discreteBisimplicial (orderSpace Bool)) ⦋0⦌)).obj
        (op ⦋1⦌)) = 2 := by
  constructor
  · show Nat.card (Fin 2 →o Bool) = 3
    exact card_cellsSpace_orderSpace_bool.1
  · show Nat.card (Fin 1 →o Bool) = 2
    exact card_cellsSpace_orderSpace_bool.2

/-- The row at `0` is the 1-truncation, read as a simplicial space. -/
theorem ofSimplicial_row_zero (Y : NUpleSimplicialSpace.{u} 2) :
    ofSimplicial.obj (bisimplicialRow Y ⦋0⦌) = (truncation 1 1).obj Y := by
  refine op_comp_op_comp (Functor.pi_ext _ _ fun i => ?_) Y
  fin_cases i <;> rfl

/-! ### The columns and the rows as simplicial objects -/

/-- A 2-uple simplicial space as a simplicial object in simplicial spaces, through the
index `(p, q)`. -/
abbrev pairCurry (Y : NUpleSimplicialSpace.{u} 2) : SimplicialObject (SimplicialObject SSet.{u}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (Functor.pi' (C := fun _ : Fin 2 => SimplexCategory)
      ![CategoryTheory.Prod.fst SimplexCategory SimplexCategory,
        CategoryTheory.Prod.snd SimplexCategory SimplexCategory]).op ⋙ Y)

/-- The columns form a simplicial object in simplicial spaces, and the rows the flipped one. -/
theorem pairCurry_obj (Y : NUpleSimplicialSpace.{u} 2) (p q : SimplexCategory) :
    (pairCurry Y).obj (op p) = bisimplicialColumn Y p ∧
      (pairCurry Y).flip.obj (op q) = bisimplicialRow Y q :=
  ⟨op_comp_op_comp (F := Prod.sectR p SimplexCategory)
      (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl) Y,
    op_comp_op_comp (F := Prod.sectL SimplexCategory q)
      (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl) Y⟩

/-- In a 2-uple Segal space the columns form a simplicial object in simplicial Kan complexes. -/
theorem kanComplex_pairCurry (Y : NUpleSimplicialSpace.{u} 2) (hY : IsNUpleSegal Y)
    (p : SimplexCategory) (m : ℕ) :
    SSet.KanComplex (((pairCurry Y).obj (op p)).obj (op ⦋m⦌)) := by
  rw [(pairCurry_obj Y p p).1]
  exact (hY 1 fun _ => p).1 m

/-- Outside `0 < j < n` the missing index is not used: with three directions, for `j = 0` the
level `(p, q)` is `X_{q, 0, 0}` and for `j = 3` it is `X_{1, 1, p}`. -/
theorem cellsSpace_outside (X : NUpleSimplicialSpace.{u} 3) (p q : SimplexCategory) :
    (cellsSpace 0 X).obj (op ![p, q]) = X.obj (op ![q, ⦋0⦌, ⦋0⦌]) ∧
      (cellsSpace 3 X).obj (op ![p, q]) = X.obj (op ![⦋1⦌, ⦋1⦌, p]) :=
  ⟨congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl),
    congrArg (fun k => X.obj (op k)) (funext fun i => by fin_cases i <;> rfl)⟩

end CellsSegalSanity

end CobordismLurie
