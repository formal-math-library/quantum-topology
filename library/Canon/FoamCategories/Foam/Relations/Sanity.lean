/-
Tests of the relations of sl_n foams.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.Foam.Layers
import Canon.Lemmas.FoamCategories.PresentedCoarser
import Canon.Lemmas.FoamCategories.Bending.DigonPolynomials
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Decorations
import Canon.Lemmas.FoamCategories.FoamCalculus.LocalPieces
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.Foam.RelationFoams
import Canon.Lemmas.FoamCategories.SymModel.BulletDots
import Canon.Lemmas.FoamCategories.SymModel.BulletUnity
import Canon.Lemmas.FoamCategories.SymModel.CyclicColouring
import Canon.Lemmas.FoamCategories.SymModel.Sound
import Canon.Lemmas.FurtherTheory.DecorationPastMerge
import Canon.Lemmas.FurtherTheory.Foam.SymmetricDecorations
import Canon.Lemmas.FurtherTheory.FoamIdentityEnd
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# Tests for `Canon.FoamCategories.Foam.Relations`

A member of a relation family counts only if it is a combination of diagrams between its two
webs. Between webs that are not zero every member is one, whatever sheets stand beside it; each
family gets a member at explicit labels, written out in the foams it relates.

* isotopy: a seam zigzag, inverse exchanges, a cup and a seam crossing slid past a distant
  vertex, the two mates of a seam crossing;
* the Matveev–Piergallini relation and `nH2`;
* dot migration and the two blister relations at labels `1, 1`, and `nH3` there and at `1, 2`;
  dot migration and the exchange of the facets of a blister for all symmetric functions;
  dot migration beside and across points labelled `0`, which stands at the erased sequence, and
  the migration at merges that follows;
* `R2KLR` with the dots it produces, also where its middle edge is erased, its case `a = n`,
  `b = 0`, `c = 1` at every level, a term that is zero for its label above `n`, and no relation on
  a web that is zero;
* `R3KLR1`, `R3KLR2` and the four pitchforks at labels `1`;
* a web through the zero object, and `n` dots on a `1`-facet;
* with the interchange law, two dots and a dot and a cup side by side exchange their heights;
* the foams in which the relations are written: the degrees and webs of the seam crossings of
  merges and of the square foams; Schur functions, decorations by dots and by products, and the
  sign in the sum over a box;
* the dual of the complementary partition;
* what is no relation: a back-dotted blister equal to `+1`, `nH3` with its two decorations
  exchanged, the identity of a split and of a facet, a single dot; and the blisters without dots
  and with a dot at the back that follow;
* the endomorphisms of an identity web: in degree zero the multiples of the identity, uniquely,
  and nothing in negative degree.

Besides, every member of the families of `foamRel` is evaluated in the colouring model: for
distinct values of the pigments it is zero on every coloured path, which fixes the signs, the
ranges of the sums and the facets that carry the decorations. Fewer than `n` dots on a
`1`-facet are no consequence of the relations of `nFoam•`, nor is the fourth power of `e₁` on a
`2`-facet for `n = 4`, while on an `a`-facet a Schur function with a part above `n - a` is one, as
on the cohomology of a Grassmannian.
-/

namespace FoamCat.RelationsTest

open PresentedBicategory

universe u

variable {k : Type u} [CommRing k]

section

open MvPolynomial

variable (k)

/-- The foams between the two squares have degree `a c`, the seam crossings degree `0`. -/
theorem square_degrees (L : List ℕ) (a b c e : ℕ) (R : List ℕ) :
    squareToN k L a c e R ∈ PreCell.homogeneousPart k FoamGen.degree (a * c) ∧
      squareToI k L a c e R ∈ PreCell.homogeneousPart k FoamGen.degree (a * c) ∧
      mergeAssoc k L a b c R ∈ PreCell.homogeneousPart k FoamGen.degree 0 ∧
      mergeCoassoc k L a b c R ∈ PreCell.homogeneousPart k FoamGen.degree 0 :=
  ⟨(FoamHomogeneous.isDeg_squareToN L a c e R).mem,
    (FoamHomogeneous.isDeg_squareToI L a c e R).mem,
    (FoamHomogeneous.isDeg_mergeAssoc L a b c R).mem,
    (FoamHomogeneous.isDeg_mergeCoassoc L a b c R).mem⟩

/-- The shape `(2, 1)` gives `e_1 e_2` in two variables, one column of length `2` gives `e_2`,
and the empty shape gives `1`. -/
theorem schur_values :
    columnSchur k 2 ![2, 1] = X 0 * X 1 ∧ columnSchur k 2 ![2] = X 1 ∧
      columnSchur k 2 ![1, 1] = X 0 ^ 2 - X 1 ∧ columnSchur k 2 ![3] = 0 ∧
      columnSchur k 3 ![] = 1 ∧ colLengths ![3, 1] 3 = ![2, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
    simp [columnSchur, Matrix.det_fin_two, Matrix.det_unique, elemSymm] <;> ring

/-- One row of two boxes is the complete symmetric function of degree two. -/
theorem schur_row_two (x y : k) :
    aeval ![x + y, x * y] (columnSchur k 2 (colLengths ![2, 0] 2)) = x ^ 2 + x * y + y ^ 2 := by
  have h : colLengths ![2, 0] 2 = ![1, 1] := by decide
  rw [h, (schur_values k).2.2.1]
  simp
  ring

theorem decor_values (j : Fin 2) :
    facetDecor k [1, 0] 2 [0, 3] (X j) =
        FreeAlgebra.ι k ([], (⟨[1], .dot 2 j, [3]⟩ : FoamGen), []) ∧
      facetDecor k [1] 2 [3] 1 = 1 := by
  constructor
  · simp [facetDecor_X, pieceCell, FoamPiece.labels, eraseZeros]
  · exact facetDecor_one _ _ _

/-- Glueing multiplies the symmetric functions of one facet: on a `1`-facet `p` dots are `t ^ p`
and the decoration by a product is the composite of the decorations. -/
theorem decor_one_facet (L R : List ℕ) (p : ℕ) (P Q : MvPolynomial (Fin 1) k) :
    facetDecor k L 1 R (X 0 ^ p) = pieceCell k L (.dot 1 0) R ^ p ∧
      facetDecor k L 1 R (P * Q) = facetDecor k L 1 R P * facetDecor k L 1 R Q := by
  refine ⟨?_, facetDecor_one_strand_mul L R P Q⟩
  induction p with
  | zero => simp [facetDecor_one]
  | succ p ih =>
    rw [pow_succ, pow_succ, facetDecor_one_strand_mul, ih, facetDecor_X]

/-- The box of one box: the empty shape carries the sign. -/
theorem boxSum_oneBox (f : MvPolynomial (Fin 1) k → MvPolynomial (Fin 1) k → FoamCell k) :
    boxSum k 1 1 f = f (X 0) 1 - f 1 (X 0) := by
  have h : boxPartitions 1 1 = {![0], ![1]} := by decide
  rw [boxSum, h, Finset.sum_pair (by decide)]
  have h0 : colLengths (fun i => ((![0] : Fin 1 → Fin 2) i : ℕ)) 1 = ![0] := by decide
  have h1 : colLengths (fun i => ((![1] : Fin 1 → Fin 2) i : ℕ)) 1 = ![1] := by decide
  rw [h0, h1]
  simp [columnSchur, Matrix.det_unique, elemSymm]
  abel

variable {k}

/-- The seam crossings of merges at the labels `1, 1, 1` join the two ways of merging. -/
theorem seams_mem_cells :
    mergeAssoc k [2] 1 1 1 [] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [2, 1, 1, 1]) (mergeRight [2] 1 1 1) (mergeLeft [2] 1 1 1) ∧
      mergeCoassoc k [] 1 1 1 [1] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [1, 1, 1, 1]) (mergeLeft [] 1 1 1) (mergeRight [] 1 1 1) := by
  simp [mergeAssoc, mergeCoassoc, mergeLeft, mergeRight, mergeWord, splitWord, placed, pieceCell,
    FoamPiece.labels, eraseZeros, mul_assoc]
  constructor <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The other mates of the seam crossings join the same webs. -/
theorem mates_mem_cells :
    mergeAssocAlt k [2] 1 1 1 [] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [2, 1, 1, 1]) (mergeRight [2] 1 1 1) (mergeLeft [2] 1 1 1) ∧
      mergeCoassocAlt k [] 1 1 1 [1] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [1, 1, 1, 1]) (mergeLeft [] 1 1 1) (mergeRight [] 1 1 1) := by
  simp [mergeAssocAlt, mergeCoassocAlt, mergeLeft, mergeRight, mergeWord, splitWord, placed,
    pieceCell, FoamPiece.labels, eraseZeros, mul_assoc]
  constructor <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The foams between the squares at the labels `a = c = e = 1` join the two squares. -/
theorem squares_mem_cells :
    squareToN k [] 1 1 1 [] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [2, 1]) (squareI [] 1 1 1) (squareN [] 1 1 1) ∧
      squareToI k [] 1 1 1 [] ∈ cells k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod
        (some [2, 1]) (squareN [] 1 1 1) (squareI [] 1 1 1) := by
  simp [squareToN, squareToI, squareI, squareN, mergeAssoc, mergeCoassoc, mergeLeft, mergeRight,
    mergeWord, splitWord, placed, pieceCell, FoamPiece.labels, eraseZeros, mul_assoc]
  constructor <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

end

/-- No relation is left out: at labels at most `n` every relation between two webs that are not
zero is a combination of foams between them, with any sheets to its left and right. -/
theorem relations_mem_cells {n : ℕ} {s : List ℕ} (hs : ∀ a ∈ s, a ≤ n) {x y : List WebStep}
    (hx : wordAct (webAct n) x (some s) ≠ none) (hy : wordAct (webAct n) y (some s) ≠ none) :
    foamRel k n (some s) x y ⊆ foamCells k n (some s) x y :=
  foamRel_subset hs hx hy

/-- `R2KLR1` at the labels `a = c = e = 1`: the dot on the incoming `1`-edge minus the dot on
the outgoing one. -/
theorem R2KLR1_mem :
    let ρ : FoamCell k := squareToN k [] 1 1 1 [] * squareToI k [] 1 1 1 [] -
      (FreeAlgebra.ι k ([.split 0 1, .merge 0], ⟨[2], .dot 1 0, []⟩, []) -
        FreeAlgebra.ι k ([], ⟨[], .dot 1 0, [2]⟩, [.split 0 1, .merge 0]))
    ρ ∈ klrFoamRel k 3 (some [2, 1]) [.split 0 1, .merge 0] [.split 0 1, .merge 0] ∧
      ρ ∈ foamCells k 3 (some [2, 1]) [.split 0 1, .merge 0] [.split 0 1, .merge 0] := by
  intro ρ
  constructor
  · refine ⟨by decide, .inl ⟨[], 1, 1, 1, [], one_pos, one_pos, rfl, rfl, rfl, ?_⟩⟩
    simp [ρ, squareSum, boxSum_one, squareI, pieceCell, FoamPiece.labels, eraseZeros, mergeWord,
      splitWord, facetDecor_X_zero]
  · refine sub_mem (mul_mem_cells (squareToN_mem (n := 3) [] 1 1 1 [] (by omega))
      (squareToI_mem (n := 3) [] 1 1 1 [] (by omega))) (sub_mem ?_ ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The relations `R2KLR` where the middle label is `0` and its edge is erased: at the labels
`a = c = 1`, `e = 0` both composites of the foams between the squares are the dot on the incoming
right `1`-edge minus the dot on the outgoing left one. -/
theorem R2KLR_erased_mem :
    let W : List WebStep := [.split 0 1, .merge 0]
    let dots : List WebStep → FoamCell k := fun w =>
      FreeAlgebra.ι k (w, ⟨[1], .dot 1 0, []⟩, []) - FreeAlgebra.ι k ([], ⟨[], .dot 1 0, [1]⟩, w)
    let ρ : FoamCell k := squareToN k [] 1 1 0 [] * squareToI k [] 1 1 0 [] - dots W
    let ρ' : FoamCell k := squareToI k [] 1 1 0 [] * squareToN k [] 1 1 0 [] - dots []
    (ρ ∈ klrFoamRel k 2 (some [1, 1]) W W ∧ ρ ∈ foamCells k 2 (some [1, 1]) W W) ∧
      ρ' ∈ klrFoamRel k 2 (some [1, 1]) [] [] ∧ ρ' ∈ foamCells k 2 (some [1, 1]) [] [] := by
  intro W dots ρ ρ'
  have hN := squareToN_mem (k := k) (n := 2) [] 1 1 0 [] (by omega)
  have hI := squareToI_mem (k := k) (n := 2) [] 1 1 0 [] (by omega)
  refine ⟨⟨⟨by decide, .inl ⟨[], 1, 1, 0, [], one_pos, one_pos, rfl, rfl, rfl, ?_⟩⟩,
    sub_mem (mul_mem_cells hN hI) (sub_mem ?_ ?_)⟩, ⟨by decide, .inr (.inr (.inl
      ⟨[], 1, 1, 0, [], one_pos, one_pos, rfl, rfl, rfl, ?_⟩))⟩,
    sub_mem (mul_mem_cells hI hN) (sub_mem ?_ ?_)⟩
  · simp [ρ, dots, W, squareSum, boxSum_one, squareI, pieceCell, FoamPiece.labels, eraseZeros,
      mergeWord, splitWord, facetDecor_X_zero]
  · exact layer_mem_cells rfl rfl rfl rfl
  · exact layer_mem_cells rfl rfl rfl rfl
  · simp [ρ', dots, squareSum, boxSum_one, squareN, pieceCell, FoamPiece.labels, eraseZeros,
      mergeWord, splitWord, facetDecor_X_zero]
  · exact layer_mem_cells rfl rfl rfl rfl
  · exact layer_mem_cells rfl rfl rfl rfl

/-- The relations `R2KLR` where the middle label would be negative: at the labels `a = 2`,
`b = 0`, `c = d = 1` the dot `x` of the left `1`-edge satisfies `x ^ 2 - e₁ x + e₂ = 0` with the
decorations `e₁`, `e₂` of the `2`-edge. -/
theorem R2KLR_negative_mem :
    let W : List WebStep := [.split 0 1]
    let x : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .dot 1 0, [1]⟩, W)
    let e₁ : FoamCell k := FreeAlgebra.ι k (W, ⟨[], .dot 2 0, []⟩, [])
    let e₂ : FoamCell k := FreeAlgebra.ι k (W, ⟨[], .dot 2 1, []⟩, [])
    let ρ : FoamCell k := x * x - e₁ * x + e₂
    ρ ∈ klrFoamRel k 2 (some [2]) W W ∧ ρ ∈ foamCells k 2 (some [2]) W W := by
  intro W x e₁ e₂ ρ
  constructor
  · refine ⟨by decide, .inr (.inl ⟨[], 2, 0, 1, 1, [], two_pos, one_pos, rfl, rfl, rfl, rfl, ?_⟩)⟩
    simp [ρ, x, e₁, e₂, W, squareSum, boxSum_one_right, Fin.sum_univ_three, elemSymm,
      facetDecor_X, facetDecor_X_pow, pieceCell, FoamPiece.labels, eraseZeros, mergeWord,
      splitWord, sub_eq_add_neg]
    simp [pow_two]
  · refine add_mem (sub_mem ?_ ?_) ?_ <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- `R2KLR2` when the middle label `3` is above `n = 2`: the difference of dots is zero. -/
theorem R2KLR2_overflow_mem :
    let W : List WebStep := [.merge 1, .split 0 1]
    let ρ : FoamCell k := 0 - (FreeAlgebra.ι k (W, ⟨[2], .dot 1 0, []⟩, []) -
      FreeAlgebra.ι k ([], ⟨[], .dot 1 0, [2]⟩, W))
    ρ ∈ klrFoamRel k 2 (some [2, 1]) W W ∧ ρ ∈ foamCells k 2 (some [2, 1]) W W := by
  intro W ρ
  constructor
  · refine ⟨by decide, .inr (.inr (.inl ⟨[], 1, 1, 1, [], one_pos, one_pos, rfl, rfl, rfl, ?_⟩))⟩
    simp [ρ, W, squareSum, boxSum_one, squareN, pieceCell, FoamPiece.labels, eraseZeros, mergeWord,
      splitWord, facetDecor_X_zero]
  · refine sub_mem (zero_mem _) (sub_mem ?_ ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- For `n = 2` the web that merges `2` and `1` is zero, and no KLR relation is imposed on
it. -/
theorem klr_zero_web (x : FoamCell k) :
    x ∉ klrFoamRel k 2 (some [2, 1]) [.split 0 1, .merge 0] [.split 0 1, .merge 0] :=
  fun h => h.1 (by decide)

/-- `R3KLR1` and `R3KLR2` at `e = 1`. -/
theorem R3KLR_mem :
    let x : List WebStep :=
      mergeWord [] 1 1 ++ splitWord [1] 1 1 ++ mergeWord [1] 1 1 ++ splitWord [] 1 1
    let x' : List WebStep :=
      mergeWord [1] 1 1 ++ splitWord [] 1 1 ++ mergeWord [] 1 1 ++ splitWord [1] 1 1
    let ρ : FoamCell k := tripleFirstA k 3 [] 1 [] - tripleSecondA k [] 1 [] - 1
    let ρ' : FoamCell k := tripleFirstB k 3 [] 1 [] - tripleSecondB k [] 1 [] - 1
    (ρ ∈ foamRel k 3 (some [2, 1]) x x ∧ ρ ∈ foamCells k 3 (some [2, 1]) x x) ∧
      ρ' ∈ foamRel k 3 (some [1, 2]) x' x' ∧ ρ' ∈ foamCells k 3 (some [1, 2]) x' x' := by
  intro x x' ρ ρ'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact .inl (.inr ⟨by decide, .inr (.inr (.inr (.inl ⟨[], 1, [], rfl, rfl, rfl, rfl⟩)))⟩)
  · simp [ρ, x, tripleFirstA, tripleSecondA, squareToN, squareToI, squareI, squareN, mergeAssoc,
      mergeCoassoc, mergeLeft, mergeRight, mergeWord, splitWord, placed, pieceCell,
      FoamPiece.labels, eraseZeros, Vertex.labels, mul_assoc]
    refine sub_mem (sub_mem ?_ ?_) (one_mem_cells _ _) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl
  · exact .inl (.inr ⟨by decide, .inr (.inr (.inr (.inr ⟨[], 1, [], rfl, rfl, rfl, rfl⟩)))⟩)
  · simp [ρ', x', tripleFirstB, tripleSecondB, squareToN, squareToI, squareI, squareN, mergeAssoc,
      mergeCoassoc, mergeLeft, mergeRight, mergeWord, splitWord, placed, pieceCell,
      FoamPiece.labels, eraseZeros, Vertex.labels, mul_assoc]
    refine sub_mem (sub_mem ?_ ?_) (one_mem_cells _ _) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The terms of `R3KLR` with a label above `n` are zero, those within range are not. -/
theorem R3KLR_range [Nontrivial k] :
    tripleFirstA k 2 [] 1 [] = 0 ∧ tripleFirstA k 3 [] 1 [] ≠ 0 ∧
      tripleFirstB k 2 [] 1 [] = 0 ∧ tripleFirstB k 3 [] 1 [] ≠ 0 := by
  refine ⟨by simp [tripleFirstA], fun h => ?_, by simp [tripleFirstB], fun h => ?_⟩ <;>
  · have h' := congrArg (FreeAlgebra.lift k fun _ => (1 : k)) h
    simp [tripleFirstA, tripleFirstB, squareToN, squareToI, mergeAssoc, mergeCoassoc, placed,
      pieceCell, FoamPiece.labels, eraseZeros] at h'

/-- The second term of `R3KLR2` at `e = 2` joins its web to itself. -/
theorem R3KLR_second_mem :
    tripleSecondB k [] 2 [] ∈ foamCells k 4 (some [2, 2])
      (mergeWord [1] 2 1 ++ splitWord [] 1 2 ++ mergeWord [] 2 1 ++ splitWord [2] 1 1)
      (mergeWord [1] 2 1 ++ splitWord [] 1 2 ++ mergeWord [] 2 1 ++ splitWord [2] 1 1) := by
  simp [tripleSecondB, squareToN, squareToI, squareI, squareN, mergeAssoc, mergeCoassoc,
    mergeLeft, mergeRight, mergeWord, splitWord, placed, pieceCell, FoamPiece.labels, eraseZeros,
    Vertex.labels, mul_assoc]
  repeat' first
    | refine layer_mem_cells ?_ ?_ ?_ ?_
    | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
    | rfl

/-- The case `a = n`, `b = 0`, `c = 1` of `R2KLR` at every level `n = m + 1`: on the split of the
`n`-facet into `1` and `n - 1` the powers of the dot of the `1`-facet satisfy the monic equation
with the elementary symmetric functions of the `n`-facet as coefficients. -/
theorem R2KLR_top_mem (m : ℕ) :
    let n := m + 1
    let W := splitWord [] 1 m
    let ρ : FoamCell k := ∑ j : Fin (n + 1), ((-1 : k) ^ (n - (j : ℕ))) •
      (whisk k W [] (facetDecor k [] n [] (elemSymm k n ((j : ℕ) : ℤ))) *
        whisk k [] W (pieceCell k [] (.dot 1 0) [m] ^ (n - (j : ℕ))))
    ρ ∈ klrFoamRel k n (some [n]) W W ∧ ρ ∈ foamCells k n (some [n]) W W ∧
      FoamEq k n (some [n]) W W ρ 0 := by
  intro n W ρ
  have hW : wordAct (webAct n) W (some [n]) = some (eraseZeros ([1, m])) := by
    simpa [n, W, Nat.add_comm 1 m, eraseZeros] using
      wordAct_splitWord (n := m + 1) [] 1 m []
  have hrel : ρ ∈ klrFoamRel k n (some [n]) W W := by
    refine ⟨by rw [hW]; simp, .inr (.inl ⟨[], n, 0, 1, m, [], by simp [n], one_pos,
      by simp [n, Nat.add_comm], by simp [n, eraseZeros], ?_, ?_, ?_⟩)⟩
    iterate 2 simp [W, n, mergeWord]
    simp only [ρ, squareSum, boxSum_one_right, facetDecor_X_pow]
    simp [W, n, mergeWord, facetDecor, pieceCell, FoamPiece.labels, eraseZeros]
  have hcells : ρ ∈ foamCells k n (some [n]) W W := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mul_mem_cells (y := W) ?_ ?_)
    · have hf : facetDecor k [] n [] (elemSymm k n ((j : ℕ) : ℤ)) ∈
          foamCells k n (some [n]) [] [] := by
        simpa [n, eraseZeros] using
          facetDecor_mem (k := k) (n := n) [] n [] (elemSymm k n ((j : ℕ) : ℤ))
      exact whisk_mem W [] hf rfl (by simp) (by simp)
    · have hd : pieceCell k [] (.dot 1 0) [m] ^ (n - (j : ℕ)) ∈
          foamCells k n (some (eraseZeros [1, m])) [] [] :=
        pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) [] 1 0 [m]) _
      exact whisk_mem [] W hd hW (by simp) (by simp)
  exact ⟨hrel, hcells, FoamEq.of_rel (.inl (.inr hrel)) hcells⟩

/-- The seam zigzag of a merge of `1` and `1` behind a sheet of label `2`. -/
theorem zigzag_mem :
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[2], .cup 1 1, []⟩, [.merge 1]) *
      FreeAlgebra.ι k ([.merge 1], ⟨[2], .unzip 1 1, []⟩, []) - 1
    ρ ∈ isotopyRel k 2 (some [2, 1, 1]) [.merge 1] [.merge 1] ∧
      ρ ∈ foamCells k 2 (some [2, 1, 1]) [.merge 1] [.merge 1] := by
  intro ρ
  constructor
  · refine .inl ⟨[2], 1, 1, [], ?_⟩
    simp [ρ, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord]
  · refine sub_mem ?_ (one_mem_cells _ _)
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The seam zigzag of a split of `2` into `1` and `1` behind a sheet of label `2`. -/
theorem zigzag_split_mem :
    let ρ : FoamCell k := FreeAlgebra.ι k ([.split 1 1], ⟨[2], .cup 1 1, []⟩, []) *
      FreeAlgebra.ι k ([], ⟨[2], .unzip 1 1, []⟩, [.split 1 1]) - 1
    ρ ∈ isotopyRel k 2 (some [2, 2]) [.split 1 1] [.split 1 1] ∧
      ρ ∈ foamCells k 2 (some [2, 2]) [.split 1 1] [.split 1 1] := by
  intro ρ
  constructor
  · refine .inr (.inl ⟨[2], 1, 1, [], ?_⟩)
    simp [ρ, placed, pieceCell, FoamPiece.labels, eraseZeros, splitWord]
  · refine sub_mem ?_ (one_mem_cells _ _)
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The two exchanges of distant merges are inverse. -/
theorem interchange_mem :
    let u : Vertex := .merge 1 1
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .interchange u [3] u, []⟩, []) *
      FreeAlgebra.ι k ([], ⟨[], .interchangeInv u [3] u, []⟩, []) - 1
    ρ ∈ foamRel k 3 (some [1, 1, 3, 1, 1]) [.merge 0, .merge 3] [.merge 0, .merge 3] ∧
      ρ ∈ foamCells k 3 (some [1, 1, 3, 1, 1]) [.merge 0, .merge 3] [.merge 0, .merge 3] := by
  intro u ρ
  constructor
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl
      ⟨[], u, [3], u, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩)))))))
  · refine sub_mem ?_ (one_mem_cells _ _)
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- A cup slides past a distant merge. -/
theorem slide_cup_mem :
    let ρ : FoamCell k :=
      FreeAlgebra.ι k ([.merge 0], ⟨[1, 1], .cup 1 1, []⟩, []) *
          slideLeftVertex k 2 [] (.merge 1 1) [] [] [.merge 0, .split 0 1] [2] -
        FreeAlgebra.ι k ([], ⟨[2], .cup 1 1, []⟩, [.merge 0])
    ρ ∈ foamRel k 2 (some [1, 1, 2]) [.merge 0] [.merge 1, .split 1 1, .merge 0] ∧
      ρ ∈ foamCells k 2 (some [1, 1, 2]) [.merge 0] [.merge 1, .split 1 1, .merge 0] := by
  intro ρ
  constructor
  · refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨[], .merge 1 1, [], .cup 1 1, [], rfl, rfl, rfl, ?_⟩))))))))
    simp [ρ, FoamPiece.bottom, FoamPiece.top, FoamPiece.source, slideLeftVertex, Vertex.input,
      Vertex.output, Vertex.step]
  · simp [ρ, slideLeftVertex, stateAfter, webAct, WebStep.apply, WebStep.splitLabels,
      WebStep.vertex, WebStep.pos, WebStep.shift, Vertex.input, Vertex.output]
    apply sub_mem <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- A cup slides past a distant merge to its right. -/
theorem slide_right_mem :
    let π : FoamPiece := .cup 1 1
    let w : Vertex := .merge 1 1
    let ρ : FoamCell k :=
      FreeAlgebra.ι k ([w.step 1], ⟨[], π, [1, 1]⟩, []) *
          slideRightVertex k 2 [] [] w [] π.top π.source -
        slideRightVertex k 2 [] [] w [] π.bottom π.source *
          FreeAlgebra.ι k ([], ⟨[], π, [2]⟩, [w.step 1])
    ρ ∈ foamRel k 2 (some [2, 1, 1]) [.merge 1] [.merge 0, .split 0 1, .merge 1] ∧
      ρ ∈ foamCells k 2 (some [2, 1, 1]) [.merge 1] [.merge 0, .split 0 1, .merge 1] := by
  intro π w ρ
  constructor
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨[], π, [], w, [], rfl, rfl, rfl, rfl⟩)))))))))
  · simp [ρ, π, w, slideRightVertex, stateAfter, webAct, WebStep.apply, WebStep.splitLabels,
      WebStep.vertex, WebStep.pos, WebStep.shift, Vertex.input, Vertex.step,
      FoamPiece.bottom, FoamPiece.top, FoamPiece.source]
    apply sub_mem <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- A seam crossing slides past a distant split to its left. -/
theorem slide_assoc_mem :
    let π : FoamPiece := .assoc 1 1 1
    let w : Vertex := .split 1 1
    let ρ : FoamCell k :=
      FreeAlgebra.ι k ([w.step 0], ⟨[2], π, []⟩, []) *
          slideLeftVertex k 3 [] w [] [] π.top [3] -
        slideLeftVertex k 3 [] w [] [] π.bottom [3] *
          FreeAlgebra.ι k ([], ⟨[1, 1], π, []⟩, [w.step 0])
    ρ ∈ foamRel k 3 (some [2, 3]) [.split 0 1, .split 1 1, .split 1 2]
        [.split 3 1, .split 2 1, .split 0 1] ∧
      ρ ∈ foamCells k 3 (some [2, 3]) [.split 0 1, .split 1 1, .split 1 2]
        [.split 3 1, .split 2 1, .split 0 1] := by
  intro π w ρ
  constructor
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨[], w, [], π, [], rfl, rfl, rfl, rfl⟩))))))))
  · simp [ρ, π, w, slideLeftVertex, stateAfter, webAct, WebStep.apply, WebStep.splitLabels,
      WebStep.vertex, WebStep.pos, WebStep.shift, Vertex.input, Vertex.output, Vertex.step,
      FoamPiece.bottom, FoamPiece.top, mul_assoc]
    apply sub_mem <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The two mates of a seam crossing are equal. -/
theorem mates_mem :
    let ρ : FoamCell k := mergeAssoc k [] 1 1 1 [] - mergeAssocAlt k [] 1 1 1 []
    ρ ∈ foamRel k 3 (some [1, 1, 1]) (mergeRight [] 1 1 1) (mergeLeft [] 1 1 1) ∧
      ρ ∈ foamCells k 3 (some [1, 1, 1]) (mergeRight [] 1 1 1) (mergeLeft [] 1 1 1) := by
  intro ρ
  constructor
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨[], 1, 1, 1, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩)))))))))
  · simp [ρ, mergeAssoc, mergeAssocAlt, mergeLeft, mergeRight, mergeWord, splitWord, placed,
      pieceCell, FoamPiece.labels, eraseZeros, mul_assoc]
    apply sub_mem <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The other halves of the isotopies: a zip below a cap, the exchanges of heights in the other
order, and the two mates of the reverse seam crossing. -/
theorem isotopy_other_halves :
    let z : FoamCell k := FreeAlgebra.ι k ([.merge 0], ⟨[], .zip 1 1, []⟩, []) *
      FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, [.merge 0]) - 1
    let z' : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .zip 1 1, []⟩, [.split 0 1]) *
      FreeAlgebra.ι k ([.split 0 1], ⟨[], .cap 1 1, []⟩, []) - 1
    let u : Vertex := .merge 1 1
    let e : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .interchangeInv u [3] u, []⟩, []) *
      FreeAlgebra.ι k ([], ⟨[], .interchange u [3] u, []⟩, []) - 1
    let M : FoamCell k := mergeCoassoc k [] 1 1 1 [] - mergeCoassocAlt k [] 1 1 1 []
    z ∈ isotopyRel k 2 (some [1, 1]) [.merge 0] [.merge 0] ∧
      z' ∈ isotopyRel k 2 (some [2]) [.split 0 1] [.split 0 1] ∧
      e ∈ isotopyRel k 3 (some [1, 1, 3, 1, 1]) [.merge 2, .merge 0] [.merge 2, .merge 0] ∧
      M ∈ isotopyRel k 3 (some [1, 1, 1]) [.merge 0, .merge 0] [.merge 0, .merge 1] := by
  intro z z' u e M
  refine ⟨.inl ⟨[], 1, 1, [], rfl, rfl, rfl, .inr ?_⟩,
    .inr (.inl ⟨[], 1, 1, [], rfl, rfl, rfl, .inr ?_⟩),
    .inr (.inr (.inl ⟨[], u, [3], u, [], rfl, .inr ⟨rfl, rfl, rfl⟩⟩)),
    .inr (.inr (.inr (.inr (.inr ⟨[], 1, 1, 1, [], rfl, .inr ⟨rfl, rfl, rfl⟩⟩))))⟩ <;>
    simp [z, z', placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord, splitWord]

/-- The seam crossings of merges are inverse, in both orders. -/
theorem seam_inverse_mem :
    let ρ : FoamCell k := mergeAssoc k [] 1 1 1 [] * mergeCoassoc k [] 1 1 1 [] - 1
    let ρ' : FoamCell k := mergeCoassoc k [] 1 1 1 [] * mergeAssoc k [] 1 1 1 [] - 1
    (ρ ∈ seamRel k (some [1, 1, 1]) [.merge 0, .merge 1] [.merge 0, .merge 1] ∧
        ρ ∈ foamCells k 3 (some [1, 1, 1]) [.merge 0, .merge 1] [.merge 0, .merge 1]) ∧
      ρ' ∈ seamRel k (some [1, 1, 1]) [.merge 0, .merge 0] [.merge 0, .merge 0] ∧
        ρ' ∈ foamCells k 3 (some [1, 1, 1]) [.merge 0, .merge 0] [.merge 0, .merge 0] := by
  intro ρ ρ'
  have h1 := mergeAssoc_mem (k := k) (n := 3) [] 1 1 1 [] (by omega)
  have h2 := mergeCoassoc_mem (k := k) (n := 3) [] 1 1 1 [] (by omega)
  exact ⟨⟨⟨[], 1, 1, 1, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩,
      sub_mem (mul_mem_cells h1 h2) (one_mem_cells _ _)⟩,
    ⟨[], 1, 1, 1, [], rfl, .inr ⟨rfl, rfl, rfl⟩⟩,
    sub_mem (mul_mem_cells h2 h1) (one_mem_cells _ _)⟩

/-- `nH2`: the two ways of reordering the merges of four strands of label `1`. -/
theorem hexagon_mem :
    let x := mergeRight [] 1 1 (1 + 1) ++ mergeWord ([] ++ [1, 1]) 1 1
    let y := mergeLeft [] (1 + 1) 1 1 ++ mergeWord [] 1 1
    let ρ : FoamCell k :=
      whisk k [] (mergeWord ([] ++ [1, 1]) 1 1) (mergeAssoc k [] 1 1 (1 + 1) []) *
            placed k (mergeWord [] (1 + 1) (1 + 1)) []
              (.interchange (.merge 1 1) [] (.merge 1 1)) [] [] *
            whisk k [] (mergeWord [] 1 1) (mergeAssoc k [] (1 + 1) 1 1 []) -
          whisk k (mergeWord [] 1 (1 + 1 + 1)) [] (mergeAssoc k ([] ++ [1]) 1 1 1 []) *
            whisk k [] (mergeWord ([] ++ [1]) 1 1) (mergeAssoc k [] 1 (1 + 1) 1 []) *
            whisk k (mergeWord [] (1 + 1 + 1) 1) [] (mergeAssoc k [] 1 1 1 [1])
    ρ ∈ nilHeckeFoamRel k (some [1, 1, 1, 1]) x y ∧ ρ ∈ foamCells k 4 (some [1, 1, 1, 1]) x y := by
  intro x y ρ
  refine ⟨.inr ⟨[], 1, 1, 1, 1, [], rfl, rfl, rfl, rfl⟩, ?_⟩
  simp [ρ, x, y, mergeAssoc, mergeLeft, mergeRight, mergeWord, splitWord, placed, pieceCell,
    FoamPiece.labels, eraseZeros, Vertex.labels, mul_assoc]
  apply sub_mem <;>
  repeat' first
    | refine layer_mem_cells ?_ ?_ ?_ ?_
    | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
    | rfl

/-- Dot migration: the dot on a `2`-facet is the sum of the dots on the two `1`-facets. -/
theorem dot_migration_mem :
    let ρ : FoamCell k := FreeAlgebra.ι k ([.split 0 1], ⟨[], .dot 2 0, []⟩, []) -
      (FreeAlgebra.ι k ([], ⟨[1], .dot 1 0, []⟩, [.split 0 1]) +
        FreeAlgebra.ι k ([], ⟨[], .dot 1 0, [1]⟩, [.split 0 1]))
    ρ ∈ foamRel k 2 (some [2]) [.split 0 1] [.split 0 1] ∧
      ρ ∈ foamCells k 2 (some [2]) [.split 0 1] [.split 0 1] := by
  intro ρ
  constructor
  · refine .inl (.inl (.inr (.inl (.inl ⟨[], 1, 1, [], 0, rfl, rfl, rfl, ?_⟩))))
    simp [ρ, Finset.sum_range_succ, elemSymm, facetDecor_X, pieceCell, FoamPiece.labels,
      eraseZeros, splitWord]
  · refine sub_mem ?_ (add_mem ?_ ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- Points labelled `0` are erased: out of the sequence `0, 2, 0, 3` dot migration is a relation at
`2, 3`, between webs and dots that do not see the two zeros. -/
theorem erasure_mem :
    let ρ : FoamCell k := whisk k [.split 0 1] [] (pieceCell k [0] (.dot 2 0) [0, 3]) -
      (whisk k [] [.split 0 1] (pieceCell k [0, 1] (.dot 1 0) [0, 3]) +
        whisk k [] [.split 0 1] (pieceCell k [0] (.dot 1 0) [1, 0, 3]))
    eraseZeros [0, 2, 0, 3] = [2, 3] ∧
      ρ ∈ foamRel k 3 (some [2, 3]) [.split 0 1] [.split 0 1] ∧
      ρ ∈ foamCells k 3 (some [2, 3]) [.split 0 1] [.split 0 1] := by
  intro ρ
  refine ⟨rfl, ?_, ?_⟩
  · refine .inl (.inl (.inr (.inl (.inl ⟨[0], 1, 1, [0, 3], 0, rfl, rfl, rfl, ?_⟩))))
    simp [ρ, Finset.sum_range_succ, elemSymm, facetDecor_X, pieceCell, FoamPiece.labels,
      eraseZeros, splitWord]
  · simp [ρ, pieceCell, FoamPiece.labels, eraseZeros]
    refine sub_mem ?_ (add_mem ?_ ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- A digon with a dot in front is the `2`-facet. -/
theorem blister_mem :
    let ρ : FoamCell k := 1 - FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, []) *
      FreeAlgebra.ι k ([.merge 0], ⟨[1], .dot 1 0, []⟩, [.split 0 1]) *
      FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, [])
    ρ ∈ decorationRel k (some [2]) [] [] ∧ ρ ∈ foamCells k 2 (some [2]) [] [] := by
  intro ρ
  constructor
  · refine .inr (.inl ⟨[], 1, [], fun _ => 0, antitone_const, rfl, rfl, rfl, ?_⟩)
    simp [ρ, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord, splitWord,
      facetDecor_X_zero]
  · simp only [ρ, mul_assoc]
    refine sub_mem (one_mem_cells _ _) ?_
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The blister of the partition `(1, 1)`: two dots in front and one at the back make `e₂` on the
`2`-facet. -/
theorem blister_one_one_mem :
    let front : FoamCell k := FreeAlgebra.ι k ([.merge 0], ⟨[1], .dot 1 0, []⟩, [.split 0 1])
    let back : FoamCell k := FreeAlgebra.ι k ([.merge 0], ⟨[], .dot 1 0, [1]⟩, [.split 0 1])
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .dot 2 1, []⟩, []) -
      FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, []) * (front ^ 2 * back) *
        FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, [])
    ρ ∈ decorationRel k (some [2]) [] [] ∧ ρ ∈ foamCells k 2 (some [2]) [] [] := by
  intro front back ρ
  constructor
  · refine .inr (.inl ⟨[], 1, [], fun _ => 1, antitone_const, rfl, rfl, rfl, ?_⟩)
    have h₁ : colLengths (fun _ : Fin 2 => 1) 1 = ![2] := by decide
    have h₂ : colLengths (Fin.tail fun _ : Fin 2 => 1) 1 = ![1] := by decide
    simp [ρ, front, back, h₁, h₂, columnSchur, Matrix.det_unique, elemSymm, facetDecor_X,
      facetDecor_X_pow, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord, splitWord,
      map_mul, map_pow]
  · simp only [ρ, front, back, pow_two, mul_assoc]
    refine sub_mem ?_ ?_ <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The blister of the partition `(1, 0)`: two dots in front make `e₁` on the `2`-facet. -/
theorem blister_one_zero_mem :
    let front : FoamCell k := FreeAlgebra.ι k ([.merge 0], ⟨[1], .dot 1 0, []⟩, [.split 0 1])
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .dot 2 0, []⟩, []) -
      FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, []) * front ^ 2 *
        FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, [])
    ρ ∈ decorationRel k (some [2]) [] [] ∧ ρ ∈ foamCells k 2 (some [2]) [] [] := by
  intro front ρ
  constructor
  · refine .inr (.inl ⟨[], 1, [], ![1, 0], by decide, rfl, rfl, rfl, ?_⟩)
    have h₁ : columnSchur k (1 + 1) (colLengths ![1, 0] 1) = MvPolynomial.X 0 := by
      rw [show colLengths (![1, 0] : Fin (1 + 1) → ℕ) 1 = ![1] by decide]
      simp [columnSchur, Matrix.det_unique, elemSymm]
    have h₂ : columnSchur k 1 (colLengths (Fin.tail ![1, 0]) 1) = 1 := by
      rw [show colLengths (Fin.tail (![1, 0] : Fin (1 + 1) → ℕ)) 1 = ![0] by decide]
      simp [columnSchur, Matrix.det_unique, elemSymm]
    rw [show (![1, 0] : Fin (1 + 1) → ℕ) 0 = 1 from rfl, h₁, h₂]
    simp [ρ, front, facetDecor_X, facetDecor_X_pow, placed, pieceCell, FoamPiece.labels, eraseZeros,
      mergeWord, splitWord]
  · simp only [ρ, front, pow_two, mul_assoc]
    refine sub_mem ?_ ?_ <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The digon of two `1`-facets is antisymmetric: twice the undecorated one is a relation. -/
theorem blister_antisymmetry_mem :
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, []) *
        FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, []) +
      FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, []) *
        FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, [])
    ρ ∈ decorationRel k (some [2]) [] [] ∧ ρ ∈ foamCells k 2 (some [2]) [] [] := by
  intro ρ
  constructor
  · refine .inr (.inr ⟨[], 1, 1, [], 1, 1, ⟨0, by simp⟩, ⟨0, by simp⟩, rfl, rfl, rfl, ?_⟩)
    simp [ρ, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord, splitWord]
  · refine add_mem ?_ ?_ <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

open MvPolynomial in
/-- Dot migration holds for all symmetric functions as soon as it is imposed on the elementary
ones: an identity that writes a symmetric function of `a + b` variables by products of symmetric
functions of the first `a` and of the last `b` variables is an identity of decorations at a
split. -/
theorem dot_migration_all {n : ℕ} (L R : List ℕ) (a b : ℕ) {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin (a + b)) k) (f : ι → MvPolynomial (Fin a) k)
    (g : ι → MvPolynomial (Fin b) k)
    (h : aeval (fun j : Fin (a + b) => esymm (Fin a ⊕ Fin b) k ((j : ℕ) + 1)) P =
      ∑ i ∈ s, rename Sum.inl (aeval (fun j : Fin a => esymm (Fin a) k ((j : ℕ) + 1)) (f i)) *
        rename Sum.inr (aeval (fun j : Fin b => esymm (Fin b) k ((j : ℕ) + 1)) (g i))) :
    whisk k (splitWord L a b) [] (facetDecor k L (a + b) R P) -
        ∑ i ∈ s, whisk k [] (splitWord L a b)
          (facetDecor k L a (b :: R) (f i) * facetDecor k (L ++ [a]) b R (g i)) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (decorationRel k)
        (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b) :=
  ideal_le_of_rel_subset (fun _ _ _ => Set.subset_union_left) _ _ _
    (FurtherTheory.dot_migration_symmetric L R a b s P f g h)

/-- The facets of a blister, decorated by any symmetric functions, trade places up to the sign. -/
theorem blister_exchange_all {n : ℕ} (L R : List ℕ) (a b : ℕ) (h : a + b ≤ n)
    (f : MvPolynomial (Fin a) k) (g : MvPolynomial (Fin b) k) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
      (blisterFoam L b a R (facetDecor k L b (a :: R) g * facetDecor k (L ++ [b]) a R f))
      (((-1 : k) ^ (a * b)) •
        blisterFoam L a b R (facetDecor k L a (b :: R) f * facetDecor k (L ++ [a]) b R g)) :=
  FurtherTheory.blister_exchange L R a b h f g

/-- `nH3` at the labels `1, 1`. -/
theorem digon_identity_mem :
    let D : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .cap 1 1, []⟩, []) *
      FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, [])
    let ρ : FoamCell k := 1 -
      (FreeAlgebra.ι k ([.merge 0], ⟨[1], .dot 1 0, []⟩, [.split 0 1]) * D -
        D * FreeAlgebra.ι k ([.merge 0], ⟨[], .dot 1 0, [1]⟩, [.split 0 1]))
    ρ ∈ foamRel k 2 (some [2]) [.merge 0, .split 0 1] [.merge 0, .split 0 1] ∧
      ρ ∈ foamCells k 2 (some [2]) [.merge 0, .split 0 1] [.merge 0, .split 0 1] := by
  intro D ρ
  constructor
  · refine .inl (.inl (.inr (.inr (.inl ⟨[], 1, 1, [], rfl, rfl, rfl, ?_⟩))))
    simp [ρ, D, boxSum_one, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord, splitWord,
      facetDecor_X_zero, mul_assoc]
  · simp only [ρ, D, mul_assoc]
    refine sub_mem (one_mem_cells _ _) (sub_mem ?_ ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- The first pitchfork relation at the labels `1`. -/
theorem pitchfork_mem :
    let o : Option (List ℕ) := some [2, 1, 1]
    let lower := mergeWord [1] 1 2 ++ mergeWord [1, 1] 1 1 ++ splitWord [] 1 1
    let upper := splitWord [] 1 3 ++ mergeWord [] 3 1 ++ mergeWord [] 2 1
    let ρ : FoamCell k :=
      whisk k [] (splitWord [] 1 1) (mergeAssoc k [1] 1 1 1 []) *
          whisk k (mergeWord [1] 2 1) [] (squareToI k [] 1 1 1 [1]) *
          whisk k [] (mergeWord [] 2 1) (squareToI k [] 1 1 2 []) -
        placed k (mergeWord [1] 1 2) [] (.interchangeInv (.split 1 1) [] (.merge 1 1)) [] [] *
          whisk k [] (mergeWord [2] 1 1) (squareToI k [] 2 1 1 []) *
          whisk k (splitWord [] 1 3) [] (mergeAssoc k [] 2 1 1 [])
    ρ ∈ pitchforkRel k o lower upper ∧ ρ ∈ foamCells k 4 o lower upper := by
  intro o lower upper ρ
  refine ⟨.inl ⟨[], 1, 1, 1, 1, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  simp [ρ, o, lower, upper, squareToI, mergeAssoc, mergeLeft, mergeRight, squareI, squareN,
    mergeWord, splitWord, placed, pieceCell, FoamPiece.labels, eraseZeros, Vertex.labels,
    mul_assoc]
  apply sub_mem <;>
  repeat' first
    | refine layer_mem_cells ?_ ?_ ?_ ?_
    | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
    | rfl

/-- The second pitchfork relation at the labels `1`. -/
theorem pitchfork_back_mem :
    let o : Option (List ℕ) := some [2, 1, 1]
    let lower := mergeWord [1] 1 2 ++ mergeWord [1, 1] 1 1 ++ splitWord [] 1 1
    let upper := splitWord [] 1 3 ++ mergeWord [] 3 1 ++ mergeWord [] 2 1
    let ρ : FoamCell k :=
      whisk k [] (mergeWord [] 2 1) (squareToN k [] 1 1 2 []) *
          whisk k (mergeWord [1] 2 1) [] (squareToN k [] 1 1 1 [1]) *
          whisk k [] (splitWord [] 1 1) (mergeCoassoc k [1] 1 1 1 []) -
        whisk k (splitWord [] 1 3) [] (mergeCoassoc k [] 2 1 1 []) *
          whisk k [] (mergeWord [2] 1 1) (squareToN k [] 2 1 1 []) *
          placed k (mergeWord [1] 1 2) [] (.interchange (.split 1 1) [] (.merge 1 1)) [] []
    ρ ∈ pitchforkRel k o upper lower ∧ ρ ∈ foamCells k 4 o upper lower := by
  intro o lower upper ρ
  refine ⟨.inl ⟨[], 1, 1, 1, 1, [], rfl, .inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  simp [ρ, o, lower, upper, squareToN, mergeCoassoc, mergeLeft, mergeRight, squareI, squareN,
    mergeWord, splitWord, placed, pieceCell, FoamPiece.labels, eraseZeros, Vertex.labels,
    mul_assoc]
  apply sub_mem <;>
  repeat' first
    | refine layer_mem_cells ?_ ?_ ?_ ?_
    | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
    | rfl

/-- The third and fourth pitchfork relations, of two splits beside a merge, at the labels `1`. -/
theorem pitchfork_split_mem :
    let o : Option (List ℕ) := some [3, 1]
    let lower := mergeWord [1, 1] 1 1 ++ splitWord [] 1 1 ++ splitWord [] 2 1
    let upper := splitWord [1] 1 2 ++ splitWord [] 1 3 ++ mergeWord [] 3 1
    let ρ : FoamCell k :=
      placed k (mergeWord [1, 1] 1 1) [] (.assoc 1 1 1) [1] [] *
          whisk k [] (splitWord [] 1 2) (squareToI k [1] 1 1 1 []) *
          whisk k (splitWord [1] 1 2) [] (squareToI k [] 1 1 2 []) -
        placed k [] [] (.interchangeInv (.split 1 1) [] (.merge 1 1)) [] (splitWord [] 2 1) *
          whisk k (splitWord [] 1 1) [] (squareToI k [] 1 2 1 []) *
          placed k [] [] (.assoc 1 1 2) [] (mergeWord [] 3 1)
    let ρ' : FoamCell k :=
      whisk k (splitWord [1] 1 2) [] (squareToN k [] 1 1 2 []) *
          whisk k [] (splitWord [] 1 2) (squareToN k [1] 1 1 1 []) *
          placed k (mergeWord [1, 1] 1 1) [] (.coassoc 1 1 1) [1] [] -
        placed k [] [] (.coassoc 1 1 2) [] (mergeWord [] 3 1) *
          whisk k (splitWord [] 1 1) [] (squareToN k [] 1 2 1 []) *
          placed k [] [] (.interchange (.split 1 1) [] (.merge 1 1)) [] (splitWord [] 2 1)
    (ρ ∈ pitchforkRel k o lower upper ∧ ρ ∈ foamCells k 4 o lower upper) ∧
      ρ' ∈ pitchforkRel k o upper lower ∧ ρ' ∈ foamCells k 4 o upper lower := by
  intro o lower upper ρ ρ'
  refine ⟨⟨.inr ⟨[], 1, 1, 1, 1, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩,
    .inr ⟨[], 1, 1, 1, 1, [], rfl, .inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩ <;>
  · simp [ρ, ρ', o, lower, upper, squareToN, squareToI, mergeAssoc, mergeCoassoc, mergeLeft,
      mergeRight, squareI, squareN, mergeWord, splitWord, placed, pieceCell, FoamPiece.labels,
      eraseZeros, Vertex.labels, mul_assoc]
    apply sub_mem <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- A merge passes two splits in the 2-category: at the labels `1` the two foams of the third
pitchfork relation are equal. -/
theorem pitchfork_law :
    let o : Option (List ℕ) := some [3, 1]
    let lower : List WebStep := [.merge 2, .split 0 1, .split 0 2]
    let upper : List WebStep := [.split 1 1, .split 0 1, .merge 0]
    let lhs : FoamCell k :=
      placed k [.merge 2] [] (.assoc 1 1 1) [1] [] *
        whisk k [] [.split 0 1] (squareToI k [1] 1 1 1 []) *
        whisk k [.split 1 1] [] (squareToI k [] 1 1 2 [])
    let rhs : FoamCell k :=
      placed k [] [] (.interchangeInv (.split 1 1) [] (.merge 1 1)) [] [.split 0 2] *
        whisk k [.split 0 1] [] (squareToI k [] 1 2 1 []) *
        placed k [] [] (.assoc 1 1 2) [] [.merge 0]
    lhs - rhs ∈ foamRel k 4 o lower upper ∧
      lhs - rhs ∈ ideal k (webAct 4) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k 4) o lower
        upper := by
  intro o lower upper lhs rhs
  have h := (pitchfork_split_mem (k := k)).1
  exact ⟨.inr h.1, mem_ideal_of_mem (.inr h.1) h.2⟩

/-- The dual of the complementary partition: for a partition `α` in the box of `a` rows and `b`
columns its rows are the column lengths of the complement; they form a partition in the box of
`b` rows and `a` columns, with the complementary number of boxes, and its Schur function in `b`
variables has the rows of the complement as columns. -/
theorem dual_complement {a b : ℕ} (α : Fin a → Fin (b + 1)) (hα : α ∈ boxPartitions a b) :
    let hat : Fin b → ℕ := colLengths (fun i : Fin a => b - (α i.rev : ℕ)) b
    Antitone hat ∧ (∀ j, hat j ≤ a) ∧ (∑ j, hat j = a * b - ∑ i, (α i : ℕ)) ∧
      (columnSchur k b fun i : Fin a => b - (α i.rev : ℕ)) =
        columnSchur k b (colLengths hat a) := by
  intro hat
  have hc : Antitone fun i : Fin a => b - (α i.rev : ℕ) := fun i j hij =>
    Nat.sub_le_sub_left (Fin.le_def.1 ((Finset.mem_filter.1 hα).2 _ _ (Fin.rev_le_rev.2 hij))) b
  have hhat : Antitone hat := fun p q hpq => Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := Fin.le_def.1 hpq
    omega
  refine ⟨hhat, fun j => (Finset.card_le_univ _).trans (by simp), ?_, ?_⟩
  · have hsum : ∑ j, hat j = ∑ i : Fin a, (b - (α i.rev : ℕ)) := by
      simp only [hat, colLengths, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Fin.card_filter_val_lt]
      simp
    rw [hsum, ← Equiv.sum_comp Fin.revPerm, Finset.sum_tsub_distrib _ fun i _ =>
      Nat.lt_succ_iff.1 (α _).isLt]
    simp
  · congr 1
    funext i
    have key : ∀ j : Fin b, (i : ℕ) < hat j ↔ (j : ℕ) < b - (α i.rev : ℕ) := fun j => by
      constructor
      · intro hi
        by_contra hj
        refine (Nat.not_lt.2 ((Finset.card_le_card (t := Finset.Iio i) fun q hq => ?_).trans
          (le_of_eq (Fin.card_Iio i)))) hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact Finset.mem_Iio.2 (not_le.1 fun hle => hj (hq.trans_le (hc hle)))
      · intro hj
        refine Nat.lt_of_succ_le ((le_of_eq (Fin.card_Iic i).symm).trans
          (Finset.card_le_card fun q hq => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj.trans_le (hc (Finset.mem_Iic.1 hq))
    rw [colLengths, Finset.filter_congr (q := fun j : Fin b => (j : ℕ) < b - (α i.rev : ℕ))
      fun j _ => key j, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)]

/-- The signed sum over a box pairs `π_α` with `π_α̂`, the sign being that of the number of boxes
of `α̂`. -/
theorem boxSum_dual_complement (a b : ℕ)
    (f : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k) :
    boxSum k a b f = ∑ α ∈ boxPartitions a b,
      let hat : Fin b → ℕ := colLengths (fun i : Fin a => b - (α i.rev : ℕ)) b
      ((-1 : k) ^ (∑ j, hat j)) •
        f (columnSchur k a (colLengths (fun i => (α i : ℕ)) b))
          (columnSchur k b (colLengths hat a)) := by
  rw [boxSum]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨-, -, hsum, hschur⟩ := dual_complement (k := k) α hα
  simp only [hsum, hschur]

/-- The identity decomposition of a digon is a law of the 2-category at all labels: it is a member
of the thick nilHecke relations and through them of `foamRel`. -/
theorem digon_decomposition_law (n : ℕ) (L : List ℕ) (a b : ℕ) (R : List ℕ) :
    (1 - boxSum k b a fun P Q =>
        whisk k (mergeWord L a b) (splitWord L a b) (facetDecor k (L ++ [a]) b R P) *
          placed k [] L (.cap a b) R [] * placed k [] L (.cup a b) R [] *
          whisk k (mergeWord L a b) (splitWord L a b) (facetDecor k L a (b :: R) Q)) ∈
      foamRel k n (some (eraseZeros (L ++ [a + b] ++ R))) (mergeWord L a b ++ splitWord L a b)
        (mergeWord L a b ++ splitWord L a b) :=
  .inl (.inl (.inr (.inr (.inl ⟨L, a, b, R, rfl, rfl, rfl, rfl⟩))))

/-- `nH3` at a `1`-facet behind a `2`-facet: `α` runs through the partitions `∅`, `(1)`, `(1, 1)`;
its Schur function is at the bottom on the front facet, the power of the dot at the top on the
back one. -/
theorem digon_one_two_mem :
    let x : List WebStep := [.merge 0, .split 0 1]
    let front : Fin 2 → FoamCell k := fun j =>
      FreeAlgebra.ι k ([.merge 0], ⟨[1], .dot 2 j, []⟩, [.split 0 1])
    let back : FoamCell k := FreeAlgebra.ι k ([.merge 0], ⟨[], .dot 1 0, [2]⟩, [.split 0 1])
    let capCell : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .cap 1 2, []⟩, [])
    let cupCell : FoamCell k := FreeAlgebra.ι k ([], ⟨[], .cup 1 2, []⟩, [])
    let ρ : FoamCell k := 1 - (capCell * cupCell * back ^ 2 -
      front 0 * capCell * cupCell * back + front 1 * capCell * cupCell)
    ρ ∈ nilHeckeFoamRel k (some [3]) x x ∧ ρ ∈ foamCells k 3 (some [3]) x x := by
  intro x front back capCell cupCell ρ
  constructor
  · refine .inl ⟨[], 1, 2, [], rfl, rfl, rfl, ?_⟩
    simp [ρ, front, back, capCell, cupCell, boxSum_one_right, Fin.sum_univ_three, elemSymm,
      facetDecor_X, facetDecor_X_pow, placed, pieceCell, FoamPiece.labels, eraseZeros, mergeWord,
      splitWord, sub_eq_add_neg]
  · simp only [ρ, front, back, capCell, cupCell, pow_two, mul_assoc]
    refine sub_mem (one_mem_cells _ _) (add_mem (sub_mem ?_ ?_) ?_) <;>
    repeat' first
      | refine layer_mem_cells ?_ ?_ ?_ ?_
      | refine layer_mul_mem_cells ?_ ?_ ?_ ?_
      | rfl

/-- Above the level there is no digon to decompose: for `n = 1` the digon of two `1`-edges is
zero, as is the web of `nH2` for `n = 3` at the labels `1`. -/
theorem nilHecke_above_level :
    FoamEq k 1 (some [2]) [.merge 0, .split 0 1] [.merge 0, .split 0 1] 1 0 ∧
      FoamEq k 3 (some [1, 1, 1, 1]) [.merge 0, .merge 1, .merge 2] [.merge 0, .merge 1, .merge 2]
        1 0 :=
  ⟨FoamEq.of_rel (.inl (.inl (.inl (.inl (.inl ⟨rfl, rfl, rfl⟩))))) (one_mem_cells _ _),
    FoamEq.of_rel (.inl (.inl (.inl (.inl (.inl ⟨rfl, rfl, rfl⟩))))) (one_mem_cells _ _)⟩

/-- Dot migration, imposed at splits, holds at merges as well. -/
theorem dot_migration_at_merge {n : ℕ} (L R : List ℕ) (a b : ℕ) (h : a + b ≤ n)
    (j : Fin (a + b)) :
    FoamEq k n (some (eraseZeros (L ++ [a, b] ++ R))) (mergeWord L a b) (mergeWord L a b)
      (whisk k [] (mergeWord L a b) (facetDecor k L (a + b) R (MvPolynomial.X j)))
      (whisk k (mergeWord L a b) [] (∑ i ∈ Finset.range ((j : ℕ) + 2),
        facetDecor k L a (b :: R) (elemSymm k a i) *
          facetDecor k (L ++ [a]) b R (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))))) :=
  FurtherTheory.dot_migration_merge L R a b h j

/-- The endomorphisms of degree zero of the identity web of a sequence of labels are a line
spanned by the identity, and those of negative degree are zero. -/
theorem identity_end_line {K : Type u} [Field K] [CharZero K] {n : ℕ} {s : List ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) {d : ℤ} (hd : d ≤ 0) {ρ : FoamCell K}
    (hρ : ρ ∈ foamCells K n (some s) [] [])
    (hdeg : ρ ∈ PreCell.homogeneousPart K FoamGen.degree d) :
    (∃! c : K, FoamEq K n (some s) [] [] ρ (c • 1)) ∧
      (d < 0 → FoamEq K n (some s) [] [] ρ 0) := by
  obtain ⟨c, hc, hneg⟩ := FurtherTheory.exists_closed_scalar_of_degree_le_zero hs hd hρ hdeg
  refine ⟨⟨c, hc, fun c' hc' => sub_eq_zero.1 (FurtherTheory.foam_identity_unique (n := n) hs ?_)⟩,
    hneg⟩
  have e := hc'.symm.trans hc
  simpa [FoamEq, sub_smul] using e

/-- A web with a label above `n` is zero. -/
theorem out_of_range_mem :
    (1 : FoamCell k) ∈ foamRel k 2 (some [2, 1]) [.merge 0] [.merge 0] :=
  .inl (.inl (.inl (.inl (.inl ⟨rfl, rfl, rfl⟩))))

/-- In `nFoam•` two dots on a `1`-facet vanish for `n = 2`, next to a sheet of label `2` too. -/
theorem bullet_mem :
    let ρ : FoamCell k := FreeAlgebra.ι k ([], ⟨[2], .dot 1 0, []⟩, []) ^ 2
    ρ ∈ bulletFoamRel k 2 (some [2, 1]) [] [] ∧ ρ ∈ foamCells k 2 (some [2, 1]) [] [] := by
  intro ρ
  constructor
  · exact .inr ⟨[2], [], rfl, rfl, rfl, by simp [ρ, pieceCell, FoamPiece.labels, eraseZeros]⟩
  · refine pow_mem_cells ?_ _
    exact layer_mem_cells rfl rfl rfl rfl

/-- For `n = 2` one dot on a `1`-facet is no relation, in `nFoam` or in `nFoam•`. -/
theorem dot_notMem_bullet :
    pieceCell ℚ [] (.dot 1 0) [] ∉ bulletFoamRel ℚ 2 (some [1]) [] [] := by
  rintro (h | ⟨L, R, -, -, -, h⟩)
  · let x : Fin 2 → ℚ := fun i => ((i : ℕ) : ℚ) + 1
    have hx : Function.Injective x := fun i j e => Fin.ext (by simpa [x] using e)
    have h0 := SymModel.stateOp_foamRel hx h
      (c := SymModel.visible ([] ++ [({0} : Finset (Fin 2))] ++ []))
      (c' := SymModel.visible ([] ++ [({0} : Finset (Fin 2))] ++ []))
      (s := SymModel.pathOf [[] ++ [({0} : Finset (Fin 2))] ++ []])
      ⟨_, rfl, by simp [SymModel.Colours, SymModel.visible]⟩ ⟨rfl, rfl⟩
    rw [SymModel.stateOp_dot x (L := []) (R := []) (CL := []) (CR := []) (S := {(0 : Fin 2)})
      (a := 1) rfl rfl 0] at h0
    simp [SymModel.elemOn_singleton, x] at h0
  · have h0 := congrArg (FreeAlgebra.lift ℚ fun _ => (2 : ℚ)) h
    simp [pieceCell, FoamPiece.labels] at h0
    norm_num at h0

open SymModel in
/-- For `n = 4` the fourth power of `e₁` on a `2`-facet is not zero in `nFoam•`, as four dots on a
`1`-facet are: in the cohomology of the Grassmannian of planes in `4`-space it is twice the class
of a point. -/
theorem dot_two_pow_notMem_bulletIdeal :
    pieceCell ℂ [] (.dot 2 0) [] ^ 4 ∉ ideal ℂ (webAct 4) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel ℂ 4) (some [2]) [] [] := by
  intro hm
  let x : Fin 4 → ℂ := fun i => Complex.I ^ (i : ℕ)
  have hx : Function.Injective x := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [x, pow_succ, Complex.ext_iff] at h ⊢ <;> norm_num at h
  obtain ⟨c, hc⟩ := exists_value_of_mem_bulletIdeal (n := 4) (a := 2) (by omega) hx
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]) hm
  have key (i j : Fin 4) (hij : i ≠ j) : (x i + x j) ^ 4 = c := by
    have hS : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij
    have h := hc {i, j} hS
    rw [proj_of_mem (pow_mem_homogeneousPart
        (FoamHomogeneous.isDeg_pieceCell [] (.dot 2 0) []).mem 4),
      if_pos (by simp [FoamGen.degree]),
      stateOp_pow_eq_smul _ _ _ (stateOp_dot x (L := []) (R := []) (CL := []) (CR := []) rfl hS 0),
      show ((0 : Fin 2) : ℕ) + 1 = 0 + 1 from rfl, elemOn_insert x (by simpa using hij),
      elemOn_singleton, elemOn_zero, mul_one, add_comm] at h
    exact Finsupp.single_injective _ (by simpa using h)
  have h := (key 0 1 (by decide)).trans (key 0 2 (by decide)).symm
  simp [x, pow_succ, Complex.ext_iff] at h

/-- In `nFoam•` an `a`-facet, `a = b + 1`, decorated by the Schur function of a partition with a
part above `n - a` is zero: it carries the cohomology of the Grassmannian of `a`-planes in
`n`-space. -/
theorem grassmannian_mem_ideal {n b : ℕ} (hb : b + 1 ≤ n) (L R : List ℕ)
    (α : Fin (b + 1) → ℕ) (hα : Antitone α) (hpart : n - (b + 1) < α 0) :
    facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (some (eraseZeros (L ++ [b + 1] ++ R))) [] [] := by
  let d : FoamCell k := pieceCell k (L ++ [b]) (.dot 1 0) R
  let q : FoamCell k := facetDecor k L b (1 :: R) (columnSchur k b (colLengths (Fin.tail α) (α 0)))
  have hv := wordAct_splitWord (n := n) L b 1 R
  have hd : d ∈ foamCells k n (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    simpa [d] using pieceCell_dot_mem (k := k) (n := n) (L ++ [b]) 1 0 R
  have hq : q ∈ foamCells k n (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    simpa [q] using facetDecor_mem (k := k) (n := n) L b (1 :: R) _
  have hcup := pieceCell_cup_mem (k := k) L b 1 R hb
  have hcap := pieceCell_cap_mem (k := k) L b 1 R hb
  -- `n` dots in front of the blister vanish
  have hn : d ^ n ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] :=
    mem_ideal_of_mem (.inr ⟨L ++ [b], R, by simp, rfl, rfl, rfl⟩) (pow_mem_cells hd _)
  have hdots : d ^ (b + α 0) * q ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    rw [← Nat.add_sub_of_le (show n ≤ b + α 0 by omega), pow_add, mul_assoc]
    exact mul_mem_ideal_of_mem_cells hn (mul_mem_cells (pow_mem_cells hd _) hq)
  rw [← hv] at hdots
  have hdigon := whisk_mem_ideal (mergeWord L b 1) (splitWord L b 1) hdots
  simp only [List.append_nil] at hdigon
  have hblister := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hcup hdigon) hcap
  have hrel : FoamEq k n (some (eraseZeros (L ++ [b + 1] ++ R))) [] []
      (facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))))
      (pieceCell k L (.cup b 1) R *
        whisk k (mergeWord L b 1) (splitWord L b 1) (d ^ (b + α 0) * q) *
        pieceCell k L (.cap b 1) R) := by
    refine FoamEq.of_rel_sub ?_ (facetDecor_mem L (b + 1) R _)
      (mul_mem_cells (mul_mem_cells hcup (whisk_mem _ _
        (mul_mem_cells (pow_mem_cells hd _) hq) hv (by simp) (by simp))) hcap)
    refine .inl (.inl (.inr (.inl (.inr (.inl ⟨L, b, R, α, hα, rfl, rfl, rfl, ?_⟩)))))
    simp [d, q, placed, facetDecor_X_pow]
  have hrel' : _ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some (eraseZeros (L ++ [b + 1] ++ R))) [] [] :=
    ideal_le_of_rel_subset (R' := bulletFoamRel k n) (fun _ _ _ => Set.subset_union_left) _ _ _
      hrel
  have h := add_mem hrel' hblister
  rwa [sub_add_cancel] at h

/-- For `n = 2` the dot on a `2`-facet is zero in `nFoam•`, and it is not zero in `nFoam`. -/
theorem grassmannian_point :
    pieceCell ℚ [] (.dot 2 0) [] ∈
      ideal ℚ (webAct 2) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel ℚ 2) (some [2]) [] [] ∧
      pieceCell ℚ [] (.dot 2 0) [] ∉
        ideal ℚ (webAct 2) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel ℚ 2) (some [2]) [] [] := by
  constructor
  · have h := grassmannian_mem_ideal (k := ℚ) (n := 2) (b := 1) le_rfl [] [] ![1, 0]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simp)
    have hc : colLengths ![1, 0] 1 = fun _ : Fin 1 => 1 := by decide
    have he : (elemSymm ℚ 2 (1 : ℤ)) = MvPolynomial.X (0 : Fin 2) := by simp [elemSymm]
    simpa [hc, columnSchur_one, he, facetDecor_X, eraseZeros] using h
  · let x : Fin 2 → ℚ := fun i => ((i : ℕ) : ℚ) + 1
    have hx : Function.Injective x := fun i j e => Fin.ext (by simpa [x] using e)
    refine SymModel.notMem_ideal_foamRel hx
      (c := SymModel.visible ([] ++ [(Finset.univ : Finset (Fin 2))] ++ []))
      (c' := SymModel.visible ([] ++ [(Finset.univ : Finset (Fin 2))] ++ []))
      (s := SymModel.pathOf [[] ++ [(Finset.univ : Finset (Fin 2))] ++ []])
      ⟨_, rfl, by simp [SymModel.Colours, SymModel.visible, Finset.univ_eq_empty_iff]⟩
      ⟨rfl, rfl⟩ ?_
    rw [SymModel.stateOp_dot x (L := []) (R := []) (CL := []) (CR := [])
      (S := (Finset.univ : Finset (Fin 2))) (a := 2) rfl rfl 0,
      show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide]
    have h1 := SymModel.elemOn_singleton x (1 : Fin 2)
    simp [SymModel.elemOn] at h1 ⊢
    rw [SymModel.signedElemOn_insert x (by decide) 0]
    rw [show SymModel.signedElemOn x {1} (0 + 1) = -x 1 from by
      rw [← h1, neg_neg]]
    simp [x]
    norm_num

/-- The heights of two pieces side by side with no vertex between them are exchanged by the
interchange law in the ideal of the relations: two dots commute, and a dot commutes with a cup. -/
theorem distant_heights_mem_ideal :
    let I := ideal k (webAct 3) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k 3)
    let d : List ℕ → List ℕ → FoamGen := fun L R => ⟨L, .dot 1 0, R⟩
    let cup : FoamGen := ⟨[], .cup 1 1, [1]⟩
    FreeAlgebra.ι k ([], d [1] [], []) * FreeAlgebra.ι k ([], d [] [1], []) -
          FreeAlgebra.ι k ([], d [] [1], []) * FreeAlgebra.ι k ([], d [1] [], []) ∈
        I (some [1, 1]) [] [] ∧
      FreeAlgebra.ι k ([], d [2] [], []) *
            FreeAlgebra.ι k (([] : List WebStep), cup, ([] : List WebStep)) -
          FreeAlgebra.ι k (([] : List WebStep), cup, ([] : List WebStep)) *
            FreeAlgebra.ι k ([.merge 0, .split 0 1], d [2] [], []) ∈
        I (some [2, 1]) [] [.merge 0, .split 0 1] := by
  intro I d cup
  constructor
  · exact mem_ideal_of_mem_exch ⟨[], d [1] [], [], d [] [1], [],
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [← neg_sub]
    refine neg_mem (mem_ideal_of_mem_exch ⟨[], cup, [], d [2] [], [], ?_, ?_, rfl⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The identity of a web from `2` is not a consequence of the relations. -/
theorem one_notMem_ideal_two {w : List WebStep} {l : List ℕ}
    (h : wordAct (webAct 2) w (some [2]) = some l) :
    (1 : FoamCell ℚ) ∉ ideal ℚ (webAct 2) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel ℚ 2)
      (some [2]) w w := by
  have hl : ∀ a ∈ [2], a ≤ 2 := by simp
  obtain ⟨-, s, hs⟩ := SymModel.exists_isPath_cyclic hl h
  refine SymModel.notMem_ideal_foamRel (x := fun i : Fin 2 => ((i : ℕ) : ℚ))
    (fun i j e => Fin.ext (Nat.cast_injective e))
    ⟨[2], rfl, SymModel.colours_cyclicColouring hl⟩ hs ?_
  simp

/-- `nH3` is directed: the front dot below is counted positively. With the back dot below counted
positively and the front dot above negatively there is no relation. -/
theorem digon_exchanged_notMem :
    let x : List WebStep := mergeWord [] 1 1 ++ splitWord [] 1 1
    let C : FoamCell ℚ := pieceCell ℚ [] (.cap 1 1) [] * pieceCell ℚ [] (.cup 1 1) []
    let back : FoamCell ℚ :=
      whisk ℚ (mergeWord [] 1 1) (splitWord [] 1 1) (pieceCell ℚ [] (.dot 1 0) [1])
    let front : FoamCell ℚ :=
      whisk ℚ (mergeWord [] 1 1) (splitWord [] 1 1) (pieceCell ℚ ([] ++ [1]) (.dot 1 0) [])
    let ρ : FoamCell ℚ := 1 - (back * C - C * front)
    ρ ∉ nilHeckeFoamRel ℚ (some [2]) x x := by
  intro x C back front ρ h
  have hC := mul_mem_cells (pieceCell_cap_mem (k := ℚ) (n := 2) [] 1 1 [] le_rfl)
    (pieceCell_cup_mem (k := ℚ) (n := 2) [] 1 1 [] le_rfl)
  have hm : ρ ∈ foamCells ℚ 2 (some [2]) x x :=
    sub_mem (one_mem_cells _ _) (sub_mem (mul_mem_cells (digonDotBack_mem [] []) hC)
      (mul_mem_cells hC (digonDot_mem [] [])))
  have h₁ : ρ ∈ ideal ℚ (webAct 2) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel ℚ 2) (some [2])
      x x := mem_ideal_of_mem (.inl (.inl (.inr (.inr h)))) hm
  have h₂ := digon_eq (k := ℚ) (n := 2) [] [] le_rfl
  have h₃ := digonCapCup_comm (k := ℚ) (n := 2) [] [] le_rfl
  have e := add_mem (add_mem h₁ h₂) h₃
  refine one_notMem_ideal_two (w := x) rfl ?_
  have e₂ : (2 : ℚ) • (1 : FoamCell ℚ) ∈ ideal ℚ (webAct 2) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel ℚ 2) (some [2]) x x := by
    convert e using 1
    simp only [ρ, C, back, front, digonDot, digonDotBack, two_smul]
    noncomm_ring
  simpa [smul_smul] using Submodule.smul_mem _ (2⁻¹ : ℚ) e₂

/-- The blister with a dot at the back is `-1`, so `1` minus it is no decoration relation; the
blister without dots is zero. -/
theorem blister_sign :
    let B : FoamCell ℚ := pieceCell ℚ [] (.cup 1 1) [] * digonDotBack [] [] ℚ *
      pieceCell ℚ [] (.cap 1 1) []
    1 - B ∉ decorationRel ℚ (some [2]) [] [] ∧ FoamEq ℚ 2 (some [2]) [] [] B (-1) ∧
      FoamEq ℚ 2 (some [2]) [] []
        (pieceCell ℚ [] (.cup 1 1) [] * pieceCell ℚ [] (.cap 1 1) []) 0 := by
  intro B
  have hB : FoamEq ℚ 2 (some [2]) [] [] B (-1) := blister_dotBack [] [] le_rfl
  refine ⟨fun h => ?_, hB, blister_eq_zero [] [] le_rfl⟩
  have hm : 1 - B ∈ foamCells ℚ 2 (some [2]) [] [] :=
    sub_mem (one_mem_cells _ _) (mul_mem_cells (mul_mem_cells
      (pieceCell_cup_mem (k := ℚ) (n := 2) [] 1 1 [] le_rfl) (digonDotBack_mem [] []))
      (pieceCell_cap_mem (k := ℚ) (n := 2) [] 1 1 [] le_rfl))
  have hI := add_mem (mem_ideal_of_mem (R := foamRel ℚ 2) (.inl (.inl (.inr (.inl h)))) hm) hB
  rw [show 1 - B + (B - -1) = (2 : ℚ) • (1 : FoamCell ℚ) by rw [two_smul]; abel] at hI
  exact one_notMem_ideal_two (w := []) rfl
    (by simpa [smul_smul] using Submodule.smul_mem _ (2⁻¹ : ℚ) hI)

/-- No KLR relation kills the identity of a split, and none says that a dot is zero. -/
theorem klr_notMem :
    (1 : FoamCell ℚ) ∉ klrFoamRel ℚ 2 (some [2]) [.split 0 1] [.split 0 1] ∧
      pieceCell ℚ [] (.dot 1 0) [] ∉ klrFoamRel ℚ 2 (some [1]) [] [] :=
  ⟨fun h => one_notMem_ideal_two (w := [.split 0 1]) rfl
      (mem_ideal_of_mem (.inl (.inr h)) (one_mem_cells _ _)),
    fun h => dot_notMem_bullet (.inl (.inl (.inr h)))⟩

/-- The nilHecke relations say neither that the digon is zero nor that a facet is. -/
theorem nilHecke_notMem :
    (1 : FoamCell ℚ) ∉ nilHeckeFoamRel ℚ (some [2]) [.merge 0, .split 0 1] [.merge 0, .split 0 1] ∧
      (1 : FoamCell ℚ) ∉ nilHeckeFoamRel ℚ (some [2]) [] [] :=
  ⟨fun h => one_notMem_ideal_two (w := [.merge 0, .split 0 1]) rfl
      (mem_ideal_of_mem (.inl (.inl (.inr (.inr h)))) (one_mem_cells _ _)),
    fun h => one_notMem_ideal_two (w := []) rfl
      (mem_ideal_of_mem (.inl (.inl (.inr (.inr h)))) (one_mem_cells _ _))⟩

/-- Property. For distinct values of the pigments every relation is zero on every coloured path of
its web. -/
theorem stateOp_foamRel_eq_zero {n : ℕ} {K : Type u} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) {o : Option (List ℕ)} {v w : List WebStep} {ρ : FoamCell K}
    (hρ : ρ ∈ foamRel K n o v w) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : SymModel.webOk o c)
    (hs : SymModel.IsPath (SymModel.succStep SymModel.webSucc) v c c' s) :
    stateOp (SymModel.foamLoc x) ρ (Finsupp.single s 1) = 0 :=
  SymModel.stateOp_foamRel hx hρ hc hs

/-- Property. Dot migration and the blisters are zero on every coloured path. -/
theorem stateOp_decorationRel_eq_zero {n : ℕ} {K : Type u} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) {o : Option (List ℕ)} {v w : List WebStep} {ρ : FoamCell K}
    (hρ : ρ ∈ decorationRel K o v w) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : SymModel.webOk o c)
    (hs : SymModel.IsPath (SymModel.succStep SymModel.webSucc) v c c' s) :
    stateOp (SymModel.foamLoc x) ρ (Finsupp.single s 1) = 0 :=
  SymModel.stateOp_decorationRel hx hρ hc hs

/-- Property. The thick nilHecke relations are zero on every coloured path. -/
theorem stateOp_nilHeckeFoamRel_eq_zero {n : ℕ} {K : Type u} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) {o : Option (List ℕ)} {v w : List WebStep} {ρ : FoamCell K}
    (hρ : ρ ∈ nilHeckeFoamRel K o v w) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : SymModel.webOk o c)
    (hs : SymModel.IsPath (SymModel.succStep SymModel.webSucc) v c c' s) :
    stateOp (SymModel.foamLoc x) ρ (Finsupp.single s 1) = 0 :=
  SymModel.stateOp_nilHeckeFoamRel hx hρ hc hs

/-- Property. The KLR relations are zero on every coloured path. -/
theorem stateOp_klrFoamRel_eq_zero {n : ℕ} {K : Type u} [Field K] {x : Fin n → K}
    (hx : Function.Injective x) {o : Option (List ℕ)} {v w : List WebStep} {ρ : FoamCell K}
    (hρ : ρ ∈ klrFoamRel K n o v w) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : SymModel.webOk o c)
    (hs : SymModel.IsPath (SymModel.succStep SymModel.webSucc) v c c' s) :
    stateOp (SymModel.foamLoc x) ρ (Finsupp.single s 1) = 0 :=
  SymModel.stateOp_klrFoamRel hx hρ hc hs

/-- In `nFoam•` fewer than `n` dots on a `1`-facet are not a relation, nor a consequence of
relations. -/
theorem bullet_dot_notMem_ideal (n d : ℕ) (hd : d < n) :
    pieceCell ℚ [] (.dot 1 0) [] ^ d ∉
      ideal ℚ (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel ℚ n) (some [1]) [] [] :=
  SymModel.dot_pow_notMem_bulletIdeal n d hd

end FoamCat.RelationsTest
