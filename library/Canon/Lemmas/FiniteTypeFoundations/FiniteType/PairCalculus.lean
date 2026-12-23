/-
What the calculus of brackets with a pair uses.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PlacedRelations

/-!
# The calculus of a pair

The facts about a pair `(E, Y)` which the algebra of brackets uses: every surgery along
Y-graphs factors through the pair and conversely, linking matrices classify, and four relations
among brackets of very small cobordisms hold modulo the next step of the Y-filtration.

## Main definitions

* `FiniteTypeFoundations.LagrangianClass.HasIncidences`: a linking matrix given by incidences.
* `FiniteTypeFoundations.LeafLaws`, `PairRelations`: three of the relations, and the four.
* `FiniteTypeFoundations.LeafCalculus`: the facts but IHX.
* `FiniteTypeFoundations.PairCalculus`: all the facts.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

variable {n m : ℕ}

/-- The class `R` has the arcs-to-leaves incidences `l` and the leaf-to-leaf incidences `q`, and
no other linking. -/
abbrev LagrangianClass.HasIncidences (R : LagrangianClass n m) (l q : List (ℕ × ℕ)) : Prop :=
  R.HasLinking
    (fromBlocks 0 (incidenceMatrix _ _ l) (incidenceMatrix _ _ l)ᵀ (incidenceMatrix _ _ q))

/-- A symmetric list of incidences gives a symmetric matrix. -/
theorem incidenceMatrix_isSymm {q : List (ℕ × ℕ)} (h : ∀ x ∈ q, x.swap ∈ q) :
    (incidenceMatrix m m q).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => if_congr ⟨fun hm => h _ hm, fun hm => h _ hm⟩ rfl rfl

variable (E Y : LagrangianClass 3 0)

/-- The relations among brackets of small cobordisms modulo the next step which make brackets
functions of the linking of leaves: additivity in a leaf, antisymmetry in the leaves and exchange
of two graphs. -/
structure LeafLaws : Prop where
  addLeaf : ∀ (M₀ : LagrangianClass 4 0) (R R₁ R₂ : LagrangianClass 4 (0 + 3 * 1)),
    R.HasIncidences [(0, 0), (1, 0), (2, 1), (3, 2)] [] →
    R₁.HasIncidences [(0, 0), (2, 1), (3, 2)] [] →
    R₂.HasIncidences [(1, 0), (2, 1), (3, 2)] [] →
    LagrangianClass.comp R (idTensorPair E Y 0 1 ∅) ∈ yGraphClass M₀ →
    pairBracket E Y M₀ R - (pairBracket E Y M₀ R₁ + pairBracket E Y M₀ R₂) ∈ yFiltration M₀ 2
  swapLeaves : ∀ (M₀ : LagrangianClass 3 0) (R R' R'' : LagrangianClass 3 (0 + 3 * 1)),
    R.HasIncidences [(0, 0), (1, 1), (2, 2)] [] →
    R'.HasIncidences [(0, 1), (1, 0), (2, 2)] [] →
    R''.HasIncidences [(0, 0), (1, 2), (2, 1)] [] →
    LagrangianClass.comp R (idTensorPair E Y 0 1 ∅) ∈ yGraphClass M₀ →
    pairBracket E Y M₀ R' + pairBracket E Y M₀ R ∈ yFiltration M₀ 2 ∧
      pairBracket E Y M₀ R'' + pairBracket E Y M₀ R ∈ yFiltration M₀ 2
  swapGraphs : ∀ (M₀ : LagrangianClass 6 0) (R R' : LagrangianClass 6 (0 + 3 * 2)),
    R.HasIncidences [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)] [] →
    R'.HasIncidences [(0, 3), (1, 4), (2, 5), (3, 0), (4, 1), (5, 2)] [] →
    LagrangianClass.comp R (idTensorPair E Y 0 2 ∅) ∈ yGraphClass M₀ →
    pairBracket E Y M₀ R - pairBracket E Y M₀ R' ∈ yFiltration M₀ 3

/-- The relations among brackets of small cobordisms modulo the next step: additivity in a
leaf, antisymmetry in the leaves, exchange of two graphs and IHX. -/
structure PairRelations : Prop extends LeafLaws E Y where
  ihx : ∀ (M₀ : LagrangianClass 4 0) (R R₁ R₂ : LagrangianClass 4 (0 + 3 * 2)),
    R.HasIncidences [(0, 1), (1, 2), (2, 4), (3, 5)] [(0, 3), (3, 0)] →
    R₁.HasIncidences [(0, 1), (2, 2), (1, 4), (3, 5)] [(0, 3), (3, 0)] →
    R₂.HasIncidences [(0, 1), (3, 2), (2, 4), (1, 5)] [(0, 3), (3, 0)] →
    LagrangianClass.comp R (idTensorPair E Y 0 2 ∅) ∈ yGraphClass M₀ →
    pairBracket E Y M₀ R - (pairBracket E Y M₀ R₁ + pairBracket E Y M₀ R₂) ∈ yFiltration M₀ 3

/-- What the algebra of the linkings of leaves uses of a pair: the facts of the pair calculus
without IHX. -/
structure LeafCalculus : Prop extends LeafLaws E Y where
  linking : LinkingCalculus
  tensor_idClass_zero : ∀ {g f : ℕ} (c : LagrangianClass g f),
    LagrangianClass.tensor c (idClass 0) = c
  factors : FiltrationFactors E Y
  bracket_mem : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
    (∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀) →
    pairBracket E Y M₀ R ∈ yFiltration M₀ k

/-- What the algebra of brackets uses of a pair. -/
structure PairCalculus : Prop extends PairRelations E Y, LeafCalculus E Y

variable {E Y}

/-- Brackets lie in their step of the Y-filtration. -/
theorem LeafCalculus.pairBracket_mem (hP : LeafCalculus E Y) {g f k : ℕ}
    (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)) :
    pairBracket E Y M₀ R ∈ yFiltration M₀ k := by
  by_cases h : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀
  · exact hP.bracket_mem M₀ R h
  · rw [pairBracket, dif_neg h]
    exact zero_mem _

/-- A relation among brackets of classes with no bottom genus, read in the filtration by
differences. -/
theorem LeafCalculus.sum_mem_pairFiltration (hP : LeafCalculus E Y) {n j : ℕ} {ι : Type}
    [Fintype ι] (r : ι → ℚ) (μ : ι → LagrangianClass n (0 + 3 * j))
    (h : ∀ M₀ : LagrangianClass n 0,
      (∀ i p, LagrangianClass.comp (μ i) (idTensorPair E Y 0 j p) ∈ yGraphClass M₀) →
      ∑ i, r i • pairBracket E Y M₀ (μ i) ∈ yFiltration M₀ (j + 1)) :
    ∑ i, r i • compL (classVec (μ i)) (pairPower E Y 0 j) ∈
      pairFiltration E Y n 0 (j + 1) := by
  obtain ⟨M₀, hM₀⟩ := hP.linking.realise (0 : Matrix (Fin n) (Fin 0) ℤ) 0 Matrix.isSymm_zero
  refine hP.linking.mem_pairFiltration_of_toYClass hP.factors (M₀ := M₀) ?_
  simp only [map_sum, map_smul, hP.linking.toYClass_compL_pairPower]
  refine h M₀ fun i p => ?_
  obtain ⟨A, B, -, hc⟩ := hP.linking.shape (LagrangianClass.comp (μ i) (idTensorPair E Y 0 j p))
  rw [hP.linking.classify hM₀, show (0 : Matrix (Fin n) (Fin 0) ℤ) = A from
    Matrix.ext fun _ x => x.elim0, show (0 : Matrix (Fin 0) (Fin 0) ℤ) = B from
    Matrix.ext fun x => x.elim0]
  exact hc

end FiniteTypeFoundations

end
