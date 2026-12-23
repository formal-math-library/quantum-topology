import Canon.CategoryTheory.Monoidal.Fusion.Centralizer
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor
import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Mathlib.Algebra.Squarefree.Basic

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory

open scoped NNRat

local notation "ℚ>0ˣ⧸□" => (ℚ≥0)ˣ ⧸ MonoidHom.range (powMonoidHom 2 : (ℚ≥0)ˣ →* (ℚ≥0)ˣ)

namespace MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

open Classical in
/-- The degree `deg X ∈ ℚ×_{>0}/(ℚ×_{>0})²` of a simple `X`: the class of `FPdim(X)²` (a positive
integer when `C` is weakly integral); `1` if `FPdim(X)²` is not a positive rational.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.2, unnumbered
(opening paragraph).
Catalogue: qt-def-homogeneous-component-ox-c-of-the-grading. -/
def frobeniusPerronDegree (X : SimpleClass C) : ℚ>0ˣ⧸□ :=
  if h : ∃ q : (ℚ≥0)ˣ, ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2 then
    QuotientGroup.mk h.choose
  else 1

variable (C) in
/-- The homogeneous component `O_x(C) ⊂ O(C)`: the simple classes of degree `x`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.2, unnumbered
(opening paragraph).
Catalogue: qt-def-homogeneous-component-ox-c-of-the-grading. -/
def frobeniusPerronComponent (x : ℚ>0ˣ⧸□) : Set (SimpleClass C) :=
  {X | frobeniusPerronDegree k X = x}

variable (C) in
/-- The maximal integral subcategory `C^int`: the objects all of whose simple summands have
integer Frobenius–Perron dimension.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.1, unnumbered
(opening paragraph).
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
def maximalIntegralSubcategory : ObjectProperty C :=
  fun W => ∀ Z : SimpleClass C, Nonempty (Retract Z.1.out W) →
    ∃ n : ℕ, frobeniusPerronDim k Z.1.out = n

end MonoidalCategory

open Classical in
/-- The square-free representative `n ∈ ℕ` of a square class `x ∈ ℚ×_{>0}/(ℚ×_{>0})²`: the least
square-free natural number whose class is `x` (every class has exactly one).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.3, formula (135).
Catalogue: qt-def-gauss-frobenius-perron-sum. -/
def _root_.NNRat.squarefreeRep (x : ℚ>0ˣ⧸□) : ℕ :=
  if h : ∃ n : ℕ, Squarefree n ∧ ∃ q : (ℚ≥0)ˣ, (q : ℚ≥0) = n ∧ (QuotientGroup.mk q : ℚ>0ˣ⧸□) = x
  then Nat.find h else 1

namespace BraidedCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The subcategory `A = (C^int)′`: the centralizer of the maximal integral subcategory. For `C`
weakly integral non-degenerate it is a symmetric fusion subcategory contained in `C_pt`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.1, unnumbered
(opening paragraph).
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
def integralCentralizer : ObjectProperty C :=
  centralizer (maximalIntegralSubcategory k C)

variable {C}

open Classical in
/-- The scalar `χ(X) ∈ k×` with `c_{X,X} = χ(X) · id_{X ⊗ X}` (junk `1` if there is none).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.1,
formulas (131)-(132).
Catalogue: qt-def-the-invariant-xc-of-a-weakly-integral-non-degenerate-braided. -/
def selfBraidingScalar (X : C) : kˣ :=
  if h : ∃ s : kˣ, (β_ X X).hom = (s : k) • 𝟙 (X ⊗ X) then h.choose else 1

variable (C)

open Classical in
/-- The invariant `ξ(C) ∈ Γ ⊂ ℚ×_{>0}/(ℚ×_{>0})²`: the degree `x = deg Y` of a simple `Y` with
`⟨a, x⟩ = ⟨a, Y⟩ = χ(a)` for every simple `a` of `A = (C^int)′`, where `⟨a, Y⟩` is the scalar of
`c_{Y,a} c_{a,Y}` (the pairing (47)); `1` if there is no such `Y`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §6.4.1,
formulas (131)-(132).
Catalogue: qt-def-the-invariant-xc-of-a-weakly-integral-non-degenerate-braided. -/
def squareClassInvariant : ℚ>0ˣ⧸□ :=
  if h : ∃ x : ℚ>0ˣ⧸□, ∃ Y : SimpleClass C, frobeniusPerronDegree k Y = x ∧
      ∀ a : SimpleClass C, integralCentralizer k C a.1.out →
        doubleBraidingScalar k a.1.out Y.1.out = selfBraidingScalar k a.1.out
  then h.choose else 1

end BraidedCategory

end CategoryTheory
