import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.TensorCat.FiniteFPdim
import Mathlib.Order.RelSeries

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits ZeroObject TensorProduct

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The multiplicity `[X : L]` of `L` among the composition factors of `X`, in `ℕ`. It is `0`
when `X` has no composition series. -/
def jordanHolderMultiplicity (X L : C) : ℕ :=
  (compositionMultiplicity X L).toNat

namespace MonoidalCategory

variable [MonoidalCategory C]

/-- The fusion coefficient of three classes of simple objects: the multiplicity of the `l`-th
simple object among the composition factors of the product of the `i`-th and the `j`-th.

See more: egno-tensor-categories p.119
Convention: the constituent is the last argument; `C` may be any abelian monoidal category, and the
coefficient is `0` when the product has no composition series. -/
def jordanHolderFusionCoeff (i j l : SimpleClass C) : ℕ :=
  jordanHolderMultiplicity (i.1.out ⊗ j.1.out) l.1.out

/-- The Frobenius–Perron dimension of a simple class: the largest non-negative eigenvalue of
the matrix of left multiplication by it on classes of simple objects. -/
def frobeniusPerronDimSimple (i : SimpleClass C) : ℝ :=
  Matrix.perronRoot fun l j : SimpleClass C => (jordanHolderFusionCoeff i j l : ℝ)

variable (C) in
/-- The Frobenius–Perron dimension of `C`, that of its regular object: the sum, over the classes
of simple objects, of the dimension of the simple object times that of its projective cover. It
is `TensorCat.finiteFPdim C`, read on an abelian category.

See more: egno-tensor-categories p.137
See more: egno-tensor-categories p.137
Convention: the formula is used on any abelian monoidal category; outside finite tensor categories a simple object without a projective cover contributes `0`, and a sum with infinitely many non-zero terms is `0`. -/
def frobeniusPerronDimRegular : ℝ :=
  TensorCat.finiteFPdim C

end MonoidalCategory

end CategoryTheory

namespace CategoryTheory.MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A finite tensor category with simple unit is integral if every simple object has integral
Frobenius–Perron dimension. -/
def IsIntegralTensorCategory : Prop :=
  IsFiniteTensorCategory k C ∧ Module.finrank k (End (𝟙_ C)) = 1 ∧
    ∀ i : SimpleClass C, ∃ n : ℤ, frobeniusPerronDimSimple i = n

end CategoryTheory.MonoidalCategory
