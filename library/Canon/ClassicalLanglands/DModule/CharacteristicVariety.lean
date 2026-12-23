import Canon.ClassicalLanglands.DModule.CotangentBundle
import Canon.ClassicalLanglands.DModule.GoodFiltration
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The characteristic variety of a D-module

Over each affine open `U` the characteristic variety of a sheaf `M` of left `D_X`-modules is the
support of the graded module of a good filtration of `M(U)`, in the chart of `T*X` over `U`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The sections of a sheaf of left `D_X`-modules over an open, a module over `D_X(U)`. -/
abbrev dSections (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    ModuleCat.{u} (differentialOperatorsOn X U) :=
  M.val.obj (op U)

/-- The characteristic variety `Ch(M) ⊆ T*X` of a left `D_X`-module: in the chart over each affine
open `U`, the support of the graded module of a good filtration of `M(U)`.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Definition 3.28; Miličić, Lectures on Algebraic Theory
of D-Modules; Etingof, Introduction to algebraic D-modules, Definition 3.10
Convention: defined for every module and every scheme; it is the union over the affine opens `U` with `M(U)` finitely generated, which for a coherent module on a smooth scheme in characteristic zero is the usual characteristic variety. -/
def characteristicVariety (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Set (cotangentBundle X) :=
  ⋃ U : X.left.affineOpens,
    cotangentChart X U '' characteristicLocus X U.1 (dSections M U.1)

theorem mem_characteristicVariety {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : cotangentBundle X} :
    x ∈ characteristicVariety M ↔ ∃ U : X.left.affineOpens,
      ∃ 𝔭 ∈ characteristicLocus X U.1 (dSections M U.1), cotangentChart X U 𝔭 = x := by
  simp only [characteristicVariety, Set.mem_iUnion, Set.mem_image]

end ClassicalLanglands
