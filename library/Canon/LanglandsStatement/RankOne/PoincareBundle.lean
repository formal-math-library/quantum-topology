import Canon.DerivedGeometry.ClassifyingStack
import Canon.LanglandsStatement.RankOne.Poincare
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The Poincaré line bundle of a curve

Let `X` be a smooth projective curve and `LS = Maps(X_dR, pt/𝔾_m)` the stack of its local systems of
rank one.  The Poincaré line bundle on `LS × Pic_dR`, a line bundle with connection along `Pic`, is
the pairing of a local system `σ` with a line bundle on `X`: at `O(x)` it is the fibre of `σ` at `x`,
and it is multiplicative in the line bundle.

## Main definitions

* `FurtherTheory.IsDualLineBundle M N`: the line bundle `N` is dual to `M`.
* `FurtherTheory.IsPoincareLineBundle L P`: `P` is a Poincaré line bundle.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement

namespace FurtherTheory

section Dual

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The line bundle `N` on `Y` is *dual* to the line bundle `M`: their tensor product is the
structure sheaf.

See more: standard textbooks -/
def IsDualLineBundle (M N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  Prestack.IsLineBundle Y M ∧ Prestack.IsLineBundle Y N ∧
    ∃ o : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌,
      IsTensorOf (Prestack.qcohProj Y) ![M.1, N.1] o ∧ IsTensorOf (Prestack.qcohProj Y) ![] o

end Dual

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- The pullback of a sheaf on `LS × Pic_dR` along a map from the square of `Pic` to `Pic`. -/
def pullbackFromSquare
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌)
    (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardSquare X).deRham) :
      SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
    (ClassicalPrestack.deRhamMap F))).app _ P

/-- Let `Z` be the classifying stack of the multiplicative group, with a line bundle `L` that
generates its line bundles, and `LS = Maps(X_dR, Z)` the stack of local systems of rank one on a
smooth projective curve `X`.  A sheaf `P` on `LS × Pic_dR` is a *Poincaré line bundle* if it is a
line bundle, its pullback along the Abel–Jacobi map of `X` is the universal local system on
`LS × X_dR`, and it is multiplicative: its pullback along the tensor product `Pic × Pic ⟶ Pic` is the
tensor product of its pullbacks along the two projections.

See more: glc-i-construction-functor p.13
Convention: for the torus `𝔾_m`; the Weil pairing is characterised by its values on the curve and multiplicativity, and the connection along `Pic` is that of sheaves on `Pic_dR`; stated for any `X` with an Abel–Jacobi map. -/
def IsPoincareLineBundle
    (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) : Prop :=
  (∃ η, IsClassifyingStack k (AddMonoidAlgebra k ℤ) (Z := Z) η) ∧
    ∃ a m, IsPoincareBundle (X := X) (L := L) (a := a) (m := m) (P := P)

end FurtherTheory

end
