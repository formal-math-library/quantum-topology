import Canon.LanglandsStatement.RankOne.Poincare

/-!
# The laws of a Poincaré bundle

In a proof the maps `X ⟶ Pic` and `Pic × Pic ⟶ Pic` are often known by their values alone.  This
file states for any such maps what a Poincaré bundle satisfies.

## Main definitions

* `LanglandsStatement.HasPoincareLaws L a m P`: the sheaf `P` restricts to the universal local
  system along `a` and is multiplicative along `m`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- A line bundle `P` on `LS × Pic_dR` whose pullback along `a` is the universal local system given
by `L`, and whose pullback along `m` is the tensor product of those along the two projections.  For
a generating line bundle `L` on `pt/𝔾_m`, an Abel–Jacobi map `a` and a tensor product map `m` it is
a Poincaré bundle, `IsPoincareBundle L a m P`. -/
def HasPoincareLaws (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) : Prop :=
  Prestack.IsLineBundle _ P ∧
    Nonempty (hoObj ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _))).app _ P) ≅
        hoObj (universalBundle L)) ∧
    let pullAlong (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
      ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
        (ClassicalPrestack.deRhamMap F))).app _ P).1
    IsTensorOf (Prestack.qcohProj _)
      ![pullAlong (picardSquareFst X),
        pullAlong (picardSquareSnd X)] (pullAlong m)

end LanglandsStatement

end
