import Canon.DerivedGeometry.AffineIntersectionCover
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SheafValues
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.MappingFibration
import Canon.InfinityCat.RightAdjointValueAt
import Canon.InfinityCat.UnitVertex
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Mapping prestacks

The step of geometric Langlands that fixes mapping prestacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

/-- Mapping prestacks.  Let `k` be a field of characteristic zero.  For prestacks `Z` and `W`
the mapping object `Maps(Z, W)` is a prestack, and for every prestack `T` composition with
evaluation is an equivalence, natural in `T`, from the maps `T → Maps(Z, W)` to the maps
`T × Z → W`.  If `W` is a derived stack, so is `Maps(Z, W)`.  If `Z` is a derived stack with a
finite cover by affine Zariski opens with affine pairwise intersections, then the global
sections of its structure sheaf exist, as the value at a unit of `QCoh(Z)` of the right adjoint
of pullback along the map `f` to the point, and for any of them the functor
`A ↦ Maps(Z, 𝔸¹)(A)`, on the dg algebras that model the animated algebras, is equivalent to
`A ↦ Map(k, Γ(Z, O) ⊗ₖ A)`.

Catalogue: qt-thm-w-gl-mapping-prestacks
First proved or stated (we believe): Standard. -/
theorem mapping_prestacks (k : Type u) [Field k] [CharZero k] :
    (∀ Z W : Prestack k,
      SSet.leftFibrations (mappingFibration Z.obj W.obj).hom ∧
      (∀ T : Prestack k,
        InfinityCat.IsEquivalence (mappingFibration.uncurryMap T.obj Z.obj W.obj)) ∧
      ∀ (T T' : Prestack k) (g : T.obj ⟶ T'.obj),
        mappingFibration.uncurryMap T'.obj Z.obj W.obj ≫
            SSet.overSHomPrecomp ((Over.pullback Z.proj ⋙ Over.map Z.proj).map g) W.obj =
          SSet.overSHomPrecomp g (mappingFibration Z.obj W.obj) ≫
            mappingFibration.uncurryMap T.obj Z.obj W.obj) ∧
    (∀ Z W : Prestack k, IsDerivedStack W.obj → IsDerivedStack (mappingFibration Z.obj W.obj)) ∧
    InfinityCat.IsEquivalence (toAnimated k) ∧
    ∀ (Z : Prestack k) (f : Z ⟶ Prestack.point k), IsDerivedStack Z.obj →
      HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj →
      (∃ (O : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
          (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
        IsUnitVertex (Prestack.qcohProj Z) O.1 ∧
          IsRightAdjointValueAt (Prestack.underlyingPullback f) O s) ∧
      ∀ (O : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
          (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
        IsUnitVertex (Prestack.qcohProj Z) O.1 →
          IsRightAdjointValueAt (Prestack.underlyingPullback f) O s →
          ∃ e : ((Over.pullback (toAnimated k)).obj (mappingFibration Z.obj
              (Prestack.Spec (animatedAlgebras.ofAlgebra
                (MvPolynomial (Fin 1) k))).obj)).left ⟶
              (mapsFromGround (Prestack.values s)).left,
            IsEquivalenceOver
              ((Over.pullback (toAnimated k)).obj (mappingFibration Z.obj
                (Prestack.Spec (animatedAlgebras.ofAlgebra (MvPolynomial (Fin 1) k))).obj)).hom
              (mapsFromGround (Prestack.values s)).hom e := sorry

end DerivedGeometry
