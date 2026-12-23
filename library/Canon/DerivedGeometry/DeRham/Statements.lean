import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.Descent
import Canon.DerivedGeometry.DModFamily
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.InfinityCat.EquivalenceOver
import Canon.DerivedGeometry.RestrictedPoints
import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.RingTheory.FiniteType

/-!
# De Rham prestacks see reduced points

The step of geometric Langlands that D-modules depend only on reduced points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- D-modules depend only on reduced points.  Let `k` be a field of characteristic zero, the dg
algebras being a model of the animated algebras, and let `Y` be a prestack locally almost of
finite type.  With `i` the embedding of the finitely generated commutative algebras and `j` that
of the reduced ones:
`Y_dR` receives, universally among left fibrations, its restriction along `i`, that is, it is the
left Kan extension of that restriction, and this restriction is equivalent over the finitely
generated algebras to `B ↦ Y (B_red)`; pullback along the points `Y (B)` over all reduced
finitely generated `B` is a symmetric monoidal equivalence of `D-mod Y` with the limit of the
`D-mod (Spec B)` over these points and all maps between them; so a map of such prestacks that is
an equivalence on all these spaces of points gives a symmetric monoidal equivalence on D-modules.

Catalogue: qt-thm-w-gl-de-rham-prestacks-see-reduced-points
First proved or stated (we believe): Gaitsgory–Rozenblyum (2014), Crystals and D-modules. -/
theorem deRham_sees_reducedPoints (k : Type u) [Field k] [CharZero k] :
    let fg : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B
    let fgRed : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B ∧ IsReduced B
    let i := nerveMap fg.ι ≫ animatedAlgebras.ofAlgebraFunctor k
    let iRed := nerveMap (fg.ι ⋙ CommAlgCat.nilradicalReduction k) ≫
      animatedAlgebras.ofAlgebraFunctor k
    let j := nerveMap fgRed.ι ≫ animatedAlgebras.ofAlgebraFunctor k
    InfinityCat.IsEquivalence (toAnimated k) ∧
    (∀ Y : Prestack k, Prestack.IsLocallyAlmostOfFiniteType Y →
      IsUniversalMapTo (B := animatedAlgebras k) ⊤
        (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham Y) i)
            (Prestack.restrictedPoints.point_proj _ i) :
          Over.mk (Prestack.restrictedPoints.base (Prestack.deRham Y) i ≫ i) ⟶
            Over.mk (Prestack.deRham Y).proj) ∧
      (∃ e, IsEquivalenceOver (Prestack.restrictedPoints.base (Prestack.deRham Y) i)
        (Prestack.restrictedPoints.base Y iRed) e) ∧
      let f := Prestack.restrictedPoints.point Y j
      (∃ ev, Prestack.IsPointExtension f ev) ∧
      ∀ (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
        (h : Prestack.IsPointExtension f ev),
        IsSymmetricMonoidal (Prestack.dmodProj Y) ∧
        IsSymmetricMonoidal (dmodLimitProj (f ≫ Y.proj)) ∧
        IsSymMonFunctor (Prestack.dmodProj Y) (dmodLimitProj (f ≫ Y.proj))
          (Prestack.dmodToLimit f ev h) ∧
        InfinityCat.IsEquivalence (Prestack.dmodToLimit f ev h)) ∧
    ∀ (X Y : Prestack k) (f : X ⟶ Y), Prestack.IsLocallyAlmostOfFiniteType X →
      Prestack.IsLocallyAlmostOfFiniteType Y →
      (∀ B, SSet.IsWeakEquivalence
        (Prestack.pointsAtMap f (j.app _ B))) →
      IsSymMonFunctor (Prestack.dmodProj Y) (Prestack.dmodProj X) (Prestack.dmodPullback f) ∧
        InfinityCat.IsEquivalence (Prestack.dmodPullback f) := sorry

end DerivedGeometry
