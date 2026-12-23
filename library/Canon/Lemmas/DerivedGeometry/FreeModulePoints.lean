import Canon.DerivedGeometry.FreeModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.RestrictionMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints

/-!
# Components of free modules

The components of a pair of an animated algebra `B` and a connective module are the points of an
ordinary pair.  If the components of `B` are the points of `A`, those of the free module of rank `m`
over `B` are the points of `A` and `A ^ m`.  Maps into a pair with discrete values are known on
components.

## Main definitions and results

* `DerivedGeometry.PolynomialModuleCat.coordinatesPointsIso`.
* `DerivedGeometry.animatedModules.componentsFreeIso`.
* `DerivedGeometry.animatedModules.homotopyHom_eq_of_componentsMap`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite MvPolynomial InfinityCat
  InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace PolynomialModuleCat

variable (m : ℕ) (A : Type u) [CommRing A] [Algebra k A]

/-- A point of the algebra with coordinates is a point of the algebra with `m` elements for every
basis vector. -/
def coordinatesEquiv (P : PolynomialModuleCat k) :
    ((coordinateAlgebra m P).Ring →ₐ[k] A) ≃
      (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fin m → A) where
  toFun φ := (φ.comp (rename (Fin.castAdd _)), fun i l => φ (coordinate i l))
  invFun x := aeval (Fin.append (fun j => x.1 (X j)) fun y =>
    x.2 (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2)
  left_inv φ := coordinateHom_ext (P := P) (fun x => by simp)
    fun i l => by simp [coordinate, -finProdFinEquiv_symm_apply]
  right_inv x := Prod.ext (MvPolynomial.algHom_ext fun j => by simp)
    (funext fun i => funext fun l => by simp [coordinate, -finProdFinEquiv_symm_apply])

/-- The points of an algebra at the algebras with coordinates are those of the free module of rank
`m` over it. -/
def coordinatesPointsIso :
    (coordinates k m).op ⋙ PolynomialAlgebraCat.points A ≅ points A (Fin m → A) :=
  NatIso.ofComponents (fun P => Equiv.toIso (coordinatesEquiv m A P.unop)) fun {P Q} f => by
    apply ConcreteCategory.hom_ext
    intro (φ : (coordinateAlgebra m P.unop).Ring →ₐ[k] A)
    refine Prod.ext (MvPolynomial.algHom_ext fun x =>
      congrArg φ (coordinateHom_rename f.unop (X x))) (funext fun i => funext fun l => ?_)
    change φ (coordinateHom f.unop (coordinate i l)) =
      (∑ j, φ (rename (Fin.castAdd _) (f.unop.matrix i j)) • fun l => φ (coordinate j l)) l
    rw [coordinateHom_coordinate, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => map_mul φ _ _

end PolynomialModuleCat

namespace animatedModules

open PolynomialModuleCat

/-- If the components of an animated algebra are the points of `A`, those of its free module of rank
`m` are the points of `A` and `A ^ m`. -/
def componentsFreeIso {A : Type u} [CommRing A] [Algebra k A] {B : (animatedAlgebras k) _⦋0⦌}
    (e : animatedAlgebras.components B ≅ PolynomialAlgebraCat.points A) (m : ℕ) :
    animatedModules.components (free m B) ≅ points A (Fin m → A) :=
  eqToIso (componentsOfVertex_pre (coordinates k m) B.1) ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    coordinatesPointsIso m A

/-- If the components of a pair are the points of `A` and `M`, those of its algebra are the points
of `A`. -/
def componentsToAlgebraIso {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
    {X : (animatedModules k) _⦋0⦌} (e : animatedModules.components X ≅ points A M) :
    animatedAlgebras.components ((toAlgebra k).app _ X) ≅ PolynomialAlgebraCat.points A :=
  eqToIso (componentsOfVertex_pre (zeroModule k) X.1) ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    zeroModulePointsIso

/-- Two maps into a pair with discrete values that agree on components are homotopic. -/
theorem homotopyHom_eq_of_componentsMap {X Y : (animatedModules k) _⦋0⦌}
    (hY : ∃ w, Y.1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w) {e e' : SSet.Edge X Y}
    (h : Cotangent.componentsMap e = Cotangent.componentsMap e') :
    homotopyHom e = homotopyHom e' := by
  obtain ⟨w, hw⟩ := hY
  obtain ⟨y, hy⟩ := Y
  obtain rfl : y = _ := hw
  have : SSet.Quasicategory (valueFunctors.{u} (PolynomialModuleCat k)ᵒᵖ) :=
    (funQCat (smallNerve.{u} (PolynomialModuleCat k)ᵒᵖ) spacesQCat.{u}).property
  have key : ∀ e : SSet.Edge X ⟨_, hy⟩, (indexFunctor (valueComponents _)).map
      (homotopyHom (e.map (animatedModules.ι k))) = Cotangent.componentsMap e := fun e =>
    mk₁_injective ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ _)).trans
      ((mk₁_arrowBelow _ _).trans (mk₁_arrowBelow (pairComponents k) e).symm))
  exact homotopyHom_eq_of_map_ι e e' ((bijective_indexFunctor_components _ X.1 w).1
    ((key e).trans (h.trans (key e').symm)))

end animatedModules

end DerivedGeometry

end
