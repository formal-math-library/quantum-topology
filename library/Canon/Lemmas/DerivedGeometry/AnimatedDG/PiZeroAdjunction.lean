import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteAdjunction

/-!
# π₀ is left adjoint to the embedding of commutative algebras

The algebra carried by a product-preserving presheaf at one variable is inverse to the presheaf
of points, and `π₀` of animated algebras is this algebra of the components of the values.

## Main results

* `DerivedGeometry.AlgebraPresheaf.toAlgebraPointsIso`
* `DerivedGeometry.nonempty_adjunction_piZero`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet InfinityCat MvPolynomial

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

namespace AlgebraPresheaf

variable {k} (A : CommAlgCat.{u} k)

/-- The element of a point at one variable. -/
def pointValue (φ : Carrier ((toPresheaves k).obj A)) : A :=
  (show MvPolynomial (Fin 1) k →ₐ[k] A from φ) (X 0)

/-- A polynomial operates on points by evaluation. -/
theorem pointValue_eval {n : ℕ} (p : MvPolynomial (Fin n) k)
    (a : Fin n → Carrier ((toPresheaves k).obj A)) :
    pointValue A (eval _ p a) = aeval (fun i => pointValue A (a i)) p := by
  have h : (show MvPolynomial (Fin n) k →ₐ[k] A from combine _ a) =
      aeval fun i => pointValue A (a i) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [aeval_X]
    refine Eq.trans ?_ (congrArg (pointValue A) (congrFun (coords_combine _ a) i))
    exact congrArg (show MvPolynomial (Fin n) k →ₐ[k] A from combine _ a)
      (aeval_X (fun _ => X i) (0 : Fin 1)).symm
  refine Eq.trans ?_ (AlgHom.congr_fun h p)
  exact congrArg (show MvPolynomial (Fin n) k →ₐ[k] A from combine _ a)
    (aeval_X (fun _ => p) (0 : Fin 1))

/-- The algebra carried by the points of an algebra is that algebra. -/
def pointsAlgEquiv : Carrier ((toPresheaves k).obj A) ≃ₐ[k] A :=
  AlgEquiv.ofBijective
    { toFun := pointValue A
      map_one' := (pointValue_eval A 1 ![]).trans (map_one _)
      map_mul' := fun x y => (pointValue_eval A (X 0 * X 1) ![x, y]).trans (by simp)
      map_zero' := (pointValue_eval A 0 ![]).trans (map_zero _)
      map_add' := fun x y => (pointValue_eval A (X 0 + X 1) ![x, y]).trans (by simp)
      commutes' := fun c => (pointValue_eval A (C c) ![]).trans (by simp) }
    ⟨fun φ ψ h => MvPolynomial.algHom_ext fun i => by
        rw [Subsingleton.elim i 0]
        exact h,
      fun a => ⟨(aeval fun _ => a : MvPolynomial (Fin 1) k →ₐ[k] A), aeval_X _ _⟩⟩

variable (k)

/-- The algebra carried by the presheaf of points, naturally. -/
def toAlgebraPointsIso : toPresheaves k ⋙ toAlgebra k ≅ 𝟭 (CommAlgCat.{u} k) :=
  NatIso.ofComponents
    (fun A => { hom := CommAlgCat.ofHom (pointsAlgEquiv A).toAlgHom
                inv := CommAlgCat.ofHom (pointsAlgEquiv A).symm.toAlgHom
                hom_inv_id := CommAlgCat.hom_ext
                  (AlgHom.ext fun x => (pointsAlgEquiv A).symm_apply_apply x)
                inv_hom_id := CommAlgCat.hom_ext
                  (AlgHom.ext fun x => (pointsAlgEquiv A).apply_symm_apply x) })
    fun _g => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The algebra carried by a presheaf is left adjoint to the presheaf of points. -/
def toAlgebraAdjunction : toAlgebra k ⊣ toPresheaves k :=
  have := toPresheaves_isEquivalence k
  let e := (toPresheaves k).asEquivalence
  e.symm.toAdjunction.ofNatIsoLeft
    ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft e.inverse (toAlgebraPointsIso k).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso (toAlgebra k) ≪≫
        Functor.leftUnitor _)

end AlgebraPresheaf

/-- `π₀` of animated algebras is the algebra carried by the components of their values. -/
theorem piZero_eq : animatedAlgebras.piZero k =
    (componentsModel k).hom ≫ nerveMap (AlgebraPresheaf.toAlgebra k) := by
  ext d σ
  refine congrArg (fun c => c ⋙ AlgebraPresheaf.toAlgebra k) (lift_congr ?_ _ _)
  change Functor.curry.obj (FunctorNerve.functorOfMap
    (simplexValues σ ≫ invariantMap isProductInvariant_componentsFunctor.constant)) =
      Functor.curry.obj (FunctorNerve.functorOfMap
        (FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ d.unop.len ≫
          uncurry (yonedaEquiv.symm (((ihom (algebraIndex k)).map componentsMap).app d σ.1))))
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, simplexValues, Category.assoc]
  rfl

/-- `π₀` as a functor of quasicategories. -/
def piZeroQCat : animatedQCat k ⟶ nerveQCat (CommAlgCat.{u} k) :=
  ObjectProperty.homMk (animatedAlgebras.piZero k)

/-- `π₀` is left adjoint to the embedding of commutative algebras as discrete animated
algebras. -/
theorem nonempty_adjunction_piZero :
    Nonempty (InfinityCat.Adjunction (piZeroQCat k) (ofAlgebraQCat k)) := by
  have h : piZeroQCat k = componentsModel k ≫ nerveQCatMap (AlgebraPresheaf.toAlgebra k) :=
    ObjectProperty.hom_ext _ (piZero_eq k)
  exact h ▸ nonempty_adjunction_ofAlgebraFunctor k (AlgebraPresheaf.toAlgebraAdjunction k)

end DerivedGeometry

end
