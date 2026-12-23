/-
The spaces of points of affine prestacks and of their de Rham prestacks.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ThickeningDModules
import Canon.Lemmas.InfinityCat.DiscreteFibres

/-!
# Points of affine prestacks

The space of points of `Spec A` over an ordinary algebra `R` is the set of maps from the components
of `A` to `R`, and that of its de Rham prestack over an animated algebra `C` is the set of maps to
the reduced algebra `(π₀ C)_red`.  For affine space these are the tuples of elements of
`(π₀ C)_red`.

## Main results

* `DerivedGeometry.Prestack.exists_isWeakEquivalence_fibre_spec`: points of `Spec A`.
* `DerivedGeometry.Prestack.exists_isWeakEquivalence_fibre_deRham_spec`: of `(Spec A)_dR`.
* `DerivedGeometry.Prestack.exists_isWeakEquivalence_fibre_deRham_affineSpace`: of affine space.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The points over an algebra are discrete if they are equivalent to those of a discrete left
fibration. -/
theorem exists_isWeakEquivalence_fibre {X Y : Prestack k} {f : X ⟶ Y}
    (hY : IsDiscreteLeftFibration Y.proj) {C : (animatedAlgebras k) _⦋0⦌}
    (hf : HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const (X := Δ[0]) C)))
    {S : Type (u + 1)} (e : {y : Y.points _⦋0⦌ // Y.proj.app _ y = C} ≃ S) :
    ∃ g : (fibre X.proj C : SSet.{u + 1}) ⟶ HigherCat.discrete.obj S,
      HigherCat.IsWeakEquivalence g := by
  obtain ⟨i⟩ := hY.nonempty_discrete_iso_fibre C
  let a := (isPullback_fibre_const X.proj C).isoPullback
  let b := (isPullback_fibre_const Y.proj C).isoPullback
  exact ⟨a.hom ≫ SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) _ ≫ b.inv ≫ i.inv ≫
      HigherCat.discrete.map (↾e),
    (HigherCat.isWeakEquivalence_of_isIso _).comp (hf.comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp ((HigherCat.isWeakEquivalence_of_isIso _).comp
        ((HigherCat.isWeakEquivalence_discrete_map_iff _).2 e.bijective))))⟩

/-- The points of the prestack of a functor are discrete. -/
theorem isDiscreteLeftFibration_functorPrestack (F : CommAlgCat.{u} k ⥤ Type u) :
    IsDiscreteLeftFibration (functorPrestack F).proj :=
  IsDiscreteLeftFibration.of_isPullback
    (ReducedPoints.isDiscreteLeftFibration_ofFunctor F) (isPullback_fibreProduct _ _)

/-- **The points of the de Rham prestack of `Spec A`** over `C` are the maps from the components of
`A` to the reduced algebra of those of `C`. -/
theorem exists_isWeakEquivalence_fibre_deRham_spec (A C : (animatedAlgebras k) _⦋0⦌) :
    ∃ g : (fibre (deRham (Spec A)).proj C : SSet.{u + 1}) ⟶ HigherCat.discrete.obj
        (ULift.{u + 1} ((componentPoints A).obj
          (((animatedAlgebras.reducedPiZero k).app _ C : ComposableArrows _ 0).obj 0))),
      HigherCat.IsWeakEquivalence g := by
  let F := componentPoints A
  obtain ⟨e⟩ := nonempty_fibre_deRham_ofFunctor_equiv F C
  have := isIso_points_functorDeRhamToDeRham F
  let i := ((asIso (Hom.points (functorDeRhamToDeRham F))).app (op ⦋0⦌)).toEquiv
  exact exists_isWeakEquivalence_fibre (f := deRhamMap (specToComponents A))
    ((isDiscreteLeftFibration_functorPrestack F).of_isPullback (isPullback_fibreProduct _ _))
    (isPointwiseEquivalence_deRhamMap_specToComponents A C)
    ((i.subtypeEquiv fun P => by
      refine Eq.congr_left ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj
        (functorDeRhamToDeRham F)) (op ⦋0⦌)) P).symm).symm.trans (e.trans Equiv.ulift.symm))

/-- **The points of `Spec A`** over an ordinary algebra are the maps from the components of `A`. -/
theorem exists_isWeakEquivalence_fibre_spec (A : (animatedAlgebras k) _⦋0⦌) (R : CommAlgCat.{u} k) :
    ∃ g : (fibre (Spec A).proj ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R)) : SSet.{u + 1}) ⟶
          HigherCat.discrete.obj (ULift.{u + 1} ((componentPoints A).obj R)),
      HigherCat.IsWeakEquivalence g := by
  let F := componentPoints A
  obtain ⟨e⟩ := nonempty_fibre_ofFunctor_equiv F (animatedAlgebras.piZero k)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))
  exact exists_isWeakEquivalence_fibre (isDiscreteLeftFibration_functorPrestack F)
    (isWeakEquivalence_fibre_of_rlp _ (rlp_classicalPointsMap_specToComponents A) R)
    (e.trans ((F.mapIso (piZeroOfAlgebraIso R)).toEquiv.trans Equiv.ulift.symm))

/-- Maps out of a polynomial algebra are the values of the variables. -/
def mvPolynomialHomEquiv (σ : Type u) (R : CommAlgCat.{u} k) :
    (CommAlgCat.of k (MvPolynomial σ k) ⟶ R) ≃ (σ → R) where
  toFun f i := f.hom (MvPolynomial.X i)
  invFun x := CommAlgCat.ofHom (MvPolynomial.aeval x)
  left_inv _ := CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i)
  right_inv x := funext fun i => MvPolynomial.aeval_X x i

/-- **The points of the de Rham prestack of affine space** over `C` are the tuples of elements of
the reduced algebra of the components of `C`. -/
theorem exists_isWeakEquivalence_fibre_deRham_affineSpace (σ : Type u)
    (C : (animatedAlgebras k) _⦋0⦌) :
    ∃ g : (fibre (deRham (Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k (MvPolynomial σ k)))))).proj C : SSet.{u + 1}) ⟶
          HigherCat.discrete.obj (ULift.{u + 1} (σ → ((animatedAlgebras.reducedPiZero k).app _ C :
            ComposableArrows (CommAlgCat k) 0).obj 0)),
      HigherCat.IsWeakEquivalence g := by
  obtain ⟨g, hg⟩ := exists_isWeakEquivalence_fibre_deRham_spec
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (MvPolynomial σ k)))) C
  exact ⟨g ≫ HigherCat.discrete.map (↾(Equiv.ulift.trans
      ((((piZeroOfAlgebraIso _).homFromEquiv).trans (mvPolynomialHomEquiv σ _)).trans
        Equiv.ulift.symm))),
    hg.comp ((HigherCat.isWeakEquivalence_discrete_map_iff _).2 (Equiv.bijective _))⟩

end DerivedGeometry.Prestack

end
