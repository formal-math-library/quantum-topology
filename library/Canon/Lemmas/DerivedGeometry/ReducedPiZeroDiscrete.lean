import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.DiscreteAlgebras

/-!
# The reduced components of a discrete animated algebra

The components of the discrete animated algebra of a nonzero algebra, and their reduced quotient,
are nonzero.

## Main results

* `DerivedGeometry.nontrivial_reducedPiZero_discrete`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The spaces of values of a discrete animated algebra are the discrete spaces of algebra
maps. -/
theorem valuesFunctor_ofAlgebraFunctor {P : Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    valuesFunctor hP (simplexValues ((animatedAlgebras.ofAlgebraFunctor k).app m x)) =
      (Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up)
        (CategoryTheory.Prod.fst _ _ ⋙ x) ⋙ algebraPoints k) ⋙ P := by
  have h : uncurry (SSet.yonedaEquiv.symm ((animatedAlgebras.ofAlgebraFunctor k).app m x).1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ algebraPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (algebraPointsMap k)).app m x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  refine Eq.trans (congrArg FunctorNerve.functorOfMap ?_) (FunctorNerve.functorOfMap_mapOfFunctor _)
  rw [simplexValues, h]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine (CoherentNerve.toNerveApp_ofOrderFunctor hP d.unop.len _).trans ?_
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl

/-- `π₀` of the discrete animated algebra of a nonzero algebra is nonzero. -/
theorem nontrivial_piZero_discrete (R : CommAlgCat.{u} k) [Nontrivial R] :
    Nontrivial (((animatedAlgebras.piZero k).app _
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))).obj 0) := by
  have h := congrArg (fun F => F.obj ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat.{u} k)))
    (valuesFunctor_ofAlgebraFunctor (k := k) isProductInvariant_componentsFunctor.constant
      (m := op ⦋0⦌) (ComposableArrows.mk₀ R))
  change Nontrivial ((valuesFunctor isProductInvariant_componentsFunctor.constant
    (simplexValues ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)))).obj ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k)))
  have : Nontrivial (MvPolynomial (Fin 1) k →ₐ[k] R) :=
    ⟨MvPolynomial.aeval fun _ => 0, MvPolynomial.aeval fun _ => 1, fun e => zero_ne_one
      ((MvPolynomial.aeval_X _ 0).symm.trans ((AlgHom.congr_fun e (MvPolynomial.X 0)).trans
        (MvPolynomial.aeval_X (fun _ => (1 : R)) 0)))⟩
  refine h ▸ ?_
  exact @Equiv.nontrivial _ _ (componentsConstantIso.{u}.app (MvPolynomial (Fin 1) k →ₐ[k] R)).toEquiv this

/-- The reduced quotient of `π₀` of the discrete animated algebra of a nonzero algebra is
nonzero. -/
theorem nontrivial_reducedPiZero_discrete (R : CommAlgCat.{u} k) [Nontrivial R] :
    Nontrivial (((animatedAlgebras.reducedPiZero k).app _
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))).obj 0) := by
  have key : ∀ S : CommAlgCat.{u} k, Nontrivial S →
      Nontrivial ((CommAlgCat.nilradicalReduction k).obj S) := fun S _ =>
    Ideal.Quotient.nontrivial_iff.2 fun h => by
      obtain ⟨n, hn⟩ := show IsNilpotent (1 : S) by rw [← mem_nilradical, h]; trivial
      exact one_ne_zero ((one_pow n).symm.trans hn)
  exact key _ (nontrivial_piZero_discrete R)

end DerivedGeometry

end
