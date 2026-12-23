import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.RestrictionMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints

/-!
# Tests of connective modules over animated algebras

An ordinary module over an ordinary algebra gives a pair with discrete spaces, whose components are
the points of the algebra and the module; its algebra is the given one and its square-zero
extension that of ordinary algebra.  Maps of such pairs are the maps of algebras with the
semilinear maps of modules.  For every pair the space of the square-zero extension is a product.
-/

namespace DerivedGeometry.AnimatedModuleSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MvPolynomial

variable (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] (M : Type) [AddCommGroup M]
  [Module A M]

/-- The functor underlying the discrete pair of an algebra and a module. -/
noncomputable abbrev pairFunctor :=
  SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1

theorem pairFunctor_eq : SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1 =
    spacesOfFunctor (modulePointsFunctor (k := k) A M) :=
  SSet.homOfVertex_diagramVertex_eq _

/-- The spaces of an ordinary pair are discrete: an edge starts where it ends. -/
theorem edge_ends_eq (P : PolynomialModuleCat k)
    (e : (spaceAt (SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1) P) _⦋1⦌) :
    (spaceAt (SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1) P).δ 0 e =
      (spaceAt (SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1) P).δ 1 e := by
  revert e
  rw [pairFunctor_eq, spaceAt_spacesOfFunctor]
  exact fun _ => rfl

/-- The components of an ordinary pair are the points of the algebra and the module. -/
theorem nonempty_components_iso :
    Nonempty (animatedModules.components (animatedModules.ofModule (k := k) A M) ≅
      PolynomialModuleCat.points A M) :=
  ⟨componentsOfModuleIso A M⟩

/-- The algebra of an ordinary pair of `A` and `M` is `A`. -/
theorem nonempty_toAlgebra_components_iso :
    Nonempty (animatedAlgebras.components
        ((animatedModules.toAlgebra k).app _ (animatedModules.ofModule A M)) ≅
      PolynomialAlgebraCat.points A) :=
  ⟨eqToIso (componentsOfVertex_pre (PolynomialModuleCat.zeroModule k) _) ≪≫
    Functor.isoWhiskerLeft _ (componentsOfModuleIso A M) ≪≫
      PolynomialModuleCat.zeroModulePointsIso⟩

/-- The square-zero extension of an ordinary pair is the one of ordinary algebra. -/
theorem nonempty_trivialSquareZero_components_iso [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module k M]
    [IsScalarTower k A M] :
    Nonempty (animatedAlgebras.components
        ((animatedModules.trivialSquareZero k).app _ (animatedModules.ofModule A M)) ≅
      PolynomialAlgebraCat.points (TrivSqZeroExt A M)) :=
  ⟨eqToIso (componentsOfVertex_pre (PolynomialModuleCat.differentials k) _) ≪≫
    Functor.isoWhiskerLeft _ (componentsOfModuleIso A M) ≪≫
      PolynomialModuleCat.differentialsPointsIso⟩

/-- The underlying algebra of the pair of `A` and `M` has at `k[x]` the points of `A`: the module
leaves no trace. -/
theorem nonempty_toAlgebra_points :
    Nonempty ((spaceAt (SSet.homOfVertex
      ((animatedModules.toAlgebra k).app _ (animatedModules.ofModule A M)).1)
        (⟨1⟩ : PolynomialAlgebraCat k)) _⦋0⦌ ≃ A) := by
  rw [animatedModules.homOfVertex_toAlgebra, spaceAt_comp, pairFunctor_eq, spaceAt_spacesOfFunctor]
  exact ⟨{ toFun := fun x => (show MvPolynomial (Fin 1) k →ₐ[k] A from x.1) (X 0)
           invFun := fun a => ((aeval fun _ => a : MvPolynomial (Fin 1) k →ₐ[k] A), Fin.elim0)
           left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => by
             rw [Subsingleton.elim (α := Fin 1) i 0]; exact aeval_X _ _)
             (funext fun i => i.elim0)
           right_inv := fun a => by simp }⟩

/-- The trivial square-zero extension has at `k[x]` the points of `A` times `M`, not of `A`
alone. -/
theorem nonempty_trivialSquareZero_points :
    Nonempty ((spaceAt (SSet.homOfVertex
      ((animatedModules.trivialSquareZero k).app _ (animatedModules.ofModule A M)).1)
        (⟨1⟩ : PolynomialAlgebraCat k)) _⦋0⦌ ≃ A × M) := by
  rw [animatedModules.homOfVertex_trivialSquareZero, spaceAt_comp, pairFunctor_eq, spaceAt_spacesOfFunctor]
  exact ⟨{ toFun := fun x => ((show MvPolynomial (Fin 1) k →ₐ[k] A from x.1) (X 0),
             (show Fin 1 → M from x.2) 0)
           invFun := fun a => ((aeval fun _ => a.1 : MvPolynomial (Fin 1) k →ₐ[k] A),
             fun _ => a.2)
           left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => by
             rw [Subsingleton.elim (α := Fin 1) i 0]; exact aeval_X _ _)
             (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
           right_inv := fun a => by simp }⟩

/-- For every pair, discrete or not, the space underlying the square-zero extension is the product
of the space of the algebra and that of the module. -/
theorem exists_isHomotopyEquivalence_trivialSquareZero (X : (animatedModules k) _⦋0⦌) :
    ∃ f : spaceAt (SSet.homOfVertex ((animatedModules.trivialSquareZero k).app _ X).1)
        (⟨1⟩ : PolynomialAlgebraCat k) ⟶
      spaceAt (SSet.homOfVertex ((animatedModules.toAlgebra k).app _ X).1)
        (⟨1⟩ : PolynomialAlgebraCat k) ⊗
          spaceAt (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k),
      InfinityCat.IsHomotopyEquivalence f := by
  rw [animatedModules.homOfVertex_trivialSquareZero, animatedModules.homOfVertex_toAlgebra,
    spaceAt_comp, spaceAt_comp]
  have h : IsProductPreservingModule k (SSet.homOfVertex X.1) := X.2 (𝟙 _)
  exact ⟨_, h.2 ⟨⟨1⟩, 0⟩ ⟨⟨0⟩, 1⟩⟩

/-- The pair of `A` and `M` has at one basis vector and no variable the elements of `M`. -/
theorem nonempty_vector_points :
    Nonempty ((spaceAt (SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) _⦋0⦌ ≃ M) := by
  rw [pairFunctor_eq, spaceAt_spacesOfFunctor]
  exact ⟨{ toFun := fun x => (show Fin 1 → M from x.2) 0
           invFun := fun a => ((aeval Fin.elim0 : MvPolynomial (Fin 0) k →ₐ[k] A), fun _ => a)
           left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
             (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
           right_inv := fun a => rfl }⟩

/-- A free module of rank one is not the zero module: the pair of `A` and `A` has at one basis
vector and no variable as many points as `A`. -/
theorem nonempty_free_points :
    Nonempty ((spaceAt (pairFunctor k A A) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) _⦋0⦌ ≃ A) := by
  rw [pairFunctor, pairFunctor_eq, spaceAt_spacesOfFunctor]
  exact ⟨{ toFun := fun x => (show Fin 1 → A from x.2) 0
           invFun := fun a => ((aeval Fin.elim0 : MvPolynomial (Fin 0) k →ₐ[k] A), fun _ => a)
           left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
             (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
           right_inv := fun a => rfl }⟩

/-- The constant functor at two points is not a pair: it takes the zero pair to two points. -/
theorem not_isProductPreservingModule_twoPoints :
    ¬ IsProductPreservingModule k (spacesOfFunctor (C := PolynomialModuleCat k)
      ((Functor.const _).obj (discreteKanComplex.obj Bool))) := by
  rintro ⟨⟨g, ⟨H⟩, -⟩, -⟩
  have h : ∀ b : Bool, (show Bool from g.app (op ⦋0⦌) PUnit.unit) = b := fun b => by
    have := SSet.vertex_comp_eq_of_homotopy_const
      (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) (T := Bool)
      ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b) H
    exact congrArg (fun v => (show Bool from SSet.yonedaEquiv v)) this
  exact Bool.noConfusion ((h false).symm.trans (h true))

section maps

variable {k A M} {B : Type} [CommRing B] [Algebra k B] {N : Type} [AddCommGroup N] [Module B N]

/-- A map of algebras and a semilinear map of modules act on the points of a pair. -/
noncomputable def semilinearPoints (f : A →ₐ[k] B) (g : M →ₛₗ[f.toRingHom] N) :
    PolynomialModuleCat.points (k := k) A M ⟶ PolynomialModuleCat.points B N where
  app P := ↾fun x => (f.comp x.1, g ∘ x.2)
  naturality P Q u := by
    ext x
    refine Prod.ext (AlgHom.comp_assoc _ _ _).symm (funext fun i => ?_)
    change g (∑ j, x.1 (u.unop.matrix i j) • x.2 j) =
      ∑ j, f (x.1 (u.unop.matrix i j)) • g (x.2 j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => g.map_smulₛₗ _ _

variable (a : animatedModules.components (animatedModules.ofModule (k := k) A M) ≅
    PolynomialModuleCat.points A M)
  (b : animatedModules.components (animatedModules.ofModule (k := k) B N) ≅
    PolynomialModuleCat.points B N)

/-- Every map of algebras with a semilinear map of modules comes from a map of ordinary pairs. -/
theorem exists_edge_of_semilinear (f : A →ₐ[k] B) (g : M →ₛₗ[f.toRingHom] N) :
    ∃ e : SSet.Edge (animatedModules.ofModule (k := k) A M) (animatedModules.ofModule B N),
      Cotangent.componentsMap e ≫ b.hom = a.hom ≫ semilinearPoints f g := by
  obtain ⟨e, he⟩ := exists_edge_pairComponents B N (a.hom ≫ semilinearPoints f g ≫ b.inv)
  refine ⟨e, ?_⟩
  rw [show Cotangent.componentsMap e = a.hom ≫ semilinearPoints f g ≫ b.inv from
    mk₁_injective ((InfinityCat.mk₁_arrowBelow (pairComponents k) e).trans he)]
  simp

/-- Every map of ordinary pairs acts on components by a map of algebras with a semilinear map of
modules. -/
theorem exists_semilinear_of_edge
    (e : SSet.Edge (animatedModules.ofModule (k := k) A M) (animatedModules.ofModule B N)) :
    ∃ (f : A →ₐ[k] B) (g : M →ₛₗ[f.toRingHom] N),
      Cotangent.componentsMap e ≫ b.hom = a.hom ≫ semilinearPoints f g := by
  obtain ⟨f, g, h⟩ := PolynomialModuleCat.exists_map_points
    (a.inv ≫ Cotangent.componentsMap e ≫ b.hom)
  refine ⟨f, g, ?_⟩
  rw [← Iso.inv_comp_eq]
  ext P x
  exact h P.unop x

end maps

end DerivedGeometry.AnimatedModuleSanity
