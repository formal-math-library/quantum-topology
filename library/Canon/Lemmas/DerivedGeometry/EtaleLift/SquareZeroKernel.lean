import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.DerivationAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.PointsAlgebra

/-!
# The kernel of the projection of a square-zero extension on components

The algebra of components of the square-zero extension `B ⊕ M` of a pair is the trivial square-zero
extension of `π₀ B` by `π₀ M`, so the kernel of the map on `π₀` of the projection `B ⊕ M ⟶ B`
squares to zero.

## Main results

* `DerivedGeometry.AlgebraPresheaf.mul_eq_zero_of_points`: a map of product-preserving presheaves
  which is `f` on points has a square-zero kernel if `f` has one.
* `DerivedGeometry.animatedAlgebras.mul_eq_zero_of_squareZeroProjection`: the kernel on `π₀`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace AlgebraPresheaf

variable {C B : CommAlgCat.{u} k} {F G : (IsProductPreserving k).FullSubcategory}

theorem homOfPoints_bijective (ρ : (points k).obj C ≅ F.obj) :
    Function.Bijective (homOfPoints ρ.hom) := by
  refine ⟨fun x y h => ?_, fun a => ?_⟩
  · have h' : (MvPolynomial.aeval fun _ : Fin 1 => x : MvPolynomial (Fin 1) k →ₐ[k] C) =
        MvPolynomial.aeval fun _ => y :=
      (ConcreteCategory.bijective_of_isIso (ρ.hom.app (op ⟨1⟩))).1 h
    exact (MvPolynomial.aeval_X (R := k) (fun _ : Fin 1 => x) 0).symm.trans
      ((DFunLike.congr_fun h' (MvPolynomial.X 0)).trans
        (MvPolynomial.aeval_X (R := k) (fun _ : Fin 1 => y) 0))
  · obtain ⟨φ, hφ⟩ := (ConcreteCategory.bijective_of_isIso (ρ.hom.app (op ⟨1⟩))).2 a
    let ψ : MvPolynomial (Fin 1) k →ₐ[k] C := φ
    refine ⟨ψ (MvPolynomial.X 0), Eq.trans ?_ hφ⟩
    refine congrArg (ρ.hom.app (op ⟨1⟩)) ?_
    exact MvPolynomial.algHom_ext fun i =>
      (MvPolynomial.aeval_X _ i).trans
        (congrArg (fun j => ψ (MvPolynomial.X j)) (Subsingleton.elim 0 i))

/-- If a map of presheaves is a map of algebras on points whose kernel squares to zero, then so
does its kernel on the algebras of the presheaves. -/
theorem mul_eq_zero_of_points (f : C ⟶ B) (hf : ∀ x y, f.hom x = 0 → f.hom y = 0 → x * y = 0)
    (α : F ⟶ G) (i : (points k).obj C ≅ F.obj) (j : (points k).obj B ≅ G.obj)
    (h : i.hom ≫ α.hom = (points k).map f ≫ j.hom) (x y : Carrier F)
    (hx : mapHom α x = 0) (hy : mapHom α y = 0) : x * y = 0 := by
  have key : ∀ c, mapHom α (homOfPoints i.hom c) = homOfPoints j.hom (f.hom c) := fun c => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⟨1⟩)) _).trans ?_
    refine congrArg (j.hom.app (op ⟨1⟩)) ?_
    exact MvPolynomial.algHom_ext fun l => ((congrArg f.hom
      (MvPolynomial.aeval_X (fun _ : Fin 1 => c) l))).trans
        (MvPolynomial.aeval_X (fun _ : Fin 1 => f.hom c) l).symm
  obtain ⟨a, rfl⟩ := (homOfPoints_bijective i).2 x
  obtain ⟨b, rfl⟩ := (homOfPoints_bijective i).2 y
  rw [key] at hx hy
  rw [← map_mul, hf a b ((homOfPoints_bijective j).1 (hx.trans (map_zero _).symm))
    ((homOfPoints_bijective j).1 (hy.trans (map_zero _).symm)), map_zero]

end AlgebraPresheaf

/-- The chain of values of components along a simplex is its chain of presheaves of
components. -/
theorem valuesChain_componentsFunctor {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    valuesChain isProductInvariant_componentsFunctor σ =
      (componentsPresheaves (PolynomialAlgebraCat k)).app n σ.1 := by
  have e : invariantMap isProductInvariant_componentsFunctor.constant = componentsMap.{u} := rfl
  refine congrArg (fun P => Functor.curry.obj (functorOfMap P)) ?_
  refine (congrArg (simplexValues σ ≫ ·) e).trans ?_
  rw [simplexValues, Category.assoc]
  refine congrArg (splitMap _ _ ≫ ·) ?_
  rw [simplexMap, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
  rfl

/-- The presheaves of components of the projection in the triangle of a pair. -/
theorem componentsPresheaves_squareZeroTriangle_edge (X : (animatedModules k) _⦋0⦌) :
    (componentsPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        ((SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
          (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide))) =
      ComposableArrows.mk₁ (squareZeroProjectionMap (animatedModules.components X)) := by
  have he : (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)) =
      (Δ[2] : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1}))) :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  rw [he, ← NatTrans.comp_app_apply, SSet.δ_naturality_apply]
  refine (congrArg _ ?_).trans (nerve.δ₀_mk₂_eq (zeroSectionMap (animatedModules.components X))
    (squareZeroProjectionMap (animatedModules.components X)))
  refine Eq.trans ?_ (componentsTriangle_squareZeroTriangle X)
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp _))

open PolynomialModuleCat in
/-- The kernel of the projection of a productive presheaf on pairs, as a map of algebras, squares
to zero. -/
theorem mul_eq_zero_of_projection {P : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}
    {B₀ : Type u} [CommRing B₀] [Algebra k B₀] {M₀ : Type u} [AddCommGroup M₀] [Module B₀ M₀]
    [Module k M₀] [IsScalarTower k B₀ M₀] [Module B₀ᵐᵒᵖ M₀] [IsCentralScalar B₀ M₀]
    (l : P ≅ points B₀ M₀) {F G : (AlgebraPresheaf.IsProductPreserving k).FullSubcategory}
    (α : F ⟶ G) (p : (differentials k).op ⋙ P ≅ F.obj) (q : (zeroModule k).op ⋙ P ≅ G.obj)
    (h : p.hom ≫ α.hom = squareZeroProjectionMap P ≫ q.hom)
    (x y : AlgebraPresheaf.Carrier F) (hx : AlgebraPresheaf.mapHom α x = 0)
    (hy : AlgebraPresheaf.mapHom α y = 0) : x * y = 0 := by
  let i : (AlgebraPresheaf.points k).obj (CommAlgCat.of k (TrivSqZeroExt B₀ M₀)) ≅ F.obj :=
    differentialsPointsIso.symm ≪≫ Functor.isoWhiskerLeft (differentials k).op l.symm ≪≫ p
  let j : (AlgebraPresheaf.points k).obj (CommAlgCat.of k B₀) ≅ G.obj :=
    zeroModulePointsIso.symm ≪≫ Functor.isoWhiskerLeft (zeroModule k).op l.symm ≪≫ q
  refine AlgebraPresheaf.mul_eq_zero_of_points (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k B₀ M₀))
    (fun a b ha hb => ?_) α i j ?_ x y hx hy
  · replace ha : TrivSqZeroExt.fst a = 0 := ha
    replace hb : TrivSqZeroExt.fst b = 0 := hb
    exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])
  · refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun φ => ?_)
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((differentialsPointsIso (A := B₀) (M := M₀)).hom.app R)).2 φ
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h R) _).trans ?_
    refine congrArg (q.hom.app R) ?_
    change (P.map ((toDifferentials k).app R.unop).op)
        (l.inv.app _ (differentialsPointsIso.inv.app R (differentialsPointsIso.hom.app R z))) =
      l.inv.app _ (zeroModulePointsIso.inv.app R
        ((TrivSqZeroExt.fstHom k B₀ M₀).comp (differentialsPointsIso.hom.app R z)))
    rw [Iso.hom_inv_id_app_apply, differentialsPointsIso_fst R.unop z, Iso.hom_inv_id_app_apply]
    exact (NatTrans.naturality_apply l.inv ((toDifferentials k).app R.unop).op z).symm

/-- The kernel of a chain of algebras whose presheaves are the projection of a productive
presheaf on pairs squares to zero. -/
theorem mul_eq_zero_of_chain {P : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}
    (hP : PolynomialModuleCat.IsProductive P)
    (c : ComposableArrows (AlgebraPresheaf.IsProductPreserving k).FullSubcategory 1)
    (hc : c ⋙ ObjectProperty.ι _ = ComposableArrows.mk₁ (squareZeroProjectionMap P))
    (x y : AlgebraPresheaf.Carrier (c.obj (0 : Fin 2)))
    (hx : AlgebraPresheaf.mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) x = 0)
    (hy : AlgebraPresheaf.mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) y = 0) :
    x * y = 0 := by
  obtain ⟨B₀, M₀, ⟨l⟩⟩ := PolynomialModuleCat.exists_iso_points hP
  let : Module k M₀ := Module.compHom M₀ (algebraMap k B₀)
  have : IsScalarTower k B₀ M₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module (B₀ : Type u)ᵐᵒᵖ M₀ :=
    Module.compHom M₀ (RingEquiv.toOpposite B₀).symm.toRingHom
  have : IsCentralScalar B₀ M₀ := ⟨fun _ _ => rfl⟩
  let t := eqToIso hc.symm
  exact mul_eq_zero_of_projection l (c.map (homOfLE (Fin.zero_le (1 : Fin 2))))
    (t.app (0 : Fin 2)) (t.app (1 : Fin 2))
    (t.hom.naturality (homOfLE (Fin.zero_le (1 : Fin 2)))).symm x y hx hy

namespace animatedAlgebras

/-- The kernel on `π₀` of the projection of a square-zero extension squares to zero. -/
theorem mul_eq_zero_of_squareZeroProjection (X : (animatedModules k) _⦋0⦌)
    (e : (animatedAlgebras k) _⦋1⦌)
    (he : (animatedAlgebras.ι k).app _ e = (SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
      (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)))
    (x y : (piZeroChain e).obj (0 : Fin 2)) (hx : piZeroMap e x = 0) (hy : piZeroMap e y = 0) :
    x * y = 0 := by
  have hv := componentsPresheaves_squareZeroTriangle_edge X
  rw [← he] at hv
  exact mul_eq_zero_of_chain (isProductive_pairComponents X)
    (modelChain isProductInvariant_componentsFunctor e)
    ((valuesChain_componentsFunctor e).trans hv) x y hx hy

end animatedAlgebras

end DerivedGeometry

end
