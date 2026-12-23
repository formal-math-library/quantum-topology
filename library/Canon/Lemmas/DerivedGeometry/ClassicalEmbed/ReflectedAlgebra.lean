import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The algebra of the discretisation of an animated algebra

The reflection of animated algebras onto the discrete part, followed by the algebras of discrete
animated algebras, is the functor of components: the discretisation inverts every map to
components.

## Main results

* `DerivedGeometry.animatedAlgebras.reflectedAlgebra`: the composite.
* `DerivedGeometry.animatedAlgebras.areNaturallyEquivalent_reflectedAlgebra`: it is `piZero`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat FunctorNerve CoherentNerve

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The presheaves of components, as product-preserving presheaves. -/
def componentsModels : animatedAlgebras k ⟶
    (nerve (AlgebraPresheaf.IsProductPreserving k).FullSubcategory : SSet.{u + 1}) :=
  toNerveFull _ (componentsPresheaves k) (isProductPreserving_componentsPresheaves_vertex k)

/-- On the discrete part these are the presheaves defining the algebras of discrete ones. -/
theorem ι_componentsModels : (discretePart k).ι ≫ componentsModels k = discreteToPresheaves k :=
  rfl

/-- The algebra of the reflection. -/
def reflectedAlgebra : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  reflection k ≫ discreteToAlgebras k

/-- The functor of components is the algebra of the presheaf of components. -/
theorem componentsModels_comp_toAlgebra :
    componentsModels k ≫ nerveMap (AlgebraPresheaf.toAlgebra k) = piZero k := by
  ext d σ
  have h : (componentsPresheaves k).app d σ =
      valuesChain isProductInvariant_componentsFunctor σ := by
    unfold valuesChain valuesFunctor simplexValues
    rw [Category.assoc]
    refine congrArg (fun P : opIndex (PolynomialAlgebraCat k) ⊗ Δ[d.unop.len] ⟶
      (nerve (Type u) : SSet.{u + 1}) => Functor.curry.obj (functorOfMap
      (splitMap (PolynomialAlgebraCat k)ᵒᵖ d.unop.len ≫ P))) ?_
    change uncurry (SSet.yonedaEquiv.symm (((ihom (opIndex (PolynomialAlgebraCat k))).map
      componentsMap.{u}).app d σ.1)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]
    rfl
  exact congrArg (fun c => c ⋙ AlgebraPresheaf.toAlgebra k) (lift_congr h _ _)

/-- A component of the homotopy to the reflection is sent to an isomorphism of presheaves of
components. -/
theorem isIso_componentsPresheaves_track (a : (animatedAlgebras k) _⦋0⦌) :
    IsIso (((componentsPresheaves k).app (op ⦋1⦌) (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const a) ≫ reflectionHomotopy k)) :
        ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 1).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  let τ := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const a) ≫ reflectionHomotopy k)
  suffices ∀ o : (PolynomialAlgebraCat k)ᵒᵖ,
      IsIso ((((componentsPresheaves k).app (op ⦋1⦌) τ :
        ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 1).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).app o) from NatIso.isIso_of_isIso_app _
  intro o
  let f : ((0 : Fin 2), o) ⟶ ((1 : Fin 2), o) :=
    CategoryTheory.Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 o)
  let P := splitMap (PolynomialAlgebraCat k)ᵒᵖ 1 ≫ simplexMap (m := 1)
    (((ihom (opIndex (PolynomialAlgebraCat k))).map componentsMap.{u}).app _ τ.1)
  change IsIso ((functorOfMap P).map f)
  let o₀ : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj o)
  let S := (evaluation k).app _ (o₀, a)
  have hP : P.app (op ⦋1⦌) (nerve.edgeMk ((AsSmall.up
      (C := Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ)).map f)).edge =
        ComposableArrows.mk₁ (componentsFunctor.map (discretiseUnit (spaceObj S))) := by
    have hu : P = splitMap (PolynomialAlgebraCat k)ᵒᵖ 1 ≫
        (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm τ) ≫ evaluation k ≫
          componentsMap.{u} := by
      refine congrArg (splitMap (PolynomialAlgebraCat k)ᵒᵖ 1 ≫ ·) ?_
      change uncurry (SSet.yonedaEquiv.symm _) = _
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, ← uncurry_natural_left_assoc]
      refine congrArg (fun z => uncurry z ≫ componentsMap.{u}) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hu]
    refine Eq.trans ?_ ((congrArg (componentsMap.{u}.app (op ⦋1⦌))
      (transformation_app_edge (C := InfinityCat.Kan.{u}) (D := InfinityCat.Kan.{u})
        (F₀ := EnrichedFunctor.id SSet.{u} InfinityCat.Kan.{u}) (F₁ := discretise.{u})
        discretiseUnit.{u} (isNatural_stationaryUnit _ isNatural_componentsUnit)
        (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
          InfinityCat.Kan.{u} from S))).trans
      ((toNerveApp_ofOrderFunctor isConstantOnEdges_componentsFunctor 1 _).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))
    refine congrArg (componentsMap.{u}.app (op ⦋1⦌)) ?_
    let o₁ : (opIndex (PolynomialAlgebraCat k)) _⦋1⦌ :=
      (opIndex (PolynomialAlgebraCat k)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op o₀
    let a₁ : (animatedAlgebras k) _⦋1⦌ :=
      (animatedAlgebras k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
    let t : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
    refine Eq.trans (congrArg ((evaluation k).app (op ⦋1⦌)) (Prod.ext
      (y := (o₁, (reflectionHomotopy k).app _ (t, a₁))) ?_ ?_)) ?_
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine (congrArg ((SSet.yonedaEquiv.symm τ).app (op ⦋1⦌)) (SSet.stdSimplex.ext _ t
        fun i => by fin_cases i <;> rfl)).trans ?_
      exact Equiv.apply_symm_apply SSet.yonedaEquiv τ
    refine (evaluation_reflectionHomotopy o₁ t a₁).trans ?_
    refine congrArg₂ (fun x y => discretiseHomotopy.app (op ⦋1⦌) (x, y)) ?_ ?_
    · exact (NatTrans.naturality_apply (evaluation k) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((o₀, a) : (opIndex (PolynomialAlgebraCat k) ⊗ animatedAlgebras k) _⦋0⦌)).trans
          (congrArg (fun h => SSet.infinityCategoryOfSpaces.{u}.map h S)
            (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hM := hP.symm.trans (edge_eq_mk₁ ((nerve.edgeMk ((AsSmall.up
    (C := Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ)).map f)).map P))
  have := isIso_componentsFunctor_componentsUnit (spaceObj S)
  have : IsIso (componentsFunctor.map (discretiseUnit (spaceObj S))) := by
    change IsIso (componentsFunctor.map (componentsUnit _ ≫ (discretiseIso _).hom))
    rw [Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this
      ((componentsFunctor.mapIso (discretiseIso (spaceObj S))).isIso_hom)
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (g : X ⟶ Y) (g' : X' ⟶ Y')
      (_ : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') [IsIso g], IsIso g' := by
    intro C _ X Y X' Y' g g' e _
    obtain rfl : X = X' := congrArg (fun z : ComposableArrows C 1 => z.obj 0) e
    obtain rfl : Y = Y' := congrArg (fun z : ComposableArrows C 1 => z.obj 1) e
    obtain rfl : g = g' := eq_of_heq (congr_arg_heq (fun z : ComposableArrows C 1 => z.map' 0 1) e)
    infer_instance
  exact @key _ _ _ _ _ _ _ _ hM this

/-- An edge of a nerve is invertible if its arrow is an isomorphism. -/
private theorem isInvertibleEdge_of_isIso {C : Type (u + 1)} [Category.{u} C]
    {a b : (nerve C : SSet.{u + 1}) _⦋0⦌} {e : Edge a b} {y : ComposableArrows C 1}
    (hy : e.edge = y) (h : IsIso (y.map (homOfLE (Fin.zero_le (1 : Fin 2))))) :
    IsInvertibleEdge e := by
  subst hy
  exact isInvertibleEdge_of_edge_eq
    (f := nerve.edgeMk ((e.edge : ComposableArrows C 1).map (homOfLE (Fin.zero_le (1 : Fin 2)))))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (isInvertibleEdge_edgeMk_of_isIso _)

/-- **The algebra of the reflection is the algebra of components.** -/
theorem areNaturallyEquivalent_reflectedAlgebra :
    AreNaturallyEquivalent (reflectedAlgebra k) (piZero k) := by
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  let e : (AlgebraPresheaf.toPresheaves k).inv ≅ AlgebraPresheaf.toAlgebra k :=
    (AlgebraPresheaf.toPresheaves k).asEquivalence.symm.toAdjunction.leftAdjointUniq
      (AlgebraPresheaf.toAlgebraAdjunction k)
  have h₁ : AreNaturallyEquivalent (componentsModels k)
      (reflection k ≫ discreteToPresheaves k) := by
    refine ⟨(β_ _ _).hom ≫ reflectionHomotopy k ≫ componentsModels k, ?_, ?_, fun a => ?_⟩
    · rw [← Category.assoc, ← Category.assoc, show ι₀ ≫ (β_ (animatedAlgebras k) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        lift_zero_reflectionHomotopy, Category.id_comp]
    · rw [← Category.assoc, show ι₁ ≫ (β_ (animatedAlgebras k) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        lift_one_reflectionHomotopy_assoc, ι_componentsModels]
    · rw [← Category.assoc, show lift (SSet.const a) (𝟙 Δ[1]) ≫
          (β_ (animatedAlgebras k) Δ[1]).hom = lift (𝟙 Δ[1]) (SSet.const a) from
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), ← Category.assoc,
        SSet.yonedaEquiv_comp]
      let y : ComposableArrows (AlgebraPresheaf.IsProductPreserving k).FullSubcategory 1 :=
        (componentsModels k).app (op ⦋1⦌) (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const a) ≫
          reflectionHomotopy k))
      have : IsIso ((AlgebraPresheaf.IsProductPreserving k).ι.map
          (y.map (homOfLE (Fin.zero_le (1 : Fin 2))))) := isIso_componentsPresheaves_track k a
      have : IsIso (y.map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
        isIso_of_reflects_iso _ (AlgebraPresheaf.IsProductPreserving k).ι
      exact isInvertibleEdge_of_isIso (y := y) rfl this
  have h₂ := (areNaturallyEquivalent_nerveMap e).comp_left
    (reflection k ≫ discreteToPresheaves k)
  refine h₂.trans ?_
  rw [← componentsModels_comp_toAlgebra]
  exact h₁.symm.comp_right _

end DerivedGeometry.animatedAlgebras

end
