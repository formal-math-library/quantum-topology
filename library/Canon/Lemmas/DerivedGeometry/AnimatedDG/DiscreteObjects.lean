import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteAdjunction
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence

/-!
# Discrete animated algebras are commutative algebras

An animated algebra is discrete when each of its values is homotopy equivalent to the discrete
space of its components.  The embedding of commutative algebras is an equivalence onto the full
subcategory of these.

## Main results

* `DerivedGeometry.exists_isEquivalence_toDiscrete`: the equivalence.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet CoherentNerve InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The space at a polynomial algebra, as a Kan complex. -/
def valueKan (P : algebraIndex k ⟶ SSet.infinityCategoryOfSpaces.{u})
    (a : (algebraIndex k) _⦋0⦌) : Kan.{u} :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from
    P.app _ a).obj ⟨⟨0⟩⟩

/-- The animated algebras all of whose values are homotopy discrete. -/
def discreteVertices : Set ((presheafQCat k).obj _⦋0⦌) :=
  {v | v ∈ animatedVertices k ∧
    ∀ a, IsHomotopyEquivalence (componentsUnit (valueKan k (SSet.homOfVertex v) a)).hom}

/-- The discrete values of a product-preserving presheaf are homotopy discrete. -/
theorem discreteValues_mem_discreteVertices
    (x : (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) _⦋0⦌)
    (hx : AlgebraPresheaf.IsProductPreserving k (nerveEquiv x)) :
    (discreteValues k).hom.app _ x ∈ discreteVertices k := by
  have h := discreteValues_vertex k x
  refine ⟨?_, fun a => ?_⟩
  · exact (congrArg (IsProductPreservingAlgebra k) h).mpr
      (isProductPreservingAlgebra_discrete k hx)
  · refine (congrArg (fun P => IsHomotopyEquivalence (componentsUnit (valueKan k P a)).hom)
      h).mpr ?_
    have : IsIso (componentsUnit
        (valueKan k (FunctorNerve.mapOfFunctor (nerveEquiv x) ≫ discreteMap) a)).hom := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      refine ⟨fun s t hst => ?_, fun c => ?_⟩
      · exact congrArg (componentsConstantIso.{u}.hom.app _) hst
      · induction c using π₀.rec with
        | mk s => exact ⟨s, rfl⟩
    exact isHomotopyEquivalence_of_isIso _

/-- The homotopy from a functor to spaces to its discrete values of components. -/
def valuesUnit : (presheafQCat k).obj ⊗ Δ[1] ⟶ (presheafQCat k).obj :=
  postcompTransformation (algebraIndex k) componentsTransformation.{u}

/-- The homotopy from components of discrete values to the presheaf. -/
def valuesCounit :
    (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) :=
  (FunctorNerve.ofFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)) ▷ Δ[1] ≫
    postcompTransformation (algebraIndex k) (nerveHomotopy componentsConstantIso.{u}.hom) ≫
      FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)

/-- The first homotopy starts at the identity. -/
theorem ι₀_valuesUnit : ι₀ ≫ valuesUnit k = 𝟙 _ :=
  (componentsAdjunction.{u}.funQCat (algebraIndex k)).ι₀_unit

/-- The first homotopy ends at the discrete values of components. -/
theorem ι₁_valuesUnit :
    ι₁ ≫ valuesUnit k = (componentsValues k).hom ≫ (discreteValues k).hom :=
  (componentsAdjunction.{u}.funQCat (algebraIndex k)).ι₁_unit.trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) FunctorNerve.toFunctorNerve_ofFunctorNerve).trans
        (Category.id_comp _))))).symm)

/-- The second homotopy starts at components of discrete values. -/
theorem ι₀_valuesCounit :
    ι₀ ≫ valuesCounit k = (discreteValues k).hom ≫ (componentsValues k).hom :=
  (ι₀_comp_assoc _ _).trans ((congrArg (FunctorNerve.ofFunctorNerve _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ FunctorNerve.toFunctorNerve _ _)
      (componentsAdjunction.{u}.funQCat (algebraIndex k)).ι₀_counit))).trans
    ((Category.assoc _ _ _).trans (congrArg (FunctorNerve.ofFunctorNerve _ _ ≫ ·)
      (Category.assoc _ _ _).symm)).symm)

/-- The second homotopy ends at the identity. -/
theorem ι₁_valuesCounit : ι₁ ≫ valuesCounit k = 𝟙 _ :=
  (ι₁_comp_assoc _ _).trans ((congrArg (FunctorNerve.ofFunctorNerve _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ FunctorNerve.toFunctorNerve _ _)
      (componentsAdjunction.{u}.funQCat (algebraIndex k)).ι₁_counit).trans
        (Category.id_comp _)))).trans FunctorNerve.ofFunctorNerve_toFunctorNerve)

/-- The first homotopy is invertible at the functors with homotopy discrete values. -/
theorem isInvertibleEdge_valuesUnit (v : (presheafQCat k).obj _⦋0⦌)
    (hv : v ∈ discreteVertices k) :
    InfinityCat.IsInvertibleEdge
      (Edge.mk' (yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ valuesUnit k))) := by
  have hs : Quasicategory spacesQCat.{u}.obj := spacesQCat.{u}.property
  exact isInvertibleEdge_mk'_of_isInvertibleEdge
    (isInvertibleEdge_postcompTransformation _ v fun a =>
      isInvertibleEdge_componentsTransformation _ (hv.2 a))

/-- The second homotopy is invertible. -/
theorem isInvertibleEdge_valuesCounit
    (x : (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsInvertibleEdge
      (Edge.mk' (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ valuesCounit k))) := by
  refine isInvertibleEdge_mk'_of_isInvertibleEdge ?_
  unfold valuesCounit
  rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact LocalizationExistence.isInvertibleEdge_app _
    (isInvertibleEdge_postcompTransformation _ _ fun a => isInvertibleEdge_componentsCounit _)

/-- Commutative algebras are equivalent to the discrete animated algebras, compatibly with the
embedding of algebras as discrete animated algebras. -/
theorem exists_isEquivalence_toDiscrete :
    ∃ J : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k) : SSet.{u + 1}),
      J ≫ (InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)).ι =
        animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.ι k ∧
      InfinityCat.IsEquivalence J := by
  have hq : Quasicategory (presheafQCat k).obj := (presheafQCat k).property
  let N : SSet.{u + 1} := nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u)
  let Q : Set (N _⦋0⦌) := nerveVertices (AlgebraPresheaf.IsProductPreserving k)
  have hF : ∀ v ∈ discreteVertices k, (componentsValues k).hom.app _ v ∈ Q := fun v hv =>
    (congrArg (AlgebraPresheaf.IsProductPreserving k) (componentsValues_vertex k v)).mpr
      (isProductPreserving_componentsPresheaf k _ hv.1)
  have hG : ∀ x ∈ Q, (discreteValues k).hom.app _ x ∈ discreteVertices k := fun x hx =>
    discreteValues_mem_discreteVertices k x hx
  obtain ⟨G', hG', heG⟩ := exists_isEquivalence_restrict_fullSubcomplex_right (valuesUnit k)
    (valuesCounit k) (ι₀_valuesUnit k) (ι₁_valuesUnit k) (ι₀_valuesCounit k)
    (ι₁_valuesCounit k)
    hF hG (isInvertibleEdge_valuesUnit k) fun x _ => isInvertibleEdge_valuesCounit k x
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  have hn : InfinityCat.IsEquivalence
      (nerveToFull (AlgebraPresheaf.IsProductPreserving k)) :=
    ⟨inferInstance, heG.1, fullToNerve _,
      by rw [nerveToFull_fullToNerve]; exact areNaturallyEquivalent_refl _,
      by rw [fullToNerve_nerveToFull]; exact areNaturallyEquivalent_refl _⟩
  refine ⟨nerveMap (AlgebraPresheaf.toPresheaves k) ≫ nerveToFull _ ≫ G', ?_,
    (isEquivalence_nerveMap_of_isEquivalence _).comp (hn.comp heG)⟩
  refine Eq.trans ?_ (ofAlgebraFunctor_ι k).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) hG'))).trans ?_)
  rfl

end DerivedGeometry

end
