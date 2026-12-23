import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDensity
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DiscreteUniversal
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialPoints
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Subdiagram.Products
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Polynomial algebras are dense in animated algebras

The restricted Yoneda functor takes a polynomial algebra to the functor of maps into it, with
discrete values, and the value at a polynomial algebra is corepresented by that algebra, so the
identities are universal points and every animated algebra is the colimit of the polynomial
algebras over it.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.3 and Proposition 5.5.8.10.

## Main results

* `DerivedGeometry.polynomialYoneda k`: the polynomial algebras in the dg algebras.
* `DerivedGeometry.isColimitCocone_commaCone_polynomial`: their images are dense.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve mapOfFunctor)
open InfinityCat.KanExtensions (commaCone)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The polynomial algebras, in the infinity-category of dg algebras. -/
def polynomialYoneda : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ DGAlgebra k :=
  mapOfFunctor (polynomialInclusion k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj

variable {k}

/-- The value at a polynomial algebra is the functor of its points. -/
theorem polynomialYoneda_evalAt (a : PolynomialAlgebraCat k) :
    (polynomialYoneda k ≫ toPresheaves k) ≫
        evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      mapOfFunctor (polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt a)) ≫
        CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  rw [Category.assoc, toPresheaves, curry_comp_evalAt]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  rfl

/-- The functor of a polynomial algebra is the functor of its points. -/
theorem homOfVertex_polynomialYoneda (a : PolynomialAlgebraCat k) :
    homOfVertex ((polynomialYoneda k ≫ toPresheaves k).app _
        (nerveEquiv.symm (AsSmall.up.obj a))) =
      mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
        CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  refine (toPresheaves_vertex _).trans ?_
  rfl

variable (k) [Algebra ℚ k]

/-- The identity is a point universal both for the functor of points of a polynomial algebra and
for the functor of values at that algebra. -/
theorem exists_universal_points (a : PolynomialAlgebraCat k) :
    ∃ (η₁ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        ((mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _
            (nerveEquiv.symm (AsSmall.up.obj (op a)))))
      (η₂ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        ((mapOfFunctor (polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt a)) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _
            (nerveEquiv.symm (AsSmall.up.obj a)))),
      η₁.edge = η₂.edge ∧
        IsUniversalArrow (mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}) η₁ ∧
        IsUniversalArrow
          (mapOfFunctor (polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt a)) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}) η₂ := by
  let q := pointHom (T := a ⟶ a) (𝟙 a) ≫ constantPoints a a
  obtain ⟨η₁, e₁⟩ : ∃ η : Edge (X := SSet.infinityCategoryOfSpaces.{u})
      SSet.kanComplexNerve.point.{u}
        ((mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _
            (nerveEquiv.symm (AsSmall.up.obj (op a)))),
      η.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ q) :=
    ⟨Edge.mk _ (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl), rfl⟩
  obtain ⟨η₂, e₂⟩ : ∃ η : Edge (X := SSet.infinityCategoryOfSpaces.{u})
      SSet.kanComplexNerve.point.{u}
        ((mapOfFunctor (polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt a)) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _
            (nerveEquiv.symm (AsSmall.up.obj a))),
      η.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ q) :=
    ⟨Edge.mk _ (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl), rfl⟩
  exact ⟨η₁, η₂, e₁.trans e₂.symm,
    isUniversalArrow_of_corepresentable _ (yoneda.obj a) (polynomialPointsIn a)
      (fun b => isHomotopyEquivalence_constantPoints a b.unop) (op a) (𝟙 a)
      (fun b => ⟨fun f g h => Quiver.Hom.unop_inj (by simpa using h),
        fun g => ⟨g.op, by simp⟩⟩) η₁ e₁,
    isUniversalArrow_of_corepresentable _ (coyoneda.obj (op a)) (polynomialPointsOut a)
      (fun b => isHomotopyEquivalence_constantPoints b a) a (𝟙 a)
      (fun b => ⟨fun f g h => by simpa using h, fun g => ⟨g, by simp⟩⟩) η₂ e₂⟩

/-- The functors of points of polynomial algebras are dense in all functors on polynomial
algebras. -/
theorem isExtendedAt_proj_polynomial
    [Quasicategory ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u})]
    (G : ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    KanExtensions.IsExtendedAt (mapCollage.IsSource (polynomialYoneda k ≫ toPresheaves k))
      (mapCollage.proj (polynomialYoneda k ≫ toPresheaves k))
      ((mapCollage.inclBase (polynomialYoneda k ≫ toPresheaves k)).app _ G) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : ∀ n, Small.{u} ((opIndex (PolynomialAlgebraCat k)).obj n) :=
    CoherentNerve.Subdiagram.small_opIndex _
  refine isExtendedAt_proj_of_universal_points _ (fun x => ?_) G
  obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ : ∃ a, AsSmall.up.obj (op a) = a' := ⟨(AsSmall.down.obj a').unop, rfl⟩
  refine ⟨nerveEquiv.symm (AsSmall.up.obj a), ?_⟩
  obtain ⟨η₁, η₂, he, h₁, h₂⟩ := exists_universal_points k a
  have key : ∀ {D : SSet.{u + 1}} {P P' : D ⟶ SSet.infinityCategoryOfSpaces.{u}} {d : D _⦋0⦌}
      (e : Edge SSet.kanComplexNerve.point.{u} (P'.app _ d)), P = P' → IsUniversalArrow P' e →
      ∃ e' : Edge SSet.kanComplexNerve.point.{u} (P.app _ d),
        e'.edge = e.edge ∧ IsUniversalArrow P e' := by
    rintro D P _ d e rfl h
    exact ⟨e, rfl, h⟩
  obtain ⟨e₁, he₁, hu₁⟩ := key η₁ (homOfVertex_polynomialYoneda a) h₁
  obtain ⟨e₂, he₂, hu₂⟩ := key η₂ (polynomialYoneda_evalAt a) h₂
  exact ⟨e₁, e₂, (he₁.trans he).trans he₂.symm, hu₁, hu₂⟩

/-- Polynomial algebras are dense in animated algebras: every animated algebra is the colimit of
the polynomial algebras over it. -/
theorem isColimitCocone_commaCone_polynomial [Quasicategory (animatedAlgebras k)]
    (F : (animatedAlgebras k) _⦋0⦌) :
    IsColimitCocone (commaCone (polynomialYoneda k ≫ toAnimated k) F) F := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) := inferInstance
  let ι : animatedAlgebras k ⟶
      (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
    animatedAlgebras.ι k
  have hι : SSet.IsFullInclusion ι := isFullInclusion_infinityCat_fullSubcomplex _
  have h := isExtendedAt_proj_polynomial k (ι.app _ F)
  have e : polynomialYoneda k ≫ toPresheaves k = (polynomialYoneda k ≫ toAnimated k) ≫ ι := rfl
  rw [e] at h
  exact (isExtendedAt_proj_iff (polynomialYoneda k ≫ toAnimated k) F).1
    (isExtendedAt_proj_of_fullInclusion _ hι h)

end DerivedGeometry

end
