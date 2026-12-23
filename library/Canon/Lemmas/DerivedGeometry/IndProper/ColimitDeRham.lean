import Canon.Lemmas.DerivedGeometry.ReducedPoints.CorepresentedColimit
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamElements
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The de Rham prestack of an ind-proper fibre product

Let the fibre product of `f : Y ⟶ Z` with a point over a reduced algebra of finite type `R` be,
over reduced algebras of finite type, a filtered colimit of schemes proper over `Spec R`.  For
`Y` and `Z` preserving filtered colimits of discrete algebras its de Rham prestack is then
pointwise equivalent to that of the colimit of functors of points, over an equivalence of the de
Rham prestack of `Spec R` with that of its functor of points.

## Main results

* `ReducedPoints.isWeakEquivalence_start_spec`: affine prestacks of finite presentation.
* `DerivedGeometry.Prestack.exists_deRham_colimit`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  AlgebraicGeometry InfinityCat DerivedGeometry

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- A scheme proper over the spectrum of an algebra of finite type is locally of finite
presentation over a noetherian ring. -/
theorem locallyOfFinitePresentation_of_isProper [IsNoetherianRing k]
    {R : (reducedFiniteType k).FullSubcategory}
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R.obj)) (hq : IsProper q.left) :
    LocallyOfFinitePresentation X.hom := by
  have := locallyOfFinitePresentation_algSpec R
  have : LocallyOfFiniteType X.hom := by
    rw [← Over.w q]
    infer_instance
  infer_instance

/-- **The points of an affine prestack of finite presentation over reduced algebras take the
subalgebras of finite type to a colimit.** -/
theorem isWeakEquivalence_start_spec [IsNoetherianRing k]
    (R : (reducedFiniteType k).FullSubcategory) (A : CommAlgCat.{u} k) [IsReduced A] :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (redBase (Prestack.Spec
        ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) := by
  let R' : RedAlg k := (finiteTypeToRed k).obj R
  let B := (nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ R')
  have hB : (reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) = B :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [hB]
  have := animatedAlgebras.quasicategory k
  exact isWeakEquivalence_start_of_isStronglyInitial R
    ⟨(Prestack.Spec.identityPoint B, ComposableArrows.mk₀ R'),
      Prestack.Spec.proj_identityPoint B⟩
    (InfinityCat.HomInitial.isStronglyInitial_identity _) rfl A

end ReducedPoints

namespace DerivedGeometry.Prestack

open ReducedPoints

variable {k : Type u} [CommRing k] [IsNoetherianRing k] {Y Z : Prestack k}

/-- **The de Rham prestack of an ind-proper fibre product is that of the colimit.** -/
theorem exists_deRham_colimit (hY : PreservesFilteredColimitsOfTruncated 0 Y)
    (hZ : PreservesFilteredColimitsOfTruncated 0 Z) (f : Y ⟶ Z)
    {R : (reducedFiniteType k).FullSubcategory}
    (s : Spec ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ⟶ Z)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (q : D ⟶ (Functor.const J).obj ((algSpec (CommRingCat.of k)).obj (op R.obj)))
    (hq : ∀ a, IsProper (q.app a).left)
    {e₀ : (restrictedPoints (Spec ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R))) (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj
        ((algSpec (CommRingCat.of k)).obj (op R.obj))).Elements}
    {e : (restrictedPoints (fibreProduct f s) (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙
        colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k))).Elements}
    (he₀ : IsEquivalenceOver (restrictedPoints.base _ _) (elementsProjection _) e₀)
    (he : IsEquivalenceOver (restrictedPoints.base _ _) (elementsProjection _) e)
    (hsq : e ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedFiniteType k).ι
        (colimit.desc (D ⋙ Scheme.schemePoints (CommRingCat.of k))
          ((Scheme.schemePoints (CommRingCat.of k)).mapCocone (Cocone.mk _ q))))) =
      restrictedPointsMap (fibreProduct.snd f s) _ ≫ e₀) :
    ∃ (Ψ₀ : deRham (Spec ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))) ⟶
        (functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj
          ((algSpec (CommRingCat.of k)).obj (op R.obj))))
      (Ψ : deRham (fibreProduct f s) ⟶
        (functorDeRham k).obj (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k)))),
      IsPointwiseEquivalence Ψ₀ ∧ IsPointwiseEquivalence Ψ ∧
        Ψ ≫ (functorDeRham k).map (colimit.desc (D ⋙ Scheme.schemePoints (CommRingCat.of k))
            ((Scheme.schemePoints (CommRingCat.of k)).mapCocone (Cocone.mk _ q))) =
          deRhamMap (fibreProduct.snd f s) ≫ Ψ₀ := by
  have := locallyOfFinitePresentation_algSpec R
  have := fun a => locallyOfFinitePresentation_of_isProper (q.app a) (hq a)
  have hl : ∀ {W : Prestack k}, PreservesFilteredColimitsOfTruncated 0 W →
      ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd (redBase W) (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) :=
    fun hW A _ => isWeakEquivalence_start_subCocone_of_isPullback A
      (isPullback_fibreProduct _ _) (isWeakEquivalence_subalgebras_of_laft hW A)
  have hP := fun (A : CommAlgCat.{u} k) [IsReduced A] =>
    isWeakEquivalence_start_fibreProduct f s A (hl hY A) (isWeakEquivalence_start_spec R A)
      (hl hZ A)
  obtain ⟨η₀, hη₀, hr₀, hw₀⟩ := exists_map_reduced e₀ he₀
    (fun A _ => isWeakEquivalence_start_spec R A)
    (fun A _ g => Scheme.exists_subalgebra_point g)
    (fun A _ S a b h => Scheme.exists_subalgebra_point_eq a b h)
  obtain ⟨η, hη, hr, hw⟩ := exists_map_reduced e he (fun A _ => hP A)
    (fun A _ g => Scheme.exists_subalgebra_colimit_point D g)
    (fun A _ S a b h => Scheme.exists_subalgebra_colimit_point_eq D a b h)
  exact ⟨deRhamOfReduced η₀ hη₀, deRhamOfReduced η hη,
    isWeakEquivalence_fibre_deRhamOfReduced η₀ hη₀ hw₀,
    isWeakEquivalence_fibre_deRhamOfReduced η hη hw,
    (deRhamMap_deRhamOfReduced η hη (fibreProduct.snd f s) _ η₀ hη₀
      (reducedSquare_of_finiteType (fun A _ => hP A) _ _ hη hη₀ hr hr₀ hsq)).symm⟩

end DerivedGeometry.Prestack

end
