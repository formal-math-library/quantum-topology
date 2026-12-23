import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.PerfectSheaves
import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.FamilySheaves.Extensions
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.InfinityCat.Proofs.InvertibleFromAdjoint
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointSquareColimits

/-!
# Exchange of pushforwards over a slice

In a commutative square `a ≫ z = f ≫ g` of maps over the parameters let the sheaves below and on
the source of `z` be compactly generated with dualisable compact objects, as on a slice and on a
perfect stack.  If pushforward along `g` is conservative, those along `g`, `a` and `z` preserve
small colimits and pushforward along `g` commutes with pullback along `z`, then pushforward along
`z` commutes with pullback along `g`; the source of `a` need not be perfect (Ben-Zvi, Francis and
Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.IsModuleFamily.isExchangeEquivalence_of_square`: base change.
* `InfinityCat.FamilySheaves.IsModuleFamily.satisfiesProjectionFormula_of_conservative`: maps to
  a target with a conservative pushforward to perfect sheaves satisfy the projection formula.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace InfinityCat.FamilySheaves.IsModuleFamily

open Operators

variable {M S K L K' L' : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p) {v : K ⟶ S}

section Square

variable {z : L ⟶ K} {g : K' ⟶ K} {a : L' ⟶ L} {f : L' ⟶ K'} (w : a ≫ z = f ≫ g)
  {G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
  (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom)
  {Gg : underlyingQCat (sheaves hp.family (g ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
  (adjg : InfinityCat.Adjunction (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v)) Gg)
  (hg : SSet.PreservesSmallColimits.{u} Gg.hom) (hgc : IsConservative Gg.hom)
  {Ga : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
    underlyingQCat (sheaves hp.family (z ≫ v))}
  (adja : InfinityCat.Adjunction (pullbackFunctor hp.family a (square_comp w v)) Ga)
  (ha : SSet.PreservesSmallColimits.{u} Ga.hom)
  {Gf : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
    underlyingQCat (sheaves hp.family (g ≫ v))}
  (adjf : InfinityCat.Adjunction
    (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) Gf)

omit [Quasicategory S] in
include w in
/-- The pullbacks along a commutative square commute, as monoidal functors. -/
theorem pullback_square_eq :
    FamilySheaves.pullback p g (rfl : g ≫ v = g ≫ v) ≫
        FamilySheaves.pullback p f (rfl : f ≫ g ≫ v = f ≫ g ≫ v) =
      FamilySheaves.pullback p z (rfl : z ≫ v = z ≫ v) ≫
        FamilySheaves.pullback p a (square_comp w v) :=
  pullback_square w.symm

include hG hg hgc ha adj adjg adja adjf in
/-- Pushforward along the side opposite to one that preserves colimits does too. -/
theorem preservesSmallColimits_of_square : SSet.PreservesSmallColimits.{u} Gf.hom :=
  Adjunction.preservesSmallColimits_of_square adjg adjf adj adja
    (underlyingFunctor_square (isSymmetricMonoidalFunctor_pullback hp.family z rfl)
      (isSymmetricMonoidalFunctor_pullback hp.family g rfl)
      (isSymmetricMonoidalFunctor_pullback hp.family a (square_comp w v))
      (isSymmetricMonoidalFunctor_pullback hp.family f rfl) (pullback_square_eq w))
    (fun _ hT => hp.hasColimitsOfShape_sheaves _ hT)
    (fun _ hT => hp.hasColimitsOfShape_sheaves _ hT) hG ha hg hgc

variable (hK : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v)))
  (hKd : ∀ x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family v).proj x)
  (hpa : SatisfiesProjectionFormula
    (isSymmetricMonoidalFunctor_pullback hp.family a (square_comp w v)) adja)

include hG hg hgc hK hKd hpa in
/-- **Base change.**  The exchange map of pushforward along `z` past pullback along `g` is
invertible if that of pushforward along `g` past pullback along `z` is and pullback along `a`
satisfies the projection formula. -/
theorem isExchangeEquivalence_of_square
    (he : IsExchangeEquivalence adjg adja (pullbackFunctor hp.family z rfl)
      (pullbackFunctor hp.family f rfl)
      (fst _ Δ[1] ≫ (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v) ≫
        pullbackFunctor hp.family a (square_comp w v)).hom)) :
    IsExchangeEquivalence adj adjf (pullbackFunctor hp.family g rfl)
      (pullbackFunctor hp.family a (square_comp w v))
      (fst _ Δ[1] ≫ (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v) ≫
        pullbackFunctor hp.family f rfl).hom) := by
  obtain ⟨e₀, he₀⟩ := exists_unitObject (sheaves hp.family (g ≫ v))
  obtain ⟨d, hd, hdi⟩ := he
  exact Operators.isExchangeEquivalence_of_projectionFormula
    (isSymmetricMonoidalFunctor_pullback hp.family z rfl)
    (isSymmetricMonoidalFunctor_pullback hp.family g rfl)
    (isSymmetricMonoidalFunctor_pullback hp.family a (square_comp w v))
    (isSymmetricMonoidalFunctor_pullback hp.family f rfl) adj adjg adja adjf
    (pullback_square_eq w) (hp.satisfiesProjectionFormula_sheaves z rfl hK hKd adj hG)
    (hp.satisfiesProjectionFormula_sheaves g rfl hK hKd adjg hg) hpa hgc hd he₀
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (Eq.refl (SSet.yonedaEquiv _)) (hdi _))

include adjg in
omit hK hKd hpa in
/-- Pullback along `z` keeps the counits of pointwise pushforward along `g` final, the corner of
the square being read over the composite through `g`. -/
theorem isStronglyFinal_mapSquare_pointwise [Quasicategory K] [Quasicategory L]
    (hz : leftFibrations z) (hsq : IsPullback f a g z) (hP : HasPointwisePushforward p v g)
    (y : (underlyingQCat (sheaves hp.family (g ≫ v))).obj _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)).hom
      (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)).hom
        (pullbackFunctor_square hp.family w).symm rfl).app _ (adjg.counitObject y)) := by
  have key : ∀ (x : L' ⟶ S) (ha : a ≫ z ≫ v = x) (hf : f ≫ g ≫ v = x)
      (e : (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v)).hom ≫
          (pullbackFunctor hp.family f hf).hom =
        (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)).hom ≫
          (pullbackFunctor hp.family a ha).hom),
      IsStronglyFinal ((overObjects.mapSquare
        (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)).hom
        (pullbackFunctor hp.family f hf).hom e rfl).app _ (adjg.counitObject y)) := by
    rintro _ rfl hf e
    exact isStronglyFinal_mapSquare_counitObject hp.family g hP adjg hz hsq y
  exact key _ (square_comp w v) rfl (pullbackFunctor_square hp.family w).symm

include hG hg hgc adjg adjf hK hKd hpa in
/-- **One slice.**  Pullback along `g` keeps the counits of pushforward along `z` final when
pushforward along `g` is pointwise. -/
theorem isStronglyFinal_mapSquare_of_square [Quasicategory K] [Quasicategory L]
    (hz : leftFibrations z) (hsq : IsPullback f a g z) (hP : HasPointwisePushforward p v g)
    (d : (underlyingQCat (sheaves hp.family (z ≫ v))).obj _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v)).hom
      (pullbackFunctor hp.family a (square_comp w v)).hom (pullbackFunctor_square hp.family w)
        rfl).app _ (adj.counitObject d)) :=
  Adjunction.isStronglyFinal_mapSquare_counitObject adj adjf
    (pullbackFunctor hp.family g rfl) (pullbackFunctor hp.family a (square_comp w v))
    (pullbackFunctor_square hp.family w)
    (hp.isExchangeEquivalence_of_square w adj hG adjg hg hgc adja adjf hK hKd hpa
      (Adjunction.isExchangeEquivalence_of_isStronglyFinal adjg adja
        (pullbackFunctor hp.family z rfl) (pullbackFunctor hp.family f rfl)
        (pullbackFunctor_square hp.family w).symm
        (hp.isStronglyFinal_mapSquare_pointwise w adjg hz hsq hP))) d

end Square

variable {N : SSet.{u + 1}} {x : N ⟶ S} {w : L ⟶ S}

include hp in
/-- **The projection formula to a target with conservative pushforward**: if compact sheaves on
`v` are dualisable and generate and pushforward along `z` preserves colimits and is conservative,
then pullback along every map to the source of `z` satisfies the projection formula as soon as a
right adjoint preserves colimits. -/
theorem satisfiesProjectionFormula_of_conservative (z : L ⟶ K) (h : z ≫ v = w)
    (hK : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v)))
    (hKd : ∀ x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family v).proj x)
    {G : underlyingQCat (sheaves hp.family w) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) (hGc : IsConservative G.hom)
    (a : N ⟶ L) (ha₀ : a ≫ w = x)
    {Ga : underlyingQCat (sheaves hp.family x) ⟶ underlyingQCat (sheaves hp.family w)}
    (adja : InfinityCat.Adjunction (pullbackFunctor hp.family a ha₀) Ga)
    (ha : SSet.PreservesSmallColimits.{u} Ga.hom) :
    SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hp.family a ha₀) adja := by
  have hsm := isSymmetricMonoidalFunctor_pullback hp.family a ha₀
  have : Quasicategory (underlying (sheaves hp.family w).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family w)).property
  have : Quasicategory (underlying (sheaves hp.family x).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family x)).property
  intro M N
  refine ⟨Operators.exists_isProjectionMap _ adja M N, fun P Q d hd => ?_⟩
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (sheaves hp.family w)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct (sheaves hp.family x)
  obtain ⟨τ, e₀, e₁, hτ⟩ := Operators.exists_projectionTransformation hsm adja hT hT' M (𝟙 _)
  have h₀ : SSet.PreservesSmallColimits.{u} (ι₀ ≫ τ) :=
    e₀ ▸ (hp.preservesColimitsInEachVariable_sheaves w T hT).2 _
  have h₁ : SSet.PreservesSmallColimits.{u} (ι₁ ≫ τ) := by
    rw [e₁, Category.id_comp]
    have e : lift (SSet.const M) (underlyingFunctor hsm).hom ≫ T' ≫ Ga.hom =
        (underlyingFunctor hsm).hom ≫ (lift (SSet.const M) (𝟙 _) ≫ T') ≫ Ga.hom := by
      rw [Category.assoc (lift _ _), comp_lift_assoc, comp_const, Category.comp_id]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp ((preservesSmallColimits_iff _).2
      fun _ _ _ _ hh => adja.isColimitCocone_comp hh)
      (PresentableObj.preservesSmallColimits_comp
        ((hp.preservesColimitsInEachVariable_sheaves x T' hT').2 M) ha)
  have : Quasicategory (underlyingQCat (sheaves hp.family v)).obj :=
    (underlyingQCat (sheaves hp.family v)).property
  let F := (pullbackFunctor hp.family z h).hom
  have hF : SSet.PreservesSmallColimits.{u} F :=
    hp.preservesSmallColimits_pullbackFunctor z h
  -- invertible at the pullbacks of all sheaves below
  have hinv : IsInvertibleTransformation (F ▷ Δ[1] ≫ τ) := by
    refine hK.isInvertibleTransformation _ ?_ ?_ fun s hs => ?_
    · rw [ι₀_comp_assoc]
      exact PresentableObj.preservesSmallColimits_comp hF h₀
    · rw [ι₁_comp_assoc]
      exact PresentableObj.preservesSmallColimits_comp hF h₁
    · obtain ⟨P', Q', d', hd'⟩ := Operators.exists_isProjectionMap hsm adja M (F.app _ s)
      have := (hτ (F.app _ s) P' Q' d' hd').1 (Operators.isInvertibleEdge_projectionMap _ adja hd'
        (Operators.isDualisable_map (isSymmetricMonoidalFunctor_pullback hp.family z h)
          (hKd s hs)))
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := Edge.mk' _)
        (HoCat.component_whiskerRight τ F s).symm this
  refine (hτ N P Q d hd).2 ?_
  exact isInvertibleTransformation_of_adjunction
    InfinityFoundations.exists_isTriangulated_hoFunctor (hp.isStableCategory_sheaves v)
    (C := underlyingQCat (sheaves hp.family v)) (D := underlyingQCat (sheaves hp.family w))
    (E := underlyingQCat (sheaves hp.family w))
    (hp.isStableCategory_sheaves w) (hp.isStableCategory_sheaves w) hK.2.1
    (hp.isCocomplete_sheaves w) adj hG hGc
    (F₀ := ObjectProperty.homMk (ι₀ ≫ τ)) (F₁ := ObjectProperty.homMk (ι₁ ≫ τ)) h₀ h₁ τ rfl rfl
    (fun c => (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
        (HoCat.component_whiskerRight τ F c) (hinv c))) N

end InfinityCat.FamilySheaves.IsModuleFamily

end
