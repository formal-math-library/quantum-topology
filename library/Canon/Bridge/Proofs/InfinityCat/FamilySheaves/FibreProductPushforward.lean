import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.FamilySheaves.Colimits
import Canon.Lemmas.InfinityCat.FamilySheaves.Extensions
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SliceBaseChange

/-!
# Pushforward of sheaves of a family of modules from the slices of the target

Let `v : K ⟶ S` be parameters, `z : L ⟶ K` a map, and let every vertex of `K` be the image of a
strongly initial vertex of a slice, a left fibration over `K`.  If pushforward along the base
changes of `z` to the slices is pointwise, then so is pushforward along `z`; it commutes with
restriction to left fibrations over `K`, and it preserves small colimits when those along the
base changes do (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.hasPointwisePushforward_of_slices`: pointwise pushforward.
* `InfinityCat.FamilySheaves.areNaturallyEquivalent_pushforward_restrict`: restriction to slices.
* `InfinityCat.FamilySheaves.IsModuleFamily.exists_cocontinuous_pushforward_of_slices`: the
  colimit preserving right adjoint.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.MarkedPair InfinityCat.LocalComma InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace InfinityCat.FamilySheaves

section Pointwise

variable {M S K L : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory K]
  (hp : IsCoCartesianFamily p) {v : K ⟶ S} {z : L ⟶ K}

include hp in
/-- **Pushforward is pointwise if it is so over the slices of the target.** -/
theorem hasPointwisePushforward_of_slices
    (h : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
      (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
        IsStronglyInitial x ∧ HasPointwisePushforward p (g ≫ v) f) :
    HasPointwisePushforward p v z := by
  have hs : HasSliceFinals (oneProj p) v z := fun c => by
    obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf⟩ := h c
    exact ⟨U, L', g, f, a, hsq, x, hg, hgx, hx, hf⟩
  intro d
  obtain ⟨t, -, ht⟩ := hs.exists_isPointwiseFinal_toComma (isCoCartesianFibration_oneProj hp.1) d
  exact ⟨t, ht⟩

variable (hext : HasPointwisePushforward p v z)
  {G : underlyingQCat (sheaves hp (z ≫ v)) ⟶ underlyingQCat (sheaves hp v)}
  (adj : InfinityCat.Adjunction (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)) G)

include hext adj in
/-- **Restriction to a slice**: pointwise pushforward followed by pullback along a left fibration
is pullback followed by pushforward. -/
theorem areNaturallyEquivalent_pushforward_restrict {K' L' : SSet.{u}} [Quasicategory K']
    {g : K' ⟶ K} {f : L' ⟶ K'} {a : L' ⟶ L} (hg : leftFibrations g) (hsq : IsPullback a f z g)
    {G' : underlyingQCat (sheaves hp (f ≫ g ≫ v)) ⟶ underlyingQCat (sheaves hp (g ≫ v))}
    (adj' : InfinityCat.Adjunction
      (pullbackFunctor hp f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) G') :
    AreNaturallyEquivalent (G.hom ≫ (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom)
      ((pullbackFunctor hp a (square_comp hsq.w v)).hom ≫ G'.hom) := by
  obtain ⟨d, ⟨-, -, h₀, h₁, -⟩, hd⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)) (pullbackFunctor hp a (square_comp hsq.w v))
    (pullbackFunctor_square hp hsq.w)
    (isStronglyFinal_mapSquare_counitObject hp z hext adj hg hsq)
  exact ⟨d, h₀, h₁, hd⟩

end Pointwise

namespace IsModuleFamily

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p) {v : K ⟶ S} {z : L ⟶ K}

include hp

/-- Pullback along a map followed by evaluation is evaluation at the image. -/
theorem pullbackFunctor_comp_evaluation {U : SSet.{u + 1}} (g : U ⟶ K)
    (x : U _⦋0⦌) :
    (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v)).hom ≫
        fibreMap (evaluation p (g ≫ v) x) (evaluation_proj (g ≫ v) x) (NFin.pt.{u + 1} 1) =
      fibreMap (evaluation p v (g.app _ x)) (evaluation_proj v (g.app _ x))
        (NFin.pt.{u + 1} 1) := by
  refine (cancel_epi (sectionsIso hp.family v).hom).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (sectionsIso_hom_comp_pullback hp.family g rfl)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (sectionsIso_hom_comp_evaluation hp.family (g ≫ v) x)).trans ?_))))
  refine Eq.trans ?_ (sectionsIso_hom_comp_evaluation hp.family v (g.app _ x)).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (oneFibreIso p _).hom) ?_)
  exact (cancel_mono (InfinityCat.fibre (oneProj p) _).ι).1
    ((Category.assoc _ _ _).trans (restriction_comp_sectionsOverValue_ι g x))

/-- **A functor to sheaves preserves small colimits when its composites with the pullbacks to the
slices do.** -/
theorem preservesSmallColimits_of_comp_slices {C : SSet.{u + 1}} [Quasicategory C]
    {F : C ⟶ (underlying (sheaves hp.family v).proj : SSet.{u + 1})}
    (h : ∀ c : K _⦋0⦌, ∃ (U : SSet.{u + 1}) (g : U ⟶ K) (x : U _⦋0⦌), g.app _ x = c ∧
      SSet.PreservesSmallColimits.{u}
        (F ≫ (pullbackFunctor hp.family g (rfl : g ≫ v = g ≫ v)).hom)) :
    SSet.PreservesSmallColimits.{u} F := by
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family v)).property
  refine (preservesSmallColimits_iff _).2 fun T hT d x hd =>
    (hp.isColimitCocone_sheaves_iff v hT _ _ (by rw [reassoc_of% hd.1, SSet.const_comp])).2
      fun c => ?_
  obtain ⟨U, g, y, rfl, hF⟩ := h c
  have : Quasicategory (underlying (sheaves hp.family (g ≫ v)).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family (g ≫ v))).property
  have hU := (preservesSmallColimits_iff _).1 hF T hT d x hd
  have hy := (hp.isColimitCocone_sheaves_iff (g ≫ v) hT _ _
    (by rw [reassoc_of% hd.1, SSet.const_comp])).1 hU y
  rw [← hp.pullbackFunctor_comp_evaluation g y]
  simp only [Category.assoc, NatTrans.comp_app_apply] at hy ⊢
  exact hy

variable [Quasicategory K]
  (h : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u + 1}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
    (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
      IsStronglyInitial x ∧ HasPointwisePushforward p (g ≫ v) f ∧
        ∃ (G' : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
            underlyingQCat (sheaves hp.family (g ≫ v)))
          (_ : InfinityCat.Adjunction
            (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) G'),
          SSet.PreservesSmallColimits.{u} G'.hom)

include h in
/-- **Pullback along a map with good pushforwards over slices has a right adjoint**, which is
pointwise and preserves small colimits. -/
theorem exists_cocontinuous_pushforward_of_slices :
    ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
      (_ : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
      HasPointwisePushforward p v z ∧ SSet.PreservesSmallColimits.{u} G.hom := by
  have hext : HasPointwisePushforward p v z :=
    hasPointwisePushforward_of_slices hp.family fun c => by
      obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf, -⟩ := h c
      exact ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf⟩
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_hasPointwisePushforward hp.family z hext
  have : Quasicategory (underlyingQCat (sheaves hp.family (z ≫ v))).obj :=
    (underlyingQCat (sheaves hp.family (z ≫ v))).property
  refine ⟨G, adj, hext, hp.preservesSmallColimits_of_comp_slices fun c => ?_⟩
  obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, -, -, G', adj', hG'⟩ := h c
  have := hg.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration g
  have : Quasicategory (underlying (sheaves hp.family (g ≫ v)).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family (g ≫ v))).property
  have : Quasicategory (underlying (sheaves hp.family (f ≫ g ≫ v)).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family (f ≫ g ≫ v))).property
  exact ⟨U, g, x, hgx, preservesSmallColimits_of_areNaturallyEquivalent
    (fun T hT => hp.hasColimitsOfShape_sheaves (g ≫ v) hT)
    (PresentableObj.preservesSmallColimits_comp
      (hp.preservesSmallColimits_pullbackFunctor a (square_comp hsq.w v)) hG')
    (areNaturallyEquivalent_pushforward_restrict hp.family hext adj hg hsq adj').symm⟩

end IsModuleFamily

end InfinityCat.FamilySheaves

end
