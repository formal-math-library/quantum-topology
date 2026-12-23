import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# Base change for the squares of an integral transform

The pullbacks of sheaves on colours, and the invertible exchange maps of the strict squares of a fibre
product and of the path replacement.

## Main results

* `DerivedGeometry.Prestack.isIso_exchangeMap_fst`
* `DerivedGeometry.Prestack.isIso_exchangeMap_toPathReplacement`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback of sheaves, as a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_pullback {X Y : Prestack k} (f : X ⟶ Y) :
    IsSymmetricMonoidalFunctor (qcohMonoidal hq Y) (qcohMonoidal hq X) (pullback f) :=
  isSymMonFunctor_pullback hq f

/-- The functor of homotopy categories of colours of pullback of sheaves. -/
noncomputable abbrev colourPullback {X Y : Prestack k} (f : X ⟶ Y) :=
  colourMap (isSymmetricMonoidalFunctor_pullback hq f)

/-- The functor of underlying infinity-categories of pullback of sheaves. -/
noncomputable abbrev qcatPullback {X Y : Prestack k} (f : X ⟶ Y) :
    underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq X) :=
  underlyingFunctor (isSymmetricMonoidalFunctor_pullback hq f)

variable {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The square over `V` of the fibre product and the path replacement, on homotopy categories. -/
noncomputable def colourSquare :
    colourPullback hq f ⋙ colourPullback hq (fibreProduct.fst f g) ≅
      colourPullback hq (pathReplacement.proj g) ⋙
        colourPullback hq (fibreProduct.toPathReplacement f g) :=
  colourStrictSquare _ _ _ _ (((pullback_comp _ _).symm.trans
    (congrArg pullback (fibreProduct.toPathReplacement_proj f g).symm)).trans (pullback_comp _ _))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The components of the square over `V` are identities. -/
theorem colourSquare_hom_app (x : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq V))) :
    ∃ hx, (colourSquare hq f g).hom.app x = eqToHom hx := by
  unfold colourSquare
  exact ⟨Subtype.ext (congrArg (fun φ : (qcohMonoidal hq V).total ⟶
        (qcohMonoidal hq (fibreProduct f g)).total =>
      (Truncated.mapHomotopyCategory ((truncation 2).map φ)).obj _)
        (((pullback_comp _ _).symm.trans
          (congrArg pullback (fibreProduct.toPathReplacement_proj f g).symm)).trans
            (pullback_comp _ _))), colourStrictSquare_app _ _ _ _ _ x _⟩

/-- **Base change of `g` along `f`, on homotopy categories.** -/
theorem isIso_exchangeMap_fst
    {G : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq g) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct f g)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f g)) (fibreProduct.pullbackTransformation f g))
    {Γ} (adjC : colourPullback hq (pathReplacement.proj g) ⊣ Γ)
    {Ψ} (adjD : colourPullback hq (fibreProduct.fst f g) ⊣ Ψ) (A) :
    IsIso (Adjunction.exchangeMap adjC adjD (colourSquare hq f g).hom A) := by
  refine isIso_exchangeMap_of_sourceEquivalence _ _ (isSymmetricMonoidalFunctor_pullback hq g)
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 V) g)) _ _
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f g))
    ((pullback_comp _ _).symm.trans (congrArg pullback (fibreProduct.toPathReplacement_snd f g))) _
    (fibreProduct.pullbackTransformation (𝟙 V) g) ?_ ?_
    (isInvertibleTransformation_pullbackHomotopy hq _ _)
    (pathReplacement.isEquivalence_underlyingPullback_snd g) adj adj' ?_ adjC adjD A
  · refine (lift_const_pullbackHomotopy (pathReplacement.proj g) _ _ _ ?_).trans rfl
    exact (pathFibreProduct.ι₀_homotopy (𝟙 V.obj) g.hom).trans (Category.comp_id _)
  · refine (lift_const_pullbackHomotopy (fibreProduct.snd (𝟙 V) g ≫ g) _ _ _ ?_).trans ?_
    · exact pathFibreProduct.ι₁_homotopy (𝟙 V.obj) g.hom
    · exact (underlyingFunctor_comp (isSymmetricMonoidalFunctor_pullback hq g)
        (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 V) g))
        (isSymmetricMonoidalFunctor_pullback hq _) (pullback_comp _ _).symm).symm
  · exact (congrArg (fun α => IsExchangeEquivalence adj adj' (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f g)) α)
        (fibreProduct.pullbackTransformation_toPathReplacement f g)).mp hbc

/-- **Base change of `f` along the projection of the path replacement, on homotopy categories.** -/
theorem isIso_exchangeMap_toPathReplacement
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement g))}
    (adj' : InfinityCat.Adjunction
      (qcatPullback hq (fibreProduct.fst (pathReplacement.proj g) f)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq (pathReplacement.proj g))
      (qcatPullback hq (fibreProduct.snd (pathReplacement.proj g) f))
      (fibreProduct.pullbackTransformation (pathReplacement.proj g) f))
    {Γ} (adjC : colourPullback hq f ⊣ Γ)
    {Ψ} (adjD : colourPullback hq (fibreProduct.toPathReplacement f g) ⊣ Ψ) (A) :
    IsIso (Adjunction.exchangeMap adjC adjD (colourSquare hq f g).inv A) := by
  have w : fibreProduct.toFibreProductProj f g ≫
      fibreProduct.fst (pathReplacement.proj g) f = fibreProduct.toPathReplacement f g :=
    fibreProduct.toFibreProductProj_fst f g
  rw [colourSquare, colourStrictSquare_inv]
  refine isIso_exchangeMap_of_targetEquivalence _ _
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toFibreProductProj f g)) _
    ((pullback_comp _ _).symm.trans (congrArg pullback (fibreProduct.toFibreProductProj_snd f g))) _
    ((pullback_comp _ _).symm.trans (congrArg pullback w)) _
    (fibreProduct.pullbackTransformation (pathReplacement.proj g) f) ?_ ?_
    (isInvertibleTransformation_pullbackHomotopy hq _ _) ?_
    (fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj f g) adj adj' hbc adjC adjD A
  · exact hbc.elim fun _ h => h.1.1
  · exact hbc.elim fun _ h => h.1.2.1
  · refine (fibreProduct.pullbackTransformation_toFibreProductProj f g).trans
      (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) ?_)
    exact (underlyingFunctor_comp (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj g))
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement f g))
      (isSymmetricMonoidalFunctor_pullback hq _) (pullback_comp _ _).symm).symm

end DerivedGeometry.Prestack
