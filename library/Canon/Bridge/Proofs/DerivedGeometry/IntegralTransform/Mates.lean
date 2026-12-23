import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ColourSquare
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EntryExchange
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjection
import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# The mates of an integral transform

For `f : X ⟶ V` and `g : U ⟶ V` write `B`, `C` and `T` for the sheaves on `X`, on the path
replacement of `g` and on the fibre product, and `p₁`, `p₂` for the pullbacks to `T`.  From base
change for `g` along `f`, and for `f` along the projection of the path replacement, the strict
square over `V` has invertible exchange maps on homotopy categories; with the projection formula
this gives `x ⊗ f^* g_* w ≅ p₁_* (p₁ x ⊗ p₂ w)` and `g^* f_* w ⊗ c ≅ p₂_* (p₁ w ⊗ p₂ c)`
(Ben-Zvi, Francis and Nadler, proof of Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.isIso_exchangeMap_entryColours`,
  `DerivedGeometry.Prestack.isIso_exchangeMap_entryColours_toPathReplacement`: base change on the
  entries of the monoidal pullbacks.
* `DerivedGeometry.Prestack.isIso_of_universal_counit_fst`,
  `DerivedGeometry.Prestack.isIso_of_universal_counit_toPathReplacement`: the two mates.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Functor.OplaxMonoidal (δ)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

variable {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Monoidal pullback followed by the colours is the colours followed by pullback. -/
theorem assocColours_comp_colourPullback {Y : Prestack k} (h : X ⟶ Y) :
    assocColours (qcohMonoidal hq Y) ⋙ colourPullback hq h =
      entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj h) :=
  assocColours_comp_colourFunctor (isSymmetricMonoidalFunctor_pullback hq h)
    (monoidalPullback_proj h) (Limits.pullback.lift_fst _ _ _)

/-- **Base change of `g` along `f`, on entries.**  The square over `V` of the entries of the
monoidal pullbacks along `f` and along the projection of the path replacement of `g` has
invertible exchange maps. -/
theorem isIso_exchangeMap_entryColours
    {G : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq g) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct f g)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f g)) (fibreProduct.pullbackTransformation f g))
    {g'} (adjg : entryColours (D := qcohMonoidal hq (pathReplacement g))
      (monoidalPullback_proj (pathReplacement.proj g)) ⊣ g')
    {p'} (adjp : colourPullback hq (fibreProduct.fst f g) ⊣ p')
    (h : entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj f) ⋙
        colourPullback hq (fibreProduct.fst f g) =
      entryColours (D := qcohMonoidal hq (pathReplacement g))
          (monoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourPullback hq (fibreProduct.toPathReplacement f g)) (A) :
    IsIso (Adjunction.exchangeMap adjg adjp (eqToHom h) A) := by
  have : (assocColours (qcohMonoidal hq V)).IsEquivalence := isEquivalence_assocColours _
  have hP := assocColours_comp_colourPullback hq (pathReplacement.proj g)
  have := adjg.isLeftAdjoint
  have : (colourPullback hq (pathReplacement.proj g)).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerLeft (assocColours (qcohMonoidal hq V)).inv (eqToIso hP.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (assocColours (qcohMonoidal hq V)).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  let adjC := Adjunction.ofIsLeftAdjoint (colourPullback hq (pathReplacement.proj g))
  have := isIso_exchangeMap_fst hq f g adj adj' hbc adjC adjp A
  exact Adjunction.isIso_exchangeMap_eqToHom (assocColours_comp_colourPullback hq f) hP h
    (colourSquare hq f g).hom (colourSquare_hom_app hq f g) adjg adjC adjp A

/-- **Base change of `f` along the projection of the path replacement, on entries.** -/
theorem isIso_exchangeMap_entryColours_toPathReplacement
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement g))}
    (adj' : InfinityCat.Adjunction
      (qcatPullback hq (fibreProduct.fst (pathReplacement.proj g) f)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq (pathReplacement.proj g))
      (qcatPullback hq (fibreProduct.snd (pathReplacement.proj g) f))
      (fibreProduct.pullbackTransformation (pathReplacement.proj g) f))
    {f'} (adjf : entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj f) ⊣ f')
    {p'} (adjp : colourPullback hq (fibreProduct.toPathReplacement f g) ⊣ p')
    (h : entryColours (D := qcohMonoidal hq (pathReplacement g))
          (monoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourPullback hq (fibreProduct.toPathReplacement f g) =
      entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj f) ⋙
        colourPullback hq (fibreProduct.fst f g)) (A) :
    IsIso (Adjunction.exchangeMap adjf adjp (eqToHom h) A) := by
  have : (assocColours (qcohMonoidal hq V)).IsEquivalence := isEquivalence_assocColours _
  have hP := assocColours_comp_colourPullback hq f
  have := adjf.isLeftAdjoint
  have : (colourPullback hq f).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerLeft (assocColours (qcohMonoidal hq V)).inv (eqToIso hP.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (assocColours (qcohMonoidal hq V)).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  let adjC := Adjunction.ofIsLeftAdjoint (colourPullback hq f)
  have := isIso_exchangeMap_toPathReplacement hq f g adj adj' hbc adjC adjp A
  refine Adjunction.isIso_exchangeMap_eqToHom
    (assocColours_comp_colourPullback hq (pathReplacement.proj g)) hP h (colourSquare hq f g).inv (fun x => ?_) adjf adjC adjp A
  obtain ⟨hx, e⟩ := colourSquare_hom_app hq f g x
  refine ⟨hx.symm, ?_⟩
  rw [← cancel_epi ((colourSquare hq f g).hom.app x), Iso.hom_inv_id_app, e, eqToHom_trans]
  rfl

/-- **The first mate.**  From base change of `g` along `f` and the projection formula for the
first projection, the map `x ⊗ f^* r ⟶ r'` adjunct to the counit is invertible, where `r` and
`r'` are values of the pushforwards at `w` and at `p₁ x ⊗ p₂ w`. -/
theorem isIso_of_universal_counit_fst
    {G : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq g) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct f g)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f g)) (fibreProduct.pullbackTransformation f g))
    (hpf : SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f g)) adj')
    {Γ} (adjC : colourPullback hq (pathReplacement.proj g) ⊣ Γ)
    {Ψ} (adjD : colourPullback hq (fibreProduct.fst f g) ⊣ Ψ) {x w r r'}
    (c : (colourPullback hq (pathReplacement.proj g)).obj r ⟶ w)
    (c' : (colourPullback hq (fibreProduct.fst f g)).obj r' ⟶
      (colourPullback hq (fibreProduct.fst f g)).obj x ⊗
        (colourPullback hq (fibreProduct.toPathReplacement f g)).obj w)
    (hc : ∀ V', Function.Bijective fun z : V' ⟶ r =>
      (colourPullback hq (pathReplacement.proj g)).map z ≫ c)
    (hc' : ∀ V', Function.Bijective fun z : V' ⟶ r' =>
      (colourPullback hq (fibreProduct.fst f g)).map z ≫ c')
    (d : x ⊗ (colourPullback hq f).obj r ⟶ r')
    (hd : (colourPullback hq (fibreProduct.fst f g)).map d ≫ c' =
      δ (colourPullback hq (fibreProduct.fst f g)) x ((colourPullback hq f).obj r) ≫
        (colourPullback hq (fibreProduct.fst f g)).obj x ◁ ((colourSquare hq f g).hom.app r ≫
          (colourPullback hq (fibreProduct.toPathReplacement f g)).map c)) : IsIso d := by
  have := isIso_exchangeMap_fst hq f g adj adj' hbc adjC adjD w
  have := isIso_projectionMap _ adj' hpf adjD x
    ((colourPullback hq (fibreProduct.toPathReplacement f g)).obj w)
  exact adjC.isIso_of_universal_counit_baseChange adjD _ c c' hc hc' d hd

/-- **The second mate.**  From base change of `f` along the projection of the path replacement
and the projection formula for the second projection, the map `g^* r ⊗ x ⟶ r'` adjunct to the
counit is invertible, where `r` and `r'` are values of the pushforwards at `w` and at
`p₁ w ⊗ p₂ x`. -/
theorem isIso_of_universal_counit_toPathReplacement
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement g))}
    (adj' : InfinityCat.Adjunction
      (qcatPullback hq (fibreProduct.fst (pathReplacement.proj g) f)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq (pathReplacement.proj g))
      (qcatPullback hq (fibreProduct.snd (pathReplacement.proj g) f))
      (fibreProduct.pullbackTransformation (pathReplacement.proj g) f))
    {G₂ : underlyingQCat (qcohMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement g))}
    (adj₂ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.toPathReplacement f g)) G₂)
    (hpf : SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement f g)) adj₂)
    {Γ} (adjC : colourPullback hq f ⊣ Γ)
    {Ψ} (adjD : colourPullback hq (fibreProduct.toPathReplacement f g) ⊣ Ψ) {x w r r'}
    (c : (colourPullback hq f).obj r ⟶ w)
    (c' : (colourPullback hq (fibreProduct.toPathReplacement f g)).obj r' ⟶
      (colourPullback hq (fibreProduct.fst f g)).obj w ⊗
        (colourPullback hq (fibreProduct.toPathReplacement f g)).obj x)
    (hc : ∀ V', Function.Bijective fun z : V' ⟶ r => (colourPullback hq f).map z ≫ c)
    (hc' : ∀ V', Function.Bijective fun z : V' ⟶ r' =>
      (colourPullback hq (fibreProduct.toPathReplacement f g)).map z ≫ c')
    (d : (colourPullback hq (pathReplacement.proj g)).obj r ⊗ x ⟶ r')
    (hd : (colourPullback hq (fibreProduct.toPathReplacement f g)).map d ≫ c' =
      δ (colourPullback hq (fibreProduct.toPathReplacement f g))
          ((colourPullback hq (pathReplacement.proj g)).obj r) x ≫
        ((colourSquare hq f g).inv.app r ≫ (colourPullback hq (fibreProduct.fst f g)).map c) ▷
          (colourPullback hq (fibreProduct.toPathReplacement f g)).obj x) : IsIso d := by
  have := isIso_exchangeMap_toPathReplacement hq f g adj adj' hbc adjC adjD w
  have := isIso_projectionMapRight _ adj₂ hpf adjD
    ((colourPullback hq (fibreProduct.fst f g)).obj w) x
  exact adjC.isIso_of_universal_counit_baseChange_right adjD _ c c' hc hc' d hd

end DerivedGeometry.Prestack
