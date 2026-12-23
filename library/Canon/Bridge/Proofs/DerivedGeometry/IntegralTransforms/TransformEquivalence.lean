import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EntryExchange
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfPerfect
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves

/-!
# Integral transforms of sheaves on a fibre product, over any commutative ring

For maps `f : X ⟶ Y` and `g : X' ⟶ Y` of prestacks over a commutative ring with `X` and `Y`
perfect, let `U` be the path replacement of `g`.  If sheaves are presentably symmetric monoidal,
pullback along `f` and to the fibre product from `U` has colimit-preserving right adjoints with
base change and the projection formula, and tensor products of sheaves pulled back from the two
factors, the first dualisable, detect zero objects, every integral transform of sheaves on the
fibre product is an equivalence (Ben-Zvi, Francis and Nadler, Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.isIso_exchangeMap_entryColours_qc`: exchange maps from base change.
* `DerivedGeometry.Prestack.isEquivalence_of_isIntegralTransform_qc`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X X' Y : Prestack k} (f : X ⟶ Y) (g : X' ⟶ Y)

open CartesianMonoidalCategory (fst) in
/-- **Exchange maps on entries from base change** in the square of the fibre product over `Y`, the
second factor read on the path replacement, which commutes strictly. -/
theorem isIso_exchangeMap_entryColours_qc
    {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjf : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
    {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adjc : Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc)
    (hbc : IsExchangeEquivalence adjf adjc
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
      (fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement f g))).hom))
    {g'} (adjg : entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⊣ g')
    {p'} (adjp : colourMap (C := qcMonoidal hq (pathReplacement g))
      (D := qcMonoidal hq (fibreProduct f g))
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) ⊣ p')
    (h : entryColours (D := qcMonoidal hq (pathReplacement g))
          (qcMonoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourMap
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) =
      entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⋙
        colourMap (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) (x) :
    IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) x) :=
  isIso_exchangeMap_entryColours_of_isExchangeEquivalence (A := qcMonoidal hq Y)
    (B := qcMonoidal hq X) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g)) _ _
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)) _
    (qcMonoidalPullback_proj f) (qcMonoidalPullback_proj (pathReplacement.proj g))
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj])
    adjf adjc hbc adjg adjp h x

open leftModuleOfFunctor in
/-- **Every integral transform of sheaves on a fibre product is an equivalence.** -/
theorem isEquivalence_of_isIntegralTransform_qc (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hYp : (qcMonoidal hq Y).IsPresentablySymmetricMonoidal.{u})
    (hXp : (qcMonoidal hq X).IsPresentablySymmetricMonoidal.{u})
    (hUp : (qcMonoidal hq (pathReplacement g)).IsPresentablySymmetricMonoidal.{u})
    (hTp : (qcMonoidal hq (fibreProduct f g)).IsPresentablySymmetricMonoidal.{u})
    (hst : IsStableCategory (underlyingSSet (qcMonoidal hq (fibreProduct f g))))
    (hgc : SSet.PreservesSmallColimits.{u} (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))).hom)
    (hbc : SSet.PreservesSmallColimits.{u} (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom)
    {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjf : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
    (hGf : SSet.PreservesSmallColimits.{u} Gf.hom)
    {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adjc : Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc)
    (hGc : SSet.PreservesSmallColimits.{u} Gc.hom)
    (hpf : SatisfiesProjectionFormula
      (C := qcMonoidal hq (pathReplacement g)) (D := qcMonoidal hq (fibreProduct f g))
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) adjc)
    (hexch : ∀ {g'} (adjg : entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⊣ g')
      {p'} (adjp : colourMap (C := qcMonoidal hq (pathReplacement g))
        (D := qcMonoidal hq (fibreProduct f g))
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) ⊣ p')
      (h : entryColours (D := qcMonoidal hq (pathReplacement g))
            (qcMonoidalPullback_proj (pathReplacement.proj g)) ⋙
          colourMap
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) =
        entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⋙
          colourMap (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) x,
      IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) x))
    (hdet : ∀ Z : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct f g))),
      (∀ (m : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X)))
        (n : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g)))),
        (∃ d, Nonempty (ExactPairing m d)) →
          Subsingleton ((colourMap (C := qcMonoidal hq X)
              (D := qcMonoidal hq (fibreProduct f g))
              (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).obj m ⊗
            (colourMap (C := qcMonoidal hq (pathReplacement g))
              (D := qcMonoidal hq (fibreProduct f g))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.toPathReplacement f g))).obj n ⟶ Z)) →
      Limits.IsZero Z)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj Y))
        (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)))}
    (hΦ : IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (qcMonoidalPullback_proj _) Φ) :
    InfinityCat.IsEquivalence Φ := by
  have hfg : qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f g) =
      qcMonoidalPullback (pathReplacement.proj g) ≫
        qcMonoidalPullback (fibreProduct.toPathReplacement f g) := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_proj]
  exact IsIntegralTransform.isEquivalence_of_perfect
    (A := qcMonoidal hq Y) (B := qcMonoidal hq X) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g))
    (isSymmetricMonoidalFunctor_qcPullback hq f)
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (isMonoidalFunctor_qcMonoidalPullback hq f) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (isMonoidalFunctor_qcMonoidalPullback hq _) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _) hfg
    hYp hXp hUp hTp hst
    hY.compact.1 (fun x hx => (hY.compact.2 x).1 hx) hX.compact.1 hX.compact.2 hgc hbc adjf
    hGf adjc hGc hpf hexch hdet hΦ

end DerivedGeometry.Prestack
