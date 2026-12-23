import Canon.Bridge.Proofs.InfinityCat.LinearTransform.NaturalityPostcomposition
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.IntegralTransform.TargetSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback

/-!
# Integral transforms commute with pullback of the target factor

For a map `v : X'' ⟶ X'` over `Y`, following the integral transform of a kernel on `X ×_Y X'` by
pullback along `v` is the integral transform of the pulled back kernel, as soon as pullback along
`v` preserves small colimits and base change holds for the square of the two fibre products over
the two path replacements.

The family of modules over simplicial algebras is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.exists_commutesWithPostcomposition_pullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X Y X' X'' : Prestack k} (f : X ⟶ Y) {g : X' ⟶ Y} {g' : X'' ⟶ Y} (v : X'' ⟶ X')
  (h : v ≫ g = g')

include hq in
/-- **Naturality of the integral transform of sheaves in the target factor.** -/
theorem exists_commutesWithPostcomposition_pullback
    (hvc : SSet.PreservesSmallColimits.{u} (fibreMap
      (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) (qcMonoidalPullback_proj _)
      (NDelta.corolla.{u + 1} 1)))
    (hBC : ∀ c e, IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
        (qcMonoidalPullback_proj _) c e →
      IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
        (qcMonoidalPullback_proj _)
        ((qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)).app _ c)
        ((qcMonoidalPullback (fibreProduct.mapRight f v h)).app _ e))
    {Φ} (hΦ : IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (qcMonoidalPullback_proj _) Φ)
    {Φ'} (hΦ' : IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g')) (qcMonoidalPullback (fibreProduct.fst f g'))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g')) (qcMonoidalPullback_proj _) Φ') :
    ∃ (S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g')))
          (qcMonoidalPullback (pathReplacement.proj g')))
      (κ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g'))) : SSet.{u + 1})),
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
        κ ≫ Subcomplex.ι _ =
          Subcomplex.ι _ ≫ qcMonoidalPullback (fibreProduct.mapRight f v h) ∧
        CommutesWithPostcomposition S κ Φ Φ' := by
  have := isSymmetricMonoidal_qcProj hq Y
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq (pathReplacement g)
  have := isSymmetricMonoidal_qcProj hq (pathReplacement g')
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g')
  have hw := isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.mapRight (𝟙 Y) v h)
  have hgv : qcMonoidalPullback (pathReplacement.proj g) ≫
      qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h) =
        qcMonoidalPullback (pathReplacement.proj g') := by
    rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_proj]
  obtain ⟨S, hS⟩ : ∃ S, IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (pathReplacement g')))
      (qcMonoidalPullback (pathReplacement.proj g))
      (qcMonoidalPullback (pathReplacement.proj g'))
      (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S := by
    rw [← hgv]
    exact hw.exists_moduleMap _
  refine ⟨S, fibreMap (qcMonoidalPullback (fibreProduct.mapRight f v h))
    (qcMonoidalPullback_proj _) (NDelta.corolla 1), hS, rfl,
    hΦ.commutesWithPostcomposition (isDeltaMonoidal_associativeMonoidal _)
      (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
      (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
      (isDeltaMonoidal_associativeMonoidal _) hw (isMonoidalFunctor_qcMonoidalPullback hq _) hgv
      ?_ ?_ hvc hBC hS rfl hΦ'⟩
  · rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_fst]
  · rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_mapRight]

end DerivedGeometry.Prestack
