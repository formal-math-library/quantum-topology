import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# Inverse images preserve holonomic cohomology

A map of smooth separated schemes of finite type over a field of characteristic zero is the
projection after its graph, a closed immersion, and inverse images compose on bounded complexes.
As inverse images along smooth maps preserve bounded complexes with holonomic cohomology, so do
all `Lf^*`, and hence their componentwise shifts `f^!`, as soon as those along closed immersions
do.

## Main results

* `ClassicalLanglands.holonomicComplexes_derivedInverseImage_of_closed`
* `ClassicalLanglands.holonomicComplexes_shriekPullback_of_closed`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

open ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (closed : ∀ {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] (g : X ⟶ Y),
    IsClosedImmersion g.left → ∀ N, holonomicComplexes Y N →
      holonomicComplexes X ((derivedInverseImage g).obj N))

include closed

/-- If derived inverse images along closed immersions preserve bounded complexes with holonomic
cohomology, then so do those along all maps. -/
theorem holonomicComplexes_derivedInverseImage_of_closed {X Y : Over (Spec (CommRingCat.of k))}
    [hX : Smooth X.hom] [hX' : IsSeparated X.hom] [hX'' : QuasiCompact X.hom] [hY : Smooth Y.hom]
    [hY' : IsSeparated Y.hom] [hY'' : QuasiCompact Y.hom] (f : X ⟶ Y)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((derivedInverseImage f).obj N) := by
  let X' : SmoothVariety k := ⟨X, hX, hX', hX''⟩
  let Y' : SmoothVariety k := ⟨Y, hY, hY', hY''⟩
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint X') (toPoint Y') (𝟙 X') (ObjectProperty.homMk f)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.id_comp _).trans (Over.w f).symm)))
  have hγ := isClosedImmersion_of_comp_eq_id hγ₁
  have hp := holonomicComplexes_derivedInverseImage_of_smooth
    (pullbackSnd (toPoint X') (toPoint Y')).hom hN
  have e : γ.hom ≫ (pullbackSnd (toPoint X') (toPoint Y')).hom = f :=
    congrArg InducedCategory.Hom.hom hγ₂
  subst e
  exact (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).prop_of_iso
    ((derivedInverseImageCompIso γ.hom (pullbackSnd (toPoint X') (toPoint Y')).hom).app
      ⟨N, hN.1⟩) (closed γ.hom hγ _ hp)

/-- If derived inverse images along closed immersions preserve bounded complexes with holonomic
cohomology, then every `f^!` does. -/
theorem holonomicComplexes_shriekPullback_of_closed {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] (f : X ⟶ Y)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((shriekPullback f).obj N) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  holonomicComplexes_componentShift (pairwise_disjoint_dimensionPairLocus f)
    (iSup_dimensionPairLocus f) (fun p => (p.1 : ℤ) - p.2)
    (holonomicComplexes_derivedInverseImage_of_closed closed f hN)

end ClassicalLanglands
