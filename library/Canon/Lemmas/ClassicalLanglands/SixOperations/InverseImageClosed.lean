import Canon.Lemmas.CategoryTheory.ObjectPropertyRestrict
import Canon.Lemmas.ClassicalLanglands.DModule.Components
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.HolonomicPreservation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImagePreservation

/-!
# Inverse images along closed immersions preserve holonomic cohomology

For a closed immersion `g : X ⟶ Y` the derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` keeps bounded
complexes with holonomic cohomology and is `g^!` on them. So `g^!` keeps them, and `Lg^*`, a
componentwise shift of it, does as well.

## Main results

* `ClassicalLanglands.essImage_embeddingImage_of_isHolonomicDModule`: Kashiwara's equivalence.
* `ClassicalLanglands.holonomicComplexes_shriekPullback_of_rightComparison`
* `ClassicalLanglands.holonomicComplexes_derivedInverseImage_of_rightComparison`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

/-- A property of the values of isomorphic functors on a full subcategory. The functor `F'` is `F`,
on a category that is written in another way. -/
private theorem prop_obj_of_nonempty_iso {D : Type*} {C C' : Type w'} [cC : Category.{w} C]
    [cC' : Category.{w} C'] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}
        [Q.IsClosedUnderIsomorphisms]
    {F G : C ⥤ D} (e : Nonempty (P.ι ⋙ F ≅ P.ι ⋙ G)) {N : C} (hN : P N) {F' : C' ⥤ D} {N' : C'}
    (h : Q (F'.obj N')) (hC : C' = C) (hc : HEq cC' cC) (hF : HEq F' F) (hN' : HEq N' N) :
    Q (G.obj N) := by
  subst hC
  cases hc
  cases hF
  cases hN'
  exact e.elim fun e => Q.prop_of_iso (e.app ⟨N', hN⟩) h

namespace ClassicalLanglands

private theorem isClosedUnderIsomorphisms_holonomicComplexes {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    (holonomicComplexes X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (DerivedCategory.boundedHomologyIn
    (IsHolonomicDModule (X := X))).IsClosedUnderIsomorphisms

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

omit [QuasiCompact X.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint] in
/-- **A holonomic module supported on a closed smooth subscheme is a direct image from it.** -/
theorem essImage_embeddingImage_of_isHolonomicDModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (hsupp : ∀ y, y ∉ Set.range g.left.base →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) :
    (transferBimoduleLeft g).embeddingImage.essImage M :=
  essImage_embeddingImage_of_isQuasicoherentDModule g
      (isHolonomicDModule_iff.1 hM).1.isQuasicoherent hsupp

variable (hR : Nonempty ((holonomicComplexes Y).ι ⋙
      DerivedCategory.kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ≅
    (holonomicComplexes Y).ι ⋙ shriekPullback g))

include hR

/-- `g^!` keeps bounded complexes with holonomic cohomology, given its description as the right
adjoint of the direct image. -/
theorem holonomicComplexes_shriekPullback_of_rightComparison
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((shriekPullback g).obj N) := by
  have := isClosedUnderIsomorphisms_holonomicComplexes X
  exact prop_obj_of_nonempty_iso hR hN
    (holonomicComplexes_kInjectiveDerived_embeddingRestriction g
      (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
      (isKashiwaraNear_transferBimoduleLeft g) (isAnnihilated_sheafTensor_transferBimoduleLeft g)
      (fun _ h hs => essImage_embeddingImage_of_isHolonomicDModule g h hs) hN)
    rfl HEq.rfl HEq.rfl HEq.rfl

/-- **`Lg^*` keeps bounded complexes with holonomic cohomology**, for a closed immersion. -/
theorem holonomicComplexes_derivedInverseImage_of_rightComparison
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) : holonomicComplexes X ((derivedInverseImage g).obj N) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact (X := X)
  have : CompactSpace X.left.toTopCat := compactSpace_of_quasiCompact (X := X)
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus g p) (differentialOperatorSheaf X)))
  let hdisj := pairwise_disjoint_dimensionPairLocus g
  let hcov := iSup_dimensionPairLocus g
  let d : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - p.2
  have h := holonomicComplexes_componentShift hdisj hcov (-d)
    (holonomicComplexes_shriekPullback_of_rightComparison g hR hN)
  refine (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).prop_of_iso
    (((componentShiftAddIso hdisj hcov d (-d) ≪≫
      componentShiftCongr hdisj hcov (fun p _ => add_neg_cancel (d p)) ≪≫
      componentShiftZeroIso hdisj hcov).app ((derivedInverseImage g).obj N))) h

end ClassicalLanglands

end
