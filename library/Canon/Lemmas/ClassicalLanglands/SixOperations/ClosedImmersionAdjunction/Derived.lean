import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedPart

/-!
# The derived restriction along a closed embedding is a derived tensor product

Let `f : X ⟶ Y` and `T` an `(f⁻¹R, R')`-bimodule which on each part of a disjoint cover of `X` is
presented by pullbacks of a number of sections of `R`, regular on both sides, as the transfer
bimodule of a closed immersion is by equations, one for each codimension. Then on objects bounded
above the derived functor of `M ↦ Hom(T, f⁻¹M)`, shifted on each part by that number, is the
derived tensor product with the bimodule given on each part by the top cohomology of `Hom(T, -)`.

## Main results

* `SheafRightQuotient.nonempty_minusEmbeddingRestrictionIso`
-/

noncomputable section

universe w w' u t

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedCategory

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj}
  {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
  {d : ι → ℕ} [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  {T' : RelativeBimodule f R'.obj R.obj} (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)

include hdisj hcov in
/-- **`RHom(T, f⁻¹M)[d] ≅ T' ⊗^L M` on objects bounded above**, part by part. -/
theorem nonempty_minusEmbeddingRestrictionIso (h : ∀ i, IsPresentedByPullbacks T (W i) (d i))
    (hiso : ∀ i, W i ≠ ⊥ →
      ∀ {I : SheafOfModules.{u} (restrictSheafRing (W i) (inverseImageRing f R.obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (W i) (inverseImageRing f R.obj))) ℤ}
      (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (IsoOn (topBimodule η hI (h i).exists_presentation)
        ((T'.overInverseImage hT').restrictSheafOpen (id_comp_inclusion' (W i))) ⊤)) :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        kInjectiveDerived T.embeddingRestriction ⋙
          componentShift R' hdisj hcov (fun i => (d i : ℤ)) ≅
      (TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙ derivedTensor α T') := by
  let (i : ι) := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing (W i) R'))
  let (i : ι) := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing (W i) (inverseImageRing f R.obj)))
  have (i : ι) := isLeftAdjoint_Qh_sheafOfModules
    (restrictSheafRing (W i) (inverseImageRing f R.obj))
  have := finite_nonempty_of_cover hdisj hcov
  have e (i : {i // W i ≠ ⊥}) :=
    (nonempty_minusEmbeddingRestrictionPartIso (h i.1) α hT' (hiso i.1 i.2)).some
  exact ⟨(nonemptyPartsSplitFamily (R := R') hdisj hcov).natIso fun i =>
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (componentShiftRestrictIso hdisj hcov _ i.1 le_rfl) ≪≫
          (Functor.associator _ _ _).symm) ≪≫
      e i ≪≫ (Functor.associator _ _ _).symm⟩

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
