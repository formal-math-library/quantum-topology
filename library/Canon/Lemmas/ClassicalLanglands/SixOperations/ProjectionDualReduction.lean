import Canon.Lemmas.CategoryTheory.Adjunction.SplitFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionStarAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionTwist
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift

/-!
# Duality and inverse image along a projection with a factor of mixed dimension

Let duality commute with derived inverse images along maps smooth of pure relative dimension.
Over the part of `X` of dimension `i` the projection `X × Y → Y` is such a map, and so are the
inclusions of these parts.  As the bounded complexes with holonomic cohomology on `X × Y` split
along the parts, duality commutes with the derived inverse image along the projection.

## Main results

* `ClassicalLanglands.ProperComparison.smoothOfRelativeDimension_fstPart`.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_projectionDual`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] (X Y : SmoothVariety k)

/-- On the part of `X` of dimension `i` the projection is smooth of relative dimension `i`. -/
theorem smoothOfRelativeDimension_fstPart (i : ℕ) :
    SmoothOfRelativeDimension i ((fstDimensionLocus X Y i).ι ≫
      toSchemeHom (pullbackSnd (toPoint X) (toPoint Y))) := by
  have hp := isPullback_pullbackVariety (toPoint X) (toPoint Y)
  have h := ((isPullback_morphismRestrict (toSchemeHom (pullbackFst (toPoint X) (toPoint Y)))
    (dimensionLocus X.obj i)).paste_vert hp)
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := i)).of_isPullback h
    (smoothOfRelativeDimension_dimensionLocus X.obj i)

namespace HolonomicPreservation

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- The inclusion of the part of `X × Y` over the part of `X` of dimension `i`. -/
abbrev fstPartInclusion (i : ℕ) :=
  openInclusion (pullbackVariety (toPoint X) (toPoint Y)) (fstDimensionLocus X Y i)

/-- The derived inverse image along the projection on holonomic complexes. -/
abbrev holProjectionInverse : Hol.{w} Y ⥤ Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) :=
  P.holPull (pullbackSnd (toPoint X) (toPoint Y)) ⋙ holFstShift X Y fun i => -(i : ℤ)

/-- It is the derived inverse image. -/
def holProjectionInverseιIso : P.holProjectionInverse X Y ⋙ (holonomicComplexes _).ι ≅
    (holonomicComplexes Y.obj).ι ⋙
      derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom :=
  haveI : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  letI : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  Functor.isoWhiskerLeft (holonomicComplexes Y.obj).ι
    (Functor.isoWhiskerRight (shriekProjectionIso X Y) (fstShift X Y fun i => -(i : ℤ)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (derivedInverseImage (pullbackSnd (toPoint X) (toPoint Y)).hom)
        (componentShiftAddIso (pairwise_disjoint_fstDimensionLocus X Y)
            (iSup_fstDimensionLocus X Y) (fun i => (i : ℤ)) (fun i => -(i : ℤ)) ≪≫
          componentShiftCongr _ _ (d := (fun i : ℕ => (i : ℤ)) + fun i : ℕ => -(i : ℤ))
            (e := fun _ => (0 : ℤ)) (fun i _ => add_neg_cancel (i : ℤ)) ≪≫
          componentShiftZeroIso _ _) ≪≫
      Functor.rightUnitor _)

/-- On an open it is the derived inverse image along the projection from the open. -/
theorem nonempty_holProjectionInverse_open {U : SmoothVariety k}
    (g : U ⟶ pullbackVariety (toPoint X) (toPoint Y))
    (hg : SmoothOfRelativeDimension 0 (toSchemeHom g)) :
    Nonempty ((P.holProjectionInverse X Y ⋙ P.holPull g) ⋙ (holonomicComplexes _).ι ≅
      (holonomicComplexes Y.obj).ι ⋙
        derivedInverseImage (g ≫ pullbackSnd (toPoint X) (toPoint Y)).hom) := by
  have : SmoothOfRelativeDimension 0 g.hom.left := hg
  exact ⟨Functor.isoWhiskerLeft (P.holProjectionInverse X Y)
      (Functor.isoWhiskerLeft (holonomicComplexes _).ι
        (shriekPullbackSmoothIso g.hom 0 ≪≫
          Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _)) ≪≫
    Functor.isoWhiskerRight (P.holProjectionInverseιIso X Y) (derivedInverseImage g.hom) ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (inf_le_left :
        holonomicComplexes Y.obj ≤ DerivedCategory.TStructure.t.bounded))
      (derivedInverseImageCompIso g.hom (pullbackSnd (toPoint X) (toPoint Y)).hom)⟩

variable (hA3 : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))

include hA3 in
/-- Duality commutes with restriction to an open. -/
theorem nonempty_holDual_holPull_openInclusion {U V : SmoothVariety k} (f : U ⟶ V)
    [hf : SmoothOfRelativeDimension 0 (toSchemeHom f)] :
    Nonempty (P.holDual V ⋙ P.holPull f ≅ (P.holPull f).op ⋙ P.holDual U) := by
  have : SmoothOfRelativeDimension 0 f.hom.left := hf
  let e := shriekPullbackSmoothIso f.hom 0 ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _
  obtain ⟨a⟩ := hA3 f 0 hf
  exact ⟨((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj) e ≪≫ a ≪≫
      Functor.isoWhiskerLeft (holonomicComplexes V.obj).ι.op
        (Functor.isoWhiskerRight (NatIso.op e) (duality U.obj)))⟩

include hA3 in
/-- On an open where the projection has pure relative dimension duality commutes with the derived
inverse image along it. -/
theorem nonempty_holProjectionInverse_holDual {U : SmoothVariety k}
    (g : U ⟶ pullbackVariety (toPoint X) (toPoint Y))
    (hg : SmoothOfRelativeDimension 0 (toSchemeHom g)) (d : ℕ)
    (hd : SmoothOfRelativeDimension d (toSchemeHom (g ≫ pullbackSnd (toPoint X) (toPoint Y)))) :
    Nonempty (((P.holProjectionInverse X Y).op ⋙ P.holDual _) ⋙ P.holPull g ≅
      (P.holDual Y ⋙ P.holProjectionInverse X Y) ⋙ P.holPull g) := by
  obtain ⟨e⟩ := P.nonempty_holProjectionInverse_open X Y g hg
  obtain ⟨a⟩ := hA3 (g ≫ pullbackSnd (toPoint X) (toPoint Y)) d hd
  obtain ⟨b⟩ := P.nonempty_holDual_holPull_openInclusion hA3 g
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (P.holProjectionInverse X Y).op b ≪≫
    ((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerRight (NatIso.op e.symm) (duality _) ≪≫ a.symm ≪≫
        Functor.isoWhiskerLeft (P.holDual Y) e.symm)⟩

variable [hbp : HasFiniteBiproducts (Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)))]

include hA3 hbp in
/-- Duality commutes with the derived inverse image along the projection, if the complexes split
along a family of opens where it has pure relative dimension. -/
theorem nonempty_projectionDual_of_family {ι : Type*} [Finite ι] {U : ι → SmoothVariety k}
    {g : ∀ i, U i ⟶ pullbackVariety (toPoint X) (toPoint Y)}
    {R : ∀ i, Hol.{w} (U i) ⥤ Hol.{w} (pullbackVariety (toPoint X) (toPoint Y))}
    (S : SplitFamily (fun i => P.holPull (g i)) R)
    (hg : ∀ i, SmoothOfRelativeDimension 0 (toSchemeHom (g i))) (d : ι → ℕ)
    (hd : ∀ i, SmoothOfRelativeDimension (d i)
      (toSchemeHom (g i ≫ pullbackSnd (toPoint X) (toPoint Y)))) :
    Nonempty (ProjectionDual.{w} X Y) :=
  ⟨Functor.isoWhiskerRight (NatIso.op (P.holProjectionInverseιIso X Y)) (duality _) ≪≫
    Functor.isoWhiskerRight (S.natIso fun i =>
      (P.nonempty_holProjectionInverse_holDual X Y hA3 (g i) (hg i) (d i) (hd i)).some)
        (holonomicComplexes _).ι ≪≫
    Functor.isoWhiskerLeft (P.holDual Y) (P.holProjectionInverseιIso X Y)⟩

omit hbp in
include P hA3 in
/-- Duality commutes with the derived inverse image along the projection, if it has pure relative
dimension on the members of a finite disjoint open cover. -/
theorem nonempty_projectionDual_of_cover {ι : Type} [Finite ι] {U : ι → SmoothVariety k}
    (g : ∀ i, U i ⟶ pullbackVariety (toPoint X) (toPoint Y))
    [∀ i, IsOpenImmersion (toSchemeHom (g i))]
    (hdisj : Pairwise fun i i' =>
      (toSchemeHom (g i)).opensRange ⊓ (toSchemeHom (g i')).opensRange = ⊥)
    (hcov : ⨆ i, (toSchemeHom (g i)).opensRange = ⊤) (d : ι → ℕ)
    (hd : ∀ i, SmoothOfRelativeDimension (d i)
      (toSchemeHom (g i ≫ pullbackSnd (toPoint X) (toPoint Y)))) :
    Nonempty (ProjectionDual.{w} X Y) :=
  have : HasFiniteBiproducts (Hol.{w} (pullbackVariety (toPoint X) (toPoint Y))) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  P.nonempty_projectionDual_of_family X Y hA3 (P.holSplitFamily g hdisj hcov)
    (fun _ => inferInstance) d hd

variable [Finite {i // fstDimensionLocus X Y i ≠ ⊥}]
  {R : ∀ i : {i // fstDimensionLocus X Y i ≠ ⊥},
    Hol.{w} (restrictOpen (pullbackVariety (toPoint X) (toPoint Y))
      (fstDimensionLocus X Y i.1)) ⥤ Hol.{w} (pullbackVariety (toPoint X) (toPoint Y))}
  (S : SplitFamily (fun i : {i // fstDimensionLocus X Y i ≠ ⊥} =>
    P.holPull (fstPartInclusion X Y i.1)) R)

omit R S hbp [Finite {i // fstDimensionLocus X Y i ≠ ⊥}] in
include P hA3 in
/-- **Duality commutes with the derived inverse image along every projection**, as it does along
maps smooth of pure relative dimension. -/
theorem nonempty_projectionDual : Nonempty (ProjectionDual.{w} X Y) := by
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  have := finite_nonempty_of_cover (pairwise_disjoint_fstDimensionLocus X Y)
    (iSup_fstDimensionLocus X Y)
  have : ∀ i : {i // fstDimensionLocus X Y i ≠ ⊥},
      IsOpenImmersion (toSchemeHom (fstPartInclusion X Y i.1)) := fun i =>
    inferInstanceAs (IsOpenImmersion (fstDimensionLocus X Y i.1).ι)
  have hr : ∀ i : {i // fstDimensionLocus X Y i ≠ ⊥},
      (toSchemeHom (fstPartInclusion X Y i.1)).opensRange = fstDimensionLocus X Y i.1 :=
    fun i => Scheme.Opens.opensRange_ι _
  refine P.nonempty_projectionDual_of_cover X Y hA3
    (fun i : {i // fstDimensionLocus X Y i ≠ ⊥} => fstPartInclusion X Y i.1) (fun i j h => ?_) ?_
    (fun i => i.1) fun i => smoothOfRelativeDimension_fstPart X Y i.1
  · show _ ⊓ _ = ⊥
    rw [hr, hr]
    exact pairwise_disjoint_fstDimensionLocus X Y fun e => h (Subtype.ext e)
  · simp only [hr]
    exact iSup_nonempty_parts (iSup_fstDimensionLocus X Y)

end HolonomicPreservation

end ClassicalLanglands.ProperComparison
