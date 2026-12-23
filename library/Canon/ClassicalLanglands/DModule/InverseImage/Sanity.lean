import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.ClassicalLanglands.DModule.ComponentShift.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.SatakeTheory.DModuleFunctors.InverseImage

/-!
# Tests for the inverse images of D-modules

The derived inverse image of `D_Y` is `D_{X→Y}`, in degree zero, and is not zero. Between schemes
of pure dimensions `n` and `m` the extraordinary inverse image is `Lf^*[n - m]`, so along the
origin of the affine line it moves `D` to degree one. Along an identity both inverse images fix
every bounded complex, and along a composite they are the composites.

The derived inverse image is computed by resolutions, so its stalks are the `Tor` of the stalks.
Along a closed immersion `i` of codimension `c` it takes `i_* M` to `M` in degree `-c`; at the
origin of the line the delta module has a `Tor` in degree minus one.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.InverseImageTests

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived inverse image of `D_Y` is `D_{X→Y} ⊗ D_Y`, in degree zero. -/
theorem nonempty_derivedInverseImage_free (f : X ⟶ Y) :
    Nonempty ((derivedInverseImage f).obj ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf Y))) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((transferBimodule f).sheafTensorOnSheaves.obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf Y)))) :=
  RelativeBimodule.nonempty_derivedTensor_free (constantsHom Y) (transferBimodule f)

/-- So the derived inverse image of `D_Y` is the sheaf of operators `D_{X→Y}`. -/
theorem nonempty_derivedInverseImage_free_iso (f : X ⟶ Y) :
    Nonempty ((derivedInverseImage f).obj ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf Y))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ⟨(transferBimodule f).carrier, functionSetting_isSheaf f⟩) := by
  obtain ⟨e⟩ := nonempty_derivedInverseImage_free f
  obtain ⟨e'⟩ := RelativeBimodule.nonempty_sheafTensor_free_iso
    (S := differentialOperatorSheaf X) (R := differentialOperatorSheaf Y)
    (transferBimodule f) (functionSetting_isSheaf f)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e'⟩

/-- It is not zero when the source is not empty. -/
theorem not_isZero_derivedInverseImage_free (f : X ⟶ Y) [Nonempty X.left] :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((derivedInverseImage f).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf Y))))) := fun h => by
  obtain ⟨e⟩ := nonempty_derivedInverseImage_free f
  exact not_isZero_transfer_free f ((h.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso
    e.symm)).of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm)

/-- It has no homology outside degree zero. -/
theorem isZero_derivedInverseImage_free (f : X ⟶ Y) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((derivedInverseImage f).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf Y))))) := by
  obtain ⟨e⟩ := nonempty_derivedInverseImage_free f
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- Between schemes of pure dimensions `n` and `m`, the extraordinary inverse image is the derived
inverse image shifted by `n - m`. -/
theorem shriekPullback_of_dimension (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact X.hom] [Nonempty X.left] (n m : ℕ) (hn : dimensionLocus X n = ⊤)
    (hm : dimensionLocus Y m = ⊤) :
    Nonempty (shriekPullback f ≅ derivedInverseImage f ⋙
      shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
        ((n : ℤ) - m)) := by
  have := compactSpace_of_quasiCompact X
  obtain ⟨e⟩ := ComponentShiftTests.componentShift_eq_top (differentialOperatorSheaf X)
    (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
    (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) (n, m) (by simp [dimensionPairLocus, hn, hm])
  exact ⟨Functor.isoWhiskerLeft _ e⟩

/-- Along an identity both inverse images fix every bounded complex, naturally. -/
theorem nonempty_inverseImage_id {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    Nonempty (DerivedCategory.TStructure.t.bounded.ι ⋙ derivedInverseImage (𝟙 X) ≅
        (DerivedCategory.TStructure.t
          (C := SheafOfModules.{u} (differentialOperatorSheaf X))).bounded.ι) ∧
      Nonempty (DerivedCategory.TStructure.t.bounded.ι ⋙ shriekPullback (𝟙 X) ≅
        (DerivedCategory.TStructure.t
          (C := SheafOfModules.{u} (differentialOperatorSheaf X))).bounded.ι) :=
  ⟨⟨derivedInverseImageIdIso X⟩, ⟨shriekPullbackIdIso X⟩⟩

section Resolutions

variable (f : X ⟶ Y)

/-- The derived inverse image is computed by resolutions: on a complex bounded above, with terms
whose stalks are projective over the operators, it is the inverse image of each term. -/
theorem nonempty_derivedInverseImage_of_projective
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p y, Projective
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj y).obj (K.X p).val)) :
    Nonempty ((derivedInverseImage f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((transferBimodule f).sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) := by
  have : QuasiIso ((RelativeBimodule.tensorComplexAugmentation (constantsHom Y)
      (transferBimodule f)).app K) :=
    RelativeBimodule.quasiIso_tensorComplexAugmentation_app _ _ K hK fun p =>
      (RelativeBimodule.quasiIso_tensorResolutionAugmentation_iff _ _ _).2 fun x =>
        @RelativeBimodule.IsTorAcyclicAt.of_projective _ _ _ _ _ _ _ _ (h p (f.left x))
  exact ⟨(RelativeBimodule.derivedTensorFactors (constantsHom Y) (transferBimodule f)).app K ≪≫
    asIso (DerivedCategory.Q.map ((RelativeBimodule.tensorComplexAugmentation (constantsHom Y)
      (transferBimodule f)).app K))⟩

/-- In degree zero the derived inverse image of a module is the inverse image, naturally. -/
theorem nonempty_homology_zero_derivedInverseImage :
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ derivedInverseImage f ⋙
        DerivedCategory.homologyFunctor _ 0 ≅ (transferBimodule f).sheafTensorOnSheaves) :=
  ⟨RelativeBimodule.derivedTensorSingleHomologyIso (constantsHom Y) (transferBimodule f)⟩

/-- In a negative degree its stalks are the higher Tor of the stalks of `D_{X→Y}` and of the
module. -/
theorem nonempty_stalk_homology_derivedInverseImage
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (x : X.left) (n : ℕ) :
    Nonempty ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj
        ((DerivedCategory.homologyFunctor _ (-((n + 1 : ℕ) : ℤ))).obj ((derivedInverseImage f).obj
          ((DerivedCategory.singleFunctor _ 0).obj M))) ≅
      (((transferBimodule f).stalkTensor x).leftDerived (n + 1)).obj
        ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj (f.left x)).obj M.val)) :=
  ⟨(SheafOfModules.stalkAb _ x).mapIso ((RelativeBimodule.derivedTensorSingleHomology
      (constantsHom Y) (transferBimodule f) (-((n + 1 : ℕ) : ℤ))).app M) ≪≫
    RelativeBimodule.tensorResolutionStalkHomologyIso (constantsHom Y) (transferBimodule f) M x n⟩

end Resolutions

/-- Along a composite both inverse images are the composites, on bounded complexes. -/
theorem nonempty_inverseImage_comp {k : Type u} [Field k] [CharZero k]
    {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth X.hom] [Smooth Y.hom]
    [Smooth Z.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] :
    Nonempty (DerivedCategory.TStructure.t.bounded.ι ⋙ derivedInverseImage g ⋙
        derivedInverseImage f ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf Z))).bounded.ι ⋙
          derivedInverseImage (f ≫ g)) ∧
    Nonempty (DerivedCategory.TStructure.t.bounded.ι ⋙ shriekPullback g ⋙ shriekPullback f ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf Z))).bounded.ι ⋙
          shriekPullback (f ≫ g)) :=
  ⟨⟨derivedInverseImageCompIso f g⟩, ⟨shriekPullbackCompIso f g⟩⟩

/-- It restricts to complexes bounded above, where the sources define it, and keeps the bound. -/
theorem isLE_derivedInverseImage (f : X ⟶ Y)
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))) (n : ℤ) [M.IsLE n] :
    ((derivedInverseImage f).obj M).IsLE n :=
  SatakeTheory.DModuleFunctors.isLE_derivedInverseImage f M n

section Closed

open SatakeTheory.DModuleFunctors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] (i : X ⟶ Y) [IsClosedImmersion i.left]

/-- Along a closed immersion `i` the extraordinary inverse image of `i_* M` is `M`. -/
theorem nonempty_directImage_shriekPullback :
    Nonempty ((holonomicComplexes X).ι ⋙ directImage i ⋙ shriekPullback i ≅
      (holonomicComplexes X).ι) :=
  nonempty_directImage_shriekPullback_iso i

/-- Along a closed immersion of codimension `c` the derived inverse image of `i_* M` is `M` in
degree `-c`. -/
theorem nonempty_derivedInverseImage_pushforward (c : ℤ)
    (h : ∀ p : ℕ × ℕ, dimensionPairLocus i p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    Nonempty ((derivedInverseImage i).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((pushforwardDModule i).obj M)) ≅ ((DerivedCategory.singleFunctor _ 0).obj M)⟦c⟧) :=
  nonempty_derivedInverseImage_pushforwardDModule_iso i c h hM

variable (k)

/-- At the origin of the affine line the derived inverse image of the delta module is the ground
field in degree minus one. -/
theorem nonempty_derivedInverseImage_delta :
    Nonempty ((derivedInverseImage (lineOrigin k)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((pushforwardDModule (lineOrigin k)).obj (structureModule (Point.point k)))) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (structureModule (Point.point k)))⟦(1 : ℤ)⟧) :=
  nonempty_derivedInverseImage_delta_iso

end Closed

section Origin

attribute [local instance] HasDerivedCategory.standard

/-- So on the affine line some module has a `Tor` at a point. -/
theorem exists_tor_line :
    ∃ (i : Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) ⟶
        affineLineOver (AlgebraicClosure ℚ))
      (M : SheafOfModules.{0} (differentialOperatorSheaf (affineLineOver (AlgebraicClosure ℚ)))),
      ¬ IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj ((derivedInverseImage i).obj
        ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  obtain ⟨e⟩ := SatakeTheory.DModuleFunctors.nonempty_homology_derivedInverseImage_delta_iso.{1}
    (k := AlgebraicClosure ℚ)
  have : Nonempty (⊤ : (Point.point (AlgebraicClosure ℚ)).left.Opens) :=
    ⟨⟨(⊥ : PrimeSpectrum (AlgebraicClosure ℚ)), trivial⟩⟩
  exact ⟨_, _, fun h => one_ne_zero (α := Γ((Point.point (AlgebraicClosure ℚ)).left, ⊤))
    (congrArg (fun φ : structureModule (Point.point (AlgebraicClosure ℚ)) ⟶ _ =>
      φ.val.app (op ⊤) (1 : Γ((Point.point (AlgebraicClosure ℚ)).left, ⊤)))
        ((h.of_iso e.symm).eq_of_src (𝟙 _) 0))⟩

/-- Along the origin of the line the extraordinary inverse image puts `D` in degree one only. -/
theorem shriekPullback_origin :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 1).obj ((shriekPullback rationalOrigin).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf rationalLine))))) := by
  obtain ⟨e⟩ := shriekPullback_of_dimension rationalOrigin 0 1 dimensionLocus_rationalPoint
    dimensionLocus_rationalLine
  obtain ⟨e'⟩ := nonempty_derivedInverseImage_free rationalOrigin
  obtain ⟨e''⟩ := nonempty_homology_single_shift
    ((transferBimodule rationalOrigin).sheafTensorOnSheaves.obj
      (RelativeBimodule.freeModule (differentialOperatorSheaf rationalLine))) (-1)
  intro h
  refine not_isZero_transfer_free rationalOrigin (IsZero.of_iso ?_ e''.symm)
  exact h.of_iso ((DerivedCategory.homologyFunctor _ _).mapIso
    ((shiftFunctor _ (-1 : ℤ)).mapIso e'.symm ≪≫
      (e.app ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf rationalLine)))).symm))

/-- The derived inverse image of `D` along the origin is not zero. -/
theorem not_isZero_derivedInverseImage_origin :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((derivedInverseImage rationalOrigin).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf rationalLine))))) :=
  not_isZero_derivedInverseImage_free rationalOrigin

end Origin

end ClassicalLanglands.InverseImageTests

end
