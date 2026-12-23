import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.ClassicalLanglands.DModule.ConjugatePuncturedLine
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageIdentity
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.SatakeTheory.DModuleFunctors.Composition
import Canon.Lemmas.SatakeTheory.DModuleFunctors.DirectImageLine
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Tests for the direct image of D-modules

Along the identity the pushforward of modules is exact, so the direct image of `D_X` is
`D_{X←X} ⊗ D_X` in degree zero.  It is not zero on a point, where the identity of the top forms is
a non-zero section of the bimodule; the forms of degree zero of a point include the constant one.
Along an open immersion the direct image is right adjoint to the extraordinary inverse image and
restricts back to the complex. Along the origin of the line it takes the functions to a non-zero
holonomic module in degree zero. Its sections depend only on the trace of the open on the source,
so from the punctured line it receives only the zero map from a module at the origin.

The direct image is computed by resolutions and along a composite it is the composite. Along a
smooth map of relative dimension `d` it starts in degree `-d` with the sections horizontal along the
fibres; from the line to the point it gives the de Rham cohomology of the line.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.DirectImageTests

attribute [local instance] sectionsAlgebra

section Pushforward

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A module is zero if its pushforward along the identity is. -/
theorem isZero_of_isZero_pushforwardModules_id
    (M : SheafOfModules.{u} (inverseImageRing (𝟙 X : X ⟶ X).left.base
      (differentialOperatorSheaf X).obj))
    (h : IsZero ((pushforwardModules (𝟙 X)).obj M)) : IsZero M :=
  (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.toSheaf _).map_injective
    ((((SheafOfModules.toSheaf (differentialOperatorSheaf X)).map_isZero h).of_iso
      (pushforwardIdToSheafIso.app M).symm).eq_of_src _ _))

end Pushforward

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

/-- The form of degree zero with value one. -/
def constantForm (U : X.left.Opens) : TopForm X U :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => AlternatingMap.constLinearEquivOfIsEmpty 1
    | ⟨_ + 1, _⟩ => 0,
  fun n W W' h v => by
    cases n with
    | zero => exact map_one _
    | succ n => exact map_zero _⟩

/-- The identity of the top forms, as a section of `D_{X←X}`. -/
def formsIdentity : (formSetting (𝟙 X)).operators ⊤ :=
  ⟨fun p => restrictFormLinear X p.2.2, fun _ _ _ _ _ => rfl, fun _ _ => ⟨⊤, trivial, 0, fun p _ =>
    isOrderLE_zero_iff.2 fun a η => TopForm.restrict_smul p.2.2 a η⟩⟩

/-- On a scheme of dimension zero the identity of the forms is not zero. -/
theorem formsIdentity_ne_zero (hX : dimensionLocus X 0 = ⊤) [Nonempty X.left] :
    (show (transferBimoduleLeft (𝟙 X)).carrier.obj (op (⊤ : X.left.Opens)) from formsIdentity) ≠
      0 := by
  intro h
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, trivial⟩⟩
  have h' := congrArg
    (fun φ : (formSetting (𝟙 X)).operators ⊤ =>
      φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ (constantForm ⊤)) h
  refine one_ne_zero (α := Γ(X.left, ⊤)) (Eq.trans ?_
    (congrArg (fun η : TopForm X ⊤ => η.eval 0 ⟨⊤, le_inf le_rfl hX.ge⟩ Fin.elim0) h'))
  rfl

/-- The direct image of `D_X` along the identity of a scheme of dimension zero is not zero. -/
theorem not_isZero_directImage_id
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (hX : dimensionLocus X 0 = ⊤) [Nonempty X.left] :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((directImage (𝟙 X)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf X))))) := fun h => by
  obtain ⟨e⟩ := nonempty_directImage_id_free (X := X)
  refine RelativeBimodule.not_isZero_sheafTensor_free (transferBimoduleLeft (𝟙 X))
    (formRelativeAction (𝟙 X)).isSheaf
    formsIdentity (formsIdentity_ne_zero hX) (isZero_of_isZero_pushforwardModules_id _ ?_)
  exact ((h.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso e.symm))).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm

/-- The direct image of `D` along the identity is concentrated in degree zero. -/
theorem isZero_homology_directImage_id
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((directImage (𝟙 X)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf X))))) := by
  obtain ⟨e⟩ := nonempty_directImage_id_free (X := X)
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- Along an open immersion `f_*` is right adjoint to `f^!`, with invertible counit. -/
theorem exists_adjunction_directImage_openImmersion (j : X ⟶ Y) [IsOpenImmersion j.left]
    [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    ∃ adj : shriekPullback.{w', w, u} j ⊣ directImage.{w, w', u} j, IsIso adj.counit :=
  ⟨shriekPullbackDirectImageAdjunction j, inferInstance⟩

/-- Along an affine immersion the direct image of the functions is a holonomic module in degree
zero. -/
theorem isHolonomicDModule_directImage_immersion (j : X ⟶ Y) [IsImmersion j.left]
    [IsAffineHom j.left]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    IsHolonomicDModule ((DerivedCategory.homologyFunctor _ 0).obj ((directImage j).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)))) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj ((directImage j).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)))) :=
  ⟨isHolonomicDModule_homology_directImage_structureModule j, fun _ hi =>
    isZero_homology_directImage_of_ne_zero (hasTransferCharts j)
      (isIntegrableConnection_functions X).isQuasicoherentDModule hi⟩

section AffineImmersion

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (j : X ⟶ Y) [IsImmersion j.left] [IsAffineHom j.left]

/-- Along an affine immersion the sections of the direct image of the functions over an open
depend only on the trace of the open on the source: restriction between opens with the same trace
is bijective. -/
theorem bijective_restriction_directImage_functions {V V' : Y.left.Opens} (hle : V' ≤ V)
    (hV : (V : Set Y.left) ∩ Set.range j.left ⊆ V') :
    Function.Bijective (((DerivedCategory.homologyFunctor _ 0).obj ((directImage j).obj
      ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)))).val.map
        (homOfLE hle).op) :=
  bijective_restriction_homology_directImage (hasTransferCharts j)
    (isIntegrableConnection_functions X) hle hV

end AffineImmersion

section Functoriality

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (f : X ⟶ Y)

/-- The direct image is computed by resolutions. Let `K` be a complex bounded above with terms whose
stalks are projective over the operators, and `I` a K-injective resolution of `D_{Y←X} ⊗ K`. Then
the direct image of `K` is the pushforward of `I`. -/
theorem nonempty_directImage_of_resolutions
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p x, Projective
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).obj (K.X p).val))
    (I : CochainComplex (SheafOfModules.{u}
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ℤ) [I.IsKInjective]
    (i : ((transferBimoduleLeft f).sheafTensorOnSheaves.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ I) [QuasiIso i] :
    Nonempty ((directImage f).obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj
      (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  let R := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  have := isLeftAdjoint_Qh_sheafOfModules R
  have : QuasiIso ((RelativeBimodule.tensorComplexAugmentation (constantsHom X)
      (transferBimoduleLeft f)).app K) :=
    RelativeBimodule.quasiIso_tensorComplexAugmentation_app _ _ K hK fun p =>
      (RelativeBimodule.quasiIso_tensorResolutionAugmentation_iff _ _ _).2 fun x =>
        @RelativeBimodule.IsTorAcyclicAt.of_projective _ _ _ _ _ _ _ _ (h p x)
  exact DerivedCategory.nonempty_iso_rightAdjointComp_obj (pushforwardModules f)
    ((RelativeBimodule.derivedTensorFactors (constantsHom X) (transferBimoduleLeft f)).app K ≪≫
      asIso (DerivedCategory.Q.map ((RelativeBimodule.tensorComplexAugmentation (constantsHom X)
        (transferBimoduleLeft f)).app K)) ≪≫ asIso (DerivedCategory.Q.map i))

/-- Along a closed immersion followed by any map the direct image is the composite, on complexes
bounded above. -/
theorem nonempty_directImage_comp {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] (g : Y ⟶ Z)
    [IsClosedImmersion f.left] :
    Nonempty ((DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
          directImage f ⋙ directImage g ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙ directImage (f ≫ g)) :=
  LanglandsSatake.nonempty_directImage_comp_iso f g

/-- Along a map smooth of relative dimension `d` the direct image of a module starts in degree `-d`,
where it is the sheaf of maps from `D_{X→Y}` to the module, the sections horizontal along the
fibres. -/
theorem directImage_smooth [IsAlgClosed k] (d : ℕ) [SmoothOfRelativeDimension d f.left] :
    (∀ M, ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE (-(d : ℤ))) ∧
      Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ directImage f ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y))
          (-(d : ℤ)) ≅ (transferBimodule f).sheafHom) :=
  LanglandsSatake.exists_lowest_directImage f d

end Functoriality

section Varieties

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- On complexes with holonomic cohomology the direct image along any composite is the composite,
and that along an identity is the identity. -/
theorem nonempty_directImage_functorial {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom] (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    Nonempty ((holonomicComplexes X).ι ⋙ directImage f ⋙ directImage g ≅
        (holonomicComplexes X).ι ⋙ directImage (f ≫ g)) ∧
      Nonempty ((holonomicComplexes X).ι ⋙ directImage (𝟙 X) ≅ (holonomicComplexes X).ι) :=
  ⟨SatakeTheory.DModuleFunctors.nonempty_directImage_comp_iso f g,
    SatakeTheory.DModuleFunctors.nonempty_directImage_id_iso⟩

open SatakeTheory.DModuleFunctors in
variable (k) in
/-- From the affine line to the point the direct image of the functions is the cohomology of the
de Rham complex of the line: the ground field, in degree minus one. -/
theorem nonempty_directImage_line :
    Nonempty ((directImage (lineProjection k)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureModule (affineLineOver k))) ≅
      (DerivedCategory.singleFunctor _ (-1)).obj (structureModule (Point.point k))) :=
  nonempty_directImage_line_iso

end Varieties

section Line

attribute [local instance] HasDerivedCategory.standard

/-- So from the affine line to the point the direct image of the functions has cohomology in degree
minus one. -/
theorem exists_directImage_line :
    ∃ f : affineLineOver (AlgebraicClosure ℚ) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure ℚ)))),
      ¬ IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj ((directImage f).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule (affineLineOver (AlgebraicClosure ℚ)))))) := by
  obtain ⟨e⟩ := SatakeTheory.DModuleFunctors.nonempty_homology_directImage_line_iso.{1}
    (k := AlgebraicClosure ℚ)
  have : Nonempty (⊤ : (Point.point (AlgebraicClosure ℚ)).left.Opens) :=
    ⟨⟨(⊥ : PrimeSpectrum (AlgebraicClosure ℚ)), trivial⟩⟩
  exact ⟨_, fun h => one_ne_zero (α := Γ((Point.point (AlgebraicClosure ℚ)).left, ⊤))
    (congrArg (fun φ : structureModule (Point.point (AlgebraicClosure ℚ)) ⟶ _ =>
      φ.val.app (op ⊤) (1 : Γ((Point.point (AlgebraicClosure ℚ)).left, ⊤)))
        ((h.of_iso e.symm).eq_of_src (𝟙 _) 0))⟩

local instance smooth_affineLine : Smooth (affineLineOver ℚ).hom := smooth_affineLineOver ℚ

/-- From the punctured line the direct image of the functions has, over the whole line, the
sections over the punctured line, and a module at the origin maps to it by zero only. -/
theorem directImage_puncturedLine :
    let j := puncturedLineInclusion ℚ
    let M := (directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj
      (structureModule (Over.mk ((puncturedLine ℚ).ι ≫ (affineLineOver ℚ).hom))))
    Function.Bijective (((DerivedCategory.homologyFunctor _ 0).obj M).val.map
        (homOfLE (le_top : puncturedLine ℚ ≤ ⊤)).op) ∧
      ∀ N : SheafOfModules.{0} (differentialOperatorSheaf (affineLineOver ℚ)),
        IsZeroOn N (puncturedLine ℚ) →
          ∀ g : (DerivedCategory.singleFunctor _ 0).obj N ⟶ M, g = 0 := by
  have := isAffineHom_puncturedLineInclusion ℚ
  have := isImmersion_puncturedLineInclusion ℚ
  exact ⟨bijective_restriction_directImage_functions (puncturedLineInclusion ℚ) le_top
      fun x hx => (range_puncturedLineInclusion ℚ).le hx.2,
    fun N hN g => eq_zero_hom_to_directImage (puncturedLineInclusion ℚ)
      (range_puncturedLineInclusion ℚ).le hN _ g⟩

end Line

section Point

attribute [local instance] HasDerivedCategory.standard

/-- The point over `ℚ`. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

instance smooth_point : Smooth point.hom :=
  inferInstanceAs (Smooth (𝟙 _))

/-- On the point over `ℚ` the direct image of `D` along the identity is not zero. -/
theorem not_isZero_directImage_point :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((directImage (𝟙 point)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf point))))) :=
  have : Nonempty point.left := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  not_isZero_directImage_id (X := point) <| by
    have : SmoothOfRelativeDimension 0 point.hom :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of ℚ))))
    refine eq_top_iff.2 (le_sSup ?_)
    simpa using smoothOfRelativeDimension_comp (n := 0) (m := 0)
      (⊤ : point.left.Opens).ι point.hom

instance isClosedImmersion_rationalOrigin : IsClosedImmersion rationalOrigin.left :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨MvPolynomial.C a, by simp⟩

/-- Along the origin of the line the direct image of the functions is not zero in degree zero. -/
theorem not_isZero_directImage_origin :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((directImage rationalOrigin).obj
      ((DerivedCategory.singleFunctor _ 0).obj (structureModule rationalPoint)))) :=
  not_isZero_homology_directImage_structureModule rationalOrigin

end Point

end ClassicalLanglands.DirectImageTests

end
