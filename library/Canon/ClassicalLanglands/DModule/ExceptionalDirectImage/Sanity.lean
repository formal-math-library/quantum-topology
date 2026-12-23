import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.ConjugatePuncturedLine
import Canon.Lemmas.ClassicalLanglands.DModule.DualityVanishing
import Canon.Lemmas.ClassicalLanglands.DModule.PointFunctors

/-!
# Tests for the direct image with proper supports

The cohomology of `f_! K` vanishes over every open of the target that does not meet the image, so
for an empty source it vanishes altogether.
On the rational point `f_!` along the identity takes `D` in degree zero to itself: the cohomology
is non-zero in degree zero and vanishes in every other.  Along an affine immersion `f_!` takes the
dual of the functions to a module in degree zero, not zero when the source is not empty.  From the
punctured line it receives a non-zero map from a module at the origin, which no direct image does,
so `f_!` is not `f_*`.
-/

namespace ClassicalLanglands.ExceptionalDirectImageTests

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- A direct image is computed by a complex whose sections vanish over opens with empty
preimage. -/
theorem exists_complex_directImage (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) {W : Y.left.Opens}
    (hW : f.left ⁻¹ᵁ W = ⊥) :
    ∃ C : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ,
      Nonempty (DerivedCategory.Q.obj C ≅ (directImage f).obj K) ∧
        ∀ p, IsZero ((C.X p).over W) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  let L := DerivedCategory.Qh.rightAdjoint.obj
    ((RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f)).obj K)
  refine ⟨((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.as,
    ⟨((DerivedCategory.quotientCompQhIso _).app _).symm⟩, fun p => ?_⟩
  refine (SheafOfModules.isZero_over_iff _).2 fun V hV => ?_
  have hbot : f.left ⁻¹ᵁ V = ⊥ := eq_bot_iff.2 ((f.left.preimage_mono hV).trans_eq hW)
  have hsub : ∀ U : X.left.Opens, U = ⊥ → Subsingleton ((L.as.X p).val.obj (op U)) := by
    rintro U rfl
    exact ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq' (X := X.left.toTopCat)
      ((SheafOfModules.toSheaf _).obj (L.as.X p)) (fun i : PEmpty.{u + 1} => i.elim) ⊥
      (fun i => i.elim) bot_le s t fun i => i.elim⟩
  exact hsub _ hbot

/-- `f_! K` has no cohomology over an open of the target that does not meet the image of `f`. -/
theorem isZero_over_homology_of_preimage_eq_bot (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) {W : Y.left.Opens}
    (hW : f.left ⁻¹ᵁ W = ⊥) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj
      ((exceptionalDirectImage f).obj K)).over W) := by
  obtain ⟨C, ⟨e⟩, hC⟩ := exists_complex_directImage f ((duality X).obj (op K)) hW
  exact (isZero_over_homology_duality Y hC n).of_iso ((SheafOfModules.overFunctor _ W).mapIso
    ((DerivedCategory.homologyFunctor _ n).mapIso ((duality Y).mapIso e.op)))

/-- On opens outside a closed set containing the image, `f_! K` has no cohomology: its support
lies in the closure of the image. -/
theorem isZero_over_homology_compl_closure (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj ((exceptionalDirectImage f).obj K)).over
      (⟨(closure (Set.range f.left))ᶜ, isClosed_closure.isOpen_compl⟩ : Y.left.Opens)) :=
  isZero_over_homology_of_preimage_eq_bot f K
    (eq_bot_iff.2 fun x hx => (hx (subset_closure ⟨x, rfl⟩)).elim) n

/-- From the empty scheme `f_!` takes everything to zero. -/
theorem isZero_over_homology_of_isEmpty (f : X ⟶ Y) [IsEmpty X.left]
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj ((exceptionalDirectImage f).obj K)).over
      (⊤ : Y.left.Opens)) :=
  isZero_over_homology_of_preimage_eq_bot f K (eq_bot_iff.2 fun x _ => isEmptyElim x) n

/-- Along an affine immersion `f_!` of the dual of the functions is in degree zero. -/
theorem isZero_homology_dual_of_isAffineHom (f : X ⟶ Y) [IsImmersion f.left] [IsAffineHom f.left]
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((exceptionalDirectImage f).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)))))) :=
  isZero_homology_conjugate_directImage f hi

/-- Along an affine immersion with non-empty source `f_!` of the dual of the functions is not
zero. -/
theorem not_isZero_homology_dual_of_isAffineHom (f : X ⟶ Y) [IsImmersion f.left]
    [IsAffineHom f.left] [Nonempty X.left] :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((exceptionalDirectImage f).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)))))) :=
  not_isZero_homology_conjugate_directImage f

/-- The direct image from an open receives no map from a module that is zero on it. -/
theorem eq_zero_hom_to_directImage_of_isZeroOn (f : X ⟶ Y) {U : Y.left.Opens}
    (hU : Set.range f.left ⊆ U) {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : IsZeroOn N U) (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (g : (DerivedCategory.singleFunctor _ 0).obj N ⟶ (directImage f).obj K) : g = 0 :=
  eq_zero_hom_to_directImage f hU hN K g

section Point

open RationalPoint

attribute [local instance] HasDerivedCategory.standard

/-- On the rational point `f_!` along the identity keeps `D` in degree zero. -/
theorem nonempty_exceptionalDirectImage_id_point :
    Nonempty ((exceptionalDirectImage (𝟙 rationalPoint)).obj (operatorsComplex rationalPoint) ≅
      operatorsComplex rationalPoint) := by
  have := subsingleton_rationalPoint
  obtain ⟨a⟩ := nonempty_duality_unit_iso algebraMap_surjective_rationalPoint
    dimensionLocus_rationalPoint
  obtain ⟨b⟩ := nonempty_directImage_id_unit_iso algebraMap_surjective_rationalPoint
    dimensionLocus_rationalPoint
  exact ⟨(duality rationalPoint).mapIso (b.symm ≪≫ (directImage (𝟙 rationalPoint)).mapIso a.symm).op ≪≫ a⟩

/-- So `f_! D` is not zero in degree zero. -/
theorem not_isZero_homology_point :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj
      ((exceptionalDirectImage (𝟙 rationalPoint)).obj (operatorsComplex rationalPoint))) :=
  fun h => by
    obtain ⟨e⟩ := nonempty_exceptionalDirectImage_id_point
    exact not_isZero_homology_operatorsComplex
      (h.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso e.symm))

/-- `f_! D` is zero in every other degree. -/
theorem isZero_homology_point {n : ℤ} (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((exceptionalDirectImage (𝟙 rationalPoint)).obj (operatorsComplex rationalPoint))) := by
  obtain ⟨e⟩ := nonempty_exceptionalDirectImage_id_point
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ n).mapIso e)
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 n h
  · exact DerivedCategory.isZero_of_isLE _ 0 n h

end Point

section Line

attribute [local instance] HasDerivedCategory.standard

local instance smooth_line : Smooth (affineLineOver ℚ).hom := smooth_affineLineOver ℚ

/-- For the punctured line in the affine line some module at the origin maps non-trivially to
`f_!`, whereas it has only the zero map to every direct image. -/
theorem exists_ne_zero_hom_puncturedLine :
    ∃ (N : SheafOfModules.{0} (differentialOperatorSheaf (affineLineOver ℚ))),
      IsZeroOn N (puncturedLine ℚ) ∧
        ∃ g : (DerivedCategory.singleFunctor _ 0).obj N ⟶
          (exceptionalDirectImage (puncturedLineInclusion ℚ)).obj ((duality _).obj
            (op ((DerivedCategory.singleFunctor _ 0).obj
              (structureModule (Over.mk ((puncturedLine ℚ).ι ≫ (affineLineOver ℚ).hom)))))),
          g ≠ 0 :=
  exists_ne_zero_hom_conjugate_puncturedLine ℚ

end Line

end

end ClassicalLanglands.ExceptionalDirectImageTests
