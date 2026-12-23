import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic.DualizingObject
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Unramified.Basic

universe w u

namespace AlgebraicGeometry.Scheme.DualizingSanity

open CategoryTheory

/-- On `Spec R`, the map `R → O(U)` of `Hom.constToPresheaf (𝟙 _)` is the algebra map. -/
theorem constToPresheaf_id_app (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op U) =
      CommRingCat.ofHom (algebraMap R Γ(Spec R, U)) := by
  simp only [Hom.constToPresheaf, Hom.id_appTop, Category.id_comp]
  rfl

/-- `Ω[B⁄A] = 0` for a localization `A → B` away from an element. -/
theorem subsingleton_kaehlerDifferential_away {A B : CommRingCat.{u}}
    (f : A ⟶ B) (r : A) (h : letI := f.hom.toAlgebra; IsLocalization.Away r B) :
    Subsingleton (CommRingCat.KaehlerDifferential f) := by
  let := f.hom.toAlgebra
  have := Algebra.FormallyUnramified.of_isLocalization (Rₘ := B) (Submonoid.powers r)
  exact Algebra.FormallyUnramified.subsingleton_kaehlerDifferential (R := A) (A := B)

/-- The zero map out of the presheaf `U ↦ Ω[O(U)⁄R]` on `Spec R` is locally injective. -/
theorem isLocallyInjective_zero_relativeDifferentials' (R : CommRingCat.{u}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Spec R))
      (0 : (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
        (Hom.constToPresheaf (𝟙 (Spec R)))).presheaf ⟶
          (Functor.const _).obj (AddCommGrpCat.of PUnit)) := by
  constructor
  intro U x y _ pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  refine ⟨_, homOfLE hle, ?_, hr⟩
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have : Subsingleton (CommRingCat.KaehlerDifferential
      ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D))) := by
    refine
      AlgebraicGeometry.Scheme.DualizingSanity.subsingleton_kaehlerDifferential_away _ r ?_
    have e : (inferInstance : Algebra R Γ(Spec R, D)) =
        ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D)).hom.toAlgebra :=
      Algebra.algebra_ext _ _ fun a => by
        rw [AlgebraicGeometry.Scheme.DualizingSanity.constToPresheaf_id_app]; rfl
    exact e ▸ (inferInstance : IsLocalization.Away r Γ(Spec R, D))
  exact Subsingleton.elim (α := CommRingCat.KaehlerDifferential
      ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D))) _ _

/-- The sheaf of relative differentials of the identity of `Spec R` is zero: `Ω_{R/R} = 0`. -/
theorem isZero_relativeDifferentials_id (R : CommRingCat.{u}) :
    Limits.IsZero (relativeDifferentials (𝟙 (Spec R))) := by
  let J := Opens.grothendieckTopology (Spec R)
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Hom.constToPresheaf (𝟙 (Spec R)))
  have :=
    AlgebraicGeometry.Scheme.DualizingSanity.isLocallyInjective_zero_relativeDifferentials' R
  let G : (TopologicalSpace.Opens (Spec R))ᵒᵖ ⥤ AddCommGrpCat.{u} :=
    (Functor.const _).obj (AddCommGrpCat.of PUnit)
  have hG : Limits.IsZero G := Functor.isZero _ fun _ =>
    show Limits.IsZero (AddCommGrpCat.of PUnit) from AddCommGrpCat.isZero_of_subsingleton _
  have : Presheaf.IsLocallySurjective J (0 : P.presheaf ⟶ G) :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ _ => ⟨0, rfl⟩
  have hW := J.W_of_isLocallyBijective (0 : P.presheaf ⟶ G)
  rw [GrothendieckTopology.W_iff] at hW
  have h0 : Limits.IsZero ((presheafToSheaf J AddCommGrpCat.{u}).obj P.presheaf) :=
    (Functor.map_isZero _ hG).of_iso (asIso ((presheafToSheaf J _).map 0))
  have h1 : Limits.IsZero
      ((SheafOfModules.toSheaf _).obj (relativeDifferentials (𝟙 (Spec R)))) := h0
  rw [Limits.IsZero.iff_id_eq_zero] at h1 ⊢
  exact (SheafOfModules.toSheaf _).map_injective
    (((SheafOfModules.toSheaf _).map_id _).trans
      (h1.trans ((SheafOfModules.toSheaf _).map_zero _ _).symm))

/-- The structure sheaf of `Spec ℚ` is not zero: its global sections are `ℚ`. -/
theorem not_isZero_unit_spec_rat :
    ¬ Limits.IsZero (SheafOfModules.unit (Spec (CommRingCat.of ℚ)).ringCatSheaf) := by
  intro h
  have h2 := ((SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _ ⋙
    (evaluation _ _).obj (Opposite.op ⊤))).map_isZero h
  have h3 := AddCommGrpCat.subsingleton_of_isZero h2
  have : Subsingleton Γ(Spec (CommRingCat.of ℚ), ⊤) := h3
  have h01 : (0 : Γ(Spec (CommRingCat.of ℚ), ⊤)) = 1 :=
    Subsingleton.elim (α := Γ(Spec (CommRingCat.of ℚ), ⊤)) _ _
  have h4 := congrArg (ΓSpecIso (CommRingCat.of ℚ)).hom.hom h01
  simp only [map_zero, map_one, zero_ne_one] at h4

/-- An `O_X`-module `M` placed in degree `0` and shifted by `[1]` has `M` as its cohomology in
degree `-1`. -/
theorem nonempty_homologyFunctor_neg_one_iso {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (M : X.Modules) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules (-1)).obj
      (curveDualizingObject ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≅ M) := by
  let e₁ := ((DerivedCategory.homologyFunctor X.Modules 0).shiftIso 1 (-1) 0 (by norm_num)).app
    ((DerivedCategory.singleFunctor X.Modules 0).obj M)
  let e₂ := (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M
  exact ⟨e₁ ≪≫ e₂⟩

end AlgebraicGeometry.Scheme.DualizingSanity

namespace AlgebraicGeometry.Scheme

open CategoryTheory

/-- The dualizing object `Ω_{X/R}[1]` has cohomology `Ω_{X/R}` in degree `-1`.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem nonempty_homologyFunctor_neg_one_curveDualizingComplex {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules (-1)).obj (curveDualizingComplex f) ≅
      relativeDifferentials f) :=
  AlgebraicGeometry.Scheme.DualizingSanity.nonempty_homologyFunctor_neg_one_iso _

/-- For the identity of `Spec R`, where `Ω_{R/R} = 0`, `curveDualizingComplex` is zero.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem isZero_curveDualizingComplex_id (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec R).Modules] :
    Limits.IsZero (curveDualizingComplex (𝟙 (Spec R))) :=
  Functor.map_isZero _ (Functor.map_isZero _
    (AlgebraicGeometry.Scheme.DualizingSanity.isZero_relativeDifferentials_id R))

/-- `curveDualizingComplex` of the identity of `Spec ℚ` is zero, while the shift `O[1]` of the
structure sheaf placed in degree `0` is not: the object is computed from `f`.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem isZero_curveDualizingComplex_id_rat
    [HasDerivedCategory.{1} (Spec (CommRingCat.of ℚ)).Modules] :
    Limits.IsZero (curveDualizingComplex (𝟙 (Spec (CommRingCat.of ℚ)))) :=
  Functor.map_isZero _ (Functor.map_isZero _
    (AlgebraicGeometry.Scheme.DualizingSanity.isZero_relativeDifferentials_id _))

/-- The near miss: the shift of the structure sheaf `O` of `Spec ℚ`, placed in degree `0`, is not
zero; so `O[1]` is not `curveDualizingComplex` of the identity of `Spec ℚ`.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem not_isZero_curveDualizingObject_unit_rat
    [HasDerivedCategory.{1} (Spec (CommRingCat.of ℚ)).Modules] :
    ¬ Limits.IsZero (curveDualizingObject
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℚ)).Modules 0).obj
        (SheafOfModules.unit (Spec (CommRingCat.of ℚ)).ringCatSheaf))) := fun h =>
  AlgebraicGeometry.Scheme.DualizingSanity.not_isZero_unit_spec_rat
    (((DerivedCategory.homologyFunctor (Spec (CommRingCat.of ℚ)).Modules (-1)).map_isZero h).of_iso
      (AlgebraicGeometry.Scheme.DualizingSanity.nonempty_homologyFunctor_neg_one_iso
        _).some.symm)

end AlgebraicGeometry.Scheme

