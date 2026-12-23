import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Sanity
import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preorientation
import Canon.Lemmas.SSet.RealizationComponents

/-!
# Tests for preoriented elliptic curves
-/

namespace AlgebraicGeometry.Spectral.ClassicalShadow

open CategoryTheory Opposite FurtherNotions ComplementaryLemmas SpectralScheme PreorientedCurve Simplicial

/-- Every elliptic curve over a ring spectrum has a preorientation, the constant map at zero. -/
theorem exists_preorientedCurve {X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme}
    (h : strictEllipticCurves X) : ∃ Y : PreorientedCurve, Y.group = X :=
  ⟨⟨X, h, Under.homMk
    (Over.homMk (sphereProj _ ≫ toSpace.map (X.map (isInitialLattice.to (lattice 1))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (pointedSpace X).hom)).trans
        (Category.comp_id _))))
    (Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (atInfty_sphereProj _)).trans (Category.id_comp _))))⟩, rfl⟩

variable {A : CommutativeRingSpectrum}

/-- Each point of the classifying space is given by an elliptic curve over a ring spectrum whose
ring `π₀` is that of `A`. -/
theorem isIso_homotopyRing_map (X : CurvesOver A) : IsIso (homotopyRing.map X.obj.hom.unop) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (X.property 0)

/-- A map of preoriented elliptic curves whose map of ring spectra is an isomorphism on `π₀` is an
isomorphism of the underlying elliptic curves. -/
theorem isIso_classical_map_of_isIso {X Y : PreorientedCurve} (f : PreorientedCurve.Hom X Y)
    (h : IsIso (homotopyRing.map (PreorientedCurve.base.map (X := X) (Y := Y) f).unop)) :
    IsIso (classical.map (X := X) (Y := Y) f) :=
  have : IsIso (EllipticCurve.Total.Hom.ring (classical.map (X := X) (Y := Y) f)) := h
  EllipticCurve.isIso_of_isIso_ring _

/-- The maps between preoriented elliptic curves over `A` are isomorphisms of the underlying
elliptic curves. -/
theorem isIso_classical_map {X Y : CurvesOver A} (f : X ⟶ Y) :
    IsIso (classical.map f.hom.left) := by
  have h : Y.obj.hom.unop ≫ (PreorientedCurve.base.map f.hom.left).unop = X.obj.hom.unop :=
    congrArg Quiver.Hom.unop (CostructuredArrow.w f.hom)
  have := isIso_homotopyRing_map X
  have := isIso_homotopyRing_map Y
  have : IsIso (homotopyRing.map Y.obj.hom.unop ≫
      homotopyRing.map (PreorientedCurve.base.map f.hom.left).unop) := by
    rw [← Functor.map_comp, h]
    infer_instance
  exact isIso_classical_map_of_isIso _
    (IsIso.of_isIso_comp_left (homotopyRing.map Y.obj.hom.unop) _)

/-- Objects of a category whose points lie in the same path component of the realisation of its
nerve have isomorphic images under every functor that inverts all maps. -/
theorem nonempty_iso_of_joined_nerve {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), IsIso (F.map f)) (X Y : C)
    (h : Joined ((nerve C).toTopVertex (nerveEquiv.symm X))
      ((nerve C).toTopVertex (nerveEquiv.symm Y))) : Nonempty (F.obj X ≅ F.obj Y) := by
  have key : ∀ c d : (nerve C) _⦋0⦌, SSet.π₀.mk c = SSet.π₀.mk d →
      Nonempty (F.obj (nerveEquiv c) ≅ F.obj (nerveEquiv d)) := by
    intro c d h
    rw [SSet.π₀.mk_eq_mk_iff] at h
    induction h with
    | rel c d e =>
      obtain ⟨e⟩ := e
      have := hF (nerve.homEquiv e)
      exact ⟨asIso (F.map (nerve.homEquiv e))⟩
    | refl c => exact ⟨Iso.refl _⟩
    | symm c d _ ih => exact ih.map Iso.symm
    | trans c d e _ _ ih₁ ih₂ => exact ih₁.elim fun i => ih₂.map (i ≪≫ ·)
  exact key _ _ ((SSet.joined_toTopVertex_iff _ _).1 h)

/-- If the points of two preoriented elliptic curves over `A` lie in the same path component of the
classifying space, their underlying elliptic curves are isomorphic. -/
theorem nonempty_iso_of_joined (X Y : CurvesOver A)
    (h : Joined (X := preorientedClassifyingSpace A)
      ((nerve (CurvesOver A)).toTopVertex (nerveEquiv.symm X))
      ((nerve (CurvesOver A)).toTopVertex (nerveEquiv.symm Y))) :
    Nonempty (classical.obj X.obj.left ≅ classical.obj Y.obj.left) :=
  nonempty_iso_of_joined_nerve (ObjectProperty.ι _ ⋙ CostructuredArrow.proj _ _ ⋙ classical)
    isIso_classical_map X Y h

end AlgebraicGeometry.Spectral.ClassicalShadow
