/-
Representatives of the morphisms of the category of extended spin surfaces.
-/
import Canon.Lemmas.Bordism.ExtendedTheory.SymmetricFunctor
import Canon.Lemmas.Bordism.SpinTheory.ExtendedCategory

/-!
# Representatives of classes of extended spin bordisms

Gluings, product cylinders, mapping cylinders and disjoint unions of extended spin bordisms
represent the composites, the identities, the canonical isomorphisms and the tensor products of the
category of extended spin surfaces.

## Main results

* `BordismB.ExtendedSpinBordism.IsGluing.of_comp_of`: gluings.
* `BordismB.ExtendedSpinBordism.IsCylinder.of_eq_id`: product cylinders.
* `BordismB.ExtendedSpinBordism.IsMappingCylinder.of_eq_ofDiffeo`: mapping cylinders.
* `BordismB.ExtendedSpinBordism.of_sum`: disjoint unions.
-/

open CategoryTheory MonoidalCategory Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The disjoint union of two extended spin surfaces has the disjoint union of the two spin
structures. -/
theorem isSum_union (S S' : ExtendedSpinSurface) : SpinSurface.IsSum S S' (S.union S').spin :=
  ⟨SpinSurface.isPullback_inl S.toSpinSurface S'.toSpinSurface,
    SpinSurface.isPullback_inr S.toSpinSurface S'.toSpinSurface⟩

namespace ExtendedSpinBordism

attribute [local instance] category monoidalCategory symmetricCategory

variable {S T U S' T' : ExtendedSpinSurface}

/-- A gluing represents the composite. -/
theorem IsGluing.of_comp_of {W₁ : ExtendedSpinBordism S T} {W₂ : ExtendedSpinBordism T U}
    {X : ExtendedSpinBordism S U} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) :
    (Hom.of W₁).comp (Hom.of W₂) = Hom.of X :=
  Hom.ext (SpinBordism.IsGluing.mk_comp_mk (W₁ := W₁.toSpinBordism) (W₂ := W₂.toSpinBordism)
    (X := X.toSpinBordism) ⟨h.1.1, h.2⟩) h.1.of_comp_of

/-- A mapping cylinder represents the class of the diffeomorphism. -/
theorem IsMappingCylinder.of_eq_ofDiffeo {W : ExtendedSpinBordism S T}
    {f : S.toSpinSurface.Diffeo T.toSpinSurface}
    (h : W.IsMappingCylinder f.toDiffeomorph f.preserves) : Hom.of W = Hom.ofDiffeo f := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := h
  refine Hom.ext (SpinBordism.Hom.mk_eq_mk ?_) rfl
  let V : SpinBordism S.toSpinSurface T.toSpinSurface :=
    ⟨(BordismB.cylinder T.toExtendedSurface.surface).relabelIn f.toDiffeomorph f.preserves, q, h₀,
      h₁⟩
  exact V.isEquivalent_of_isPullback_id ((Supplements.SpinP1.isPullback_id_of_isProductSpin hq
    (exists_isProductSpin T.spin).choose_spec).mono (endFrames_relabelIn_subset f.preserves)) _ _

/-- Every diffeomorphism of spin surfaces has a mapping cylinder. -/
theorem exists_isMappingCylinder (f : S.toSpinSurface.Diffeo T.toSpinSurface) :
    ∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f.toDiffeomorph f.preserves ∧
      Hom.of W = Hom.ofDiffeo f := by
  obtain ⟨W, hW⟩ := exists_isMappingCylinder_of_isPullback f.toDiffeomorph f.preserves f.isPullback
  exact ⟨W, hW, hW.of_eq_ofDiffeo⟩

/-- A product cylinder represents the identity. -/
theorem IsCylinder.of_eq_id {W : ExtendedSpinBordism S S} (h : W.IsCylinder) : Hom.of W = 𝟙 S := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := isCylinder_iff.1 h
  refine Hom.ext (SpinBordism.Hom.mk_eq_mk ?_) rfl
  let V : SpinBordism S.toSpinSurface S.toSpinSurface :=
    ⟨BordismB.cylinder S.toExtendedSurface.surface, q, h₀, h₁⟩
  exact V.isEquivalent_of_isPullback_id (Supplements.SpinP1.isPullback_id_of_isProductSpin hq
    (exists_isProductSpin S.spin).choose_spec) _ _

/-- A disjoint union represents the tensor product. -/
theorem of_sum (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T')
    {q : RigidSpinStructure (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation}
    (h₀ h₁)
    (h : W.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inl q W.toExtendedBordismB.toBordismB.endFrames)
    (h' : W'.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames) :
    Hom.of (S := S.union S') (T := T.union T') ⟨W.toExtendedBordismB.sum W'.toExtendedBordismB, q,
      h₀, h₁⟩ = (Hom.of W).tensor (Hom.of W') := by
  refine Hom.ext (SpinBordism.Hom.mk_eq_mk ?_) rfl
  let V : SpinBordism (S.toSpinSurface.union S'.toSpinSurface)
    (T.toSpinSurface.union T'.toSpinSurface) :=
    ⟨W.toSpinBordism.toBordismB.sum W'.toSpinBordism.toBordismB, q, h₀, h₁⟩
  exact V.isEquivalent_of_isPullback_id (W.toSpinBordism.isPullback_id_of_sum W'.toSpinBordism h h'
    ((W.toSpinBordism.isPullback_inl W'.toSpinBordism).mono (subset_univ _))
    ((W.toSpinBordism.isPullback_inr W'.toSpinBordism).mono (subset_univ _))) _ _

end ExtendedSpinBordism

end BordismB
