import Canon.Geometry.Manifold.Bordism.Local.Locality.ModelStructure
import Canon.AlgebraicTopology.Localization.Bousfield
import Canon.Geometry.Manifold.StructuredManifold.SubmersionPullback

namespace StructuredManifoldSite.Locality.ModelStructure.Sanity

open CategoryTheory HomotopicalAlgebra SimplicialPresheaf

variable {S : StructuredManifoldSite} {d : ℕ}

/-- The injective cofibrations of `PSh_Δ(FEmb_d)` (objectwise monomorphisms) are exactly its
monomorphisms, the form in which the subject's standing statements bind the cofibrations.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem injectiveCofibrations_eq_monomorphisms :
    injectiveCofibrations (S.FEmb d)ᵒᵖ =
      MorphismProperty.monomorphisms (S.GeometricStructure d) := by
  ext F G f
  exact (NatTrans.mono_iff_mono_app f).symm

/-- `IsFlcModelStructure M` says exactly what the subject's standing statements assume of the flc
structure: cofibrations the monomorphisms, weak equivalences the flc weak equivalences.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem isFlcModelStructure_iff (M : ModelCategory (S.GeometricStructure d)) :
    GeometricStructure.IsFlcModelStructure M ↔
      @cofibrations _ _ M.categoryWithCofibrations =
          MorphismProperty.monomorphisms (S.GeometricStructure d) ∧
        @HomotopicalAlgebra.weakEquivalences _ _ M.categoryWithWeakEquivalences =
          GeometricStructure.flcWeakEquivalences S d := by
  unfold GeometricStructure.IsFlcModelStructure
  rw [injectiveCofibrations_eq_monomorphisms]

/-- The flc model structure is a left Bousfield localization of the Čech model structure: the
same cofibrations, and every Čech weak equivalence is an flc weak equivalence.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem cech_flc_isLeftBousfieldLocalization (M₁ M₂ : ModelCategory (S.GeometricStructure d))
    (h₁ : GeometricStructure.IsCechModelStructure M₁)
    (h₂ : GeometricStructure.IsFlcModelStructure M₂) :
    ModelCategory.IsLeftBousfieldLocalization M₁ M₂ := by
  refine ⟨h₂.1.trans h₁.1.symm, ?_⟩
  rw [h₁.2, h₂.2]
  exact fun _ _ _ hf Z hZ => hf Z hZ.1

/-- The fibrations of a model structure meeting `IsCechModelStructure` are `cechFibrations`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem fibrations_eq_cechFibrations [M : ModelCategory (S.GeometricStructure d)]
    (h : GeometricStructure.IsCechModelStructure M) :
    fibrations (S.GeometricStructure d) = GeometricStructure.cechFibrations S d := by
  rw [← trivialCofibrations_rlp]
  unfold trivialCofibrations
  rw [h.1, h.2]
  rfl

/-- The fibrations of a model structure meeting `IsFlcModelStructure` are `flcFibrations`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem fibrations_eq_flcFibrations [M : ModelCategory (S.GeometricStructure d)]
    (h : GeometricStructure.IsFlcModelStructure M) :
    fibrations (S.GeometricStructure d) = GeometricStructure.flcFibrations S d := by
  rw [← trivialCofibrations_rlp]
  unfold trivialCofibrations
  rw [h.1, h.2]
  rfl

/-- Localizing further has fewer fibrations: every flc fibration is a Čech fibration.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem flcFibrations_le_cechFibrations :
    GeometricStructure.flcFibrations S d ≤ GeometricStructure.cechFibrations S d :=
  fun _ _ _ hp _ _ i hi => hp i ⟨hi.1, fun Z hZ => hi.2 Z hZ.1⟩

/-- In the flc model structure the discrete representable `y f` of every flc localizer
`(ℝ^d × U → ℝ^d × U, id_U)` is a weak equivalence.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem weakEquivalence_flcGenerators [M : ModelCategory (S.GeometricStructure d)]
    (h : GeometricStructure.IsFlcModelStructure M) {X Y : S.FEmb d} {f : X ⟶ Y}
    (hf : FEmb.flcGenerators S d f) :
    WeakEquivalence (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) := by
  refine ⟨?_⟩
  rw [h.2]
  exact fun Z hZ => hZ.2 f hf

/-- Two model structures meeting `IsFlcModelStructure` have the same fibrations: the predicate
pins the model structure down.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem isFlcModelStructure_fibrations_unique (M₁ M₂ : ModelCategory (S.GeometricStructure d))
    (h₁ : GeometricStructure.IsFlcModelStructure M₁)
    (h₂ : GeometricStructure.IsFlcModelStructure M₂) :
    @fibrations _ _ M₁.categoryWithFibrations = @fibrations _ _ M₂.categoryWithFibrations :=
  (@fibrations_eq_flcFibrations S d M₁ h₁).trans (@fibrations_eq_flcFibrations S d M₂ h₂).symm

/-- On the source's canonical site `StMan = Man` (`manSite`), for `d = 2`: any model structure
meeting `IsFlcModelStructure` is a left Bousfield localization of any meeting
`IsCechModelStructure`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
theorem manSite_cech_flc_isLeftBousfieldLocalization
    (M₁ M₂ : ModelCategory (GeometricStructure StructuredManifoldSite.Sanity.manSite 2))
    (h₁ : GeometricStructure.IsCechModelStructure M₁)
    (h₂ : GeometricStructure.IsFlcModelStructure M₂) :
    ModelCategory.IsLeftBousfieldLocalization M₁ M₂ :=
  cech_flc_isLeftBousfieldLocalization M₁ M₂ h₁ h₂

end StructuredManifoldSite.Locality.ModelStructure.Sanity
