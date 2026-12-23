import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Amplitude
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Approximation
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Packaging

/-!
# Perfect complexes computing coherent cohomology

For a proper finitely presented morphism to an affine scheme and a finitely presented module flat
over the base, the Čech complex of an affine cover has a model by finitely generated projective
modules in the degrees up to the dimension of the fibres, and it commutes with base change.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_baseChangeMap_of_isPullback`: base change.
* `AlgebraicGeometry.Scheme.Modules.exists_perfect_cechModuleComplex`: the perfect model.
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}

/-- The maps of Čech complexes induced by an isomorphism and its inverse cancel. -/
lemma cechModuleSystem_map_comp_map (U : ι → X.Opens) {M N : X.Modules} (e : M ≅ N) :
    FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.hom) (sectionsFunctor f)) ≫
      FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.inv) (sectionsFunctor f)) =
        𝟙 _ := by
  ext k : 1
  refine Pi.hom_ext _ _ fun s ↦ ?_
  have h : (cechSystemMap U e.hom).app s.1 ≫ (cechSystemMap U e.inv).app s.1 = 𝟙 _ := by
    simp [cechSystemMap, extendOpenMap, ← Functor.map_comp]
    rfl
  simp [FinsetComplex.map_f, FinsetComplex.mapObj, ← Functor.map_comp, h]

/-- Isomorphic modules have isomorphic Čech complexes. -/
def cechModuleComplexMapIso (U : ι → X.Opens) {M N : X.Modules} (e : M ≅ N) :
    cechModuleComplex f U M ≅ cechModuleComplex f U N :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    { hom := FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.hom) (sectionsFunctor f))
      inv := FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.inv) (sectionsFunctor f))
      hom_inv_id := cechModuleSystem_map_comp_map f U e
      inv_hom_id := cechModuleSystem_map_comp_map f U e.symm }

variable [X.IsSeparated]

/-- The base change map along a cartesian square is an isomorphism for flat quasi-coherent
modules. -/
theorem isIso_baseChangeMap_of_isPullback [HasDerivedCategory.{w₁} X.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] {A' : CommRingCat.{u}} {φ : A ⟶ A'}
    {X' : Scheme.{u}} {f' : X' ⟶ Spec A'} {g : X' ⟶ X} [HasDerivedCategory.{w₃} X'.Modules]
    [HasDerivedCategory.{w₄} (ModuleCat.{u} A')] [IsSeparated f]
    (h : IsPullback g f' f (Spec.map φ)) (F : X.Modules) [F.IsQuasicoherent]
    (hF : IsFlatOverSpec f F) (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) :
    IsIso (derivedBaseChangeMap f f' g h.w F) := by
  have : IsSeparated f' := MorphismProperty.of_isPullback h ‹IsSeparated f›
  have := isSeparated_of_spec f'
  have : IsAffineHom g := MorphismProperty.of_isPullback h.flip (isAffineHom_of_isAffine _)
  have := isQuasicoherent_pullback_obj g F
  have := isIso_transposeComplexHom_cechPullbackComplex F h haff
  exact isIso_baseChangeMap_of_cech f f' g h.w hF hU haff
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top])
    (fun i ↦ (haff i).preimage g)
    (cechPullbackComplex g F U) (cechResolution_pullback g F U)

/-- The Čech complex commutes with base change along a cartesian square. -/
def extendScalarsCechIso {A' : CommRingCat.{u}} {φ : A ⟶ A'} {X' : Scheme.{u}}
    {f' : X' ⟶ Spec A'} {g : X' ⟶ X} (h : IsPullback g f' f (Spec.map φ)) (F : X.Modules)
    [F.IsQuasicoherent] (haff : ∀ i, IsAffineOpen (U i)) :
    ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).obj
        (cechModuleComplex f U F) ≅
      cechModuleComplex f' (fun i ↦ g ⁻¹ᵁ U i) ((pullback g).obj F) :=
  have := isIso_transposeComplexHom_cechPullbackComplex F h haff
  asIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom
    (cechModuleComplexMap f f' g h.w (cechPullbackComplex g F U)))

/-- The Čech complex is exact above the dimension of the fibres modulo each maximal ideal. -/
theorem exactAt_extendScalars_cechModuleComplex [IsProper f] (F : X.Modules) [F.IsQuasicoherent]
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) {d : ℕ}
    (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d) (m : Ideal A) [m.IsMaximal] {i : ℤ}
    (hi : (d : ℤ) < i) :
    (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk m)).mapHomologicalComplex _).obj
      (cechModuleComplex f U F)).ExactAt i := by
  let k : CommRingCat.{u} := CommRingCat.of (A ⧸ m)
  let φ : A ⟶ k := CommRingCat.ofHom (Ideal.Quotient.mk m)
  let := Ideal.Quotient.field m
  have h := (IsPullback.of_hasPullback f (Spec.map φ))
  exact (exactAt_cechModuleComplex_closedPoint f h (Field.toIsField (A ⧸ m))
    Ideal.Quotient.mk_surjective hd F hU haff hi).of_iso (extendScalarsCechIso f h F haff).symm

/-- The Čech complex of a flat finitely presented module on a proper scheme has a perfect model
in the degrees up to the dimension of the fibres. -/
theorem exists_perfect_cechModuleComplex [IsProper f] [LocallyOfFinitePresentation f] {d : ℕ}
    (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d) (F : X.Modules)
    [SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) F]
    (hF : IsFlatOverSpec f F) :
    ∃ (n : ℕ) (U : Fin n → X.Opens), ⨆ i, U i = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (ψ : P ⟶ cechModuleComplex f U F),
        P.IsStrictlyGE 0 ∧ P.IsStrictlyLE d ∧
        (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧ QuasiIso ψ := by
  obtain ⟨A₀, φ, X₀, f₀, g, F₀, hA₀, hf₀, h, hF₀c, hF₀, ⟨e⟩⟩ :
      ∃ (A₀ : CommRingCat.{u}) (φ : A₀ ⟶ A) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec A₀) (g : X ⟶ X₀)
        (F₀ : X₀.Modules), IsNoetherianRing A₀ ∧ IsProper f₀ ∧ IsPullback g f f₀ (Spec.map φ) ∧
          coherent F₀ ∧ IsFlatOverSpec f₀ F₀ ∧ Nonempty ((pullback g).obj F₀ ≅ F) := by
    obtain ⟨S, X₀, f₀, g, F₀, hf₀, h, hF₀c, hF₀, he⟩ :=
      GLCoherent.exists_noetherian_model f F hF
    exact ⟨_, _, X₀, f₀, g, F₀, inferInstanceAs (IsNoetherianRing S.1), hf₀, h.flip, hF₀c, hF₀,
      he⟩
  have := hA₀
  have := hf₀
  have := hF₀c.1
  have := isQuasicoherent_of_isFinitePresentation F
  have := isSeparated_of_spec f₀
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : IsAffineHom g := MorphismProperty.of_isPullback h.flip (isAffineHom_of_isAffine _)
  have := HasDerivedCategory.standard.{u} X₀.Modules
  have := HasDerivedCategory.standard.{u} (ModuleCat.{u} A₀)
  obtain ⟨n, U₀, haff₀, hU₀⟩ := X₀.exists_finite_affine_cover
  have hU : ⨆ i, g ⁻¹ᵁ U₀ i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU₀, Scheme.Hom.preimage_top]
  have haff (i : Fin n) : IsAffineOpen (g ⁻¹ᵁ U₀ i) := (haff₀ i).preimage g
  have hfin (i : ℤ) : Module.Finite A₀ ((cechModuleComplex f₀ U₀ F₀).homology i) :=
    have := finite_cohomology_of_coherent f₀ hF₀c i
    Module.Finite.equiv (cohomologyIsoOfIso f₀
      (derivedSectionsObjCechIso f₀ F₀ hU₀ haff₀) i).toLinearEquiv.symm
  refine ⟨n, _, hU, haff, ?_⟩
  exact CochainComplex.exists_finite_projective_quasiIso_of_extendScalars_of_exactAt φ.hom
    (Fintype.card (Fin n)) (cechModuleComplex f₀ U₀ F₀) (flat_cechModuleComplex f₀ hF₀ haff₀) hfin
    (extendScalarsCechIso f₀ h F₀ haff₀ ≪≫ cechModuleComplexMapIso f _ e) d
    fun m hm i hi ↦ exactAt_extendScalars_cechModuleComplex f F hU haff hd m hi

end AlgebraicGeometry.Scheme.Modules
