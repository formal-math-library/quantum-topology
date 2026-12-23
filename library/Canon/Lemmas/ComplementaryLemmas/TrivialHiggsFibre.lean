import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle
import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.TensorCategory
import Canon.Lemmas.ComplementaryLemmas.TrivialFibre
import Canon.Lemmas.ComplementaryLemmas.ZeroField
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# The trivial bundle with Higgs field zero

On a scheme over a field, a representation `V` of an affine group gives the sum of `dim V` copies of
the structure sheaf with Higgs field zero. The scalars may act through a map `φ` of fields: then the
functor sends `c • f` to `φ c • F f`.

## Main results

* `ComplementaryLemmas.TrivialHiggsTorsor.fibre`: the functor. It respects tensor products and is exact;
  it is faithful if the scheme is not empty.
* `ComplementaryLemmas.TrivialHiggsTorsor.exists_map_smul_ne`: it is not linear if `φ` is a map of the base
  field to itself that is not the identity.
* `ComplementaryLemmas.TrivialHiggsTorsor.isLocallyFree_of_iso`: a sheaf of modules that is isomorphic to a
  free one of finite rank is locally free and finitely presented.
-/

universe u v₁ u₁

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.TrivialHiggsTorsor

section Free

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] [HasBinaryProducts C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A basis of a sheaf of modules is a basis on each object of the site. -/
theorem isLocallyFreeData {M : SheafOfModules.{u} R} (σ : M.GeneratingSections) [IsIso σ.π] :
    σ.localGeneratorsData.IsLocallyFreeData where
  isIso i := by
    dsimp
    infer_instance

/-- A sheaf of modules that is isomorphic to a free one of finite rank is locally free and finitely
presented. -/
theorem isLocallyFree_of_iso {M : SheafOfModules.{u} R} {I : Type u} [Finite I]
    (e : SheafOfModules.free (R := R) I ≅ M) : M.IsLocallyFree ∧ M.IsFinitePresentation := by
  let σ := (SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom
  have hπ : IsIso (SheafOfModules.free.generatingSections (R := R) I).π := inferInstance
  have hσ : IsIso σ.π := by
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    exact IsIso.comp_isIso' hπ inferInstance
  have h : σ.localGeneratorsData.IsLocallyFreeData := isLocallyFreeData σ
  refine ⟨σ.localGeneratorsData.isLocallyFree, ⟨σ.localGeneratorsData.quasiCoherentData, ⟨fun i =>
    ⟨⟨inferInstanceAs (Finite I)⟩, ⟨inferInstanceAs (Finite (ULift Empty))⟩⟩⟩⟩⟩

end Free

attribute [local instance] modulesMonoidalCategory modulesSymmetricCategory
  modulesMonoidalPreadditive Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}}

/-- The structure sheaf of a nonempty scheme is not zero. -/
theorem unit_ne_zero [Nonempty X] : 𝟙 (𝟙_ X.Modules) ≠ 0 := by
  intro h
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have := X.component_nontrivial ⊤
  exact one_ne_zero (α := Γ(X, ⊤)) congr(($h).val.app (.op ⊤) (1 : Γ(X, ⊤)))

/-- A finite sum of copies of the structure sheaf is free. -/
def freeIso (n : ℕ) : SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) ≅
    (⨁ fun _ : Fin n => 𝟙_ X.Modules : X.Modules) :=
  show (∐ fun _ : ULift.{u} (Fin n) => 𝟙_ X.Modules) ≅ _ from
    Sigma.whiskerEquiv (f := fun _ : ULift.{u} (Fin n) => 𝟙_ X.Modules)
      (g := fun _ : Fin n => 𝟙_ X.Modules) Equiv.ulift (fun _ => Iso.refl _) ≪≫
        (biproduct.isoCoproduct _).symm

section Functor

variable (H : X.HilbertPolynomialData) {k : Type u} [Field k] (A : Type u) [CommRing A]
  [HopfAlgebra k A] (φ : k →+* H.baseField)

/-- The sum of `dim V` copies of the structure sheaf with Higgs field zero, as a functor of the
representation `V`. -/
def fibre : AffineGroupScheme.Rep k A ⥤ HiggsSheafCategory H :=
  letI := modulesLinear H
  TrivialFibre.fibre A φ X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)

/-- The functor is additive. -/
instance additive_fibre : (fibre H A φ).Additive :=
  letI := modulesLinear H
  inferInstanceAs
    (TrivialFibre.fibre A φ X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)).Additive

/-- The functor respects tensor products and the exchange of their factors. -/
instance braided_fibre : (fibre H A φ).Braided :=
  letI := modulesLinear H
  have := monoidalLinear_linearOfUnit (constantEnd H)
  inferInstanceAs
    (TrivialFibre.fibre A φ X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)).Braided

/-- The functor is faithful if the scheme is not empty. -/
instance faithful_fibre [Nonempty X] : (fibre H A φ).Faithful :=
  letI := modulesLinear H
  have := TrivialFibre.faithful_fibre A φ X.Modules unit_ne_zero
  inferInstanceAs
    (TrivialFibre.fibre A φ X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)).Faithful

/-- The functor is left exact. -/
instance preservesFiniteLimits_fibre : PreservesFiniteLimits (fibre H A φ) :=
  letI := modulesLinear H
  letI := TrivialFibre.linear φ X.Modules
  let F := UnitCopies.functor k X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)
  have := VectorSpaceExact.preservesFiniteLimits F
  inferInstanceAs (PreservesFiniteLimits (RepComodule.forgetRep k A ⋙ F))

/-- The functor is right exact. -/
instance preservesFiniteColimits_fibre : PreservesFiniteColimits (fibre H A φ) :=
  letI := modulesLinear H
  letI := TrivialFibre.linear φ X.Modules
  let F := UnitCopies.functor k X.Modules ⋙ ZeroField.zeroField (cotangentSheaf H)
  have := VectorSpaceExact.preservesFiniteColimits F
  inferInstanceAs (PreservesFiniteColimits (RepComodule.forgetRep k A ⋙ F))

/-- The functor on multiples of a map. -/
theorem map_smul {V W : AffineGroupScheme.Rep k A} (c : k) (f : V ⟶ W) :
    (fibre H A φ).map (c • f) = φ c • (fibre H A φ).map f :=
  letI := modulesLinear H
  TwistedEndomorphism.hom_ext (TrivialFibre.map_smul A φ X.Modules c f)

/-- The values of the functor are Higgs bundles. -/
theorem isHiggsBundle (V : AffineGroupScheme.Rep k A) : ∃ E : X.HiggsBundle H,
    E.toHiggsSheaf = HiggsSheafCategory.equiv H ((fibre H A φ).obj V) := by
  obtain ⟨h1, h2⟩ := isLocallyFree_of_iso (freeIso (X := X) (Module.finrank k V.carrier))
  have h0 : (HiggsSheafCategory.equiv H ((fibre H A φ).obj V)).field = 0 := zero_comp
  exact ⟨⟨HiggsSheafCategory.equiv H ((fibre H A φ).obj V), h2, h1, fun _ _ _ _ =>
    ((congrArg (· ≫ _) h0).trans zero_comp).trans ((congrArg (· ≫ _) h0).trans zero_comp).symm⟩,
    rfl⟩

/-- The cokernels of the values on maps are locally free. -/
theorem isLocallyFree_cokernel {V W : AffineGroupScheme.Rep k A} (f : V ⟶ W) :
    SheafOfModules.IsLocallyFree (R := X.ringCatSheaf)
      (cokernel ((HiggsSheafCategory.forget H).map ((fibre H A φ).map f))) := by
  let := modulesLinear H
  let := TrivialFibre.linear φ X.Modules
  let F := UnitCopies.functor k X.Modules
  have := VectorSpaceExact.preservesFiniteColimits F
  let e : F.obj (cokernel ((RepComodule.forgetRep k A).map f)) ≅
    cokernel (F.map ((RepComodule.forgetRep k A).map f)) := PreservesCokernel.iso F _
  exact (isLocallyFree_of_iso (freeIso _ ≪≫ e)).1

end Functor

/-- If the scalars act through a map of the base field to itself that is not the identity, then the
functor is not linear. -/
theorem exists_map_smul_ne [Nonempty X] (H : X.HilbertPolynomialData) (A : Type u) [CommRing A]
    [HopfAlgebra H.baseField A] {φ : H.baseField →+* H.baseField} (hφ : φ ≠ RingHom.id _) :
    ∃ c : H.baseField, (fibre H A φ).map (c • 𝟙 (𝟙_ (AffineGroupScheme.Rep H.baseField A))) ≠
      c • (fibre H A φ).map (𝟙 (𝟙_ (AffineGroupScheme.Rep H.baseField A))) := by
  let := modulesLinear H
  obtain ⟨c, hc⟩ := TrivialFibre.exists_map_smul_ne A hφ (unit_ne_zero (X := X))
  exact ⟨c, fun h => hc (congrArg TwistedEndomorphism.Hom.hom h)⟩

end ComplementaryLemmas.TrivialHiggsTorsor
