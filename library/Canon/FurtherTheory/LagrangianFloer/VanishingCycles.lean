/-
Vanishing cycles of a holomorphic function.
-/
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Manifold.SpinCovering
import Canon.MicrolocalSheaf.MicroSupport
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Vanishing cycles of a holomorphic function

Let `f` be a holomorphic function on a complex manifold `U`, or any continuous function on a space
`U`, and `i : U₀ → U` the inclusion of its zero fibre `U₀ = f⁻¹(0)`.  The universal cover of
`ℂ ∖ {0}` is pulled back along `f` to a space `π : Ũ → U`.  The nearby cycles of a complex `C` of
sheaves on `U` are `ψ_f(C) = i^* Rπ_* π^* C`, and the vanishing cycles `φ_f(C)` are the cone of the
comparison `i^* C → ψ_f(C)`.  Both are functors of the complex `C`, for the derived direct image is
taken of a functorial K-injective resolution.

## Main definitions

* `FurtherTheory.LagrangianFloer.nearbyCycles k f i`, `vanishingCycleFunctor k f i`: the functors of
  nearby and of vanishing cycles, for any map `i` to `U` in the place of the inclusion.
* `FurtherTheory.LagrangianFloer.vanishingCycles k f`: the vanishing cycle functor `φ_f`, to the
  complexes on the zero fibre and on its subsets.
* `FurtherTheory.LagrangianFloer.localSystem k hp`: the rank one local system of a double cover.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- Direct images of sheaves of modules are additive. -/
instance pushforward_additive {k : Type} [Ring k] {U V : TopCat.{0}} (g : U ⟶ V) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).Additive where
  map_add := by intros; rfl

variable (k : Type) [CommRing k]

/-- The complexes of sheaves of `k`-modules on a space. -/
abbrev SheafComplex (U : TopCat.{0}) : Type 1 :=
  CochainComplex (U.Sheaf (ModuleCat.{0} k)) ℤ

section Functor

variable {U V P : TopCat.{0}}

/-- The inverse image of complexes of sheaves. -/
abbrev inverseImageFunctor (g : U ⟶ V) : SheafComplex k V ⥤ SheafComplex k U :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) g).mapHomologicalComplex _

/-- The direct image of complexes of sheaves, applied to each sheaf. -/
abbrev directImageFunctor (g : U ⟶ V) : SheafComplex k U ⥤ SheafComplex k V :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).mapHomologicalComplex _

/-- The inverse image of complexes of sheaves is left adjoint to the direct image. -/
abbrev imageAdjunction (g : U ⟶ V) : inverseImageFunctor k g ⊣ directImageFunctor k g :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g).mapComplexes

variable (U) in
/-- A functorial resolution of complexes of sheaves by K-injective complexes. -/
def resolution : SheafComplex k U ⥤ SheafComplex k U :=
  (CochainComplex.exists_functorial_kInjective_resolution (U.Sheaf (ModuleCat.{0} k)) :
    ∃ (R : SheafComplex k U ⥤ SheafComplex k U) (η : 𝟭 _ ⟶ R), ∀ C, Mono (η.app C) ∧
      QuasiIso (η.app C) ∧ (R.obj C).IsKInjective ∧ ∀ n, Injective ((R.obj C).X n)).choose

variable (U) in
/-- The quasi-isomorphism of a complex of sheaves to its resolution. -/
def toResolution : 𝟭 _ ⟶ resolution k U :=
  (CochainComplex.exists_functorial_kInjective_resolution
    (U.Sheaf (ModuleCat.{0} k))).choose_spec.choose

theorem resolution_spec (C : SheafComplex k U) :
    Mono ((toResolution k U).app C) ∧ QuasiIso ((toResolution k U).app C) ∧
      ((resolution k U).obj C).IsKInjective ∧ ∀ n, Injective (((resolution k U).obj C).X n) :=
  (CochainComplex.exists_functorial_kInjective_resolution
    (U.Sheaf (ModuleCat.{0} k))).choose_spec.choose_spec C

variable (f : U → ℂ) (i : P ⟶ U)

/-- The pull back along `f` of the universal cover `exp : ℂ → ℂ ∖ {0}`: the points of `U` with a
logarithm of the value of `f`. -/
def expCover : TopCat.{0} :=
  TopCat.of {p : ↑U × ℂ // Complex.exp p.2 = f p.1}

/-- The projection of the cover. -/
def expProjection : expCover f ⟶ U :=
  TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The functor `Rπ_* π^*`, for the projection `π` of the cover. -/
def coverDirectImage : SheafComplex k U ⥤ SheafComplex k U :=
  inverseImageFunctor k (expProjection f) ⋙ resolution k (expCover f) ⋙
    directImageFunctor k (expProjection f)

/-- The natural map `C → Rπ_* π^* C`. -/
def toCoverDirectImage : 𝟭 _ ⟶ coverDirectImage k f :=
  (imageAdjunction k (expProjection f)).unit ≫
    Functor.whiskerLeft (inverseImageFunctor k (expProjection f)) (Functor.whiskerRight
      (toResolution k (expCover f)) (directImageFunctor k (expProjection f)))

/-- The functor `ψ_f = i^* Rπ_* π^*` of nearby cycles. -/
def nearbyCycles : SheafComplex k U ⥤ SheafComplex k P :=
  coverDirectImage k f ⋙ inverseImageFunctor k i

/-- The comparison `i^* C → ψ_f(C)` with the nearby cycles. -/
def toNearbyCycles : inverseImageFunctor k i ⟶ nearbyCycles k f i :=
  Functor.whiskerRight (toCoverDirectImage k f) (inverseImageFunctor k i)

/-- The functor `φ_f` of vanishing cycles: the cone of the comparison with the nearby cycles. -/
def vanishingCycleFunctor : SheafComplex k U ⥤ SheafComplex k P where
  obj C := CochainComplex.mappingCone ((toNearbyCycles k f i).app C)
  map φ := CochainComplex.mappingCone.map _ _ _ _ ((toNearbyCycles k f i).naturality φ).symm
  map_id C := by
    simp only [CategoryTheory.Functor.map_id]
    exact CochainComplex.mappingCone.map_id _
  map_comp φ φ' := by
    simp only [Functor.map_comp]
    exact CochainComplex.mappingCone.map_comp ..

end Functor

section ZeroFibre

variable {U : Type} [TopologicalSpace U]

/-- The functors from the complexes of sheaves on `U` to those on the subsets of the zero fibre
`f⁻¹(0)` of a function `f`. -/
def ZeroFibreFunctor (f : U → ℂ) : Type _ :=
  SheafComplex k (TopCat.of U) ⥤ ∀ X : {X : Set U // X ⊆ f ⁻¹' {0}}, SheafComplex k (TopCat.of X.1)

variable {k} in
/-- The value of such a functor at a complex `C`, on a subset `X` of the zero fibre. -/
def ZeroFibreFunctor.value {f : U → ℂ} (Φ : ZeroFibreFunctor k f) (C : SheafComplex k (TopCat.of U))
    {X : Set U} (hX : X ⊆ f ⁻¹' {0}) : SheafComplex k (TopCat.of X) :=
  Functor.obj Φ C ⟨X, hX⟩

/-- Such a functor is written as a function of the complex and of the subset. -/
instance (f : U → ℂ) : CoeFun (ZeroFibreFunctor k f) fun _ =>
    SheafComplex k (TopCat.of U) → ∀ {X : Set U}, X ⊆ f ⁻¹' {0} → SheafComplex k (TopCat.of X) :=
  ⟨ZeroFibreFunctor.value⟩

/-- The vanishing cycle functor `φ_f` of a continuous function `f : U → ℂ`, for example of a
holomorphic function on a complex manifold.  It sends a complex `C` of sheaves on `U` to a complex
of sheaves on the zero fibre `U₀ = f⁻¹(0)`: for the inclusion `i : U₀ → U`, the cone of the
comparison `i^* C → ψ_f(C)` with the nearby cycles.  On a subset `X` of `U₀` the inclusion of `X`
takes the place of `i`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.24
Convention: the functor is given on complexes, which represent the objects of the derived category; it is wider than that of the source: for any continuous function on a space, any complex of sheaves and any commutative ring, and with a value on each subset of the zero fibre. -/
def vanishingCycles {F : Type*} [FunLike F U ℂ] [ContinuousMapClass F U ℂ] (f : F) :
    ZeroFibreFunctor k f :=
  Functor.pi' fun X => vanishingCycleFunctor k f
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of X.1 ⟶ TopCat.of U)

end ZeroFibre

section LocalSystem

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p)

/-- The locally constant functions on the part over `V` of a double cover which change their sign
under the exchange of the sheets. -/
def oddFunctions (V : Set U) : Submodule k (p ⁻¹' V → k) where
  carrier := {s | IsLocallyConstant s ∧ ∀ y h h', s ⟨hp.sheetSwap y, h'⟩ = -s ⟨y, h⟩}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ => neg_zero.symm⟩
  add_mem' hs ht := ⟨hs.1.add ht.1, fun y h h' => by
    rw [Pi.add_apply, Pi.add_apply, hs.2 y h h', ht.2 y h h', neg_add]⟩
  smul_mem' c s hs := ⟨hs.1.comp (c • ·), fun y h h' => by
    rw [Pi.smul_apply, Pi.smul_apply, hs.2 y h h', smul_neg]⟩

/-- The presheaf of these functions. -/
def oddFunctionPresheaf : (TopCat.of U).Presheaf (ModuleCat.{0} k) where
  obj V := ModuleCat.of k (oddFunctions k hp (V.unop : Opens (TopCat.of U)))
  map g := ModuleCat.ofHom
    ((LinearMap.funLeft k k (Set.inclusion (Set.preimage_mono g.unop.le))).restrict
      fun _ hs => ⟨hs.1.comp_continuous (continuous_inclusion _), fun y _ _ => hs.2 y _ _⟩)

/-- The rank one local system of a double cover, as a complex in degree zero: its sections are the
locally constant functions on the cover which change their sign under the exchange of the sheets. -/
def localSystem : SheafComplex k (TopCat.of U) :=
  (CochainComplex.singleFunctor _ 0).obj ((presheafToSheaf _ _).obj (oddFunctionPresheaf k hp))

/-- A double cover in the place of a complex of sheaves stands for its rank one local system. -/
instance : CoeDep (IsDoubleCovering p) hp (SheafComplex k (TopCat.of U)) where
  coe := localSystem k hp

end LocalSystem

end FurtherTheory.LagrangianFloer

end
