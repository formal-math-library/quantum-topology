import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Higgs
import Canon.CategoryTheory.Monoidal.LinearOfUnit
import Canon.CategoryTheory.Monoidal.TwistedEndomorphism
import Canon.FurtherNotions.GeometricCanonicalBasis.DerivedTensor

/-!
# The tensor category of Higgs sheaves

Let `X` be a scheme over a field `k`. Higgs sheaves `(E, θ)` on `X`, with `θ : E → E ⊗ Ω¹`, form a
`k`-linear symmetric monoidal category: the tensor product of `(E, θ)` and `(F, η)` is `E ⊗ F` with
the Higgs field `θ ⊗ 1 + 1 ⊗ η`, and the unit is the structure sheaf with Higgs field zero.

## Main definitions

* `ComplementaryLemmas.HiggsSheafCategory H`: the category of Higgs sheaves.
* `ComplementaryLemmas.HiggsSheafCategory.equiv`: its objects are the Higgs sheaves `X.HiggsSheaf H`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf
  monoidalPreadditive_presheafOfModules

section Twist

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}]

/-- A sheaf of modules is the sheaf associated with its underlying presheaf. -/
def associatedIso (E : SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) :
    (moduleSheafification hR).obj E.val ≅ E :=
  (asIso (PresheafOfModules.sheafificationAdjunction
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u}).obj)).counit).app E

theorem associatedIso_naturality {E F : SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})}
    (f : E ⟶ F) : (moduleSheafification hR).map f.val ≫ (associatedIso hR F).hom =
      (associatedIso hR E).hom ≫ f :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u}).obj)).counit.naturality f

attribute [local instance] sheafOfModulesMonoidalCategory

/-- Passing from presheaves of modules to the associated sheaves is monoidal. -/
@[instance_reducible]
def associatedMonoidal : (moduleSheafification hR).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (moduleSheafification hR)
    (J.W.inverseImage (PresheafOfModules.toPresheaf.{u} (R ⋙ forget₂ CommRingCat RingCat)))
    (moduleSheafificationUnitIso hR)).Monoidal

attribute [local instance] associatedMonoidal

/-- The sheaf associated with `U ↦ E(U) ⊗ Q(U)` is the tensor product of `E` with the sheaf
associated with `Q`. -/
def twistIso (Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    SheafOfModules.forget.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u}) ⋙
      tensorRight (C := PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) Q ⋙
        moduleSheafification hR ≅ tensorRight ((moduleSheafification hR).obj Q) :=
  NatIso.ofComponents (fun E => (Functor.Monoidal.μIso (moduleSheafification hR) E.val Q).symm ≪≫
    whiskerRightIso (associatedIso hR E) _) fun {E F} f => by
    change (moduleSheafification hR).map (f.val ▷ Q) ≫
        Functor.OplaxMonoidal.δ (moduleSheafification hR) F.val Q ≫
          (associatedIso hR F).hom ▷ (moduleSheafification hR).obj Q =
      (Functor.OplaxMonoidal.δ (moduleSheafification hR) E.val Q ≫
        (associatedIso hR E).hom ▷ (moduleSheafification hR).obj Q) ≫
          f ▷ (moduleSheafification hR).obj Q
    rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, Category.assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, associatedIso_naturality]

end Twist

variable {X : Scheme.{u}}

variable (X) in
/-- The tensor product of sheaves of modules on a scheme. -/
@[instance_reducible]
def modulesMonoidalCategory : MonoidalCategory X.Modules :=
  sheafOfModulesMonoidalCategory (R := X.presheaf) X.ringCatSheaf.property

attribute [local instance] modulesMonoidalCategory

variable (X) in
/-- The tensor product of sheaves of modules on a scheme is symmetric. -/
@[instance_reducible]
def modulesSymmetricCategory : SymmetricCategory X.Modules :=
  sheafOfModulesSymmetricCategory (R := X.presheaf) X.ringCatSheaf.property

variable (X) in
theorem modulesMonoidalPreadditive : MonoidalPreadditive X.Modules :=
  monoidalPreadditive_sheafOfModules (R := X.presheaf) X.ringCatSheaf.property

attribute [local instance] modulesSymmetricCategory modulesMonoidalPreadditive

variable (H : X.HilbertPolynomialData)

/-- The constants `c ∈ k` as endomorphisms of the structure sheaf. -/
def constantEnd : H.baseField →+* End (𝟙_ X.Modules) where
  toFun c := ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (AddMonoidHom.mulLeft (H.baseFieldToPresheaf.app U c : Γ(X, U.unop)))
      naturality := fun U V i => by
        ext s
        refine Eq.trans ?_ (map_mul (X.presheaf.map i).hom (H.baseFieldToPresheaf.app U c) s).symm
        exact congrArg (· * (X.presheaf.map i).hom s)
          (ConcreteCategory.congr_hom (H.baseFieldToPresheaf.naturality i) c) }
    fun U r s => mul_left_comm (G := Γ(X, U.unop)) _ _ _⟩
  map_one' := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(X, U.unop)) => ?_))
    exact (congrArg (· * s) (map_one (H.baseFieldToPresheaf.app U).hom)).trans (one_mul s)
  map_mul' c d := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(X, U.unop)) => ?_))
    exact (congrArg (· * s) (map_mul (H.baseFieldToPresheaf.app U).hom c d)).trans (mul_assoc _ _ _)
  map_zero' := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(X, U.unop)) => ?_))
    exact (congrArg (· * s) (map_zero (H.baseFieldToPresheaf.app U).hom)).trans (zero_mul s)
  map_add' c d := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun (s : Γ(X, U.unop)) => ?_))
    exact (congrArg (· * s) (map_add (H.baseFieldToPresheaf.app U).hom c d)).trans (add_mul _ _ _)

/-- Sheaves of modules on a scheme over a field `k` form a `k`-linear category. -/
abbrev modulesLinear : Linear H.baseField X.Modules := linearOfUnit (constantEnd H)

/-- The sheaf `Ω¹_{X/k}` of differentials: `kaehlerTwist` is the tensor product with it. -/
def cotangentSheaf : X.Modules :=
  (moduleSheafification (R := X.presheaf) X.ringCatSheaf.property).obj
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' H.baseFieldToPresheaf)

/-- `E ⊗ Ω¹` formed with `kaehlerTwist` and with the tensor product of sheaves of modules. -/
def kaehlerTwistIso : H.kaehlerTwist ≅ tensorRight (cotangentSheaf H) :=
  twistIso (R := X.presheaf) X.ringCatSheaf.property _

/-- The category of Higgs sheaves on `X`: pairs `(E, θ)` with `θ : E → E ⊗ Ω¹`, and maps of sheaves
that commute with the Higgs fields. -/
def HiggsSheafCategory : Type (u + 1) := TwistedEndomorphism (cotangentSheaf H)

namespace HiggsSheafCategory

instance : Category (HiggsSheafCategory H) :=
  inferInstanceAs (Category (TwistedEndomorphism (cotangentSheaf H)))

instance : Preadditive (HiggsSheafCategory H) :=
  inferInstanceAs (Preadditive (TwistedEndomorphism (cotangentSheaf H)))

instance : Linear H.baseField (HiggsSheafCategory H) :=
  letI := modulesLinear H
  haveI := monoidalLinear_linearOfUnit (constantEnd H)
  inferInstanceAs (Linear H.baseField (TwistedEndomorphism (cotangentSheaf H)))

instance : MonoidalCategory (HiggsSheafCategory H) :=
  inferInstanceAs (MonoidalCategory (TwistedEndomorphism (cotangentSheaf H)))

instance : SymmetricCategory (HiggsSheafCategory H) :=
  inferInstanceAs (SymmetricCategory (TwistedEndomorphism (cotangentSheaf H)))

/-- The underlying sheaf of modules of a Higgs sheaf. -/
def forget : HiggsSheafCategory H ⥤ X.Modules := TwistedEndomorphism.forget (cotangentSheaf H)

/-- The objects are the Higgs sheaves on `X`. -/
def equiv : HiggsSheafCategory H ≃ X.HiggsSheaf H where
  toFun E := ⟨E.obj, E.field ≫ (kaehlerTwistIso H).inv.app _⟩
  invFun E := ⟨E.sheaf, E.field ≫ (kaehlerTwistIso H).hom.app _⟩
  left_inv E := congrArg (TwistedEndomorphism.mk E.obj) (by simp)
  right_inv E := congrArg (Scheme.HiggsSheaf.mk E.sheaf) (by simp)

end HiggsSheafCategory

end ComplementaryLemmas
