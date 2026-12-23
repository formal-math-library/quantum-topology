import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FibreMap

/-!
# The first cohomology is natural in adele classes

A map of modules acts on generic values and principal parts, so on adele classes it acts by its
map of generic fibres at each place.

## Main definitions

* `CurveBridge.LocalFamily.sheafMap`, `CurveBridge.adeleMap`.

## Main results

* `CurveBridge.cohomologyFunctor_map_adeleClass`.
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

section Families

variable {X : Scheme.{u}} {Q Q' : X → Type u} [∀ x, AddCommGroup (Q x)]
  [∀ x, Module (X.presheaf.stalk x) (Q x)] [∀ x, AddCommGroup (Q' x)]
  [∀ x, Module (X.presheaf.stalk x) (Q' x)]

/-- A family of linear maps preserving the allowed families gives a map of their sheaves. -/
def LocalFamily.sheafMap (S : LocalFamily Q) (S' : LocalFamily Q')
    (g : ∀ x, Q x →ₗ[X.presheaf.stalk x] Q' x)
    (hg : ∀ (U : X.Opens) (s : FamilySections Q U), s ∈ S.sections U →
      (fun x : U ↦ g x.1 (s x) : FamilySections Q' U) ∈ S'.sections U) : S.sheaf ⟶ S'.sheaf :=
  ⟨{  app U := ModuleCat.ofHom (R := Γ(X, U.unop)) (X := S.sections U.unop) (Y := S'.sections U.unop)
        { toFun s := ⟨_, hg U.unop s.1 s.2⟩
          map_add' s t := Subtype.ext <| funext fun x ↦ map_add (g x.1) (s.1 x) (t.1 x)
          map_smul' a s := Subtype.ext <| funext fun x ↦
            LinearMap.map_smul (g x.1) (X.presheaf.germ U.unop x.1 x.2 a) (s.1 x) }
      naturality _ := rfl }⟩

end Families

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {M N : X.Modules} (φ : M ⟶ N)

/-- The map of generic fibres over the local ring at a point. -/
def fibreAtMap (x : X) : FibreAt M x →ₗ[X.presheaf.stalk x] FibreAt N x where
  toFun := fibreMap φ
  map_add' := map_add (fibreMap φ)
  map_smul' a v := map_smul (fibreMap φ) (algebraMap _ X.functionField a) (FibreAt.value M v)

/-- The map of principal parts. -/
def partMap (x : X) : Part M x →ₗ[X.presheaf.stalk x] Part N x :=
  Submodule.mapQ _ _ (fibreAtMap φ x) fun _ hv ↦ fibreMap_mem_stalkSubgroup φ hv

/-- The map of constant sheaves. -/
def constantMap : (constantFamily M).sheaf ⟶ (constantFamily N).sheaf :=
  LocalFamily.sheafMap _ _ (fibreAtMap φ) fun _ _ hs x y ↦ congrArg (fibreMap φ) (hs x y)

variable [NoetherianSpace X]

/-- The map of sheaves of principal parts. -/
def partsMap : (partFamily M).sheaf ⟶ (partFamily N).sheaf :=
  LocalFamily.sheafMap _ _ (partMap φ) fun _ _ hs ↦ hs.subset fun x hx h ↦ hx
    (show partMap φ x.1 _ = 0 by rw [h, map_zero])

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- The map of resolutions of a map of modules. -/
def resolutionMap : resolution f (M := M) ⟶ resolution f (M := N) where
  τ₁ := φ
  τ₂ := constantMap φ
  τ₃ := partsMap φ
  comm₁₂ := Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext <| funext fun x ↦ by
      have : Nonempty U := ⟨x⟩
      exact (fibreMap_toFibre φ U s).symm
  comm₂₃ := Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext <| funext fun _ ↦ rfl

omit [NoetherianSpace X] in
/-- The image of an adele under a map of modules is an adele. -/
theorem fibreMap_comp_mem_adeles
    (a : letI := functionFieldAlgebra f; Place k X.functionField → GenericFibre M)
    (ha : letI := functionFieldAlgebra f
      letI := fibreModule f M
      a ∈ CurveField.adeles (lattice f M)) :
    letI := functionFieldAlgebra f
    letI := fibreModule f N
    (fun P ↦ fibreMap φ (a P)) ∈ CurveField.adeles (lattice f N) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  letI := fibreModule f N
  (CurveField.mem_adeles.mp ha).subset fun P hP h ↦ hP (by
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    exact (mem_lattice_toPlace f).mpr
      (fibreMap_mem_stalkSubgroup φ ((mem_lattice_toPlace f).mp h)))

/-- The image of an adele under a map of modules. -/
def adeleMap :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := fibreModule f N
    CurveField.adeles (lattice f M) → CurveField.adeles (lattice f N) :=
  fun a ↦ ⟨fun P ↦ fibreMap φ (a.1 P), fibreMap_comp_mem_adeles φ f a.1 a.2⟩

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- **A map of modules acts on adele classes placewise.** -/
theorem cohomologyFunctor_map_adeleClass (hM : HasFrames M) (hN : HasFrames N) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := fibreModule f N
    ∀ a : CurveField.adeles (lattice f M),
      (Scheme.Modules.cohomologyFunctor f 1).map φ (adeleClass f hM a) =
        adeleClass f hN (adeleMap φ f a) := by
  intro a
  have := Scheme.Modules.sectionsFunctor_additive f
  have h := Functor.twoTermConnecting_naturality (F := Scheme.Modules.sectionsFunctor f)
    (resolutionMap φ f) (shortExact_resolution' f hM) (shortExact_resolution' f hN)
  refine (ConcreteCategory.congr_hom h (adeleParts f M a)).trans (congrArg
    (Functor.twoTermConnecting (F := Scheme.Modules.sectionsFunctor f)
      (shortExact_resolution' f hN)) ?_)
  refine partFamily_ext N (eq_genericPoint_or_isClosed f) fun x ↦ ?_
  refine Eq.trans ?_ (adeleParts_apply f N x (adeleMap φ f a)).symm
  exact congrArg (partMap φ x.1) (adeleParts_apply f M x a)

end ClassicalLanglands.CurveBridge
