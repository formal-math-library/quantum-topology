import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionAffine
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.RingTheory.Flat.Basic

/-!
# Induction of quasi-coherent D-modules is exact

In coordinates the operators are free on the monomials over the functions acting from the right,
so induction is exact on quasi-coherent modules. It is therefore left adjoint to forgetting the
action on derived categories.

## Main results

* `ClassicalLanglands.induceQuasicoherentAdjunction`: the adjunction on quasi-coherent modules.
* `ClassicalLanglands.derivedInductionAdjunction`: the adjunction on derived categories.
-/

universe u w₁ w₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra inductionSectionsModule

variable {M N : X.left.Modules} (f : M ⟶ N) {U : X.left.Opens}

/-- A map of modules on the sections over an open. -/
def appLinearMap (U : X.left.Opens) : Γ(M, U) →ₗ[Γ(X.left, U)] Γ(N, U) where
  toFun := f.app U
  map_add' := map_add _
  map_smul' := f.app_smul

/-- The map of `D(U) ⊗ M(U)` given by a map of modules. -/
abbrev inductionMap (U : X.left.Opens) : InductionSections M U →+ InductionSections N U :=
  ((operatorBimodule X).tensorMapApp f.val U).toAddMonoidHom

/-- The map of induced modules on a pair. -/
theorem inductionMap_tmul (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionMap f U (inductionTmul M P m) = inductionTmul N P ((f.app U).hom m) :=
  (operatorBimodule X).tensorMapApp_tmul f.val (idNhds U) P m

/-- The map to sections of the induced modules is natural. -/
theorem inductionSection_naturality (U : X.left.Opens) (x : InductionSections M U) :
    ((induceAction X).map f).val.app (op U) (inductionSection M U x) =
      inductionSection N U (inductionMap f U x) :=
  (congr(($((PresheafOfModules.sheafificationAdjunction
    (𝟙 (differentialOperatorSheaf X).obj)).unit.naturality
      ((operatorBimodule X).tensorMap f.val))).app (op U) x)).symm

variable {n : ℕ} (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r)

/-- In a frame, to the tensor product with the right module of operators. -/
def inductionToFrame (M : X.left.Modules) :
    InductionSections M U →+ Φ.RightModule ⊗[Γ(X.left, U)] Γ(M, U) :=
  (operatorBimodule X).additiveLift (M := M.val) (U := U)
    (fun W => AddMonoidHom.mk'
      (fun P : differentialOperatorsOn X U => AddMonoidHom.mk'
        (fun m : Γ(M, W.1) => Φ.toRight P ⊗ₜ[Γ(X.left, U)] M.res W.2 m)
        fun m m' => (congrArg (_ ⊗ₜ[Γ(X.left, U)] ·) (map_add _ m m')).trans (tmul_add _ _ _))
      fun P Q => AddMonoidHom.ext fun m =>
        (congrArg (· ⊗ₜ[Γ(X.left, U)] M.res W.2 m)
          (Φ.toRight_add P Q)).trans (add_tmul _ _ _))
    (fun W r (P : differentialOperatorsOn X U) m => by
      change Φ.toRight
          ((P : differentialOperatorsOn X U) * mulOn X U (restrictSections X W.2 r)) ⊗ₜ _ =
        Φ.toRight P ⊗ₜ M.res W.2 (r • m)
      rw [← hΦ, ← DifferentialFrame.smul_toRight,
        TensorProduct.smul_tmul]
      exact congrArg (_ ⊗ₜ[Γ(X.left, U)] ·) (M.res_smul W.2 r m).symm)
    fun W W' j P m => (congrArg (_ ⊗ₜ[Γ(X.left, U)] ·) (M.res_res j.le W'.2 m)).symm

/-- In a frame, from the tensor product with the right module of operators. -/
def inductionOfFrame (M : X.left.Modules) :
    Φ.RightModule ⊗[Γ(X.left, U)] Γ(M, U) →+ InductionSections M U :=
  liftAddHom
    (AddMonoidHom.mk' (fun P => inductionTmul M (Φ.toRight.symm P))
      fun P Q => AddMonoidHom.ext fun m => inductionTmul_add M
        (Φ.toRight.symm P)
        (Φ.toRight.symm Q) m)
    fun r P m =>
      (congrArg (fun Q => inductionTmul M Q m)
        (congrArg (Φ.toRight.symm P * ·)
          (hΦ r))).trans
        (inductionTmul_mul M r (Φ.toRight.symm P) m)

/-- The description in a frame is injective. -/
theorem inductionToFrame_injective (M : X.left.Modules) :
    Function.Injective (inductionToFrame Φ hΦ M) := by
  have h : (inductionOfFrame Φ hΦ M).comp (inductionToFrame Φ hΦ M) = AddMonoidHom.id _ :=
    induction_ext M fun P m => by
      refine (congrArg (inductionOfFrame Φ hΦ M) ((operatorBimodule X).additiveLift_tmul
        (M := M.val) _ _ _ (idNhds U) P m)).trans ?_
      exact congrArg (inductionTmul M P) (M.res_self m)
  exact Function.LeftInverse.injective (g := inductionOfFrame Φ hΦ M) (DFunLike.congr_fun h)

/-- The description in a frame inverts the map from the tensor product. -/
theorem inductionToFrame_inductionOfFrame (M : X.left.Modules)
    (y : Φ.RightModule ⊗[Γ(X.left, U)] Γ(M, U)) :
    inductionToFrame Φ hΦ M (inductionOfFrame Φ hΦ M y) = y := by
  induction y using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (inductionToFrame Φ hΦ M) (map_zero (inductionOfFrame Φ hΦ M))).trans
      (map_zero (inductionToFrame Φ hΦ M))
  | add a b ha hb =>
    exact (congrArg (inductionToFrame Φ hΦ M) (map_add (inductionOfFrame Φ hΦ M) a b)).trans
      ((map_add (inductionToFrame Φ hΦ M) _ _).trans (congrArg₂ (· + ·) ha hb))
  | tmul P m =>
    refine ((operatorBimodule X).additiveLift_tmul (M := M.val) _ _ _ (idNhds U) _ m).trans ?_
    exact congrArg₂ (· ⊗ₜ[Γ(X.left, U)] ·) (Φ.toRight.apply_symm_apply P) (M.res_self m)

/-- From the tensor product to the sections is bijective in a frame. -/
theorem inductionOfFrame_bijective (M : X.left.Modules) :
    Function.Bijective (inductionOfFrame Φ hΦ M) :=
  ⟨Function.LeftInverse.injective (inductionToFrame_inductionOfFrame Φ hΦ M), fun x =>
    ⟨inductionToFrame Φ hΦ M x, inductionToFrame_injective Φ hΦ M
      (inductionToFrame_inductionOfFrame Φ hΦ M _)⟩⟩

/-- The description in a frame is natural. -/
theorem inductionToFrame_naturality (x : InductionSections M U) :
    inductionToFrame Φ hΦ N (inductionMap f U x) =
      LinearMap.lTensor _ (appLinearMap f U) (inductionToFrame Φ hΦ M x) :=
  DFunLike.congr_fun (induction_ext M
    (φ := (inductionToFrame Φ hΦ N).comp (inductionMap f U))
    (ψ := (LinearMap.lTensor _ (appLinearMap f U)).toAddMonoidHom.comp
      (inductionToFrame Φ hΦ M))
    fun P m => by
      refine (congrArg (inductionToFrame Φ hΦ N) (inductionMap_tmul f P m)).trans ?_
      refine ((operatorBimodule X).additiveLift_tmul (M := N.val) _ _ _ (idNhds U) P _).trans ?_
      refine Eq.trans ?_ (congrArg (LinearMap.lTensor _ (appLinearMap f U))
        ((operatorBimodule X).additiveLift_tmul (M := M.val) _ _ _ (idNhds U) P m)).symm
      exact congrArg (_ ⊗ₜ[Γ(X.left, U)] ·) ((N.res_self _).trans
        (congrArg (f.app U).hom (M.res_self m)).symm)) x

include Φ hΦ in
/-- In a frame induction keeps injectivity on sections. -/
theorem inductionMap_injective [Mono f] : Function.Injective (inductionMap f U) := by
  have := Module.Free.of_basis Φ.rightBasis
  intro x y h
  refine inductionToFrame_injective Φ hΦ M
    (Module.Flat.lTensor_preserves_injective_linearMap (appLinearMap f U)
      (Scheme.Modules.app_injective_of_mono f U) ?_)
  rw [← inductionToFrame_naturality, ← inductionToFrame_naturality, h]

variable [CharZero k] [Smooth X.hom]

/-- Induction keeps monomorphisms of quasi-coherent modules. -/
theorem mono_induceAction_map [M.IsQuasicoherent] [N.IsQuasicoherent] [Mono f] :
    Mono ((induceAction X).map f) := by
  refine Preadditive.mono_of_cancel_zero _ fun {P} ψ hψ => ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun p => ?_))
  obtain ⟨V⟩ := V
  have e : ((induceAction X).map f).val.app (op V) (ψ.val.app (op V) p) = 0 :=
    congr(($hψ).val.app (op V) p)
  choose W hxW hW n c using fun x => exists_isAffineOpen_coordinateSystem X x
  have hloc : ∀ x : V, ∃ g : Γ(X.left, W x.1),
      X.left.basicOpen g ≤ V ∧ x.1 ∈ X.left.basicOpen g := fun x => by
    obtain ⟨g, hg, hxg⟩ := (hW x.1).exists_basicOpen_le (V := V ⊓ W x.1) ⟨x.1, x.2, hxW x.1⟩
      (hxW x.1)
    exact ⟨g, hg.trans inf_le_left, hxg⟩
  choose g hgV hxg using hloc
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, ((induceAction X).obj M).isSheaf⟩
    (fun x : V => X.left.basicOpen (g x)) V (fun x => homOfLE (hgV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩) _ _ fun x => ?_
  let T := X.left.basicOpen (g x)
  have hT : IsAffineOpen T := (hW x.1).basicOpen _
  let q := ((induceAction X).obj M).val.map (homOfLE (hgV x)).op (ψ.val.app (op V) p)
  have e' : ((induceAction X).map f).val.app (op T) q = 0 :=
    (PresheafOfModules.naturality_apply ((induceAction X).map f).val (homOfLE (hgV x)).op _).trans
      ((congrArg (((induceAction X).obj N).val.map (homOfLE (hgV x)).op) e).trans (map_zero _))
  obtain ⟨a, ha⟩ := (bijective_inductionSection M hT).2 q
  rw [← ha, inductionSection_naturality] at e'
  have hab : a = 0 :=
    inductionMap_injective f (differentialFrameOn X hT (basicOpenCoordinates X (hW x.1) (g x) (c x.1).some))
        (coe_differentialFrameOn_coeff X hT _)
      (((bijective_inductionSection N hT).1 (e'.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact (ha.symm.trans ((congrArg _ hab).trans (map_zero _))).trans (map_zero _).symm

variable (X)

/-- Induction of quasi-coherent modules. -/
def induceQuasicoherent : (Scheme.Modules.qcProp X.left).FullSubcategory ⥤ DModule X :=
  (isQuasicoherentDModule X).lift ((Scheme.Modules.qcProp X.left).ι ⋙ induceAction X)
    fun F => isQuasicoherentDModule_induceAction F.obj

omit [CharZero k] [Smooth X.hom] in
/-- Forgetting the action on quasi-coherent D-modules. -/
def forgetQuasicoherent : DModule X ⥤ (Scheme.Modules.qcProp X.left).FullSubcategory :=
  (Scheme.Modules.qcProp X.left).lift ((isQuasicoherentDModule X).ι ⋙ forgetAction X)
    fun F => F.property

/-- On quasi-coherent modules induction is left adjoint to forgetting the action. -/
def induceQuasicoherentAdjunction : induceQuasicoherent X ⊣ forgetQuasicoherent X :=
  (induceActionAdjunction X).restrictFullyFaithful (Scheme.Modules.qcProp X.left).fullyFaithfulι
    (isQuasicoherentDModule X).fullyFaithfulι (Iso.refl _) (Iso.refl _)

omit [CharZero k] [Smooth X.hom] in
instance : (forgetQuasicoherent X).Additive where
  map_add := rfl

instance : (induceQuasicoherent X).Additive :=
  (induceQuasicoherentAdjunction X).left_adjoint_additive

omit [CharZero k] [Smooth X.hom] in
instance : PreservesFiniteLimits (forgetQuasicoherent X) :=
  haveI : PreservesFiniteLimits (isQuasicoherentDModule X).ι := by
    have := (isQuasicoherentDModule X).preservesKernels_ι
    exact Functor.preservesFiniteLimits_of_preservesKernels _
  haveI : PreservesFiniteLimits (forgetQuasicoherent X ⋙ (Scheme.Modules.qcProp X.left).ι) :=
    inferInstanceAs (PreservesFiniteLimits ((isQuasicoherentDModule X).ι ⋙ forgetAction X))
  ⟨fun _ _ _ => preservesLimitsOfShape_of_reflects_of_preserves (forgetQuasicoherent X)
    (Scheme.Modules.qcProp X.left).ι⟩

omit [CharZero k] [Smooth X.hom] in
instance : PreservesFiniteColimits (forgetQuasicoherent X) :=
  haveI : PreservesFiniteColimits (isQuasicoherentDModule X).ι := by
    have := (isQuasicoherentDModule X).preservesCokernels_ι
    exact Functor.preservesFiniteColimits_of_preservesCokernels _
  haveI : PreservesFiniteColimits (forgetQuasicoherent X ⋙ (Scheme.Modules.qcProp X.left).ι) :=
    inferInstanceAs (PreservesFiniteColimits ((isQuasicoherentDModule X).ι ⋙ forgetAction X))
  ⟨fun _ _ _ => preservesColimitsOfShape_of_reflects_of_preserves (forgetQuasicoherent X)
    (Scheme.Modules.qcProp X.left).ι⟩

instance : PreservesFiniteColimits (induceQuasicoherent X) :=
  haveI := (induceQuasicoherentAdjunction X).leftAdjoint_preservesColimits
  PreservesColimits.preservesFiniteColimits _

instance : (induceQuasicoherent X).PreservesMonomorphisms where
  preserves {F G} f _ := by
    have : Mono f.hom := (Scheme.Modules.qcProp X.left).ι.map_mono f
    have := mono_induceAction_map (M := F.obj) (N := G.obj) f.hom
    exact (isQuasicoherentDModule X).ι.mono_of_mono_map this

/-- Induction of quasi-coherent modules is exact. -/
instance : PreservesFiniteLimits (induceQuasicoherent X) :=
  haveI : (induceQuasicoherent X).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- On derived categories of quasi-coherent modules induction is left adjoint to forgetting the
action. -/
def derivedInductionAdjunction
    [HasDerivedCategory.{w₁} (Scheme.Modules.qcProp X.left).FullSubcategory]
    [HasDerivedCategory.{w₂} (DModule X)] :
    (induceQuasicoherent X).mapDerivedCategory ⊣ (forgetQuasicoherent X).mapDerivedCategory :=
  (induceQuasicoherentAdjunction X).mapDerived

end ClassicalLanglands

end
