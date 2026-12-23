import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.PrTensor.IndObjects
import Canon.PrTensor.IndCompletion
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# The functions on a finite group and the coend of its representations

For a finite group `G` and a field `k`, the representations of `G` on vector spaces are the
ind-completion of those of finite dimension, and the functions `G → k`, with conjugation and the
pointwise product, receive from every representation `V` the matrix coefficient map
`V* ⊗ V → (G → k)`, `ξ ⊗ v ↦ (x ↦ ξ (x v))`, which is the universal dinatural family.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace CoendAlgebraLemmas

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The finite-dimensional representations among all representations. -/
abbrev fdInclusion : FDRep k G ⥤ Action (ModuleCat.{u} k) G := (ModuleCat.isFG k).ι.mapAction G

omit [Finite G] in
/-- The finite-dimensional representations form an essentially small category. -/
theorem essentiallySmall_fdRep : EssentiallySmall.{u} (FDRep k G) :=
  EssentiallySmall.mk' ((Action.functorCategoryEquivalence (FGModuleCat.{u} k) G).trans
    (equivSmallModel.{u} (FGModuleCat.{u} k)).congrRight)

variable {k G}
/-- A dual pair of representations is a dual pair of vector spaces. -/
@[instance_reducible]
def underlyingPairing (R : FDRep k G) [HasRightDual R] : ExactPairing R.V (Rᘁ : FDRep k G).V where
  coevaluation' := (η_ R (Rᘁ)).hom
  evaluation' := (ε_ R (Rᘁ)).hom
  coevaluation_evaluation' := by
    have h := congrArg Action.Hom.hom (ExactPairing.coevaluation_evaluation R (Rᘁ))
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg Action.Hom.hom (ExactPairing.evaluation_coevaluation R (Rᘁ))
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at h
    exact h

omit [Finite G] in
/-- The evaluation of a dual representation is that of the dual space, up to an isomorphism. -/
theorem evaluation_eq (R : FDRep k G) [HasRightDual R] :
    ∃ e : (Rᘁ : FDRep k G).V ≅ FGModuleCat.FGModuleCatDual k R.V,
      (ε_ R (Rᘁ)).hom = e.hom ▷ R.V ≫ FGModuleCat.FGModuleCatEvaluation k R.V := by
  let P := underlyingPairing R
  let Q := FGModuleCat.exactPairing k R.V
  refine ⟨rightDualIso P Q, ?_⟩
  have h := @rightAdjointMate_comp_evaluation (FGModuleCat k) _ _ R.V R.V
    (@HasRightDual.mk _ _ _ R.V _ Q) (@HasRightDual.mk _ _ _ R.V _ P) (𝟙 R.V)
  rw [whiskerLeft_id, Category.id_comp] at h
  exact h.symm

omit [Finite G] in
/-- Every functional on a representation is the evaluation at exactly one vector of its dual. -/
theorem evaluation_nondegenerate (R : FDRep k G) [HasRightDual R]
    (f : Module.Dual k R.V.obj) :
    ∃! ξ : (Rᘁ : FDRep k G).V.obj, ∀ b : R.V.obj, (ε_ R (Rᘁ)).hom.hom.hom (ξ ⊗ₜ[k] b) = f b := by
  obtain ⟨e, he⟩ := evaluation_eq R
  have key : ∀ (ξ : (Rᘁ : FDRep k G).V.obj) (b : R.V.obj),
      (ε_ R (Rᘁ)).hom.hom.hom (ξ ⊗ₜ[k] b) = (show Module.Dual k R.V.obj from e.hom.hom.hom ξ) b := by
    intro ξ b
    rw [he]
    rfl
  refine ⟨e.inv.hom.hom f, fun b => ?_, fun ξ hξ => ?_⟩
  · rw [key]
    exact congrArg (fun φ : Module.Dual k R.V.obj => φ b) (congrArg (fun φ => φ.hom.hom f) e.inv_hom_id)
  · have : (show Module.Dual k R.V.obj from e.hom.hom.hom ξ) = f := LinearMap.ext fun b => (key ξ b).symm.trans (hξ b)
    rw [← this]
    exact (congrArg (fun φ => φ.hom.hom ξ) e.hom_inv_id).symm

omit [Finite G] in
/-- The left translations of functions compose. -/
theorem regular_comp (g h : G) (b : G → k) :
    LinearMap.funLeft k k (fun x => g⁻¹ * x) (LinearMap.funLeft k k (fun x => h⁻¹ * x) b) =
      LinearMap.funLeft k k (fun x => (g * h)⁻¹ * x) b := by
  funext x
  simp [LinearMap.funLeft_apply, mul_assoc]

variable (k G)

/-- The left regular representation on the functions on `G`. -/
def regularRep : FDRep k G :=
  FDRep.of (V := G → k)
    { toFun := fun g => LinearMap.funLeft k k fun x => g⁻¹ * x
      map_one' := LinearMap.ext fun b => funext fun x => by simp [LinearMap.funLeft_apply]
      map_mul' := fun g h => LinearMap.ext fun b => (regular_comp g h b).symm }

/-- The functions on `G` with the action by conjugation. -/
def functionRep : Action (ModuleCat.{u} k) G where
  V := ModuleCat.of k (G → k)
  ρ :=
    { toFun := fun g => ModuleCat.ofHom (LinearMap.funLeft k k fun x => g⁻¹ * x * g)
      map_one' := ModuleCat.hom_ext (LinearMap.ext fun b => funext fun x => by
        simp [LinearMap.funLeft_apply])
      map_mul' := fun g h => ModuleCat.hom_ext (LinearMap.ext fun b => funext fun x => by
        simp [End.mul_def, LinearMap.funLeft_apply, mul_assoc]) }

/-- The algebra of the functions on `G`: the constant function `1` and the pointwise product. -/
def functionMon : Mon (Action (ModuleCat.{u} k) G) where
  X := functionRep k G
  mon :=
    { one := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k (G → k) 1), fun g =>
        ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => rfl))⟩
      mul := ⟨ModuleCat.ofHom (LinearMap.mul' k (G → k)), fun g =>
        ModuleCat.hom_ext (TensorProduct.ext' fun a b => funext fun x => rfl)⟩
      one_mul := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun a b =>
        funext fun x => by
          change (show k from a) * 1 * (show G → k from b) x = (show k from a) * (show G → k from b) x
          rw [mul_one]))
      mul_one := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun b a =>
        funext fun x => by
          change (show G → k from b) x * ((show k from a) * 1) = (show k from a) * (show G → k from b) x
          rw [mul_one, mul_comm]))
      mul_assoc := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c =>
        funext fun x => mul_assoc _ _ _)) }

variable {k G}

/-- The matrix coefficients of a representation: `ξ ⊗ v` goes to `x ↦ ξ (x v)`. -/
def coefficient (V : FDRep k G) [HasRightDual V] :
    (fdInclusion k G).obj (Vᘁ ⊗ V) ⟶ functionRep k G where
  hom := ModuleCat.ofHom (LinearMap.pi fun x =>
    (((Vᘁ : FDRep k G).V ◁ Action.ρ V x) ≫ (ε_ V (Vᘁ)).hom).hom.hom)
  comm g := ModuleCat.hom_ext (TensorProduct.ext' fun ξ v => funext fun x => by
    have h := congrArg (fun φ => φ.hom.hom (ξ ⊗ₜ[k] V.ρ (g⁻¹ * x * g) v))
      ((ε_ V (Vᘁ)).comm g)
    have hv : V.ρ g (V.ρ (g⁻¹ * x * g) v) = V.ρ x (V.ρ g v) := by
      simp only [← Module.End.mul_apply, ← map_mul]
      rw [← mul_assoc, mul_inv_cancel_left]
    change (ε_ V (Vᘁ)).hom.hom.hom
      (((Action.ρ (Vᘁ : FDRep k G) g).hom.hom ξ) ⊗ₜ[k] V.ρ g (V.ρ (g⁻¹ * x * g) v)) = _ at h
    rw [hv] at h
    exact h)

omit [Finite G] in
/-- The value of the matrix coefficient map. -/
theorem coefficient_apply (V : FDRep k G) [HasRightDual V] (ξ : (Vᘁ : FDRep k G).V.obj)
    (v : V.V.obj) (x : G) :
    (coefficient V).hom.hom (ξ ⊗ₜ[k] v) x = (ε_ V (Vᘁ)).hom.hom.hom (ξ ⊗ₜ[k] V.ρ x v) :=
  rfl

omit [Finite G] in
/-- The matrix coefficients are dinatural. -/
theorem coefficient_dinatural (V W : FDRep k G) [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    (fdInclusion k G).map (rightAdjointMate f ▷ V) ≫ coefficient V =
      (fdInclusion k G).map ((Wᘁ : FDRep k G) ◁ f) ≫ coefficient W := by
  refine Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun ξ v => funext fun x => ?_))
  have h := congrArg (fun φ => φ.hom.hom.hom (ξ ⊗ₜ[k] V.ρ x v))
    (rightAdjointMate_comp_evaluation f)
  have hf : f.hom.hom.hom (V.ρ x v) = W.ρ x (f.hom.hom.hom v) :=
    congrArg (fun φ => φ.hom.hom v) (f.comm x)
  change (ε_ V (Vᘁ)).hom.hom.hom ((rightAdjointMate f).hom.hom.hom ξ ⊗ₜ[k] V.ρ x v) =
    (ε_ W (Wᘁ)).hom.hom.hom (ξ ⊗ₜ[k] f.hom.hom.hom (V.ρ x v)) at h
  rw [hf] at h
  exact h

/-- The representations of a finite group are the ind-completion of those of finite dimension. -/
theorem isIndCompletion_fdInclusion : PrTensor.IsIndCompletion (fdInclusion k G) := by
  let E : Action (ModuleCat.{u} k) G ≌ ModuleCat.{u} (MonoidAlgebra k G) :=
    (Rep.repIsoAction k G).symm.trans Rep.equivalenceModuleMonoidAlgebra
  have : IsNoetherianRing (MonoidAlgebra k G) := IsNoetherianRing.of_finite k _
  have hI : ∀ X, IsFinitelyPresentable.{u} (((fdInclusion k G) ⋙ E.functor).obj X) := fun X => by
    refine (PrTensorLemmas.isFinitelyPresentable_iff_finite _).2 ?_
    let V := (Rep.ActionToRep k G).obj ((fdInclusion k G).obj X)
    have : Module.Finite k V := inferInstanceAs (Module.Finite k X.V)
    have hk : Module.Finite k V.ρ.asModule := Module.Finite.equiv V.ρ.asModuleEquiv.symm
    exact Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) V.ρ.asModule
  have hd : ∀ Y : ModuleCat.{u} (MonoidAlgebra k G), ∃ (J : Type u) (_ : SmallCategory J)
      (_ : IsFiltered J) (F : J ⥤ FDRep k G) (c : Limits.Cocone (F ⋙ fdInclusion k G ⋙ E.functor)),
      Nonempty (Limits.IsColimit c) ∧ Nonempty (c.pt ≅ Y) := fun Y => by
    let H : PrTensorLemmas.FGSub Y ⥤ Action (ModuleCat.{u} k) G :=
      PrTensorLemmas.fgSubFunctor Y ⋙
        forget₂ (FGModuleCat.{u} (MonoidAlgebra k G)) (ModuleCat.{u} (MonoidAlgebra k G)) ⋙
          E.inverse
    have hH : ∀ W, (fdInclusion k G).essImage (H.obj W) := fun W => by
      have hfin : Module.Finite k (H.obj W).V :=
        letI : Module (MonoidAlgebra k G) (RestrictScalars k (MonoidAlgebra k G) W.1) :=
          RestrictScalars.moduleOrig k (MonoidAlgebra k G) W.1
        haveI : IsScalarTower k (MonoidAlgebra k G) (RestrictScalars k (MonoidAlgebra k G) W.1) :=
          IsScalarTower.of_algebraMap_smul fun _ _ => rfl
        have : Module.Finite (MonoidAlgebra k G) (RestrictScalars k (MonoidAlgebra k G) W.1) :=
          inferInstanceAs (Module.Finite (MonoidAlgebra k G) W.1)
        have h : Module.Finite k (RestrictScalars k (MonoidAlgebra k G) W.1) :=
          Module.Finite.trans (MonoidAlgebra k G) (RestrictScalars k (MonoidAlgebra k G) W.1)
        h
      refine ⟨{ V := ⟨(H.obj W).V, hfin⟩, ρ :=
        { toFun := fun g => ObjectProperty.homMk ((H.obj W).ρ g)
          map_one' := ObjectProperty.hom_ext _ (map_one (H.obj W).ρ)
          map_mul' := fun g h => ObjectProperty.hom_ext _ (map_mul (H.obj W).ρ g h) } }, ⟨?_⟩⟩
      exact Action.mkIso (Iso.refl _) fun g => (Category.comp_id _).trans (Category.id_comp _).symm
    let T := (fdInclusion k G).essImage.lift H hH
    have : (fdInclusion k G).toEssImage.IsEquivalence := inferInstance
    let F := T ⋙ (fdInclusion k G).toEssImage.inv
    let φ : F ⋙ fdInclusion k G ⋙ E.functor ≅
        PrTensorLemmas.fgSubFunctor Y ⋙
          forget₂ (FGModuleCat.{u} (MonoidAlgebra k G)) (ModuleCat.{u} (MonoidAlgebra k G)) :=
      Functor.isoWhiskerLeft T (Functor.isoWhiskerRight
          (fdInclusion k G).toEssImage.asEquivalence.counitIso
          ((fdInclusion k G).essImage.ι ⋙ E.functor)) ≪≫
        Functor.isoWhiskerLeft (PrTensorLemmas.fgSubFunctor Y ⋙
          forget₂ (FGModuleCat.{u} (MonoidAlgebra k G)) (ModuleCat.{u} (MonoidAlgebra k G)))
          E.counitIso ≪≫ Functor.rightUnitor _
    exact ⟨_, inferInstance, inferInstance, F,
      (Limits.Cocone.precompose φ.hom).obj (PrTensorLemmas.fgSubCocone Y),
      ⟨(Limits.IsColimit.precomposeHomEquiv φ _).symm (PrTensorLemmas.isColimitFGSubCocone Y)⟩,
      ⟨Iso.refl _⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := PrTensorLemmas.indCompletion_of_equivalence
    (fdInclusion k G) _ E (Iso.refl _) hI hd
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end CoendAlgebraLemmas
