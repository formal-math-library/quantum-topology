import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The coend of finite-dimensional complex vector spaces

The rank-one example for the coend `F = ∫ X ⊗ ᘁX` of a ribbon category: on `Vect_ℂ`, with the
trivial twist, the unit `𝟙` with the evaluations `ev_X : X ⊗ ᘁX → 𝟙` is the coend
(`isColimit_cowedgeV`), and
`Vect_ℂ` satisfies the standing setting of Lyubashenko's §1.2 (`standingSettingV`).
-/

namespace CategoryTheory.VectCoend

open MonoidalCategory Limits

/-- `Vect_ℂ`, finite-dimensional complex vector spaces. -/
abbrev V := FGModuleCat.{0} ℂ

/-- Left duals from the right duals and the braiding. -/
@[instance_reducible] noncomputable def rigidV : RigidCategory V :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidV

/-- The trivial twist `θ = 𝟙` (`Vect_ℂ` is symmetric). -/
@[instance_reducible] noncomputable def ribbonV : RibbonCategory V where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] ribbonV

/-- The cowedge `(𝟙, ev_X : X ⊗ ᘁX → 𝟙)` of `Vect_ℂ`. -/
noncomputable def cowedgeV : Cowedge (leftDualBifunctor V) :=
  Cowedge.mk (𝟙_ V) (fun X => ε_ (ᘁX) X) (fun _ _ f =>
    leftAdjointMate_comp_evaluation f)

/-- The points `f : 𝟙 ⟶ X` separate maps out of `X ⊗ ᘁX`. -/
theorem hom_ext_point {X Z : V} {u v : X ⊗ (ᘁX) ⟶ Z}
    (h : ∀ f : 𝟙_ V ⟶ X, f ▷ (ᘁX) ≫ u = f ▷ (ᘁX) ≫ v) : u = v := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x φ =>
    have := congrArg (fun g => g.hom.hom ((1 : ℂ) ⊗ₜ φ))
      (h ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X x)⟩)
    simp at this
    erw [LinearMap.toSpanSingleton_apply, one_smul] at this
    exact this

/-- The dual `ᘁ𝟙` of the rigid structure (not Mathlib's `𝟙 ⊣ 𝟙`). -/
@[instance_reducible] noncomputable def dualUnit : HasLeftDual (𝟙_ V) :=
  LeftRigidCategory.leftDual (𝟙_ V)

attribute [local instance] dualUnit

/-- `1 ↦ 1 ⊗ id`, the inverse of the evaluation of `𝟙`. -/
noncomputable def unitCoev : 𝟙_ V ⟶ 𝟙_ V ⊗ (ᘁ(𝟙_ V)) :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ ((𝟙_ V ⊗ (ᘁ(𝟙_ V))).obj)
    ((1 : ℂ) ⊗ₜ (by exact (LinearMap.id : Module.Dual ℂ ℂ) : (ᘁ(𝟙_ V)).obj)))⟩

/-- `ev_𝟙 (x ⊗ φ) = φ x`. -/
theorem ev_apply (x : ℂ) (φ : Module.Dual ℂ ℂ) :
    (ε_ (ᘁ(𝟙_ V)) (𝟙_ V)).hom.hom (x ⊗ₜ (by exact φ : (ᘁ(𝟙_ V)).obj)) = φ x := by
  rfl

/-- `ev_𝟙` is split by `unitCoev`. -/
theorem unitCoev_ev : unitCoev ≫ ε_ (ᘁ(𝟙_ V)) (𝟙_ V) = 𝟙 _ := by
  ext
  exact (one_mul _ : (1 : ℂ) * 1 = 1)

/-- `unitCoev` is inverse to `ev_𝟙`. -/
theorem ev_unitCoev : ε_ (ᘁ(𝟙_ V)) (𝟙_ V) ≫ unitCoev = 𝟙 _ := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul x φ =>
    have key (x : ℂ) (ψ : Module.Dual ℂ ℂ) :
        ψ x • ((1 : ℂ) ⊗ₜ[ℂ] (LinearMap.id : Module.Dual ℂ ℂ)) = x ⊗ₜ ψ := by
      have hψ : ψ = ψ 1 • LinearMap.id := by ext; simp
      have hx : ψ x = ψ 1 * x := by rw [hψ]; simp
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hx]
      conv_rhs => rw [hψ]
      rw [TensorProduct.tmul_smul, ← smul_eq_mul, TensorProduct.smul_tmul']
    exact key x φ

instance : IsIso (ε_ (ᘁ(𝟙_ V)) (𝟙_ V)) := ⟨⟨unitCoev, ev_unitCoev, unitCoev_ev⟩⟩

/-- The leg at `𝟙` is an isomorphism. -/
instance isIso_cowedgeV_π : IsIso (cowedgeV.π (𝟙_ V)) :=
  inferInstanceAs (IsIso (ε_ (ᘁ(𝟙_ V)) (𝟙_ V)))

/-- `𝟙` with the evaluations `ev_X : X ⊗ ᘁX → 𝟙` is the coend of `Vect_ℂ`. -/
noncomputable def isColimit_cowedgeV : IsColimit cowedgeV :=
  Multicofork.IsColimit.mk _ (fun E => inv (cowedgeV.π (𝟙_ V)) ≫ E.π (𝟙_ V))
    (fun E (X : V) => hom_ext_point fun f => by
      have hc : f ▷ (ᘁX) ≫ cowedgeV.π X = _ ◁ (ᘁf) ≫ cowedgeV.π (𝟙_ V) :=
        (Cowedge.condition cowedgeV f).symm
      have hE : f ▷ (ᘁX) ≫ E.π X = _ ◁ (ᘁf) ≫ E.π (𝟙_ V) := (Cowedge.condition E f).symm
      calc _ = (f ▷ (ᘁX) ≫ cowedgeV.π X) ≫ inv (cowedgeV.π (𝟙_ V)) ≫ E.π (𝟙_ V) :=
            (Category.assoc _ _ _).symm
        _ = ((_ ◁ (ᘁf)) ≫ cowedgeV.π (𝟙_ V)) ≫ inv (cowedgeV.π (𝟙_ V)) ≫ E.π (𝟙_ V) := by
            rw [hc]
        _ = (_ ◁ (ᘁf)) ≫ E.π (𝟙_ V) :=
            (Category.assoc _ _ _).trans
              (congrArg _ (@IsIso.hom_inv_id_assoc _ _ _ _ _ isIso_cowedgeV_π _ _))
        _ = _ := hE.symm)
    (fun E m hm => by rw [← hm (𝟙_ V), IsIso.inv_hom_id_assoc])

/-- Monomorphisms of `Vect_ℂ` are injective. -/
theorem injective_of_mono {A B : V} (f : A ⟶ B) [Mono f] : Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective ((forget₂ V (ModuleCat ℂ)).map f)).1 inferInstance

/-- The image of a subobject, as a subspace. -/
noncomputable def rangeSub {X : V} (S : Subobject X) : Submodule ℂ X :=
  LinearMap.range S.arrow.hom.hom

/-- Subobjects are ordered as their images. -/
theorem rangeSub_le_iff {X : V} (S T : Subobject X) : rangeSub S ≤ rangeSub T ↔ S ≤ T := by
  constructor
  · intro h
    have hT := injective_of_mono T.arrow
    let g : (S : V) ⟶ (T : V) := ⟨ModuleCat.ofHom
      ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm.toLinearMap ∘ₗ
        S.arrow.hom.hom.codRestrict (rangeSub T) (fun s => h ⟨s, rfl⟩))⟩
    refine Subobject.le_of_comm g ?_
    ext s
    change T.arrow.hom.hom ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm _) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  · intro h
    rintro _ ⟨s, rfl⟩
    rw [← Subobject.ofLE_arrow h]
    exact ⟨(Subobject.ofLE S T h).hom.hom s, rfl⟩

/-- Finite-dimensional spaces are noetherian objects. -/
theorem isNoetherianObjectV (X : V) : IsNoetherianObject X :=
  ObjectProperty.is_of_prop _
    (OrderEmbedding.ofMapLEIff rangeSub rangeSub_le_iff).strictMono.wellFoundedGT

/-- The twist of `ribbonV` is the identity. -/
theorem twistV (X : V) : BalancedCategory.twist X = Iso.refl X := rfl

/-- `(c • 𝟙) x = c x` on `𝟙 = ℂ`. -/
theorem smul_id_apply (c : ℂ) (x : ℂ) : (c • 𝟙 (𝟙_ V)).hom.hom x = c * x := by
  rw [show (c • 𝟙 (𝟙_ V)).hom = c • 𝟙 _ from rfl]
  simp

/-- `Vect_ℂ` satisfies the standing setting of §1.2. -/
theorem standingSettingV : RibbonCategory.StandingSetting ℂ V where
  bijective_smul_id := by
    constructor
    · intro c d h
      have := congrArg (fun g : 𝟙_ V ⟶ 𝟙_ V => g.hom.hom (1 : ℂ)) h
      erw [smul_id_apply, smul_id_apply] at this
      simpa using this
    · intro f
      refine ⟨f.hom.hom (1 : ℂ), ?_⟩
      ext
      erw [smul_id_apply, mul_one]
  isSquare a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    exact ⟨z, by rw [← hz, sq]⟩
  finiteDimensional_hom X Y := inferInstance
  isNoetherianObject := isNoetherianObjectV
  small_skeleton := ((essentiallySmall_iff V).1 inferInstance).1

end CategoryTheory.VectCoend
