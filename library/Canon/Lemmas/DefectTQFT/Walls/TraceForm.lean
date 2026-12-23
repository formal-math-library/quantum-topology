/-
The form of a module trace on an algebra of internal endomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Walls.FormWindow
import Canon.Lemmas.Ostrik.Functor
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.TensorCat.ModuleTrace

/-!
# The form of a module trace

Let `Θ` be a module trace on a module category over a spherical fusion category and `A` the
algebra of internal endomorphisms of an object `m`.

* `DefectTQFT.Walls.endoOf`: the elements of `A` as endomorphisms of `m`.
* `DefectTQFT.Walls.exists_traceForm`: the form on `A` with the values of `Θ`.
* `DefectTQFT.Walls.TraceForm.symmetric`, `DefectTQFT.Walls.TraceForm.exists_copairing`: it is
  symmetric and nondegenerate.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj PivotalCategoryB
open TensorCat (InternalHom ModuleTrace)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The object of internal endomorphisms. -/
abbrev endObj : C := (ih m).obj

/-- The algebra of internal endomorphisms, on that object. -/
@[instance_reducible]
def endMonObj : MonObj (endObj ih) := (TensorCat.Ostrik.endMon ih).mon

attribute [local instance] endMonObj

/-- An element of the algebra as an endomorphism of `m`. -/
abbrev endoOf (a : 𝟙_ C ⟶ endObj ih) : m ⟶ m := (λₗ m).inv ≫ a ⊵ₗ m ≫ (ih m).ev

/-- The element of an endomorphism. -/
abbrev elementOf (f : m ⟶ m) : 𝟙_ C ⟶ endObj ih := (ih m).homEquiv _ ((λₗ m).hom ≫ f)

/-- The endomorphism of the element of an endomorphism. -/
theorem endoOf_elementOf (f : m ⟶ m) : endoOf ih (elementOf ih f) = f := by
  simp [endoOf, elementOf, InternalHom.homEquiv_actionHomLeft_comp_ev]

/-- An element is determined by its endomorphism. -/
theorem endoOf_injective : Function.Injective (endoOf ih) := fun a b h => by
  apply (ih m).hom_ext_ev
  simpa [endoOf] using h

/-- The evaluation after the multiplication is evaluating twice. -/
theorem mul_ev :
    μ[endObj ih] ⊵ₗ m ≫ (ih m).ev =
      (αₗ (endObj ih) (endObj ih) m).hom ≫ endObj ih ⊴ₗ (ih m).ev ≫ (ih m).ev :=
  InternalHom.comp_ev _ _ _

/-- A product of two generalised elements as an endomorphism of `m`. -/
theorem endoOf_comp_mul {X Y : C} (v : 𝟙_ C ⟶ X ⊗ Y) (f : X ⟶ endObj ih) (g : Y ⟶ endObj ih) :
    endoOf ih (v ≫ f ▷ Y ≫ endObj ih ◁ g ≫ μ[endObj ih]) =
      (λₗ m).inv ≫ v ⊵ₗ m ≫ (αₗ X Y m).hom ≫ X ⊴ₗ (g ⊵ₗ m ≫ (ih m).ev) ≫
        f ⊵ₗ m ≫ (ih m).ev := by
  simp only [endoOf, comp_actionHomLeft, Category.assoc, mul_ev, whiskerLeft_actionHomLeft,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, ← action_exchange_assoc]

/-- The unit is the identity of `m`. -/
theorem endoOf_one : endoOf ih η[endObj ih] = 𝟙 m := by
  change (λₗ m).inv ≫ (ih m).unit ⊵ₗ m ≫ (ih m).ev = 𝟙 m
  rw [InternalHom.unit_ev, Iso.inv_hom_id]

/-- A left multiplication is composition after. -/
theorem leftMul_ev (a : 𝟙_ C ⟶ endObj ih) :
    leftMul a ⊵ₗ m ≫ (ih m).ev = (ih m).ev ≫ endoOf ih a := by
  have hl : (λ_ (endObj ih)).inv ⊵ₗ m =
      (λₗ (endObj ih ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) (endObj ih) m).inv := by
    rw [← cancel_epi ((λ_ (endObj ih)).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  simp only [leftMul, comp_actionHomLeft, Category.assoc, mul_ev, whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc, hl]
  rw [← action_exchange_assoc, actionUnitIso_inv_naturality_assoc]

/-- A right multiplication is composition before, inside the action. -/
theorem rightMul_ev (a : 𝟙_ C ⟶ endObj ih) :
    rightMul a ⊵ₗ m ≫ (ih m).ev = endObj ih ⊴ₗ endoOf ih a ≫ (ih m).ev := by
  have hr : (ρ_ (endObj ih)).inv ⊵ₗ m =
      endObj ih ⊴ₗ (λₗ m).inv ≫ (αₗ (endObj ih) (𝟙_ C) m).inv := by
    rw [← cancel_epi ((ρ_ (endObj ih)).hom ⊵ₗ m), hom_inv_actionHomLeft, rightUnitor_actionHom]
    simp
  simp only [rightMul, comp_actionHomLeft, Category.assoc, mul_ev, whiskerLeft_actionHomLeft,
    Iso.inv_hom_id_assoc, hr, actionHomRight_comp]

/-- Left multiplication composes endomorphisms. -/
theorem endoOf_comp_leftMul (z a : 𝟙_ C ⟶ endObj ih) :
    endoOf ih (z ≫ leftMul a) = endoOf ih z ≫ endoOf ih a := by
  calc endoOf ih (z ≫ leftMul a)
      = (λₗ m).inv ≫ z ⊵ₗ m ≫ leftMul a ⊵ₗ m ≫ (ih m).ev := by
        rw [endoOf, comp_actionHomLeft, Category.assoc]
    _ = _ := by rw [leftMul_ev ih a]; simp only [endoOf, Category.assoc]

/-- An endomorphism commuting with every morphism from an object acting on `m` is a central
element. -/
theorem isCentralElement_of_natural (a : 𝟙_ C ⟶ endObj ih)
    (h : ∀ (X : C) (f : X ⊙ₗ m ⟶ m), X ⊴ₗ endoOf ih a ≫ f = f ≫ endoOf ih a) :
    IsCentralElement a := by
  apply (ih m).hom_ext_ev
  rw [leftMul_ev, rightMul_ev, h]

section Trace

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsFusion k C]

/-- The scalar of an endomorphism of the unit. -/
theorem exists_smul_unit (f : 𝟙_ C ⟶ 𝟙_ C) : ∃ a : k, a • 𝟙 (𝟙_ C) = f := by
  obtain ⟨a, ha⟩ := (TensorCat.IsFusion.unit_end (k := k) (C := C)).2 f
  exact ⟨a, (TensorCat.algebraMap_end_apply (𝟙_ C) a).symm.trans ha⟩

/-- A scalar multiple of the identity of the unit determines the scalar. -/
theorem smul_unit_injective : Function.Injective fun a : k => a • 𝟙 (𝟙_ C) :=
  TensorCat.smul_id_injective k
    (TensorCat.id_ne_zero_of_bijective_algebraMap (TensorCat.IsFusion.unit_end (k := k) (C := C)))

/-- Every linear form on the morphisms from the unit to `P` is composition with a morphism from
`P` to the unit. -/
theorem exists_hom_eq_linearForm {P : C} (φ : (𝟙_ C ⟶ P) →ₗ[k] k) :
    ∃ e : P ⟶ 𝟙_ C, ∀ a, a ≫ e = φ a • 𝟙 (𝟙_ C) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom
  let T : (P ⟶ 𝟙_ C) →ₗ[k] Module.Dual k (𝟙_ C ⟶ P) :=
    LinearMap.mk₂ k (fun e a => TensorCat.endScalar k (a ≫ e))
      (fun e e' a => by
        rw [Preadditive.comp_add]
        exact TensorCat.endScalar_add (TensorCat.IsFusion.unit_end (k := k) (C := C)) _ _)
      (fun r e a => by
        rw [Linear.comp_smul]
        exact TensorCat.endScalar_smul (TensorCat.IsFusion.unit_end (k := k) (C := C)) _ _)
      (fun e a a' => by
        rw [Preadditive.add_comp]
        exact TensorCat.endScalar_add (TensorCat.IsFusion.unit_end (k := k) (C := C)) _ _)
      (fun r e a => by
        rw [Linear.smul_comp]
        exact TensorCat.endScalar_smul (TensorCat.IsFusion.unit_end (k := k) (C := C)) _ _)
  have hT : ∀ e a, T e a • 𝟙 (𝟙_ C) = a ≫ e := fun e a =>
    TensorCat.endScalar_smul_self k (exists_smul_unit k (a ≫ e))
  have h1 : Function.Injective T := fun e e' h => hom_ext_unit_comp k fun v => by
    rw [← hT, ← hT, h]
  have h2 : Function.Injective T.flip := fun a a' h => by
    rw [← sub_eq_zero]
    by_contra hne
    have := TensorCat.IsFusion.simple_unit k C
    obtain ⟨ab, hab⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
    subst hab
    have : Mono (a - a') := mono_of_nonzero_from_simple hne
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (a - a')
    have hg' : (a - a') ≫ g = 𝟙 _ := by
      rw [← cancel_mono (a - a'), Category.assoc, hg, Category.id_comp]
    rw [← hT, map_sub, show T g a = T g a' from LinearMap.congr_fun h g, sub_self,
      zero_smul] at hg'
    exact id_nonzero (𝟙_ C) hg'.symm
  have h3 : Module.finrank k (P ⟶ 𝟙_ C) = Module.finrank k (Module.Dual k (𝟙_ C ⟶ P)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective h1) ?_
    rw [Subspace.dual_finrank_eq]
    exact (LinearMap.finrank_le_finrank_of_injective h2).trans Subspace.dual_finrank_eq.le
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).1 h1 φ
  exact ⟨e, fun a => by rw [← hT, he]⟩

variable [RightRigidCategory C] [PivotalCategoryB C] [Preadditive M] [Linear k M]
  (Θ : ModuleTrace k C M)

/-- A form on the algebra with the values of the trace. -/
structure TraceForm where
  /-- The form. -/
  form : endObj ih ⟶ 𝟙_ C
  /-- The values of the form. -/
  comp_form : ∀ a : 𝟙_ C ⟶ endObj ih, a ≫ form = Θ.tr m (endoOf ih a) • 𝟙 (𝟙_ C)

/-- The trace gives a form. -/
theorem exists_traceForm [TensorCat.ActionLinear k C M] : Nonempty (TraceForm ih k Θ) := by
  let L : (𝟙_ C ⟶ endObj ih) →ₗ[k] (m ⟶ m) :=
    { toFun := endoOf ih
      map_add' := fun a b => by
        simp [endoOf, TensorCat.ActionLinear.add_actionHomLeft (k := k)]
      map_smul' := fun r a => by
        simp [endoOf, TensorCat.ActionLinear.smul_actionHomLeft (k := k)] }
  obtain ⟨e, he⟩ := exists_hom_eq_linearForm k ((Θ.tr m).comp L)
  exact ⟨⟨e, he⟩⟩

variable {ih k Θ} (T : TraceForm ih k Θ)

omit [TensorCat.IsFusion k C] in
/-- Closing the form against a generalised element on the two sides gives the same scalar. -/
theorem TraceForm.closed (g : ((endObj ih)ᘁ : C) ⟶ endObj ih) :
    η_ (endObj ih) ((endObj ih)ᘁ : C) ≫ endObj ih ◁ g ≫ μ[endObj ih] ≫ T.form =
      TensorCat.coevaluationPivotal (endObj ih) ≫ g ▷ endObj ih ≫ μ[endObj ih] ≫ T.form := by
  let A := endObj ih
  let gh : (Aᘁ : C) ⊙ₗ m ⟶ m := g ⊵ₗ m ≫ (ih m).ev
  let h : m ⟶ A ⊙ₗ m := InternalHom.actionHomEquiv A (Aᘁ : C) m m gh
  have hl : endoOf ih (η_ A (Aᘁ : C) ≫ A ◁ g ≫ μ[A]) = h ≫ (ih m).ev := by
    have := endoOf_comp_mul ih (η_ A (Aᘁ : C)) (𝟙 A) g
    rw [id_whiskerRight, Category.id_comp, id_actionHomLeft, Category.id_comp] at this
    rw [this]
    change _ = ((((λₗ m).inv ≫ η_ A (Aᘁ : C) ⊵ₗ m ≫ (αₗ A (Aᘁ : C) m).hom)) ≫ A ⊴ₗ gh) ≫ _
    simp only [Category.assoc, gh]
  have hr : endoOf ih (TensorCat.coevaluationPivotal A ≫ g ▷ A ≫ μ[A]) =
      TensorCat.actionPartialTrace ((ih m).ev ≫ h) := by
    have := endoOf_comp_mul ih (TensorCat.coevaluationPivotal A) g (𝟙 A)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_actionHomLeft,
      Category.id_comp] at this
    rw [this]
    have hs : (Aᘁ : C) ⊴ₗ h ≫ (αₗ (Aᘁ : C) A m).inv ≫ ε_ A (Aᘁ : C) ⊵ₗ m ≫ (λₗ m).hom = gh :=
      (InternalHom.actionHomEquiv A (Aᘁ : C) m m).symm_apply_apply gh
    simp only [TensorCat.actionPartialTrace, actionHomRight_comp, Category.assoc]
    rw [hs]
    simp only [gh, TensorCat.coevaluationPivotal]
    rfl
  calc η_ A (Aᘁ : C) ≫ A ◁ g ≫ μ[A] ≫ T.form
      = (η_ A (Aᘁ : C) ≫ A ◁ g ≫ μ[A]) ≫ T.form := by simp only [Category.assoc]
    _ = (TensorCat.coevaluationPivotal A ≫ g ▷ A ≫ μ[A]) ≫ T.form := by
      rw [T.comp_form, T.comp_form, hl, hr, ← Θ.tr_action, Θ.tr_comm]
    _ = _ := by simp only [Category.assoc]; rfl

/-- The form of a module trace is symmetric. -/
theorem TraceForm.symmetric [IsSpherical C] :
    FormSymmetric (μ[endObj ih] ≫ T.form) :=
  FormSymmetric.of_closed k T.closed

/-- The form of a module trace is nondegenerate on the left. -/
theorem TraceForm.eq_zero_of_comp_pairing [MonoidalPreadditive C] [TensorCat.ActionLinear k C M]
    {X : C} (f : X ⟶ endObj ih) (hf : f ▷ endObj ih ≫ μ[endObj ih] ≫ T.form = 0) : f = 0 := by
  suffices hfh : f ⊵ₗ m ≫ (ih m).ev = 0 by
    apply (ih m).hom_ext_ev
    have h0 : (0 : X ⟶ endObj ih) ⊵ₗ m = 0 := by
      simpa using TensorCat.ActionLinear.smul_actionHomLeft (k := k) (0 : k)
        (0 : X ⟶ endObj ih) m
    rw [hfh]
    exact ((congrArg (· ≫ (ih m).ev) h0).trans Limits.zero_comp).symm
  refine Θ.nondegenerate _ fun k0 => ?_
  rw [Θ.tr_comm]
  let gh := (InternalHom.actionHomEquiv X (Xᘁ : C) m m).symm k0
  let g : (Xᘁ : C) ⟶ endObj ih := (ih m).homEquiv _ gh
  have hg : g ⊵ₗ m ≫ (ih m).ev = gh := InternalHom.homEquiv_actionHomLeft_comp_ev _ _
  have hk : ((λₗ m).inv ≫ η_ X (Xᘁ : C) ⊵ₗ m ≫ (αₗ X (Xᘁ : C) m).hom) ≫ X ⊴ₗ gh = k0 :=
    (InternalHom.actionHomEquiv X (Xᘁ : C) m m).apply_symm_apply k0
  apply smul_unit_injective (C := C) k
  have hv := T.comp_form (η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ endObj ih ◁ g ≫ μ[endObj ih])
  rw [endoOf_comp_mul, hg] at hv
  simp only [zero_smul]
  rw [← hk]
  simp only [Category.assoc] at hv ⊢
  refine hv.symm.trans ?_
  rw [← whisker_exchange_assoc, hf, Limits.comp_zero, Limits.comp_zero]

/-- The form of a module trace has a copairing. -/
theorem TraceForm.exists_copairing [IsSpherical C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [TensorCat.ActionLinear k C M] :
    ∃ c : 𝟙_ C ⟶ endObj ih ⊗ endObj ih, FormCopairing (endObj ih) T.form c := by
  have hsym := T.symmetric
  let A := endObj ih
  let b := μ[A] ≫ T.form
  let Φ := formMapRight b
  have hmono : Mono Φ := Preadditive.mono_of_cancel_zero Φ fun {X} f hf => by
    refine T.eq_zero_of_comp_pairing f ?_
    change f ▷ A ≫ b = 0
    rw [← formMapRight_evaluation b, ← comp_whiskerRight_assoc, hf,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  have hdual : Φ = (pivotalIso A).hom ≫ rightAdjointMate Φ := by
    have h : ((pivotalIso A).hom ≫ rightAdjointMate Φ) ▷ A ≫ ε_ A (Aᘁ : C) =
        Φ ▷ A ≫ ε_ A (Aᘁ : C) := by
      rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
        ← whisker_exchange_assoc, formMapRight_evaluation, show Φ = formMapPivotal b from hsym]
      exact formMapPivotal_evaluation b
    exact (curry_injective h).symm
  obtain ⟨r, hr0⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k Φ
  have hr : Φ ≫ r = 𝟙 A := by
    rw [← cancel_mono Φ, Category.assoc, hr0, Category.id_comp]
  have hepi : IsSplitEpi Φ := by
    refine IsSplitEpi.mk' ⟨rightAdjointMate r ≫ (pivotalIso A).inv, ?_⟩
    conv_lhs => arg 2; rw [hdual]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, hr, rightAdjointMate_id]
  have := isIso_of_mono_of_isSplitEpi Φ
  refine ⟨η_ A (Aᘁ : C) ≫ A ◁ inv Φ, ?_⟩
  have hl : (λ_ A).inv ≫ (η_ A (Aᘁ : C) ≫ A ◁ inv Φ) ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫
      (ρ_ A).hom = 𝟙 A := by
    rw [← formMapRight_evaluation b]
    calc _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ((inv Φ ≫ Φ) ▷ A) ⊗≫ A ◁ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
          rw [IsIso.inv_hom_id]; monoidal
      _ = 𝟙 A := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  refine ⟨?_, hl⟩
  let c := η_ A (Aᘁ : C) ≫ A ◁ inv Φ
  let ψ := (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom
  have hψ : ψ ▷ A ≫ b = b := by
    calc ψ ▷ A ≫ b = 𝟙 _ ⊗≫ A ◁ (c ▷ A) ⊗≫ (b ▷ (A ⊗ A) ≫ 𝟙_ C ◁ b) ⊗≫ 𝟙 _ := by
          simp only [ψ]; monoidal
      _ = A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom) ≫ b := by
          rw [← whisker_exchange]; monoidal
      _ = b := by rw [hl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hψΦ : ψ ≫ Φ = Φ := by
    have h : (ψ ≫ Φ) ▷ A ≫ ε_ A (Aᘁ : C) = Φ ▷ A ≫ ε_ A (Aᘁ : C) := by
      rw [comp_whiskerRight_assoc, formMapRight_evaluation, hψ]
    exact curry_injective h
  change ψ = 𝟙 A
  rw [← cancel_mono Φ, hψΦ, Category.id_comp]

end Trace

end DefectTQFT.Walls
