import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Discrete
import Canon.Lemmas.Ostrik.Representable
import Canon.TensorCat.InternalHomObject

/-!
# Tests for internal Homs of a module category

Examples: a category with right duals acting on itself, with `Hom(m, n) ≅ n ⊗ mᘁ`; the category
of sets acting on itself, with `Hom(m, n)` the maps from `m` to `n`; and every locally finite
category with a bilinear action of a multifusion category. The additive monoid `ℕ` acting on
itself has no internal Homs. The internal Homs are linked to those given by representing data.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite Functor.LaxLeftLinear
  Functor.OplaxLeftLinear _root_.CategoryTheory.MonObj

open scoped RightMod

namespace MonoidalCategory.MonoidalLeftAction

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The adjunction `(- ⊗ m) ⊣ (- ⊗ mᘁ)` of a right rigid category, on `actionRight C m`
for the regular left action of `C` on itself. -/
noncomputable def regularAdjunction (m : C) : actionRight C m ⊣ tensorRight mᘁ :=
  (tensorRightAdjunction m mᘁ).ofNatIsoLeft (Iso.refl _)

/-- The regular module category of a right rigid category has internal Homs (`X ↦ X ⊗ m` has
the right adjoint `- ⊗ mᘁ`, though it is no equivalence unless `m` is invertible). -/
theorem hasInternalHom_regular : HasInternalHom C C :=
  ⟨fun m => (regularAdjunction m).isLeftAdjoint⟩

/-- `hasInternalHom_regular` as an instance. -/
instance regularHasInternalHom : HasInternalHom C C := hasInternalHom_regular

/-- In the regular module category of a right rigid `C`, `Hom(m, n) ≅ n ⊗ mᘁ`. -/
theorem nonempty_internalHom_regular_iso (m n : C) :
    Nonempty (internalHom (C := C) m n ≅ n ⊗ mᘁ) := by
  have h : Nonempty (TensorCat.InternalHom C m n) :=
    ⟨{ obj := n ⊗ mᘁ
       homEquiv := fun Z => (regularAdjunction m).homEquiv Z n
       homEquiv_naturality := fun f g =>
         (regularAdjunction m).homEquiv_naturality_left f g }⟩
  rw [internalHom, dif_pos h]
  have r : ((actionRight C m).op ⋙ yoneda.obj n).RepresentableBy h.some.obj :=
    { homEquiv := fun {X} => (h.some.homEquiv X).symm
      homEquiv_comp := fun {X X'} f g => by
        have e := h.some.homEquiv_naturality f ((h.some.homEquiv X').symm g)
        rw [Equiv.apply_symm_apply] at e
        exact (Equiv.symm_apply_eq _).2 e.symm }
  exact ⟨r.uniqueUpToIso ((regularAdjunction m).representableBy n)⟩

/-- In the regular module category of a right rigid `C` the internal Hom functor of `m` is
`n ↦ n ⊗ mᘁ`. -/
theorem nonempty_internalHomFunctor_regular_iso (m : C) :
    Nonempty (internalHomFunctor C m ≅ tensorRight mᘁ) :=
  ⟨Adjunction.rightAdjointUniq (internalHomAdjunction C m) (regularAdjunction m)⟩

end Regular

section General

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- `f : m' ⟶ m` acts on `Hom(m, n)` by the map whose transpose is `Hom(m, n) ⊴ₗ f ≫ ev`. -/
theorem internalHomBifunctor_map_ev {m m' : M} (f : m' ⟶ m) (n : M) :
    ((internalHomBifunctor C M).map f.op).app n ⊵ₗ m' ≫ internalHomEv C m' n =
      (internalHomFunctor C m).obj n ⊴ₗ f ≫ internalHomEv C m n :=
  conjugateEquiv_counit (internalHomAdjunction C m) (internalHomAdjunction C m')
    ((curriedAction C M).flip.map f) n

/-- The composition transposes to `αₗ ≫ Hom(m₂, m₃) ⊴ₗ ev ≫ ev`. -/
theorem internalHomMul_ev (m₁ m₂ m₃ : M) :
    internalHomMul C m₁ m₂ m₃ ⊵ₗ m₁ ≫ internalHomEv C m₁ m₃ =
      (αₗ ((internalHomFunctor C m₂).obj m₃) ((internalHomFunctor C m₁).obj m₂) m₁).hom ≫
        _ ⊴ₗ internalHomEv C m₁ m₂ ≫ internalHomEv C m₂ m₃ := by
  have h := (internalHomAdjunction C m₁).homEquiv_counit _ _ (internalHomMul C m₁ m₂ m₃)
  rw [internalHomMul, Equiv.symm_apply_apply] at h
  exact h.symm

/-- The unit `u_m` transposes to `λₗ m : 𝟙 ⊙ₗ m ≅ m`. -/
theorem internalHomOne_ev (m : M) :
    internalHomOne C m ⊵ₗ m ≫ internalHomEv C m m = (λₗ m).hom :=
  ((internalHomAdjunction C m).homEquiv_counit _ _ (internalHomOne C m)).symm.trans
    (Equiv.symm_apply_apply _ _)

/-- The unit of the algebra `Hom(m, m)` transposes to `λₗ m`. -/
theorem internalEnd_one_ev (m : M) :
    η[(internalHomFunctor C m).obj m] ⊵ₗ m ≫ internalHomEv C m m = (λₗ m).hom :=
  internalHomOne_ev C m

/-- The product of the algebra `Hom(m, m)` transposes to `αₗ ≫ Hom(m, m) ⊴ₗ ev ≫ ev`. -/
theorem internalEnd_mul_ev (m : M) :
    μ[(internalHomFunctor C m).obj m] ⊵ₗ m ≫ internalHomEv C m m =
      (αₗ ((internalHomFunctor C m).obj m) ((internalHomFunctor C m).obj m) m).hom ≫
        _ ⊴ₗ internalHomEv C m m ≫ internalHomEv C m m :=
  internalHomMul_ev C m m m

/-- The right `Hom(m, m)`-action on `F n = Hom(m, n)` transposes to `αₗ ≫ Hom(m, n) ⊴ₗ ev ≫ ev`. -/
theorem internalHomModFunctor_act_ev (m n : M) :
    RightMod.act ((internalHomModFunctor C m).obj n) ⊵ₗ m ≫ internalHomEv C m n =
      (αₗ ((internalHomFunctor C m).obj n) ((internalHomFunctor C m).obj m) m).hom ≫
        _ ⊴ₗ internalHomEv C m m ≫ internalHomEv C m n :=
  internalHomMul_ev C m m n

/-- `F f = Hom(m, f)` transposes to `ev ≫ f`. -/
theorem internalHomModFunctor_map_ev (m : M) {n n' : M} (f : n ⟶ n') :
    ((internalHomModFunctor C m).map f).hom ⊵ₗ m ≫ internalHomEv C m n' =
      internalHomEv C m n ≫ f :=
  (internalHomAdjunction C m).counit_naturality f

/-- The canonical map `X ⊗ Hom(m, n) ⟶ Hom(m, X ⊙ₗ n)` transposes to `αₗ ≫ X ⊴ₗ ev`. -/
theorem internalHomFunctor_μₗ_ev (m : M) (c : C) (n : M) :
    μₗ (internalHomFunctor C m) c n ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n := by
  have h := (internalHomAdjunction C m).homEquiv_counit _ _ ((internalHomAdjunction C m).homEquiv
    _ _ ((αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n))
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The lineator of `F : M ⥤ Mod_C(Hom(m, m))` has underlying map the lineator
`X ⊗ Hom(m, n) ⟶ Hom(m, X ⊙ₗ n)` of `Hom(m, -) : M ⥤ C`. -/
theorem internalHomModFunctor_μₗ_hom (m : M) (c : C) (n : M) :
    (μₗ (internalHomModFunctor C m) c n).hom = μₗ (internalHomFunctor C m) c n :=
  rfl

/-- The lineator of `F` transposes to `αₗ ≫ c ⊴ₗ ev`. -/
theorem internalHomModFunctor_μₗ_ev (m : M) (c : C) (n : M) :
    (μₗ (internalHomModFunctor C m) c n).hom ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n :=
  internalHomFunctor_μₗ_ev C m c n

/-- Unitality of `F` read through `ev`: at `c = 𝟙`, the lineator followed by `ev` and `λₗ n` is
`λ ⊵ₗ m ≫ ev`. -/
theorem internalHomModFunctor_μₗ_unit_ev (m n : M) :
    (μₗ (internalHomModFunctor C m) (𝟙_ C) n).hom ⊵ₗ m ≫
        internalHomEv C m (𝟙_ C ⊙ₗ n) ≫ (λₗ n).hom =
      (λ_ ((internalHomFunctor C m).obj n)).hom ⊵ₗ m ≫ internalHomEv C m n := by
  have h : (λ_ ((internalHomFunctor C m).obj n)).hom =
      μₗ (internalHomFunctor C m) (𝟙_ C) n ≫ (internalHomFunctor C m).map (λₗ n).hom :=
    congrArg Mod.Hom.hom (μₗ_unitality (internalHomModFunctor C m) (C := C) n)
  have hn : (internalHomFunctor C m).map (λₗ n).hom ⊵ₗ m ≫ internalHomEv C m n =
      internalHomEv C m (𝟙_ C ⊙ₗ n) ≫ (λₗ n).hom :=
    internalHomModFunctor_map_ev C m (λₗ n).hom
  rw [internalHomModFunctor_μₗ_hom, h, comp_actionHomLeft, Category.assoc, hn]
  rfl

end General

/-- A category with a bilinear action of a multifusion category over an algebraically closed field,
with finite-dimensional spaces of morphisms, has internal Homs: the source's existence statement
in the semisimple case. -/
theorem hasInternalHom_of_isMultifusion (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [TensorCat.IsMultifusion k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [TensorCat.ActionLinear k C M] [TensorCat.IsLocallyFinite k M] :
    HasInternalHom C M := by
  refine ⟨fun m => ?_⟩
  let H : ∀ n : M, TensorCat.InternalHom C m n :=
    fun n => (TensorCat.nonempty_internalHom k m n).some
  exact (Adjunction.adjunctionOfEquivRight (F := actionRight C m) (G_obj := fun n => (H n).obj)
    (fun Z n => (H n).homEquiv Z)
    (fun _ _ n f g => (H n).homEquiv_naturality f g)).isLeftAdjoint

/-- `Hom(m, n)` is an internal Hom object from `m` to `n` in the sense of representing data, the
bijections being those of the adjunction. -/
theorem isInternalHomObject_internalHomFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M] (m n : M) :
    TensorCat.IsInternalHomObject C m n ((internalHomFunctor C m).obj n) :=
  ⟨{ obj := (internalHomFunctor C m).obj n
     homEquiv := fun Z => (internalHomAdjunction C m).homEquiv Z n
     homEquiv_naturality := fun f g =>
       (internalHomAdjunction C m).homEquiv_naturality_left f g }, rfl⟩

/-- The chosen representing object `internalHom m n` is isomorphic to `Hom(m, n)`. -/
theorem nonempty_internalHom_iso_internalHomFunctor (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    [HasInternalHom C M] (m n : M) :
    Nonempty (internalHom (C := C) m n ≅ (internalHomFunctor C m).obj n) := by
  have h : Nonempty (TensorCat.InternalHom C m n) :=
    ⟨(isInternalHomObject_internalHomFunctor C m n).choose⟩
  rw [internalHom, dif_pos h]
  have r : ((actionRight C m).op ⋙ yoneda.obj n).RepresentableBy h.some.obj :=
    { homEquiv := fun {X} => (h.some.homEquiv X).symm
      homEquiv_comp := fun {X X'} f g => by
        have e := h.some.homEquiv_naturality f ((h.some.homEquiv X').symm g)
        rw [Equiv.apply_symm_apply] at e
        exact (Equiv.symm_apply_eq _).2 e.symm }
  exact ⟨r.uniqueUpToIso ((internalHomAdjunction C m).representableBy n)⟩

/-- The bijection of `internalHomAdjunction` takes a morphism into `Hom(m, n)` to its action on `m`
followed by the evaluation, and every morphism `X ⊙ₗ m ⟶ n` comes from exactly one. -/
theorem internalHomAdjunction_ev_and_existsUnique (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    [HasInternalHom C M] (m n : M) (X : C) :
    (∀ f : X ⟶ (internalHomFunctor C m).obj n,
      ((internalHomAdjunction C m).homEquiv X n).symm f = f ⊵ₗ m ≫ internalHomEv C m n) ∧
    ∀ g : X ⊙ₗ m ⟶ n,
      ∃! f : X ⟶ (internalHomFunctor C m).obj n, f ⊵ₗ m ≫ internalHomEv C m n = g := by
  refine ⟨fun f => (internalHomAdjunction C m).homEquiv_counit X n f, fun g => ?_⟩
  refine ⟨(internalHomAdjunction C m).homEquiv X n g,
    ((internalHomAdjunction C m).homEquiv_counit X n _).symm.trans (Equiv.symm_apply_apply _ g),
    fun f hf => ?_⟩
  exact ((Equiv.symm_apply_eq _).mp
    (((internalHomAdjunction C m).homEquiv_counit X n f).trans hf))

/-- The category of sets, acting on itself by the cartesian product, has internal Homs, the sets
of maps: `X ↦ X × m` is left adjoint to `n ↦ (m → n)`. -/
theorem hasInternalHom_type : HasInternalHom (Type u₁) (Type u₁) :=
  ⟨fun m => ((ihom.adjunction m).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight m)).isLeftAdjoint⟩

/-- For sets acting on sets, `Hom(m, n)` is the set of maps from `m` to `n`. -/
theorem nonempty_internalHomFunctor_type_equiv (m n : Type u₁) :
    letI := hasInternalHom_type.{u₁}
    Nonempty ((internalHomFunctor (Type u₁) m).obj n ≃ (m → n)) := by
  let _ := hasInternalHom_type.{u₁}
  let a : (actionRight (Type u₁) m) ⊣ ihom m :=
    (ihom.adjunction m).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight m)
  exact ⟨(((internalHomAdjunction (Type u₁) m).rightAdjointUniq a).app n).toEquiv.trans
    ⟨fun (f : m ⟶ n) x => f x, fun f => ↾f, fun _ => rfl, fun _ => rfl⟩⟩

/-- The additive monoid `ℕ`, a discrete monoidal category acting on itself by addition, has no
internal Homs: nothing represents `a ↦ (a + 1 = 0)`, which holds for no `a`. -/
theorem not_hasInternalHom_discrete_nat :
    ¬ HasInternalHom (Discrete (Multiplicative ℕ)) (Discrete (Multiplicative ℕ)) := by
  intro h
  let one : Discrete (Multiplicative ℕ) := ⟨Multiplicative.ofAdd 1⟩
  let zero : Discrete (Multiplicative ℕ) := ⟨1⟩
  let H := (internalHomFunctor (Discrete (Multiplicative ℕ)) one).obj zero
  have e : H.as * Multiplicative.ofAdd 1 = 1 :=
    Discrete.eq_of_hom (((internalHomAdjunction _ one).homEquiv H zero).symm (𝟙 H))
  have e' := congrArg Multiplicative.toAdd e
  simp at e'

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory

namespace CategoryTheory

open MonoidalCategory.MonoidalLeftAction in
/-- `Vec_ℚ = FGModuleCat ℚ` acting on itself by `⊗` has internal Homs: `X ↦ X ⊗ m` has the right
adjoint `- ⊗ m*`. `Vec_ℚ` has non-invertible objects (`ℚ²`), so `X ↦ X ⊗ m` is not an
equivalence in general. -/
theorem vecHasInternalHom_prepWitness : HasInternalHom (FGModuleCat ℚ) (FGModuleCat ℚ) :=
  hasInternalHom_regular

end CategoryTheory
