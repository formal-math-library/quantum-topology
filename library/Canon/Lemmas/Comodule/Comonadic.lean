import Canon.Comodule.Category
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.RingTheory.Flat.Basic

/-!
# Comodules of any dimension as coalgebras of a comonad

Over a field the comodules of any dimension over a coalgebra `A` are the coalgebras of the exact
comonad `- ⊗ A` on vector spaces.  So the forgetful functor creates all colimits and the finite
limits, and the category of comodules is abelian and has all small colimits.

## Main results

* `Comod.forget`: the forgetful functor to vector spaces.
* `Comod.equivCoalgebra`: comodules are the coalgebras of `Comod.tensorComonad`.
* `Comod.instAbelian`, `Comod.instHasColimits`.
-/

open scoped TensorProduct

open CategoryTheory Limits

universe u

noncomputable section

namespace Comod

variable (k : Type u) [Field k] (A : Type u) [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Tensoring vector spaces with `A`. -/
def tensorFunctor : ModuleCat.{u} k ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (V ⊗[k] A)
  map f := ModuleCat.ofHom (f.hom.rTensor A)
  map_id V := ModuleCat.hom_ext (LinearMap.rTensor_id A V)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp A g.hom f.hom)

instance : (tensorFunctor k A).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add A f.hom g.hom)

omit [Coalgebra k A] in
/-- Tensoring vector spaces with `A` is exact. -/
theorem exact_map_tensorFunctor (S : ShortComplex (ModuleCat.{u} k)) (hS : S.Exact) :
    (S.map (tensorFunctor k A)).Exact := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := A)
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.rTensor_exact A hS

instance : PreservesFiniteLimits (tensorFunctor k A) :=
  have h : (∀ S : ShortComplex (ModuleCat.{u} k), S.Exact → (S.map (tensorFunctor k A)).Exact) ↔
      (PreservesFiniteLimits (tensorFunctor k A) ∧ PreservesFiniteColimits (tensorFunctor k A)) :=
    (Functor.exact_tfae (tensorFunctor k A)).out 1 3
  (h.1 (exact_map_tensorFunctor k A)).1

/-- The comonad `- ⊗ A` of a coalgebra `A`. -/
def tensorComonad : Comonad (ModuleCat.{u} k) where
  toFunctor := tensorFunctor k A
  ε :=
    { app := fun V => ModuleCat.ofHom
        ((TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor V)
      naturality := fun V W f => ModuleCat.hom_ext (TensorProduct.ext' fun v a => by
        simp [tensorFunctor]) }
  δ :=
    { app := fun V => ModuleCat.ofHom
        ((TensorProduct.assoc k V A A).symm.toLinearMap ∘ₗ
          (Coalgebra.comul (R := k) (A := A)).lTensor V)
      naturality := fun V W f => ModuleCat.hom_ext (TensorProduct.ext' fun v a => by
        suffices h : ∀ z : A ⊗[k] A, (TensorProduct.assoc k W A A).symm (f.hom v ⊗ₜ[k] z) =
            (f.hom.rTensor A).rTensor A ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] z)) by
          exact h (Coalgebra.comul a)
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b c => simp
        | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]) }
  coassoc V := ModuleCat.hom_ext (TensorProduct.ext' fun v a => by
    have h := Coalgebra.coassoc_apply (R := k) a
    let L : A ⊗[k] (A ⊗[k] A) →ₗ[k] ((V ⊗[k] A) ⊗[k] A) ⊗[k] A :=
      (TensorProduct.assoc k V A A).symm.toLinearMap.rTensor A ∘ₗ
        (TensorProduct.assoc k V (A ⊗[k] A) A).symm.toLinearMap ∘ₗ
          (TensorProduct.mk k V ((A ⊗[k] A) ⊗[k] A) v) ∘ₗ
            (TensorProduct.assoc k A A A).symm.toLinearMap
    suffices h₁ : ∀ z : A ⊗[k] A,
        ((TensorProduct.assoc k (V ⊗[k] A) A A).symm
          ((Coalgebra.comul (R := k) (A := A)).lTensor (V ⊗[k] A)
            ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] z))) =
              L ((Coalgebra.comul (R := k) (A := A)).lTensor A z)) ∧
        ((((TensorProduct.assoc k V A A).symm.toLinearMap ∘ₗ
          (Coalgebra.comul (R := k) (A := A)).lTensor V).rTensor A)
            ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] z)) =
              L (TensorProduct.assoc k A A A
                ((Coalgebra.comul (R := k) (A := A)).rTensor A z))) by
      have e := (h₁ (Coalgebra.comul a)).1
      have e' := (h₁ (Coalgebra.comul a)).2
      rw [h] at e'
      exact e'.trans e.symm
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine ⟨?_, ?_⟩
      · simp only [TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, L, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        induction Coalgebra.comul (R := k) c using TensorProduct.induction_on with
        | zero => simp
        | tmul c₁ c₂ => simp
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, map_add, hx, hy]
      · simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearMap.lTensor_tmul, L, LinearEquiv.symm_apply_apply]
        simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx.1, hy.1, hx.2, hy.2, and_self])
  left_counit V := ModuleCat.hom_ext (TensorProduct.ext' fun v a => by
    have h := Coalgebra.rTensor_counit_comul (R := k) a
    suffices h₁ : ∀ z : A ⊗[k] A,
        (TensorProduct.rid k (V ⊗[k] A))
          ((Coalgebra.counit (R := k) (A := A)).lTensor (V ⊗[k] A)
            ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] z))) =
          v ⊗ₜ[k] TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A z) by
      have := h₁ (Coalgebra.comul a)
      rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this
      exact this
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])
  right_counit V := ModuleCat.hom_ext (TensorProduct.ext' fun v a => by
    suffices h₁ : ∀ z : A ⊗[k] A,
        ((TensorProduct.rid k V).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).lTensor V).rTensor A
            ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] z)) =
          v ⊗ₜ[k] TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A z) by
      have := h₁ (Coalgebra.comul a)
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
      exact this
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [TensorProduct.smul_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])

instance : PreservesFiniteLimits (tensorComonad k A).toFunctor :=
  inferInstanceAs (PreservesFiniteLimits (tensorFunctor k A))

/-- The forgetful functor from comodules to vector spaces. -/
def forget : Comod.{u, u, u} k A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M.carrier
  map f := ModuleCat.ofHom (Hom.toLinearMap f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget k A).Additive where
  map_add := rfl

instance : (forget k A).Linear k where
  map_smul _ _ := rfl

instance : (forget k A).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

variable {k A}

/-- A comodule as a coalgebra of `- ⊗ A`. -/
def toCoalgebraObj (M : Comod.{u, u, u} k A) : (tensorComonad k A).Coalgebra where
  A := (forget k A).obj M
  a := ModuleCat.ofHom M.coact
  counit := ModuleCat.hom_ext (LinearMap.ext fun (v : M.carrier) =>
    (congrArg (TensorProduct.rid k M) (M.counit_apply v)).trans
      ((TensorProduct.rid_tmul _ _).trans (one_smul k v)))
  coassoc := ModuleCat.hom_ext (LinearMap.ext fun v =>
    ((TensorProduct.assoc k M A A).symm_apply_eq).2 (M.coassoc_apply v).symm)

/-- A coalgebra of `- ⊗ A` as a comodule. -/
def ofCoalgebraObj (X : (tensorComonad k A).Coalgebra) : Comod.{u, u, u} k A where
  carrier := X.A
  coact := X.a.hom
  coassoc := LinearMap.ext fun v =>
    (((TensorProduct.assoc k X.A A A).symm_apply_eq).1
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom X.coassoc) v)).symm
  counit := LinearMap.ext fun v => by
    have h : TensorProduct.rid k X.A
        ((Coalgebra.counit (R := k) (A := A)).lTensor X.A (X.a.hom v)) = v :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom X.counit) v
    apply (TensorProduct.rid k X.A).injective
    refine h.trans ?_
    simp

variable (k A)

/-- Comodules as coalgebras of `- ⊗ A`. -/
def toCoalgebra : Comod.{u, u, u} k A ⥤ (tensorComonad k A).Coalgebra where
  obj := toCoalgebraObj
  map f := { f := (forget k A).map f, h := ModuleCat.hom_ext (Hom.comm f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category of comodules is that of coalgebras of the comonad `- ⊗ A`. -/
def equivCoalgebra : Comod.{u, u, u} k A ≌ (tensorComonad k A).Coalgebra where
  functor := toCoalgebra k A
  inverse :=
    { obj := ofCoalgebraObj
      map := fun {X Y} f => ofHom f.f.hom (congrArg ModuleCat.Hom.hom f.h).symm
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => hom_ext rfl)
  counitIso := NatIso.ofComponents (fun X => Comonad.Coalgebra.isoMk (Iso.refl _) (by
      refine (Category.id_comp _).trans ?_ |>.symm
      exact (congrArg (X.a ≫ ·) ((tensorFunctor k A).map_id _)).symm.trans rfl))
    (fun _ => Comonad.Coalgebra.Hom.ext rfl)
  functor_unitIso_comp _ := Comonad.Coalgebra.Hom.ext rfl

instance : (toCoalgebra k A).IsEquivalence :=
  inferInstanceAs (equivCoalgebra k A).functor.IsEquivalence

instance instHasColimits : HasColimitsOfSize.{u, u} (Comod.{u, u, u} k A) := by
  have : HasColimitsOfSize.{u, u} (tensorComonad k A).Coalgebra :=
    ⟨fun J _ => ⟨fun D => Comonad.hasColimit_of_comp_forget_hasColimit D⟩⟩
  exact Adjunction.has_colimits_of_equivalence (toCoalgebra k A)

instance instHasFiniteLimits : HasFiniteLimits (Comod.{u, u, u} k A) :=
  ⟨fun J _ _ => by
    have : HasLimitsOfShape J (tensorComonad k A).Coalgebra :=
      ⟨fun D => Comonad.forget_creates_limits_of_comonad_preserves D⟩
    exact Adjunction.hasLimitsOfShape_of_equivalence (toCoalgebra k A)⟩

instance instHasFiniteColimits : HasFiniteColimits (Comod.{u, u, u} k A) :=
  hasFiniteColimits_of_hasColimitsOfSize _

instance : PreservesColimitsOfSize.{u, u} (forget k A) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (toCoalgebra k A ⋙ Comonad.forget _))

instance : PreservesFiniteLimits (forget k A) :=
  ⟨fun J _ _ =>
    inferInstanceAs (PreservesLimitsOfShape J (toCoalgebra k A ⋙ Comonad.forget _))⟩

instance : PreservesFiniteColimits (forget k A) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : (forget k A).ReflectsIsomorphisms :=
  inferInstanceAs (toCoalgebra k A ⋙ Comonad.forget _).ReflectsIsomorphisms

/-- Comodules of any dimension over a coalgebra over a field form an abelian category. -/
instance instAbelian : Abelian (Comod.{u, u, u} k A) := by
  have : HasFiniteProducts (Comod.{u, u, u} k A) := inferInstance
  have : ∀ {X Y : Comod.{u, u, u} k A} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun f => by
    have : IsIso ((forget k A).map (Abelian.coimageImageComparison f)) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (Abelian.PreservesCoimageImageComparison.iso (forget k A) f)).2 inferInstance
    exact isIso_of_reflects_iso _ (forget k A)
  exact Abelian.ofCoimageImageComparisonIsIso

end Comod
