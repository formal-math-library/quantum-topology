import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.Lemmas.ComplementaryLemmas.CharacterFunctor
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.KongZheng.TwoSidedEndofunctors
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.TensorCat.ModuleInternalHom
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits Opposite Module Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear
  Functor.OplaxRightLinear

attribute [local instance] Abelian.hasFiniteBiproducts

section Multifusion

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Non-instance: a category with infinitely many pairwise non-isomorphic simple objects is not
multifusion. -/
theorem IsMultifusionCategory.not_of_infinite_simples (T : ℕ → C) (hT : ∀ j, Simple (T j))
    (hinj : ∀ a b, Nonempty (T a ≅ T b) → a = b) : ¬ IsMultifusionCategory k C := by
  intro h
  obtain ⟨n, S, hS⟩ := h.exists_simple_representatives
  choose f hf using fun j => hS (T j) (hT j)
  refine not_injective_infinite_finite f fun a b hab => hinj a b ?_
  exact ⟨(hf a).some ≪≫ eqToIso (congrArg S hab) ≪≫ (hf b).some.symm⟩

/-- Semisimplicity: every nonzero object of a multifusion category receives a nonzero morphism
from a simple object. -/
theorem IsMultifusionCategory.exists_simple_hom_ne_zero [h : IsMultifusionCategory k C] (X : C)
    (hX : ¬ IsZero X) : ∃ (S : C) (f : S ⟶ X), Simple S ∧ f ≠ 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple X
  by_contra! H
  have H' : ∀ j, biproduct.ι S j ≫ e.inv = 0 := fun j => H _ _ (hS j)
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have : e.hom ≫ (∑ j, biproduct.π S j ≫ biproduct.ι S j) ≫ e.inv = 0 := by
    simp only [Preadditive.sum_comp, Category.assoc, H', comp_zero, Finset.sum_const_zero]
  simpa [biproduct.total] using this

/-- Degenerate case: the unit of a fusion category is not zero, so the zero category is not
fusion. -/
theorem IsFusionCategory.not_isZero_tensorUnit [h : IsFusionCategory k C] : ¬ IsZero (𝟙_ C) := by
  intro hz
  have hr := h.finrank_end_tensorUnit
  have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) := ⟨fun a b => hz.eq_of_src a b⟩
  rw [finrank_zero_of_subsingleton] at hr
  exact zero_ne_one hr

/-- In a fusion category every endomorphism of the unit is a scalar: `End(𝟙) = k`. -/
theorem IsFusionCategory.exists_smul_id_tensorUnit [h : IsFusionCategory k C]
    (f : 𝟙_ C ⟶ 𝟙_ C) : ∃ a : k, a • 𝟙 (𝟙_ C) = f := by
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h0 =>
    IsFusionCategory.not_isZero_tensorUnit (k := k) ((IsZero.iff_id_eq_zero _).2 h0)
  exact (finrank_eq_one_iff_of_nonzero' _ hne).1 h.finrank_end_tensorUnit f

end Multifusion

section Opposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

/-- The left action on `M^op` is `X ⊙ op m = op (m ⊙ ᘁX)`, with the left dual `ᘁX`. -/
theorem leftActionOnOpposite_actionObj [LeftRigidCategory C] [(leftDualFunctor C).Monoidal]
    [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOpposite C M hμ
    X ⊙ₗ op m = op (m ⊙ᵣ ᘁX) := rfl

/-- On morphisms, `f ⊙ op m = op (m ⊙ ᘁf)`, through the left adjoint mate. -/
theorem leftActionOnOpposite_actionHomLeft [LeftRigidCategory C] [(leftDualFunctor C).Monoidal]
    [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    {X Y : C} (f : X ⟶ Y) (m : M) :
    letI := MonoidalRightAction.leftActionOnOpposite C M hμ
    f ⊵ₗ op m = (m ⊴ᵣ (ᘁf)).op := rfl

/-- The right action on `N^op` is `op n ⊙ X = op (Xᘁ ⊙ n)`, with the right dual `Xᘁ`. -/
theorem rightActionOnOpposite_actionObj [RightRigidCategory C] [(rightDualFunctor C).Monoidal]
    [MonoidalLeftAction C M]
    (hμ' : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalLeftAction.rightActionOnOpposite C M hμ'
    op m ⊙ᵣ X = op (Xᘁ ⊙ₗ m) := rfl

/-- `(M^op)^op ≅ M` on objects: `op (op m) ⊙ X ≅ m ⊙ X`, since `ᘁ(Xᘁ) ≅ X`. -/
theorem nonempty_oppositeOpposite_actionObj_iso [RigidCategory C] [(leftDualFunctor C).Monoidal]
    [(rightDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (hμ' : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOpposite C M hμ
    letI := MonoidalLeftAction.rightActionOnOpposite C Mᵒᵖ hμ'
    Nonempty (unop (unop (op (op m) ⊙ᵣ X)) ≅ m ⊙ᵣ X) :=
  ⟨(MonoidalRightAction.actionLeft C m).mapIso
    (leftDualIso (LeftRigidCategory.leftDual (Xᘁ)).exact (RightRigidCategory.rightDual X).exact)⟩

/-- The associator of the left action on `M^op`: `(X ⊗ Y) ⊙ op m ⟶ X ⊙ (Y ⊙ op m)` is the
opposite of `(m ⊙ ᘁY) ⊙ ᘁX ⟶ m ⊙ (ᘁY ⊗ ᘁX) ⟶ m ⊙ ᘁ(X ⊗ Y)`, the inverse right associator
followed by the canonical `ᘁY ⊗ ᘁX ≅ ᘁ(X ⊗ Y)` (`leftDualTensorIso`, through `hμ`). -/
theorem leftActionOnOpposite_actionAssocIso_hom [LeftRigidCategory C]
    [(leftDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (X Y : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOpposite C M hμ
    (αₗ X Y (op m)).hom =
      ((αᵣ m (ᘁY : C) (ᘁX : C)).inv ≫ m ⊴ᵣ (leftDualTensorIso X Y).inv).op := by
  have h : (Functor.OplaxMonoidal.δ (leftDualFunctor C) X Y).unmop.unop =
      (leftDualTensorIso X Y).inv :=
    (Iso.comp_hom_eq_id _).1
      ((congrArg (fun g : (ᘁ(X ⊗ Y) : C) ⟶ (ᘁY : C) ⊗ (ᘁX : C) =>
          (Functor.OplaxMonoidal.δ (leftDualFunctor C) X Y).unmop.unop ≫ g)
        (congrArg (fun f => f.unmop.unop) (hμ X Y)).symm).trans
      (congrArg (fun f => f.unmop.unop) (Functor.Monoidal.μ_δ (leftDualFunctor C) X Y)))
  exact congrArg
    (fun g : (ᘁY : C) ⊗ (ᘁX : C) ⟶ (ᘁ(X ⊗ Y) : C) => ((αᵣ m (ᘁY : C) (ᘁX : C)).inv ≫ m ⊴ᵣ g).op) h

end Opposite

section OppositeBimodule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]

/-- The middle associator of the `(D, C)`-bimodule `M^op` is the opposite of that of `M` at the
duals: `(d ⊙ op m) ⊙ c = op (cᘁ ⊙ (m ⊙ ᘁd)) ≅ op ((cᘁ ⊙ m) ⊙ ᘁd) = d ⊙ (op m ⊙ c)`. -/
theorem BimoduleAction.opposite_middleAssoc [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [LeftRigidCategory D] [(leftDualFunctor D).Monoidal]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
    (hμD : ∀ X Y : D,
      Functor.LaxMonoidal.μ (leftDualFunctor D) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (hμC : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (d : D) (m : M) (c : C) :
    letI := MonoidalRightAction.leftActionOnOpposite D M hμD
    letI := MonoidalLeftAction.rightActionOnOpposite C M hμC
    letI := BimoduleAction.opposite C D M hμD hμC
    BimoduleAction.middleAssoc d (op m) c =
      (BimoduleAction.middleAssoc (cᘁ : C) m (ᘁd : D)).op := rfl

end OppositeBimodule

section Bimodule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The regular `(C, C)`-bimodule structure on `C`, middle associator the associator. -/
@[instance_reducible]
def regularBimoduleAction : BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by simp
  middleAssoc_naturality_mid c m m' g := by simp
  middleAssoc_naturality_right c m d d' h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

/-- `C` is a `(C, C)`-bimodule category over itself. -/
theorem nonempty_regularBimoduleAction : Nonempty (BimoduleAction C C C) :=
  ⟨regularBimoduleAction⟩

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]

open BimoduleAction in
/-- The two unit constraints agree through the middle associator at `(𝟙, m, 𝟙)`. -/
theorem middleAssocIso_unit_unit (m : M) :
    (middleAssoc (𝟙_ C) m (𝟙_ D)).hom ≫ (λₗ[C] (m ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ[D] m).hom =
      (ρᵣ[D] (𝟙_ C ⊙ₗ m)).hom ≫ (λₗ[C] m).hom := by
  rw [← triangle_right, Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- `R(d) = (- ⊙ᵣ d)` on objects. -/
theorem rightMul_obj_obj (d : D) (m : M) :
    ((BimoduleAction.rightMul C D M).obj d).toFunctor.obj m = m ⊙ᵣ d := rfl

/-- The left `C`-module structure of `R(d)` is the inverse middle associator. -/
theorem μₗ_rightMul (d : D) (c : C) (m : M) :
    μₗ ((BimoduleAction.rightMul C D M).obj d).toFunctor c m =
      (BimoduleAction.middleAssoc c m d).inv := rfl

/-- `L(c) = (c ⊙ₗ -)` on objects. -/
theorem leftMul_obj_obj (c : C) (m : M) :
    ((BimoduleAction.leftMul C D M).obj c).toFunctor.obj m = c ⊙ₗ m := rfl

/-- The right `D`-module structure of `L(c)` is the middle associator, and `L(f)` is `f ⊙ₗ -`. -/
theorem μᵣ_leftMul {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    μᵣ ((BimoduleAction.leftMul C D M).obj c).toFunctor m d =
      (BimoduleAction.middleAssoc c m d).hom ∧
    ((BimoduleAction.leftMul C D M).map f).1.app m = f ⊵ₗ m := ⟨rfl, rfl⟩

end Bimodule

section InternalHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

/-- Where internal Homs exist, `Hom(m, n)` is the object of one of them. -/
theorem exists_internalHom_obj_eq_internalHom [MonoidalLeftAction C M] {m n : M}
    (h : Nonempty (TensorCat.InternalHom C m n)) :
    ∃ H : TensorCat.InternalHom C m n, H.obj = MonoidalLeftAction.internalHom m n :=
  ⟨h.some, by rw [MonoidalLeftAction.internalHom, dif_pos h]⟩

/-- A right adjoint of `X ↦ X ⊙ₗ m` gives internal Homs out of `m`. -/
theorem nonempty_internalHom_of_isLeftAdjoint [MonoidalLeftAction C M] (m : M)
    [(MonoidalLeftAction.actionRight C m).IsLeftAdjoint] (n : M) :
    Nonempty (TensorCat.InternalHom C m n) :=
  ⟨{ obj := (MonoidalLeftAction.actionRight C m).rightAdjoint.obj n
     homEquiv := fun Z =>
       (Adjunction.ofIsLeftAdjoint (MonoidalLeftAction.actionRight C m)).homEquiv Z n
     homEquiv_naturality := fun f g =>
       (Adjunction.ofIsLeftAdjoint
         (MonoidalLeftAction.actionRight C m)).homEquiv_naturality_left f g }⟩

/-- The internal Hom represents the functor `X ↦ Hom_M(X ⊙ₗ m, n)` from `Cᵒᵖ` to sets, as soon
as that functor is representable: the bijections are natural in `X`. -/
theorem internalHom_representableBy [MonoidalLeftAction C M] {m n : M}
    (h : Nonempty (TensorCat.InternalHom C m n)) :
    Nonempty (((MonoidalLeftAction.actionRight C m).op ⋙ yoneda.obj n).RepresentableBy
      (MonoidalLeftAction.internalHom m n)) := by
  obtain ⟨H, hH⟩ := exists_internalHom_obj_eq_internalHom h
  rw [← hH]
  exact ⟨{ homEquiv := fun {X} => (H.homEquiv X).symm
           homEquiv_comp := fun {X X'} f g => by
             have e := H.homEquiv_naturality f ((H.homEquiv X').symm g)
             rw [Equiv.apply_symm_apply] at e
             exact (Equiv.symm_apply_eq _).2 e.symm }⟩

/-- `Hom_C(X, Hom(m, n)) ≃ Hom_M(X ⊙ m, n)`. -/
theorem internalHom_homEquiv [MonoidalLeftAction C M] (m : M)
    [(MonoidalLeftAction.actionRight C m).IsLeftAdjoint] (n : M) (X : C) :
    Nonempty ((X ⟶ MonoidalLeftAction.internalHom m n) ≃ (X ⊙ₗ m ⟶ n)) :=
  (internalHom_representableBy (nonempty_internalHom_of_isLeftAdjoint m n)).map fun r =>
    r.homEquiv

/-- The internal Hom is determined up to isomorphism: every object of `C` that represents
`X ↦ Hom_M(X ⊙ₗ m, n)` is isomorphic to it. -/
theorem nonempty_iso_internalHom_of_representableBy [MonoidalLeftAction C M] (m n : M) {Y : C}
    (h : ((MonoidalLeftAction.actionRight C m).op ⋙ yoneda.obj n).RepresentableBy Y) :
    Nonempty (Y ≅ MonoidalLeftAction.internalHom m n) := by
  obtain ⟨r⟩ := internalHom_representableBy (C := C) (m := m) (n := n)
    ⟨{ obj := Y
       homEquiv := fun Z => (h.homEquiv (X := Z)).symm
       homEquiv_naturality := fun f g => by
         refine (Equiv.symm_apply_eq _).2 ?_
         refine Eq.trans ?_ (h.homEquiv_comp f (h.homEquiv.symm g)).symm
         exact congrArg (fun x => f ⊵ₗ m ≫ x) (h.homEquiv.apply_symm_apply g).symm }⟩
  exact ⟨h.uniqueUpToIso r⟩

/-- Link with `TensorCat.ModuleInternalHom`, the internal Homs given as representing objects
with their bijections: where one exists, the object `Hom(m, n)` is the object of one of them. -/
theorem exists_moduleInternalHom_obj_eq_internalHom [MonoidalLeftAction C M] {m n : M}
    (h : Nonempty (TensorCat.ModuleInternalHom C m n)) :
    ∃ H : TensorCat.ModuleInternalHom C m n, H.obj = MonoidalLeftAction.internalHom m n :=
  exists_internalHom_obj_eq_internalHom h

/-- Every internal Hom of `m` and `n` in the sense of `TensorCat.ModuleInternalHom` has its
object isomorphic to `Hom(m, n)`. -/
theorem nonempty_moduleInternalHom_obj_iso_internalHom [MonoidalLeftAction C M] (m n : M)
    (h : TensorCat.ModuleInternalHom C m n) :
    Nonempty (h.obj ≅ MonoidalLeftAction.internalHom m n) :=
  nonempty_iso_internalHom_of_representableBy m n
    { homEquiv := fun {X} => (h.homEquiv X).symm
      homEquiv_comp := fun {X X'} f g => by
        have e := h.homEquiv_naturality f ((h.homEquiv X').symm g)
        rw [Equiv.apply_symm_apply] at e
        exact (Equiv.symm_apply_eq _).2 e.symm }

/-- For the regular module `C` over a right rigid `C`, `Hom(m, n) ≅ n ⊗ m*`. -/
theorem nonempty_internalHom_regular_iso [RightRigidCategory C] (m n : C) :
    Nonempty (MonoidalLeftAction.internalHom m n ≅ n ⊗ mᘁ) :=
  (nonempty_iso_internalHom_of_representableBy (C := C) m n
    ((tensorRightAdjunction m mᘁ).representableBy n)).map Iso.symm

/-- The source's regime: a multifusion category over an algebraically closed field acting
bilinearly on a category with finite-dimensional spaces of morphisms. Every `Hom(m, n)`
represents `X ↦ Hom_M(X ⊙ₗ m, n)`, with nothing assumed about adjoints, so the default value is
never reached there. -/
theorem internalHom_representableBy_of_isMultifusion (k : Type w) [Field k] [IsAlgClosed k]
    [Preadditive C] [Linear k C] [TensorCat.IsMultifusion k C] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [TensorCat.ActionLinear k C M] [TensorCat.IsLocallyFinite k M]
    (m n : M) :
    Nonempty (((MonoidalLeftAction.actionRight C m).op ⋙ yoneda.obj n).RepresentableBy
      (MonoidalLeftAction.internalHom m n)) :=
  internalHom_representableBy (TensorCat.nonempty_internalHom k m n)

end InternalHom

section CanonicalAlgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {E : Type u₃} [Category.{v₃} E]
  [MonoidalCategory E]

/-- The canonical algebra `A` represents `Z ↦ Hom_C(T Z, 𝟙)`: `Hom_E(Z, A) ≃ Hom_C(T Z, 𝟙)`. -/
theorem canonicalAlgebra_homEquiv (T : E ⥤ C) [T.Monoidal] [T.IsLeftAdjoint] (Z : E) :
    Nonempty ((Z ⟶ (T.canonicalAlgebra).X) ≃ (T.obj Z ⟶ 𝟙_ C)) :=
  ⟨((Adjunction.ofIsLeftAdjoint T).homEquiv Z (𝟙_ C)).symm⟩

/-- For the identity tensor functor the canonical algebra is the unit algebra `𝟙`. -/
theorem nonempty_canonicalAlgebra_id_iso [(𝟭 C).IsLeftAdjoint] :
    Nonempty (((𝟭 C).canonicalAlgebra).X ≅ 𝟙_ C) :=
  ⟨((Adjunction.ofIsLeftAdjoint (𝟭 C)).rightAdjointUniq Adjunction.id).app (𝟙_ C)⟩

end CanonicalAlgebra

section Endofunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

/-- A morphism of `Fun_C(M, M)` is determined on `c ⊙ m` by its component at `m`:
`τ_{c ⊙ m} = δ_F ≫ c ⊙ τ_m ≫ μ_G`. -/
theorem LeftModuleEndofunctor.hom_app_actionObj [MonoidalLeftAction C M]
    {F G : LeftModuleEndofunctor C M} (τ : F ⟶ G) (c : C) (m : M) :
    τ.1.app (c ⊙ₗ m) = δₗ F.toFunctor c m ≫ c ⊴ₗ τ.1.app m ≫ μₗ G.toFunctor c m := by
  rw [τ.2 c m]
  simp

/-- A morphism of `C*_M` is determined on `m ⊙ c` by its component at `m`:
`τ_{m ⊙ c} = δ_F ≫ τ_m ⊙ c ≫ μ_G`. -/
theorem RightModuleEndofunctor.hom_app_actionObj [MonoidalRightAction C M]
    {F G : RightModuleEndofunctor C M} (τ : F ⟶ G) (m : M) (c : C) :
    τ.1.app (m ⊙ᵣ c) = δᵣ F.toFunctor m c ≫ τ.1.app m ⊵ᵣ c ≫ μᵣ G.toFunctor m c := by
  rw [τ.2 m c]
  simp

/-- In `C*_C` (regular module), left multiplication by `c` is an object, with module structure
the associator. -/
theorem regular_leftMul_μᵣ (c m d : C) :
    letI := regularBimoduleAction (C := C)
    μᵣ ((BimoduleAction.leftMul C C C).obj c).toFunctor m d = (α_ c m d).hom := rfl

/-- In `Fun_C(C, C)` (regular module), right multiplication by `d` is an object, with module
structure the inverse associator. -/
theorem regular_rightMul_μₗ (c m d : C) :
    letI := regularBimoduleAction (C := C)
    μₗ ((BimoduleAction.rightMul C C C).obj d).toFunctor c m = (α_ c m d).inv := rfl

/-- The unit object of `C*_M` is the identity endofunctor with the identity lineator. -/
theorem RightModuleEndofunctor.tensorUnit_toFunctor_μᵣ [MonoidalRightAction C M] (m : M) (c : C) :
    (𝟙_ (RightModuleEndofunctor C M)).toFunctor = 𝟭 M ∧
      μᵣ (𝟙_ (RightModuleEndofunctor C M)).toFunctor m c = 𝟙 (m ⊙ᵣ c) := ⟨rfl, rfl⟩

/-- The unit object of `Fun_C(M, M)` is the identity endofunctor with the identity lineator. -/
theorem LeftModuleEndofunctor.tensorUnit_toFunctor_μₗ [MonoidalLeftAction C M] (c : C) (m : M) :
    (𝟙_ (LeftModuleEndofunctor C M)).toFunctor = 𝟭 M ∧
      μₗ (𝟙_ (LeftModuleEndofunctor C M)).toFunctor c m = 𝟙 (c ⊙ₗ m) := ⟨rfl, rfl⟩

/-- The tensor product of `C*_M` is composition (first `F`, then `G`) with the composite
lineator. -/
theorem RightModuleEndofunctor.tensorObj_μᵣ [MonoidalRightAction C M]
    (F G : RightModuleEndofunctor C M) (m : M) (c : C) :
    (F ⊗ G).toFunctor.obj m = G.toFunctor.obj (F.toFunctor.obj m) ∧
      μᵣ (F ⊗ G).toFunctor m c = μᵣ G.toFunctor (F.toFunctor.obj m) c ≫
        G.toFunctor.map (μᵣ F.toFunctor m c) := ⟨rfl, rfl⟩

/-- The tensor product of `Fun_C(M, M)` applies the left factor first, with the composite
lineator; in the monoidal opposite it is the composition `F ∘ G` of the source. -/
theorem LeftModuleEndofunctor.tensorObj_μₗ [MonoidalLeftAction C M]
    (F G : LeftModuleEndofunctor C M) (c : C) (m : M) :
    (F ⊗ G).toFunctor.obj m = G.toFunctor.obj (F.toFunctor.obj m) ∧
      (MonoidalOpposite.mop F ⊗ MonoidalOpposite.mop G).unmop.toFunctor.obj m =
        F.toFunctor.obj (G.toFunctor.obj m) ∧
      μₗ (F ⊗ G).toFunctor c m = μₗ G.toFunctor c (F.toFunctor.obj m) ≫
        G.toFunctor.map (μₗ F.toFunctor c m) := ⟨rfl, rfl, rfl⟩

/-- A left module endofunctor takes the translate of `m` by `c` to an object isomorphic to the
translate of the image of `m`: its structure maps are invertible. -/
theorem LeftModuleEndofunctor.nonempty_obj_actionObj_iso [MonoidalLeftAction C M]
    (F : LeftModuleEndofunctor C M) (c : C) (m : M) :
    Nonempty (F.toFunctor.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.toFunctor.obj m) :=
  ⟨(Functor.LeftLinear.μₗIso F.toFunctor c m).symm⟩

/-- A right module endofunctor takes the translate of `m` by `c` to an object isomorphic to the
translate of the image of `m`. -/
theorem RightModuleEndofunctor.nonempty_obj_actionObj_iso [MonoidalRightAction C M]
    (F : RightModuleEndofunctor C M) (m : M) (c : C) :
    Nonempty (F.toFunctor.obj (m ⊙ᵣ c) ≅ F.toFunctor.obj m ⊙ᵣ c) :=
  ⟨(Functor.RightLinear.μᵣIso F.toFunctor m c).symm⟩

/-- A morphism of `C*_M` is a natural transformation: the forgetful functor to `M ⥤ M` is
faithful, and identities and composites are computed on components. -/
theorem RightModuleEndofunctor.forget_faithful [MonoidalRightAction C M]
    {F G : RightModuleEndofunctor C M} (τ σ : F ⟶ G)
    (h : (RightModuleEndofunctor.forget C M).map τ = (RightModuleEndofunctor.forget C M).map σ) :
    τ = σ :=
  (RightModuleEndofunctor.forget C M).map_injective h

end Endofunctor

section EndofunctorLinear

open Functor.LaxLeftLinear MonoidalLeftAction

/-- A module endofunctor carries `m ≅ 𝟙 ⊙ m ⟶ c ⊙ m` to the same morphism at `F m`. -/
theorem LeftModuleEndofunctor.map_actionHomLeft {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    (F : LeftModuleEndofunctor C M) {c : C} (m : M) (h : 𝟙_ C ⟶ c) :
    F.toFunctor.map ((λₗ m).inv ≫ h ⊵ₗ m) =
      (λₗ (F.toFunctor.obj m)).inv ≫ h ⊵ₗ F.toFunctor.obj m ≫ μₗ F.toFunctor c m := by
  rw [Functor.map_comp, ← μₗ_unitality_inv, Category.assoc, μₗ_naturality_left]

variable (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasBinaryBiproducts C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [TensorCat.ActionLinear k C M]

/-- The source's notion given back: over a linear category with direct sums acting bilinearly,
every module endofunctor is additive and `k`-linear. -/
theorem LeftModuleEndofunctor.additive_and_linear (F : LeftModuleEndofunctor C M) :
    ∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k := by
  have haddL := @TensorCat.ActionLinear.add_actionHomLeft k _ C _ _ _ _ M _ _ _ _ _
  have hsmulL := @TensorCat.ActionLinear.smul_actionHomLeft k _ C _ _ _ _ M _ _ _ _ _
  have hzero : ∀ (c c' : C) (x : M), (0 : c ⟶ c') ⊵ₗ x = 0 := fun c c' x => by
    have h := haddL (0 : c ⟶ c') 0 x
    simpa using h
  have hadd : F.toFunctor.Additive := ⟨fun {m n f g} => by
    let p₁ : (𝟙_ C ⊞ 𝟙_ C) ⊙ₗ m ⟶ m := biprod.fst ⊵ₗ m ≫ (λₗ m).hom
    let p₂ : (𝟙_ C ⊞ 𝟙_ C) ⊙ₗ m ⟶ m := biprod.snd ⊵ₗ m ≫ (λₗ m).hom
    let φ := p₁ ≫ f + p₂ ≫ g
    have hl : ((λₗ m).inv ≫ biprod.inl ⊵ₗ m) ≫ φ = f := by
      simp [φ, p₁, p₂, Preadditive.comp_add, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hzero]
    have hr : ((λₗ m).inv ≫ biprod.inr ⊵ₗ m) ≫ φ = g := by
      simp [φ, p₁, p₂, Preadditive.comp_add, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hzero]
    have hs : ((λₗ m).inv ≫ (biprod.inl + biprod.inr) ⊵ₗ m) ≫ φ = f + g := by
      clear_value φ
      rw [haddL, Preadditive.comp_add, Preadditive.add_comp, hl, hr]
    rw [← hs, Functor.map_comp, LeftModuleEndofunctor.map_actionHomLeft F, haddL, Preadditive.add_comp,
      Preadditive.comp_add, ← LeftModuleEndofunctor.map_actionHomLeft F, ← LeftModuleEndofunctor.map_actionHomLeft F, Preadditive.add_comp,
      ← Functor.map_comp, ← Functor.map_comp, hl, hr]⟩
  refine ⟨hadd, ⟨fun {m n} f r => ?_⟩⟩
  have h1 : r • 𝟙 m = ((λₗ m).inv ≫ (r • 𝟙 (𝟙_ C)) ⊵ₗ m) ≫ (λₗ m).hom := by
    simp [hsmulL]
  have h2 : F.toFunctor.map (r • 𝟙 m) = r • 𝟙 (F.toFunctor.obj m) := by
    rw [h1, Functor.map_comp, LeftModuleEndofunctor.map_actionHomLeft F, hsmulL, Linear.smul_comp, Linear.comp_smul,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Linear.smul_comp, μₗ_unitality_inv, ← Functor.map_comp,
      Iso.inv_hom_id, Functor.map_id]
  rw [← Category.id_comp f, ← Linear.smul_comp, Functor.map_comp, h2, Linear.smul_comp,
    Category.id_comp, Category.id_comp]

end EndofunctorLinear

section EndofunctorLinearRight

open Functor.LaxRightLinear MonoidalRightAction

/-- A right module endofunctor carries `m ≅ m ⊙ 𝟙 ⟶ m ⊙ c` to the same morphism at `F m`. -/
theorem RightModuleEndofunctor.map_actionHomRight {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]
    (F : RightModuleEndofunctor C M) {c : C} (m : M) (h : 𝟙_ C ⟶ c) :
    F.toFunctor.map ((ρᵣ m).inv ≫ m ⊴ᵣ h) =
      (ρᵣ (F.toFunctor.obj m)).inv ≫ F.toFunctor.obj m ⊴ᵣ h ≫ μᵣ F.toFunctor m c := by
  rw [Functor.map_comp, ← μᵣ_unitality_inv, Category.assoc, μᵣ_naturality_right]

variable (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasBinaryBiproducts C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalRightAction C M]

/-- The source's notion given back for right modules: over a linear category with direct sums
acting linearly in its morphisms, every module endofunctor is additive and `k`-linear. -/
theorem RightModuleEndofunctor.additive_and_linear
    (hadd : ∀ (m : M) {c c' : C} (f g : c ⟶ c'), m ⊴ᵣ (f + g) = m ⊴ᵣ f + m ⊴ᵣ g)
    (hsmul : ∀ (m : M) {c c' : C} (r : k) (f : c ⟶ c'), m ⊴ᵣ (r • f) = r • m ⊴ᵣ f)
    (F : RightModuleEndofunctor C M) :
    ∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k := by
  have hzero : ∀ (m : M) (c c' : C), m ⊴ᵣ (0 : c ⟶ c') = 0 := fun m c c' => by
    simpa using hadd m (0 : c ⟶ c') 0
  have hF : F.toFunctor.Additive := ⟨fun {m n f g} => by
    let p₁ : m ⊙ᵣ (𝟙_ C ⊞ 𝟙_ C) ⟶ m := m ⊴ᵣ biprod.fst ≫ (ρᵣ m).hom
    let p₂ : m ⊙ᵣ (𝟙_ C ⊞ 𝟙_ C) ⟶ m := m ⊴ᵣ biprod.snd ≫ (ρᵣ m).hom
    let φ := p₁ ≫ f + p₂ ≫ g
    have hl : ((ρᵣ m).inv ≫ m ⊴ᵣ biprod.inl) ≫ φ = f := by
      simp [φ, p₁, p₂, Preadditive.comp_add, ← MonoidalRightAction.actionHomRight_comp_assoc,
        hzero]
    have hr : ((ρᵣ m).inv ≫ m ⊴ᵣ biprod.inr) ≫ φ = g := by
      simp [φ, p₁, p₂, Preadditive.comp_add, ← MonoidalRightAction.actionHomRight_comp_assoc,
        hzero]
    have hs : ((ρᵣ m).inv ≫ m ⊴ᵣ (biprod.inl + biprod.inr)) ≫ φ = f + g := by
      clear_value φ
      rw [hadd, Preadditive.comp_add, Preadditive.add_comp, hl, hr]
    rw [← hs, Functor.map_comp, RightModuleEndofunctor.map_actionHomRight F, hadd,
      Preadditive.add_comp, Preadditive.comp_add, ← RightModuleEndofunctor.map_actionHomRight F,
      ← RightModuleEndofunctor.map_actionHomRight F, Preadditive.add_comp, ← Functor.map_comp,
      ← Functor.map_comp, hl, hr]⟩
  refine ⟨hF, ⟨fun {m n} f r => ?_⟩⟩
  have h1 : r • 𝟙 m = ((ρᵣ m).inv ≫ m ⊴ᵣ (r • 𝟙 (𝟙_ C))) ≫ (ρᵣ m).hom := by
    simp [hsmul]
  have h2 : F.toFunctor.map (r • 𝟙 m) = r • 𝟙 (F.toFunctor.obj m) := by
    rw [h1, Functor.map_comp, RightModuleEndofunctor.map_actionHomRight F, hsmul,
      Linear.smul_comp, Linear.comp_smul, MonoidalRightAction.actionHomRight_id, Category.id_comp,
      Linear.smul_comp, μᵣ_unitality_inv, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  rw [← Category.id_comp f, ← Linear.smul_comp, Functor.map_comp, h2, Linear.smul_comp,
    Category.id_comp, Category.id_comp]

end EndofunctorLinearRight

section RegularModule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- **The dual category of the regular module category.** Sending `d` to `- ⊗ d` is an equivalence
from `C` to `Fun_C(C, C)`: a left module endofunctor of `C` is right multiplication by its value
at the unit object, and a transformation by its component there. -/
theorem isEquivalence_regular_rightMul :
    letI := regularBimoduleAction (C := C)
    (BimoduleAction.rightMul C C C).IsEquivalence := by
  let := regularBimoduleAction (C := C)
  have key {d d' : C} (t : ∀ m : C, m ⊗ d ⟶ m ⊗ d')
      (ht : ∀ c m : C, c ◁ t m ≫ (α_ c m d').inv = (α_ c m d).inv ≫ t (c ⊗ m))
      (hn : ∀ {m m' : C} (f : m ⟶ m'), f ▷ d ≫ t m' = t m ≫ f ▷ d') (m : C) :
      m ◁ ((λ_ d).inv ≫ t (𝟙_ C) ≫ (λ_ d').hom) = t m := by
    rw [← cancel_epi ((ρ_ m).hom ▷ d), hn, ← cancel_epi ((α_ m (𝟙_ C) d).inv),
      ← reassoc_of% (ht m (𝟙_ C))]
    simp
  refine { faithful := ⟨fun {d d'} f g h => ?_⟩, full := ⟨fun {d d'} τ => ?_⟩,
           essSurj := ⟨fun F => ?_⟩ }
  · have h1 : 𝟙_ C ◁ f = 𝟙_ C ◁ g := congrArg (fun τ => τ.1.app (𝟙_ C)) h
    simpa using h1
  · let t : ∀ m : C, m ⊗ d ⟶ m ⊗ d' := fun m => τ.1.app m
    exact ⟨(λ_ d).inv ≫ t (𝟙_ C) ≫ (λ_ d').hom, LeftModuleEndofunctor.hom_ext
      (NatTrans.ext (funext fun m => key t (fun c m => τ.2 c m) (fun f => τ.1.naturality f) m))⟩
  · refine ⟨F.toFunctor.obj (𝟙_ C), ⟨LeftModuleEndofunctor.isoMk
      (NatIso.ofComponents (fun m => Functor.LeftLinear.μₗIso F.toFunctor m (𝟙_ C) ≪≫
        F.toFunctor.mapIso (ρ_ m)) fun {m m'} f => ?_) fun c m => ?_⟩⟩
    · have h := μₗ_naturality_left F.toFunctor f (𝟙_ C)
      change f ▷ F.toFunctor.obj (𝟙_ C) ≫ μₗ F.toFunctor m' (𝟙_ C) ≫ F.toFunctor.map (ρ_ m').hom =
        (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) ≫ F.toFunctor.map f
      change f ▷ F.toFunctor.obj (𝟙_ C) ≫ μₗ F.toFunctor m' (𝟙_ C) =
        μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (f ▷ 𝟙_ C) at h
      rw [reassoc_of% h, Category.assoc, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
        rightUnitor_naturality]
    · have h := μₗ_associativity F.toFunctor c m (𝟙_ C)
      have hr := μₗ_naturality_right F.toFunctor c (ρ_ m).hom
      change μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (α_ c m (𝟙_ C)).hom =
        (α_ c m (F.toFunctor.obj (𝟙_ C))).hom ≫ c ◁ μₗ F.toFunctor m (𝟙_ C) ≫
          μₗ F.toFunctor c (m ⊗ 𝟙_ C) at h
      change c ◁ F.toFunctor.map (ρ_ m).hom ≫ μₗ F.toFunctor c m =
        μₗ F.toFunctor c (m ⊗ 𝟙_ C) ≫ F.toFunctor.map (c ◁ (ρ_ m).hom) at hr
      change c ◁ (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) ≫ μₗ F.toFunctor c m =
        (α_ c m (F.toFunctor.obj (𝟙_ C))).inv ≫ μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫
          F.toFunctor.map (ρ_ (c ⊗ m)).hom
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hr, rightUnitor_tensor_hom,
        F.toFunctor.map_comp, reassoc_of% h]
      simp

/-- A left module endofunctor of the regular module category is right multiplication by an
object. -/
theorem LeftModuleEndofunctor.exists_iso_tensorRight (F : LeftModuleEndofunctor C C) :
    ∃ d : C, Nonempty (F.toFunctor ≅ tensorRight d) := by
  let := regularBimoduleAction (C := C)
  have := isEquivalence_regular_rightMul (C := C)
  obtain ⟨d, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := BimoduleAction.rightMul C C C) F
  exact ⟨d, ⟨(LeftModuleEndofunctor.forget C C).mapIso e.symm⟩⟩

/-- Sending `d` to `d ⊗ -` is an equivalence from `C` to the category `C*_C` of endofunctors of
`C` as a right module category over itself. -/
theorem isEquivalence_regular_leftMul :
    letI := regularBimoduleAction (C := C)
    (BimoduleAction.leftMul C C C).IsEquivalence := by
  let := regularBimoduleAction (C := C)
  have key {d d' : C} (t : ∀ m : C, d ⊗ m ⟶ d' ⊗ m)
      (ht : ∀ m c : C, t m ▷ c ≫ (α_ d' m c).hom = (α_ d m c).hom ≫ t (m ⊗ c))
      (hn : ∀ {m m' : C} (f : m ⟶ m'), d ◁ f ≫ t m' = t m ≫ d' ◁ f) (m : C) :
      ((ρ_ d).inv ≫ t (𝟙_ C) ≫ (ρ_ d').hom) ▷ m = t m := by
    rw [← cancel_epi (d ◁ (λ_ m).hom), hn, ← cancel_epi ((α_ d (𝟙_ C) m).hom),
      ← reassoc_of% (ht (𝟙_ C) m)]
    simp
  refine { faithful := ⟨fun {d d'} f g h => ?_⟩, full := ⟨fun {d d'} τ => ?_⟩,
           essSurj := ⟨fun F => ?_⟩ }
  · have h1 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := congrArg (fun τ => τ.1.app (𝟙_ C)) h
    simpa using h1
  · let t : ∀ m : C, d ⊗ m ⟶ d' ⊗ m := fun m => τ.1.app m
    exact ⟨(ρ_ d).inv ≫ t (𝟙_ C) ≫ (ρ_ d').hom, RightModuleEndofunctor.hom_ext
      (NatTrans.ext (funext fun m => key t (fun m c => τ.2 m c) (fun f => τ.1.naturality f) m))⟩
  · refine ⟨F.toFunctor.obj (𝟙_ C), ⟨RightModuleEndofunctor.isoMk
      (NatIso.ofComponents (fun m => Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) m ≪≫
        F.toFunctor.mapIso (λ_ m)) fun {m m'} f => ?_) fun m c => ?_⟩⟩
    · have h := μᵣ_naturality_right F.toFunctor (𝟙_ C) f
      change F.toFunctor.obj (𝟙_ C) ◁ f ≫ μᵣ F.toFunctor (𝟙_ C) m' ≫ F.toFunctor.map (λ_ m').hom =
        (μᵣ F.toFunctor (𝟙_ C) m ≫ F.toFunctor.map (λ_ m).hom) ≫ F.toFunctor.map f
      change F.toFunctor.obj (𝟙_ C) ◁ f ≫ μᵣ F.toFunctor (𝟙_ C) m' =
        μᵣ F.toFunctor (𝟙_ C) m ≫ F.toFunctor.map (𝟙_ C ◁ f) at h
      rw [reassoc_of% h, Category.assoc, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
        leftUnitor_naturality]
    · have h := μᵣ_associativity F.toFunctor (𝟙_ C) m c
      have hr := μᵣ_naturality_left F.toFunctor (λ_ m).hom c
      change μᵣ F.toFunctor (𝟙_ C) (m ⊗ c) ≫ F.toFunctor.map (α_ (𝟙_ C) m c).inv =
        (α_ (F.toFunctor.obj (𝟙_ C)) m c).inv ≫ μᵣ F.toFunctor (𝟙_ C) m ▷ c ≫
          μᵣ F.toFunctor (𝟙_ C ⊗ m) c at h
      change F.toFunctor.map (λ_ m).hom ▷ c ≫ μᵣ F.toFunctor m c =
        μᵣ F.toFunctor (𝟙_ C ⊗ m) c ≫ F.toFunctor.map ((λ_ m).hom ▷ c) at hr
      change (μᵣ F.toFunctor (𝟙_ C) m ≫ F.toFunctor.map (λ_ m).hom) ▷ c ≫ μᵣ F.toFunctor m c =
        (α_ (F.toFunctor.obj (𝟙_ C)) m c).hom ≫ μᵣ F.toFunctor (𝟙_ C) (m ⊗ c) ≫
          F.toFunctor.map (λ_ (m ⊗ c)).hom
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hr, leftUnitor_tensor_hom,
        F.toFunctor.map_comp, reassoc_of% h]
      simp

/-- A right module endofunctor of the regular module category is left multiplication by an
object. -/
theorem RightModuleEndofunctor.exists_iso_tensorLeft (F : RightModuleEndofunctor C C) :
    ∃ d : C, Nonempty (F.toFunctor ≅ tensorLeft d) := by
  let := regularBimoduleAction (C := C)
  have := isEquivalence_regular_leftMul (C := C)
  obtain ⟨d, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := BimoduleAction.leftMul C C C) F
  exact ⟨d, ⟨(RightModuleEndofunctor.forget C C).mapIso e.symm⟩⟩

/-- **The Drinfeld centre is a dual category.** The module endofunctors of `C`, acted on from both
sides by `(c, d) ⊙ₗ m = c ⊗ (m ⊗ d)`, form the Drinfeld centre of `C`. -/
theorem nonempty_drinfeldCenter_equiv_leftModuleEndofunctor (k : Type w) [Field k]
    [RigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    letI := TensorCat.BimoduleCategory.prodAction C C C
    Nonempty (TensorCat.DrinfeldCenter C ≌ LeftModuleEndofunctor (C × Cᴹᵒᵖ) C) :=
  have (X : C) : PreservesFiniteColimits (tensorLeft X) :=
    have : (tensorLeft X).IsLeftAdjoint := ⟨_, ⟨tensorLeftAdjunction (ᘁX) X⟩⟩
    inferInstance
  TensorCat.BimoduleCategory.nonempty_equivalence_leftModuleEndofunctor k C

end RegularModule

section TensorFunctors

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleAction C D M]

/-- The tensorator of `R : D ⥤ Fun_C(M, M)` at `(d, d')` is the inverse right associator:
`(m ⊙ d) ⊙ d' ⟶ m ⊙ (d ⊗ d')`. -/
theorem rightMul_μ_app (d d' : D) (m : M) :
    (Functor.LaxMonoidal.μ (BimoduleAction.rightMul C D M) d d').1.app m = (αᵣ m d d').inv :=
  rfl

/-- The tensorator of `L : Cᴹᵒᵖ ⥤ Fun(M, M)_D` at `(mop c, mop c')` is the inverse left
associator `c' ⊙ (c ⊙ m) ⟶ (c' ⊗ c) ⊙ m` (composition order `F ⊗ G = F ⋙ G`). -/
theorem leftMulMop_μ_app (c c' : C) (m : M) :
    (Functor.LaxMonoidal.μ (BimoduleAction.leftMulMop C D M) (MonoidalOpposite.mop c)
      (MonoidalOpposite.mop c')).1.app m = (αₗ c' c m).inv :=
  rfl

end TensorFunctors

namespace FusionBimodulePrep

section Plumbing

variable (k : Type w) [Field k]

/-- `Vec_k` is rigid: right duals are the linear duals, left duals come from the symmetry. -/
@[instance_reducible]
noncomputable def fgModuleCatRigid_prep : RigidCategory (FGModuleCat.{w} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The line `k` (the tensor unit) is a simple object of `Vec_k`. -/
theorem simple_tensorUnit_prep : Simple (𝟙_ (FGModuleCat.{w} k)) := by
  have : Simple ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).obj (𝟙_ _)) :=
    show Simple (ModuleCat.of k k) from inferInstance
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)) _

/-- A linear map between finite-dimensional spaces, as a morphism of `Vec_k`. -/
noncomputable abbrev linHom_prep {X Y : FGModuleCat.{w} k} (f : X →ₗ[k] Y) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

@[simp]
lemma linHom_prep_apply {X Y : FGModuleCat.{w} k} (f : X →ₗ[k] Y) (x : X) :
    (linHom_prep k f).hom.hom x = f x :=
  rfl

/-- The bicone exhibiting `X` as `k ^ dim X` through a basis. -/
noncomputable def basisBicone_prep (X : FGModuleCat.{w} k) :
    Bicone (fun _ : Fin (finrank k X) => 𝟙_ (FGModuleCat.{w} k)) where
  pt := X
  π i := linHom_prep k ((Module.finBasis k X).coord i)
  ι i := linHom_prep k (LinearMap.toSpanSingleton k X (Module.finBasis k X i))
  ι_π i j := by
    split_ifs with h
    · subst h
      ext
      simp
    · ext
      simp [h]

/-- Every object of `Vec_k` is a finite biproduct of copies of `k`. -/
noncomputable def basisBiconeIsBilimit_prep (X : FGModuleCat.{w} k) :
    (basisBicone_prep k X).IsBilimit :=
  isBilimitOfTotal _ (by
    apply (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    ext x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Module.finBasis k X).sum_repr x)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- `− ⊗ V` is a left `C`-module endofunctor of `C`, lineator `c ⊗ (m ⊗ V) ≅ (c ⊗ m) ⊗ V`. -/
@[instance_reducible]
def tensorRightLeftLinear_prep (V : C) : (tensorRight V).LeftLinear C where
  μₗ c m := (α_ c m V).inv
  δₗ c m := (α_ c m V).hom
  μₗ_comp_δₗ c m := (α_ c m V).inv_hom_id
  δₗ_comp_μₗ c m := (α_ c m V).hom_inv_id

/-- `V ⊗ −` is a right `C`-module endofunctor of `C`, lineator `(V ⊗ m) ⊗ c ≅ V ⊗ (m ⊗ c)`. -/
@[instance_reducible]
def tensorLeftRightLinear_prep (V : C) : (tensorLeft V).RightLinear C where
  μᵣ m c := (α_ V m c).hom
  δᵣ m c := (α_ V m c).inv
  μᵣ_comp_δᵣ m c := (α_ V m c).hom_inv_id
  δᵣ_comp_μᵣ m c := (α_ V m c).inv_hom_id

/-- The plane `ℚ²` as an object of `Vec_ℚ`. -/
abbrev ratPlane_prep : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

end Plumbing

end FusionBimodulePrep

section Witnesses

open FusionBimodulePrep

attribute [local instance] fgModuleCatRigid_prep

variable (k : Type w) [Field k]

/-- Witness: `Vec_k`, the finite-dimensional vector spaces over a field `k`, is a fusion category
(EGNO Example 4.1.2): one simple object `k`, every object a biproduct of copies of it, and
`End(k) = k`.
Catalogue: rt-def-multifusion-category. -/
theorem isFusionCategory_fgModuleCat_prepWitness : IsFusionCategory k (FGModuleCat.{w} k) where
  finiteDimensional_hom X Y := inferInstance
  exists_iso_biproduct_simple X :=
    ⟨finrank k X, fun _ => 𝟙_ _, fun _ => simple_tensorUnit_prep k,
      ⟨biproduct.uniqueUpToIso _ (basisBiconeIsBilimit_prep k X)⟩⟩
  exists_simple_representatives := by
    refine ⟨1, fun _ => 𝟙_ _, fun X hX => ⟨0, ?_⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra! H
      exact id_nonzero X (by ext y; simp [H y])
    let f : 𝟙_ (FGModuleCat.{w} k) ⟶ X := linHom_prep k (LinearMap.toSpanSingleton k X x)
    have : Mono f := (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mono_of_mono_map (by
      rw [ModuleCat.mono_iff_injective]
      exact smul_left_injective k hx)
    have : IsIso f := isIso_of_mono_of_nonzero (fun h => hx (by
      have h1 := congrArg (fun g => g.hom.hom (1 : k)) h
      exact (one_smul k x).symm.trans (h1.trans rfl)))
    exact ⟨(asIso f).symm⟩
  finrank_end_tensorUnit := by
    let e : (𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k)) ≃ₗ[k] (k →ₗ[k] k) :=
      InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
    rw [e.finrank_eq, Module.finrank_linearMap_self]
    exact finrank_self k

/-- Witness: `Vec_ℚ`, finite-dimensional rational vector spaces, is a fusion category.
Catalogue: rt-def-multifusion-category. -/
theorem vecRatFusion_prepWitness : IsFusionCategory ℚ (FGModuleCat.{0} ℚ) :=
  isFusionCategory_fgModuleCat_prepWitness ℚ

/-- Witness: `Vec_ℚ`, finite-dimensional rational vector spaces, is a multifusion category.
Catalogue: rt-def-multifusion-category. -/
theorem vecRatMultifusion_prepWitness : IsMultifusionCategory ℚ (FGModuleCat.{0} ℚ) :=
  vecRatFusion_prepWitness.toIsMultifusionCategory

/-- Witness: the left `Vec_ℚ`-module endofunctor `− ⊗ ℚ²` of `Vec_ℚ` (an object of
`Fun_C(C, C) ≃ C`), lineator the inverse associator.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
def tensorRightEndo_prepWitness :
    MonoidalCategory.LeftModuleEndofunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  letI := tensorRightLeftLinear_prep ratPlane_prep
  ⟨tensorRight ratPlane_prep⟩

/-- Witness: the right `Vec_ℚ`-module endofunctor `ℚ² ⊗ −` of `Vec_ℚ` (an object of
`C*_C ≃ C`), lineator the associator.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
def tensorLeftEndo_prepWitness :
    MonoidalCategory.RightModuleEndofunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  letI := tensorLeftRightLinear_prep ratPlane_prep
  ⟨tensorLeft ratPlane_prep⟩

/-- The witness `− ⊗ ℚ²` of `Fun_C(C, C)` sends `m` to `m ⊗ ℚ²` (not the unit `𝟭`), with the
inverse associator as lineator. -/
theorem tensorRightEndo_prepWitness_obj_μₗ (c m : FGModuleCat.{0} ℚ) :
    tensorRightEndo_prepWitness.toFunctor.obj m = m ⊗ ratPlane_prep ∧
      μₗ tensorRightEndo_prepWitness.toFunctor c m = (α_ c m ratPlane_prep).inv := ⟨rfl, rfl⟩

/-- The witness `ℚ² ⊗ −` of `C*_C` sends `m` to `ℚ² ⊗ m`, with the associator as lineator. -/
theorem tensorLeftEndo_prepWitness_obj_μᵣ (m c : FGModuleCat.{0} ℚ) :
    tensorLeftEndo_prepWitness.toFunctor.obj m = ratPlane_prep ⊗ m ∧
      μᵣ tensorLeftEndo_prepWitness.toFunctor m c = (α_ ratPlane_prep m c).hom := ⟨rfl, rfl⟩

end Witnesses

section PrintedOrder

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]

/-- In `(RightModuleEndofunctor C M)ᴹᵒᵖ`, the `C*_M` of the source, the
tensor product is composition in the order the source forces: `mop F ⊗ mop G`
acts as `F ∘ G` (first `G`, then `F`).
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem RightModuleEndofunctor.mop_tensorObj_obj [MonoidalRightAction C M]
    (F G : RightModuleEndofunctor C M) (m : M) :
    (MonoidalOpposite.mop F ⊗ MonoidalOpposite.mop G).unmop.toFunctor.obj m =
      F.toFunctor.obj (G.toFunctor.obj m) := rfl

/-- Left multiplication `L(c) = (c ⊙ₗ -)` into `Fun(M, M)_D` takes `c ⊗ c'` to `L(c') ⊗ L(c)`:
`L(c) ⊗ L(c') ≅ L(c' ⊗ c)`, the tensorator of `leftMulMop` at `(mop c, mop c')`. As
composites the same iso reads `L(c') ∘ L(c) ≅ L(c' ⊗ c)`.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem leftMul_tensorObj_iso [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] (c c' : C) :
    Nonempty ((BimoduleAction.leftMul C D M).obj c ⊗ (BimoduleAction.leftMul C D M).obj c' ≅
      (BimoduleAction.leftMul C D M).obj (c' ⊗ c)) :=
  ⟨Functor.Monoidal.μIso (BimoduleAction.leftMulMop C D M) (MonoidalOpposite.mop c)
    (MonoidalOpposite.mop c')⟩

end PrintedOrder

section MultifusionLink

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Recognition: finite-dimensional morphism spaces, every object the point of a biproduct
bicone over finitely many simple objects, and a finite list of simple objects that contains a
copy of every simple object make a multifusion category. -/
theorem IsMultifusionCategory.of_exists_bicone (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hss : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hsimp : ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧
      ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : IsMultifusionCategory k C where
  finiteDimensional_hom := hfin
  exists_iso_biproduct_simple X := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss X
    exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
  exists_simple_representatives := by
    obtain ⟨n, S, -, hS⟩ := hsimp
    exact ⟨n, S, hS⟩

/-- Link with `TensorCat.IsMultifusion`: for an abelian linear rigid monoidal category with
bilinear tensor product the two notions agree. So a multifusion category in the sense of this
file is a multitensor category, in particular every object has finite length, that is
semisimple, has enough projectives and has finitely many simple objects. -/
theorem isMultifusionCategory_iff_isMultifusion :
    IsMultifusionCategory k C ↔ TensorCat.IsMultifusion k C := by
  constructor
  · intro h
    obtain ⟨m, R, hR⟩ := h.exists_simple_representatives
    exact SemisimpleAbelian.isMultifusion_of_schur k (fun X : C => Simple X)
      (fun {S T} hS hT t ht => isIso_of_hom_simple ht)
      (fun S T _ _ => h.finiteDimensional_hom S T)
      (fun X => by
        obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple X
        exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e⟩⟩)
      R (fun A hA => Or.inr (hR A hA)) ⟨inferInstance⟩ inferInstance inferInstance
  · intro h
    exact IsMultifusionCategory.of_exists_bicone
      (fun X Y => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y)
      (fun X => TensorCat.exists_bicone_simple k X) h.finite_simples

/-- The condition on the unit object of a fusion category says that the scalars are all the
endomorphisms of the unit object, each exactly once: `k → End (𝟙_ C)`, `a ↦ a • 𝟙`, is a
bijection. -/
theorem isFusionCategory_iff_bijective_algebraMap :
    IsFusionCategory k C ↔
      IsMultifusionCategory k C ∧ Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  constructor
  · intro h
    refine ⟨h.toIsMultifusionCategory, ?_⟩
    have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h0 =>
      IsFusionCategory.not_isZero_tensorUnit (k := k) ((IsZero.iff_id_eq_zero _).2 h0)
    constructor
    · intro a b hab
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
      exact smul_left_injective k hne hab
    · intro f
      obtain ⟨a, ha⟩ := IsFusionCategory.exists_smul_id_tensorUnit (k := k) f
      exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩
  · rintro ⟨h, hbij⟩
    refine { h with finrank_end_tensorUnit := ?_ }
    have e : k ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
      LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) hbij
    rw [← e.finrank_eq, Module.finrank_self]

/-- Link with `TensorCat.IsFusion`: for an abelian linear rigid monoidal category with
bilinear tensor product the two notions of a fusion category agree. -/
theorem isFusionCategory_iff_isFusion : IsFusionCategory k C ↔ TensorCat.IsFusion k C := by
  rw [isFusionCategory_iff_bijective_algebraMap, isMultifusionCategory_iff_isMultifusion]
  exact ⟨fun ⟨h, hu⟩ => { h with unit_end := hu }, fun h => ⟨h.toIsMultifusion, h.unit_end⟩⟩

/-- A multifusion category is the same as a multitensor category that is finite (locally
finite, with enough projectives and finitely many simple objects) and semisimple. -/
theorem isMultifusionCategory_iff_isMultitensor_and_isFiniteAbelian_and_isSemisimple :
    IsMultifusionCategory k C ↔
      TensorCat.IsMultitensor k C ∧ TensorCat.IsFiniteAbelian k C ∧
        TensorCat.IsSemisimple C := by
  rw [isMultifusionCategory_iff_isMultifusion]
  exact ⟨fun h => ⟨h.toIsMultitensor, h.toIsFiniteAbelian, h.toIsSemisimple⟩,
    fun ⟨h₁, h₂, h₃⟩ => { h₁, h₂, h₃ with }⟩

/-- A fusion category is the same as a tensor category that is finite and semisimple. -/
theorem isFusionCategory_iff_isTensor_and_isFiniteAbelian_and_isSemisimple :
    IsFusionCategory k C ↔
      TensorCat.IsTensor k C ∧ TensorCat.IsFiniteAbelian k C ∧ TensorCat.IsSemisimple C := by
  rw [isFusionCategory_iff_isFusion]
  exact ⟨fun h => ⟨h.toIsTensor, h.toIsFiniteAbelian, h.toIsSemisimple⟩,
    fun ⟨h₁, h₂, h₃⟩ => { h₁, h₂, h₃ with }⟩

end MultifusionLink

section MultifusionExamples

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.functorCategory_monoidalPreadditive TensorCat.functorCategory_monoidalLinear

/-- Example of a multifusion category that is not a fusion category: the direct sum
`Vec ⊕ Vec` of two copies of the category of finite-dimensional vector spaces, taken as the
category of pairs of vector spaces with the componentwise tensor product. Its unit object
`(k, k)` is the sum of the two simple objects `(k, 0)` and `(0, k)`. -/
theorem isMultifusionCategory_pair (k : Type) [Field k] :
    IsMultifusionCategory k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) :=
  IsMultifusionCategory.of_exists_bicone TensorCat.pairFGModuleCat_finite_hom
    TensorCat.pairFGModuleCat_exists_bicone_simple TensorCat.pairFGModuleCat_finite_simples

/-- Non-example: `Vec ⊕ Vec` is not a fusion category. The endomorphisms of its unit object
`(k, k)` are the pairs of scalars, and `(1, 0)` is not a scalar. -/
theorem not_isFusionCategory_pair (k : Type) [Field k] :
    ¬ IsFusionCategory k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) := fun h =>
  TensorCat.pairFGModuleCat_unit_end_not_surjective
    (isFusionCategory_iff_bijective_algebraMap.1 h).2.2

/-- Example: the finite-dimensional representations of the group of order two over a field in
which `2 ≠ 0` are a fusion category, with two simple objects: the trivial line and the sign
line. -/
theorem isFusionCategory_fdRep_intUnits (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsFusionCategory k (FDRep k ℤˣ) :=
  isFusionCategory_iff_bijective_algebraMap.2
    ⟨IsMultifusionCategory.of_exists_bicone (fun _ _ => inferInstance)
      (TensorCat.fdRep_exists_bicone_simple_of_mul_self (fun g => Int.units_mul_self g) h2)
      (TensorCat.fdRep_intUnits_finite_simples k), TensorCat.fdRep_unit_end_bijective k ℤˣ⟩

/-- Non-example: over a field of characteristic two the finite-dimensional representations of
the group of order two are not a multifusion category. They are not semisimple: the regular
representation is not a direct sum of simple objects. All other clauses hold. -/
theorem not_isMultifusionCategory_fdRep_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ¬ IsMultifusionCategory k (FDRep k (Multiplicative (ZMod 2))) := fun h =>
  TensorCat.swapPlane_not_exists_bicone_simple (k := k)
    ((h.exists_iso_biproduct_simple (TensorCat.swapPlane k)).elim fun n hn =>
      hn.elim fun S hS => ⟨n, S, biproduct.bicone S, hS.1, ⟨biproduct.isBilimit S⟩, hS.2⟩)

/-- Non-example: the finite-dimensional rational representations of the group of sequences of
signs are not a multifusion category. They are semisimple with finite-dimensional morphism
spaces, but the lines on which a sequence acts by its `n`-th sign are infinitely many pairwise
non-isomorphic simple objects. -/
theorem not_isMultifusionCategory_fdRep_signs :
    ¬ IsMultifusionCategory ℚ (FDRep ℚ (ℕ → ℤˣ)) :=
  IsMultifusionCategory.not_of_infinite_simples (TensorCat.signLine ℚ)
    (TensorCat.signLine_simple ℚ) fun _ _ ⟨e⟩ => TensorCat.eq_of_signLine_iso ℚ two_ne_zero e

end MultifusionExamples

section MultifusionFreedTeleman

variable {k : Type w} [Field k] {C : Type u₁} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- An abelian linear rigid monoidal category with finite underlying abelian category and bilinear
tensor product, as a finite tensor category in the sense of `TensorCat.FinTensorCat`. -/
def finTensorCatOfIsFiniteAbelian (hfin : TensorCat.IsFiniteAbelian k C) :
    TensorCat.FinTensorCat.{w, w, u₁} k where
  carrier := C
  isFiniteAbelian := hfin
  tensor_bilinear := TensorCat.isRightExactBilinear_curriedTensor_of_rigid k C ⟨inferInstance⟩
  rigid := ⟨inferInstance⟩

/-- Link with `HigherFusion.IsFusionCat`, the fusion categories of Freed and Teleman, whose unit
object may be a sum of simple objects: a fusion category here is one of theirs in which the
endomorphisms of the unit object are exactly the scalars. -/
theorem isFusionCategory_iff_isFusionCat (hfin : TensorCat.IsFiniteAbelian k C) :
    IsFusionCategory k C ↔ HigherFusion.IsFusionCat (finTensorCatOfIsFiniteAbelian hfin) ∧
      Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  rw [isFusionCategory_iff_bijective_algebraMap]
  exact ⟨fun ⟨h, hb⟩ => ⟨⟨(show TensorCat.IsMultifusion k C from isMultifusionCategory_iff_isMultifusion.1 h), fun hz =>
      one_ne_zero (hb.1 ((show IsZero (𝟙_ C) from hz).eq_of_src _ _))⟩, hb⟩,
    fun ⟨h, hb⟩ => ⟨isMultifusionCategory_iff_isMultifusion.2
      (show TensorCat.IsMultifusion k C from h.1), hb⟩⟩

end MultifusionFreedTeleman

section MultifusionFreedTelemanExample

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.functorCategory_monoidalPreadditive TensorCat.functorCategory_monoidalLinear

/-- The two notions differ: `Vec ⊕ Vec`, which is not a fusion category, is one in the sense of
Freed and Teleman. -/
theorem isFusionCat_pair_and_not_isFusionCategory (k : Type) [Field k] :
    ∃ hfin : TensorCat.IsFiniteAbelian k (Discrete WalkingPair ⥤ FGModuleCat.{0} k),
      HigherFusion.IsFusionCat (finTensorCatOfIsFiniteAbelian hfin) ∧
        ¬ IsFusionCategory k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) := by
  haveI h := isMultifusionCategory_iff_isMultifusion.1 (isMultifusionCategory_pair k)
  exact ⟨inferInstance, ⟨h, fun hz => TensorCat.pairFGModuleCat_unit_end_not_surjective fun f =>
    ⟨0, (show IsZero (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) from hz).eq_of_src _ _⟩⟩,
    not_isFusionCategory_pair k⟩

end MultifusionFreedTelemanExample

section MultifusionExtension

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.fgModuleCat_monoidalLinear_of_algebra

/-- Example over a field that is not algebraically closed: finite-dimensional complex vector
spaces are a multifusion category over the real numbers. -/
theorem isMultifusionCategory_real_complex : IsMultifusionCategory ℝ (FGModuleCat.{0} ℂ) :=
  IsMultifusionCategory.of_exists_bicone
    (fun V W => haveI := TensorCat.finite_real_complex
      TensorCat.fgModuleCat_finite_hom_of_finite ℝ ℂ V W)
    TensorCat.fgModuleCat_exists_bicone_simple TensorCat.fgModuleCat_finite_simples

/-- Non-example: over the real numbers the category of finite-dimensional complex vector
spaces is not a fusion category, although its unit object is simple: the endomorphisms of the
unit object are the complex numbers, of dimension two over the real numbers. -/
theorem not_isFusionCategory_real_complex : ¬ IsFusionCategory ℝ (FGModuleCat.{0} ℂ) :=
  fun h => TensorCat.not_surjective_algebraMap_real_complex
    ((TensorCat.fgModuleCat_unit_end_bijective_iff ℝ ℂ).1
      (isFusionCategory_iff_bijective_algebraMap.1 h).2).2

/-- Non-example: over the rational numbers the category of finite-dimensional real vector
spaces is not a multifusion category. It is semisimple with one simple object, but the
endomorphisms of the line are the real numbers, which are not finite-dimensional over the
rational numbers. -/
theorem not_isMultifusionCategory_rat_real : ¬ IsMultifusionCategory ℚ (FGModuleCat.{0} ℝ) :=
  fun h => TensorCat.fgModuleCat_not_finite_end ℚ ℝ TensorCat.not_finite_rat_real
    (h.finiteDimensional_hom _ _)

end MultifusionExtension

section MultifusionZero

/-- Boundary case: the zero category, with one object and one morphism, is a multifusion
category over every field. It has no simple object, and its unit object is a zero object. -/
theorem isMultifusionCategory_zeroCat (k : Type) [Field k] :
    IsMultifusionCategory k TensorCat.ZeroCat.{0, 0} :=
  isMultifusionCategory_iff_isMultifusion.2 (TensorCat.ZeroCat.isMultifusion k)

/-- Non-example: the zero category is not a fusion category. The endomorphisms of its unit
object are zero, of dimension zero and not one. -/
theorem not_isFusionCategory_zeroCat (k : Type) [Field k] :
    ¬ IsFusionCategory k TensorCat.ZeroCat.{0, 0} := fun _ =>
  IsFusionCategory.not_isZero_tensorUnit (k := k) (TensorCat.ZeroCat.isZero _)

end MultifusionZero

section InternalHomValues

/-- In the regular module category of a right rigid monoidal category the functor
`X ↦ X ⊙ₗ m = X ⊗ m` is a left adjoint: `Y ↦ Y ⊗ mᘁ` is right adjoint to it. -/
theorem actionRight_isLeftAdjoint_of_rightRigid {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] (m : C) :
    (MonoidalLeftAction.actionRight C m).IsLeftAdjoint :=
  ⟨_, ⟨tensorRightAdjunction m mᘁ⟩⟩

attribute [local instance] actionRight_isLeftAdjoint_of_rightRigid

section Fusion

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The source's regime, a fusion category acting on itself: every internal Hom `Hom(m, n)` is
defined, and it is `n ⊗ mᘁ`. -/
theorem nonempty_internalHom_iso_of_isFusionCategory [IsFusionCategory k C] (m n : C) :
    Nonempty (MonoidalLeftAction.internalHom m n ≅ n ⊗ mᘁ) :=
  nonempty_internalHom_regular_iso m n

/-- The source's regime, a fusion category `C` acting on a linear category `M` with finite
colimits and finite-dimensional morphism spaces, as a finite semisimple module category is: if
`X ↦ X ⊙ₗ m` is additive, linear and right exact, then it has a right adjoint, so the internal
Homs `Hom(m, n)` are defined for all `n`, with `Hom_C(X, Hom(m, n)) ≃ Hom_M(X ⊙ₗ m, n)`. -/
theorem exists_internalHom_homEquiv_of_isFusionCategory [IsFusionCategory k C] {M : Type u₂}
    [Category.{v₁} M] [Preadditive M] [Linear k M] [HasFiniteColimits M] [MonoidalLeftAction C M]
    (hM : ∀ X Y : M, Module.Finite k (X ⟶ Y)) (m : M)
    [(MonoidalLeftAction.actionRight C m).Additive]
    [(MonoidalLeftAction.actionRight C m).Linear k]
    [PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)] :
    ∃ _ : (MonoidalLeftAction.actionRight C m).IsLeftAdjoint, ∀ (n : M) (X : C),
      Nonempty ((X ⟶ MonoidalLeftAction.internalHom m n) ≃ (X ⊙ₗ m ⟶ n)) := by
  have hC : TensorCat.IsFiniteAbelian k C :=
    (isFusionCategory_iff_isTensor_and_isFiniteAbelian_and_isSemisimple.1 ‹_›).2.1
  have h := TensorCat.IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits (k := k)
    (MonoidalLeftAction.actionRight C m) hM
  exact ⟨h, fun n X => internalHom_homEquiv m n X⟩

end Fusion

section Vect

variable {K : Type w} [Field K]

/-- Value: for finite-dimensional vector spaces `V`, `W` over a field, acting on themselves, the
internal Hom `Hom(V, W)` has dimension `dim W · dim V`: it is `W ⊗ V*`. -/
theorem finrank_internalHom_fgModuleCat (V W : FGModuleCat.{w} K) :
    finrank K (MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K) V W) =
      finrank K W * finrank K V := by
  obtain ⟨e⟩ := nonempty_internalHom_regular_iso V W
  rw [(FGModuleCat.isoToLinearEquiv e).finrank_eq]
  change finrank K (TensorProduct K W (Module.Dual K V)) = _
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

/-- Value: `Hom(K², K³)` has dimension `6`. -/
theorem finrank_internalHom_two_three :
    finrank K (MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K)
      (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 3 → K))) = 6 := by
  rw [finrank_internalHom_fgModuleCat]
  change finrank K (Fin 3 → K) * finrank K (Fin 2 → K) = 6
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- The internal Hom depends on its second argument: `Hom(K², K³)`, of dimension `6`, is not
isomorphic to `Hom(K², K²)`, of dimension `4`. -/
theorem not_nonempty_internalHom_two_three_iso_two_two :
    ¬ Nonempty (MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K)
        (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 3 → K)) ≅
      MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K)
        (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 2 → K))) := by
  rintro ⟨e⟩
  have h := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  rw [finrank_internalHom_two_three, finrank_internalHom_fgModuleCat] at h
  change 6 = finrank K (Fin 2 → K) * finrank K (Fin 2 → K) at h
  rw [Module.finrank_fin_fun] at h
  omega

/-- The internal Hom depends on its first argument: `Hom(K², K³)`, of dimension `6`, is not
isomorphic to `Hom(K¹, K³)`, of dimension `3`. -/
theorem not_nonempty_internalHom_two_three_iso_one_three :
    ¬ Nonempty (MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K)
        (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 3 → K)) ≅
      MonoidalLeftAction.internalHom (C := FGModuleCat.{w} K)
        (FGModuleCat.of K (Fin 1 → K)) (FGModuleCat.of K (Fin 3 → K))) := by
  rintro ⟨e⟩
  have h := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  rw [finrank_internalHom_two_three, finrank_internalHom_fgModuleCat] at h
  change 6 = finrank K (Fin 3 → K) * finrank K (Fin 1 → K) at h
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

end Vect

section Group

variable {G : Type w} [Group G]

/-- In the discrete monoidal category of a group, `g⁻¹` is a right dual of `g`: the
coevaluation `𝟙 ⟶ g ⊗ g⁻¹` and the evaluation `g⁻¹ ⊗ g ⟶ 𝟙` are the identities
`1 = g * g⁻¹` and `g⁻¹ * g = 1`. -/
@[instance_reducible]
def discreteExactPairingInv (X : Discrete G) : ExactPairing X (⟨X.as⁻¹⟩ : Discrete G) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- The discrete monoidal category of a group is right rigid, with `gᘁ = g⁻¹`. -/
@[instance_reducible]
def discreteRightRigid : RightRigidCategory (Discrete G) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩, exact := discreteExactPairingInv X }

attribute [local instance] discreteRightRigid

/-- Value: in the discrete monoidal category of a group, acting on itself, the internal Hom is
`Hom(m, n) = n * m⁻¹`, the solution `h` of `h * m = n`. -/
theorem internalHom_discrete_as (m n : Discrete G) :
    (MonoidalLeftAction.internalHom (C := Discrete G) m n).as = n.as * m.as⁻¹ := by
  obtain ⟨e⟩ := nonempty_internalHom_regular_iso m n
  have h : (MonoidalLeftAction.internalHom (C := Discrete G) m n).as = (n ⊗ mᘁ).as :=
    Discrete.eq_of_hom e.hom
  exact h

/-- Value in the permutations of three letters: for `m` the three-cycle `(0 1)(1 2)` and `n` the
transposition `(0 1)` the internal Hom is `n * m⁻¹`, which differs from `n * m`, the value without
the dual, and from `m⁻¹ * n`, the value with the sides exchanged. -/
theorem internalHom_perm :
    (MonoidalLeftAction.internalHom (C := Discrete (Equiv.Perm (Fin 3)))
        (M := Discrete (Equiv.Perm (Fin 3))) ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩
        ⟨Equiv.swap 0 1⟩).as = Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ ∧
      (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ≠
        Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ∧
      (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ≠
        (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ * Equiv.swap 0 1 :=
  ⟨internalHom_discrete_as _ _, by decide, by decide⟩

end Group

section Monoid

/-- Outside the source's regime there may be no internal Hom: in the monoid of natural numbers
acting on itself no `h` has `h + 1 = 0`, so `Hom(1, 0)` does not exist. -/
theorem isEmpty_internalHom_nat :
    IsEmpty (TensorCat.InternalHom (Discrete (Multiplicative ℕ))
      (Discrete.mk (Multiplicative.ofAdd 1)) (Discrete.mk (Multiplicative.ofAdd 0))) := by
  refine ⟨fun H => ?_⟩
  have e := congrArg Multiplicative.toAdd (Discrete.eq_of_hom ((H.homEquiv H.obj).symm (𝟙 H.obj)))
  change H.obj.as.toAdd + 1 = 0 at e
  omega

/-- Where no internal Hom exists the value is the stated default, the unit object. -/
theorem internalHom_nat :
    MonoidalLeftAction.internalHom (C := Discrete (Multiplicative ℕ))
      (Discrete.mk (Multiplicative.ofAdd 1)) (Discrete.mk (Multiplicative.ofAdd 0)) =
        𝟙_ (Discrete (Multiplicative ℕ)) :=
  dif_neg fun h => isEmpty_internalHom_nat.false h.some

/-- So `X ↦ X + 1` is not a left adjoint there. -/
theorem not_isLeftAdjoint_actionRight_nat :
    ¬ (MonoidalLeftAction.actionRight (Discrete (Multiplicative ℕ))
      (Discrete.mk (Multiplicative.ofAdd 1))).IsLeftAdjoint := fun _ =>
  isEmpty_internalHom_nat.false
    (nonempty_internalHom_of_isLeftAdjoint (Discrete.mk (Multiplicative.ofAdd 1))
      (Discrete.mk (Multiplicative.ofAdd 0))).some

end Monoid

end InternalHomValues

end CategoryTheory

namespace ComplementaryLemmas.RightModuleEndofunctors

open CategoryTheory MonoidalCategory CharacterFunctor

attribute [local instance] trivialRightAction

variable {G : Type u₁} [Group G] {k : Type w} [Field k]

/-- The identity functor of vector spaces as an object of the dual category of a group, by a
character. -/
def character (χ : G →* kˣ) : RightModuleEndofunctor (Discrete G) (ModuleCat.{w} k) :=
  letI := rightLinear χ
  ⟨𝟭 _⟩

/-- The tensor product of the dual category multiplies characters. -/
theorem nonempty_character_tensor_iso (χ χ' : G →* kˣ) :
    Nonempty (character χ ⊗ character χ' ≅ character (χ * χ')) := by
  refine ⟨RightModuleEndofunctor.isoMk (Iso.refl (𝟭 (ModuleCat.{w} k))) fun V g => ?_⟩
  change 𝟙 V ≫ (((χ * χ') g.as : k) • 𝟙 V) =
    (((χ' g.as : k) • 𝟙 V) ≫ ((χ g.as : k) • 𝟙 V)) ≫ 𝟙 V
  simp [smul_smul]

/-- Its unit is the trivial character. -/
theorem nonempty_tensorUnit_iso_character :
    Nonempty (𝟙_ (RightModuleEndofunctor (Discrete G) (ModuleCat.{w} k)) ≅
      character (1 : G →* kˣ)) := by
  refine ⟨RightModuleEndofunctor.isoMk (Iso.refl (𝟭 (ModuleCat.{w} k))) fun V g => ?_⟩
  change 𝟙 V ≫ (((1 : kˣ) : k) • 𝟙 V) = 𝟙 V ≫ 𝟙 V
  simp

/-- Different characters give objects that are not isomorphic, though the endofunctor is the same:
the dual category of a group that acts trivially on vector spaces knows its characters. -/
theorem nonempty_character_iso_iff (χ χ' : G →* kˣ) :
    Nonempty ((character χ : RightModuleEndofunctor (Discrete G) (ModuleCat.{w} k)) ≅
      character χ') ↔ χ = χ' := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  exact eq_of_comp_eq_id (t := e.hom.1.app (ModuleCat.of k k))
    (congrArg (fun α : character χ ⟶ character χ => α.1.app (ModuleCat.of k k)) e.hom_inv_id)
    fun g => e.hom.2 (ModuleCat.of k k) ⟨g⟩

end ComplementaryLemmas.RightModuleEndofunctors
