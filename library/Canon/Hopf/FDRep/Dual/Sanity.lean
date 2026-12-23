import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.RepresentationTheory.FDRep

/-!
# Tests for the duals of finite-dimensional representations of a Hopf algebra

The dual object is the dual space with the action through the antipode; the evaluation is
`φ ⊗ m ↦ φ m` on `M* ⊗ M`, and the coevaluation is the element of `M ⊗ M*` that corresponds to the
identity map of `M`. The examples are representations of Sweedler's four-dimensional Hopf
algebra, whose antipode is not an involution: there the evaluation in the other order,
`m ⊗ φ ↦ φ m` on `M ⊗ M*`, is not a morphism. On its sign character and on its two-dimensional
representation the evaluation and the coevaluation are computed on basis vectors, after the
action of `g` and of `x` on the dual. When the antipode is bijective, as it is for a
finite-dimensional Hopf algebra, the dual space with the action through the inverse of the
antipode is a dual on the other side, and the category is rigid. Over a group algebra the dual
is Mathlib's dual representation of the group, and the right dual of Mathlib's category
`FDRep k G`.

The action of the dual object is forced by the evaluation: it is the only action on the dual
space for which `φ ⊗ m ↦ φ m` is a morphism. The dual of a morphism is its transpose. The dual
on the other side is written out for an inverse of the antipode.

With the action forgotten, the evaluation and the coevaluation are those of Mathlib's rigid
category of finite-dimensional vector spaces. The dual of a tensor product is the tensor product
of the duals in the opposite order. The duals on the two sides undo each other; they are
isomorphic when the square of the antipode is the conjugation by a unit, as in Sweedler's
algebra, and they coincide when the antipode is an involution, as it is for commutative and for
cocommutative Hopf algebras.
-/

namespace Hopf

namespace FDRep

namespace DualSanity

universe u

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section Hopf

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]

/-- Value. The dual object is the dual space, on which an element acts through its antipode:
`(a • φ) m = φ (S a • m)`. -/
theorem rightDual_ρ_apply (M : FDRep k A) (a : A) (φ : Module.Dual k M.V) :
    (instRightRigidCategory.rightDual M).rightDual.ρ a φ = φ ∘ₗ M.ρ (antipode k a) :=
  rfl

/-- Value. The evaluation sends `φ ⊗ m` to `φ m`. -/
theorem evaluation_val_tmul (M : FDRep k A) (φ : Module.Dual k M.V) (m : M.V) :
    (instRightRigidCategory.rightDual M).exact.evaluation'.1 (φ ⊗ₜ[k] m) = φ m :=
  contractLeft_apply φ m

/-- Value. The coevaluation sends `1` to the element of `M ⊗ M*` that corresponds to the identity
map of `M`. -/
theorem tensorDualToEnd_coevaluation_val (M : FDRep k A) :
    LinearMap.tensorDualToEnd k M.V ((instRightRigidCategory.rightDual M).exact.coevaluation'.1 1) =
      LinearMap.id :=
  LinearMap.tensorDualToEnd_coevaluation

/-- Value. For every basis `b` of `M` the coevaluation sends `1` to `∑ bᵢ ⊗ bᵢ*`. -/
theorem coevaluation_val_one (M : FDRep k A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k M.V) :
    (instRightRigidCategory.rightDual M).exact.coevaluation'.1 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply LinearMap.tensorDualToEnd_injective (k := k) (V := M.V)
  rw [tensorDualToEnd_coevaluation_val]
  refine LinearMap.ext fun w => ?_
  rw [map_sum, LinearMap.sum_apply]
  simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
  exact (b.sum_repr w).symm

/-- Property. The dual object has the dimension of the object. -/
theorem finrank_rightDual (M : FDRep k A) :
    Module.finrank k (instRightRigidCategory.rightDual M).rightDual.V = Module.finrank k M.V :=
  Subspace.dual_finrank_eq

/-- Property. On the double dual an element acts on an evaluation functional through the square
of the antipode. -/
theorem rightDual_rightDual_ρ_eval (M : FDRep k A) (a : A) (m : M.V) :
    (instRightRigidCategory.rightDual (instRightRigidCategory.rightDual M).rightDual).rightDual.ρ a
        (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ (antipode k (antipode k a)) m) :=
  rfl

/-- Link with Mathlib. With the action forgotten, the evaluation is the evaluation of the dual
in Mathlib's rigid category of finite-dimensional vector spaces. -/
theorem evaluation_val_eq_fgModuleCat (M : FDRep k A) :
    (instRightRigidCategory.rightDual M).exact.evaluation'.1 =
      (ε_ (FGModuleCat.of k M.V) (FGModuleCat.of k M.V)ᘁ).hom.hom :=
  rfl

/-- Link with Mathlib. With the action forgotten, the coevaluation is the coevaluation of the
dual in Mathlib's rigid category of finite-dimensional vector spaces. -/
theorem coevaluation_val_eq_fgModuleCat (M : FDRep k A) :
    (instRightRigidCategory.rightDual M).exact.coevaluation'.1 =
      (η_ (FGModuleCat.of k M.V) (FGModuleCat.of k M.V)ᘁ).hom.hom :=
  rfl

/-- Property. Tensoring on the left with the dual of `M` is left adjoint to tensoring on the
left with `M`. -/
theorem nonempty_tensorLeft_rightDual_adjunction (M : FDRep k A) :
    Nonempty (tensorLeft (instRightRigidCategory.rightDual M).rightDual ⊣ tensorLeft M) :=
  ⟨@tensorLeftAdjunction _ _ _ M _ (instRightRigidCategory.rightDual M).exact⟩

/-- The linear isomorphism `N* ⊗ M* ≃ (M ⊗ N)*` that sends `ψ ⊗ φ` to the functional
`m ⊗ n ↦ φ m * ψ n`. -/
noncomputable def dualTensorEquiv (M N : FDRep k A) :
    Module.Dual k N.V ⊗[k] Module.Dual k M.V ≃ₗ[k] Module.Dual k (M.V ⊗[k] N.V) :=
  (TensorProduct.comm k _ _).trans (dualDistribEquiv k M.V N.V)

/-- The isomorphism `N* ⊗ M* ≃ (M ⊗ N)*` on pure tensors. -/
theorem dualTensorEquiv_tmul (M N : FDRep k A) (ψ : Module.Dual k N.V) (φ : Module.Dual k M.V)
    (m : M.V) (n : N.V) : dualTensorEquiv M N (ψ ⊗ₜ[k] φ) (m ⊗ₜ[k] n) = φ m * ψ n := by
  simp [dualTensorEquiv, dualDistribEquiv, dualDistribEquivOfBasis]

/-- The isomorphism `N* ⊗ M* ≃ (M ⊗ N)*` commutes with the actions, because the antipode
reverses the coproduct: `Δ (S a) = ∑ S a₂ ⊗ S a₁`. -/
theorem dualTensorEquiv_isRepHom (M N : FDRep k A) :
    IsRepHom (tensor (dual N) (dual M)).ρ (dual (tensor M N)).ρ
      (dualTensorEquiv M N).toLinearMap := by
  have key : ∀ t : A ⊗[k] A,
      (dualTensorEquiv M N).toLinearMap ∘ₗ extTensorRep (dualRep N.ρ) (dualRep M.ρ) t =
        Module.Dual.transpose (R := k) (extTensorRep M.ρ N.ρ
          (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A t))) ∘ₗ
          (dualTensorEquiv M N).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun m n => ?_
      simp [dualTensorEquiv_tmul, Module.Dual.transpose_apply]
    | add s t hs ht =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  change (dualTensorEquiv M N).toLinearMap ∘ₗ tensorRep (dualRep N.ρ) (dualRep M.ρ) a =
    dualRep (tensorRep M.ρ N.ρ) a ∘ₗ (dualTensorEquiv M N).toLinearMap
  rw [tensorRep_eq_extTensorRep, key, ← Hopf.comul_antipode]
  rfl

/-- Property. Taking duals reverses the order of a tensor product: the linear isomorphism
`N* ⊗ M* ≃ (M ⊗ N)*`, `ψ ⊗ φ ↦ (m ⊗ n ↦ φ m * ψ n)` (Mathlib's `TensorProduct.dualDistrib` after
the exchange of the two factors), is an isomorphism of representations from the tensor product
of the duals in the opposite order onto the dual of `M ⊗ N`. -/
theorem exists_iso_rightDual_tensor (M N : FDRep k A) :
    ∃ e : (instRightRigidCategory.rightDual N).rightDual ⊗
          (instRightRigidCategory.rightDual M).rightDual ≅
        (instRightRigidCategory.rightDual (M ⊗ N)).rightDual,
      ∀ (ψ : Module.Dual k N.V) (φ : Module.Dual k M.V),
        (e.hom.1 (ψ ⊗ₜ[k] φ) : Module.Dual k (M.V ⊗[k] N.V)) =
          TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ) :=
  ⟨isoOfLinearEquiv (dualTensorEquiv M N) (dualTensorEquiv_isRepHom M N), fun _ _ => rfl⟩

/-- Property. The action through the antipode is forced by the evaluation: an action `σ` of `A`
on the dual space of `M` for which `φ ⊗ m ↦ φ m` is a homomorphism from the tensor product of
`σ` with `M` to the trivial representation is the action of the dual object. -/
theorem eq_rightDual_ρ_of_isRepHom_contractLeft (M : FDRep k A)
    (σ : A →ₐ[k] Module.End k (Module.Dual k M.V))
    (h : IsRepHom (tensorRep σ M.ρ) (trivialRep k A) (contractLeft k M.V)) :
    σ = (instRightRigidCategory.rightDual M).rightDual.ρ := by
  -- the dual space with the action `σ`, and its evaluation
  let N : FDRep k A := { V := Module.Dual k M.V, ρ := σ }
  let e : N ⊗ M ⟶ 𝟙_ (FDRep k A) := ⟨contractLeft k M.V, h⟩
  -- the zigzag composite `N → N ⊗ M ⊗ M* → M*` is a morphism whose linear map is the identity
  let g : N ⟶ dual M := (ρ_ N).inv ≫ N ◁ η_ M (dual M) ≫ (α_ N M (dual M)).inv ≫
    e ▷ dual M ≫ (λ_ (dual M)).hom
  have hg : g.1 = LinearMap.id := by
    have key := contractLeft_assoc_coevaluation k M.V
    refine LinearMap.ext fun φ => ?_
    have h1 := LinearMap.congr_fun key (φ ⊗ₜ[k] (1 : k))
    refine (congrArg (TensorProduct.lid k (Module.Dual k M.V)) h1).trans ?_
    simp
  have h2 : IsRepHom σ (dualRep M.ρ) g.1 := g.2
  rw [hg] at h2
  exact AlgHom.ext fun a => (LinearMap.id_comp _).symm.trans ((h2 a).trans (LinearMap.comp_id _))

/-- Property. The dual of a morphism `f : M ⟶ N` (its mate under the duality) is the transpose
of `f`: it sends a functional `φ` on `N` to `φ ∘ f`. -/
theorem rightAdjointMate_val_apply {M N : FDRep k A} (f : M ⟶ N) (φ : Module.Dual k N.V) :
    (@rightAdjointMate _ _ _ M N (instRightRigidCategory.rightDual M)
      (instRightRigidCategory.rightDual N) f).1 φ = φ ∘ₗ f.1 := by
  refine LinearMap.ext fun m => ?_
  exact congrArg (fun t : (dual N) ⊗ M ⟶ 𝟙_ (FDRep k A) => t.1 (φ ⊗ₜ[k] m))
    (@rightAdjointMate_comp_evaluation _ _ _ M N (instRightRigidCategory.rightDual M)
      (instRightRigidCategory.rightDual N) f)

end Hopf

section LeftDual

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]

/-- The dual space of a representation with the action through an inverse `T` of the antipode:
`(a • φ) m = φ (T a • m)`. -/
noncomputable abbrev leftDual {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) : FDRep k A where
  V := Module.Dual k M.V
  ρ := leftDualRep hT hT' M.ρ

/-- The dual space with the action through an inverse of the antipode is a left dual of `M` in
Mathlib's sense, with the evaluation `m ⊗ φ ↦ φ m` on `M ⊗ *M` and the coevaluation
`1 ↦ ∑ bᵢ* ⊗ bᵢ` into `*M ⊗ M`. -/
@[instance_reducible]
noncomputable def leftExactPairing {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) : ExactPairing (leftDual hT hT' M) M where
  coevaluation' := ⟨coevaluationFlip k M.V, isRepHom_coevaluationFlip hT hT' M.ρ⟩
  evaluation' := ⟨contractFlip k M.V, isRepHom_contractFlip hT hT' M.ρ⟩
  coevaluation_evaluation' := hom_ext contractFlip_assoc_coevaluationFlip
  evaluation_coevaluation' := hom_ext contractFlip_assoc_coevaluationFlip'

/-- Value. The dual on the other side, written out for an inverse `T` of the antipode: on the
dual space an element acts through `T`, `(a • φ) m = φ (T a • m)`, the evaluation is
`m ⊗ φ ↦ φ m` on `M ⊗ *M`, and the coevaluation sends `1` to `∑ bᵢ* ⊗ bᵢ` for every basis `b`
of `M`, the image under the flip of the coevaluation of the dual object of `M`. -/
theorem leftExactPairing_values {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) :
    (∀ (a : A) (φ : Module.Dual k M.V), (leftDual hT hT' M).ρ a φ = φ ∘ₗ M.ρ (T a)) ∧
      (∀ (m : M.V) (φ : Module.Dual k M.V),
        (leftExactPairing hT hT' M).evaluation'.1 (m ⊗ₜ[k] φ) = φ m) ∧
        (leftExactPairing hT hT' M).coevaluation'.1 1 =
            TensorProduct.comm k M.V (Module.Dual k M.V)
              ((instRightRigidCategory.rightDual M).exact.coevaluation'.1 1) ∧
          ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M.V),
            (leftExactPairing hT hT' M).coevaluation'.1 1 = ∑ i, b.coord i ⊗ₜ[k] b i := by
  refine ⟨fun a φ => rfl, fun m φ => rfl, rfl, fun {ι} _ _ b => ?_⟩
  change (TensorProduct.comm k M.V (Module.Dual k M.V)) (_root_.coevaluation k M.V 1) = _
  have h := coevaluation_val_one M b
  change _root_.coevaluation k M.V 1 = _ at h
  rw [h, map_sum]
  rfl

/-- A bijective antipode has a linear inverse. -/
theorem exists_inverse_antipode (hS : Function.Bijective (antipode k : A → A)) :
    ∃ T : A →ₗ[k] A, (∀ x, T (antipode k x) = x) ∧ ∀ x, antipode k (T x) = x :=
  ⟨(LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap,
    (LinearEquiv.ofBijective (antipode k) hS).symm_apply_apply,
    (LinearEquiv.ofBijective (antipode k) hS).apply_symm_apply⟩

/-- Property. When the antipode is bijective, every object `M` also has a dual on the other
side (a left dual in Mathlib's sense, which EGNO call the right dual): the dual space, on which
`S a` acts by the transpose of the action of `a` on `M`, that is, `a` acts through `S⁻¹ a`,
with the evaluation `m ⊗ φ ↦ φ m` on `M ⊗ *M`. -/
theorem exists_exactPairing_left (hS : Function.Bijective (antipode k : A → A)) (M : FDRep k A) :
    ∃ (N : FDRep k A) (p : ExactPairing N M) (e : N.V ≃ₗ[k] Module.Dual k M.V),
      (∀ (a : A) (n : N.V) (m : M.V), e (N.ρ (antipode k a) n) m = e n (M.ρ a m)) ∧
        ∀ (m : M.V) (n : N.V), p.evaluation'.1 (m ⊗ₜ[k] n) = e n m := by
  obtain ⟨T, hT, hT'⟩ := exists_inverse_antipode hS
  refine ⟨leftDual hT hT' M, leftExactPairing hT hT' M, LinearEquiv.refl k _, fun a n m => ?_,
    fun m n => rfl⟩
  change n (M.ρ (T (antipode k a)) m) = n (M.ρ a m)
  rw [hT]

/-- Property. When the antipode is bijective the category is rigid: the duals of
`instRightRigidCategory` are part of a rigid structure. -/
theorem exists_rigidCategory (hS : Function.Bijective (antipode k : A → A)) :
    ∃ R : RigidCategory (FDRep k A), R.toRightRigidCategory = instRightRigidCategory := by
  obtain ⟨T, hT, hT'⟩ := exists_inverse_antipode hS
  exact ⟨{ toRightRigidCategory := instRightRigidCategory
           leftDual := fun M =>
            { leftDual := leftDual hT hT' M, exact := leftExactPairing hT hT' M } }, rfl⟩

/-- Property. A finite-dimensional Hopf algebra has a bijective antipode, so its category of
finite-dimensional representations is rigid. -/
theorem exists_rigidCategory_of_finite [Module.Finite k A] :
    ∃ R : RigidCategory (FDRep k A), R.toRightRigidCategory = instRightRigidCategory :=
  exists_rigidCategory (antipode_bijective k A)

/-- Property. The dual on the other side undoes the dual: for an inverse `T` of the antipode,
the canonical map `m ↦ (φ ↦ φ m)` into the double dual space is an isomorphism of
representations from `M` onto the dual of the dual of `M` on the other side. -/
theorem exists_iso_rightDual_leftDual {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) :
    ∃ e : M ≅ (instRightRigidCategory.rightDual (leftDual hT hT' M)).rightDual,
      ∀ m : M.V, (e.hom.1 m : Module.Dual k (Module.Dual k M.V)) = Module.Dual.eval k M.V m := by
  refine ⟨isoOfLinearEquiv (Module.evalEquiv k M.V) fun a => ?_, fun _ => rfl⟩
  refine LinearMap.ext fun m => LinearMap.ext fun φ => ?_
  change φ (M.ρ a m) = φ (M.ρ (T (antipode k a)) m)
  rw [hT]

/-- Property. The dual undoes the dual on the other side: for an inverse `T` of the antipode,
the canonical map `m ↦ (φ ↦ φ m)` into the double dual space is an isomorphism of
representations from `M` onto the dual on the other side of the dual of `M`. -/
theorem exists_iso_leftDual_rightDual {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) :
    ∃ e : M ≅ leftDual hT hT' (instRightRigidCategory.rightDual M).rightDual,
      ∀ m : M.V, (e.hom.1 m : Module.Dual k (Module.Dual k M.V)) = Module.Dual.eval k M.V m := by
  refine ⟨isoOfLinearEquiv (Module.evalEquiv k M.V) fun a => ?_, fun _ => rfl⟩
  refine LinearMap.ext fun m => LinearMap.ext fun (φ : Module.Dual k M.V) => ?_
  change φ (M.ρ a m) = φ (M.ρ (antipode k (T a)) m)
  rw [hT']

/-- Property. Tensoring on the left with the dual of `M` on the other side is right adjoint to
tensoring on the left with `M`. -/
theorem nonempty_tensorLeft_leftDual_adjunction {T : A →ₗ[k] A}
    (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x) (M : FDRep k A) :
    Nonempty (tensorLeft M ⊣ tensorLeft (leftDual hT hT' M)) :=
  ⟨@tensorLeftAdjunction _ _ _ (leftDual hT hT' M) M (leftExactPairing hT hT' M)⟩

/-- Property. When the square of the antipode is the conjugation by a unit `u`, the duals on
the two sides are isomorphic: `φ ↦ φ ∘ ρ u` is an isomorphism of representations from the dual
of `M` onto the dual of `M` on the other side. -/
theorem exists_iso_rightDual_leftDual_of_conj {T : A →ₗ[k] A} (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (u : Aˣ)
    (hu : ∀ a : A, antipode k (antipode k a) = ↑u * a * ↑u⁻¹) (M : FDRep k A) :
    ∃ e : (instRightRigidCategory.rightDual M).rightDual ≅ leftDual hT hT' M,
      ∀ φ : Module.Dual k M.V, e.hom.1 φ = φ ∘ₗ M.ρ u := by
  have huT : ∀ a : A, antipode k a * u = u * T a := by
    intro a
    have h := hu (T a)
    rw [hT'] at h
    rw [h, mul_assoc, Units.inv_mul, mul_one]
  let E : Module.Dual k M.V ≃ₗ[k] Module.Dual k M.V :=
    LinearEquiv.ofLinearMap (Module.Dual.transpose (R := k) (M.ρ u))
      (Module.Dual.transpose (R := k) (M.ρ ↑u⁻¹))
      (by
        refine LinearMap.ext fun φ => LinearMap.ext fun m => ?_
        change φ (M.ρ ↑u⁻¹ (M.ρ ↑u m)) = φ m
        rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply])
      (by
        refine LinearMap.ext fun φ => LinearMap.ext fun m => ?_
        change φ (M.ρ ↑u (M.ρ ↑u⁻¹ m)) = φ m
        rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply])
  refine ⟨isoOfLinearEquiv E fun a => ?_, fun _ => rfl⟩
  refine LinearMap.ext fun (φ : Module.Dual k M.V) => LinearMap.ext fun m => ?_
  change φ (M.ρ (antipode k a) (M.ρ ↑u m)) = φ (M.ρ ↑u (M.ρ (T a) m))
  rw [← Module.End.mul_apply, ← map_mul, huT, map_mul, Module.End.mul_apply]

/-- Property. When the antipode is an involution, the dual of `M` is also a dual of `M` on the
other side, with the evaluation `m ⊗ φ ↦ φ m` on `M ⊗ M*`. -/
theorem exists_exactPairing_left_of_involutive (h : ∀ a : A, antipode k (antipode k a) = a)
    (M : FDRep k A) :
    ∃ p : ExactPairing (instRightRigidCategory.rightDual M).rightDual M,
      ∀ (m : M.V) (φ : Module.Dual k M.V), p.evaluation'.1 (m ⊗ₜ[k] φ) = φ m :=
  ⟨leftExactPairing (T := antipode k) h h M, fun _ _ => rfl⟩

/-- Example. Over a cocommutative Hopf algebra the dual is a dual on both sides. -/
theorem exists_exactPairing_left_of_cocomm [Coalgebra.IsCocomm k A] (M : FDRep k A) :
    ∃ p : ExactPairing (instRightRigidCategory.rightDual M).rightDual M,
      ∀ (m : M.V) (φ : Module.Dual k M.V), p.evaluation'.1 (m ⊗ₜ[k] φ) = φ m :=
  exists_exactPairing_left_of_involutive antipode_antipode_of_cocomm M

/-- Example. Over a commutative Hopf algebra the dual is a dual on both sides. -/
theorem exists_exactPairing_left_of_comm {B : Type u} [CommRing B] [HopfAlgebra k B]
    (M : FDRep k B) :
    ∃ p : ExactPairing (instRightRigidCategory.rightDual M).rightDual M,
      ∀ (m : M.V) (φ : Module.Dual k M.V), p.evaluation'.1 (m ⊗ₜ[k] φ) = φ m :=
  exists_exactPairing_left_of_involutive antipode_antipode_of_comm M

end LeftDual

section Sweedler

variable (k : Type u) [Field k]

/-- The two-dimensional representation of Sweedler's Hopf algebra: `g` acts by `diag(1, -1)` and
`x` sends the second basis vector to the first and kills the first. -/
abbrev plane : FDRep k (Sweedler k) where
  V := Fin 2 → k
  ρ := Sweedler.rep

/-- The sign character of Sweedler's Hopf algebra as a one-dimensional representation: `g` acts
by `-1` and `x` by `0`. -/
abbrev sign : FDRep k (Sweedler k) where
  V := k
  ρ := (Algebra.lmul k k).comp Sweedler.signChar

variable {k}

/-- Example. In the plane, `x` and `g * x` send the second basis vector to the first, and `g`
fixes the first. -/
theorem plane_ρ_single :
    (plane k).ρ Sweedler.x (Pi.single 1 1) = Pi.single 0 1 ∧
      (plane k).ρ Sweedler.gx (Pi.single 1 1) = Pi.single 0 1 ∧
        (plane k).ρ Sweedler.g (Pi.single 0 1) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change Sweedler.rep Sweedler.x (Pi.single 1 1) = Pi.single 0 1
    rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change Sweedler.rep Sweedler.gx (Pi.single 1 1) = Pi.single 0 1
    rw [Sweedler.rep_apply, Sweedler.repMatrix_apply]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Sweedler.gx]
  · change Sweedler.rep Sweedler.g (Pi.single 0 1) = Pi.single 0 1
    rw [Sweedler.rep_apply, Sweedler.repMatrix_g]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Example. The dual of the sign character is again the sign character: `g` acts by `-1`. -/
theorem sign_rightDual_ρ_g (φ : Module.Dual k k) :
    (instRightRigidCategory.rightDual (sign k)).rightDual.ρ Sweedler.g φ = -φ := by
  rw [rightDual_ρ_apply, Sweedler.antipode_g]
  refine LinearMap.ext fun c => ?_
  change φ (Sweedler.signChar (Sweedler.g : Sweedler k) * c) = (-φ) c
  simp

/-- Example. In Sweedler's algebra `S x = g * x`, so on the dual of the plane `x` sends a
functional `φ` to `φ` composed with the action of `g * x`. -/
theorem plane_rightDual_ρ_x (φ : Module.Dual k (Fin 2 → k)) :
    (instRightRigidCategory.rightDual (plane k)).rightDual.ρ Sweedler.x φ =
      φ ∘ₗ (plane k).ρ Sweedler.gx := by
  rw [rightDual_ρ_apply, Sweedler.antipode_x]

/-- Value. On the dual of the sign character `g` acts by `-1`: the evaluation of the sign
character on `(g • id) ⊗ 1` is `-1`. -/
theorem evaluation_sign_g_val :
    (instRightRigidCategory.rightDual (sign k)).exact.evaluation'.1
      ((instRightRigidCategory.rightDual (sign k)).rightDual.ρ Sweedler.g
        (LinearMap.id : Module.Dual k k) ⊗ₜ[k] (1 : k)) = -1 := by
  rw [evaluation_val_tmul, sign_rightDual_ρ_g]
  simp

/-- Value. In Sweedler's algebra `S x = g * x`, which sends the second basis vector of the plane
to the first: the evaluation of the plane on `(x • e₀*) ⊗ e₁` is `1`. -/
theorem evaluation_plane_x_val :
    (instRightRigidCategory.rightDual (plane k)).exact.evaluation'.1
      ((instRightRigidCategory.rightDual (plane k)).rightDual.ρ Sweedler.x
        (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) = 1 := by
  rw [evaluation_val_tmul, plane_rightDual_ρ_x, LinearMap.comp_apply, plane_ρ_single.2.1]
  simp

/-- Value. The coevaluation of the plane sends `1` to `e₀ ⊗ e₀* + e₁ ⊗ e₁*`. -/
theorem coevaluation_plane_val :
    (instRightRigidCategory.rightDual (plane k)).exact.coevaluation'.1 1 =
      (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) := by
  have hc : ∀ i : Fin 2, (Pi.basisFun k (Fin 2)).coord i = LinearMap.proj i := fun i =>
    LinearMap.ext fun v => by simp [Module.Basis.coord_apply]
  rw [coevaluation_val_one (plane k) (Pi.basisFun k (Fin 2)), Fin.sum_univ_two, hc, hc,
    Pi.basisFun_apply, Pi.basisFun_apply]

/-- Value. The coevaluation of the sign character sends `1` to `1 ⊗ id`. -/
theorem coevaluation_sign_val :
    (instRightRigidCategory.rightDual (sign k)).exact.coevaluation'.1 1 =
      (1 : k) ⊗ₜ[k] (LinearMap.id : Module.Dual k k) := by
  rw [coevaluation_val_one (sign k) (Module.Basis.singleton PUnit.{1} k)]
  simp only [Finset.univ_unique, Finset.sum_singleton, Module.Basis.singleton_apply]
  congr 1
  refine LinearMap.ext fun c => ?_
  simp [Module.Basis.coord_apply, Module.Basis.singleton_repr]

/-- Non-example. When `2 ≠ 0` in `k`, the evaluation in the other order, `v ⊗ φ ↦ φ v`, is not a
morphism from the tensor product of the plane with its dual to the unit object: the antipode of
Sweedler's algebra is not an involution, and the dual object is a dual on one side only. -/
theorem sweedler_contractRight_not_hom (h2 : (2 : k) ≠ 0) :
    ¬ ∃ F : plane k ⊗ (instRightRigidCategory.rightDual (plane k)).rightDual ⟶
        𝟙_ (FDRep k (Sweedler k)),
      F.1 = contractRight k (Fin 2 → k) := by
  rintro ⟨F, hF⟩
  have h := F.2.apply Sweedler.x
    ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)))
  rw [hF] at h
  have hx : (plane k ⊗ (instRightRigidCategory.rightDual (plane k)).rightDual).ρ Sweedler.x
      ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 2 → k))) =
      (plane k).ρ Sweedler.x (Pi.single 1 1) ⊗ₜ[k]
          ((LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∘ₗ (plane k).ρ Sweedler.g) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k]
          ((LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∘ₗ (plane k).ρ Sweedler.gx) := by
    change tensorRep (plane k).ρ (dualRep (plane k).ρ) Sweedler.x _ = _
    rw [tensorRep_apply, Sweedler.comul_x]
    simp [Module.endTensorEndAlgHom_apply]
  rw [hx, map_add, contractRight_apply, contractRight_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, plane_ρ_single.1, plane_ρ_single.2.1, plane_ρ_single.2.2] at h
  change (Pi.single (0 : Fin 2) (1 : k) : Fin 2 → k) 0 +
      (Pi.single (0 : Fin 2) (1 : k) : Fin 2 → k) 0 =
    Coalgebra.counit (R := k) (Sweedler.x : Sweedler k) * _ at h
  have h0 : Coalgebra.counit (R := k) (Sweedler.x : Sweedler k) = 0 := by
    simp [Sweedler.x]
  rw [h0, zero_mul, Pi.single_eq_same] at h
  exact h2 (by linear_combination h)

/-- Example. The antipode of Sweedler's algebra is not an involution, but its square is the
conjugation by `g`; so for every object `M` the map `φ ↦ φ ∘ ρ g` is an isomorphism from the
dual of `M` onto the dual of `M` on the other side. -/
theorem sweedler_exists_iso_rightDual_leftDual {T : Sweedler k →ₗ[k] Sweedler k}
    (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    (M : FDRep k (Sweedler k)) :
    ∃ e : (instRightRigidCategory.rightDual M).rightDual ≅ leftDual hT hT' M,
      ∀ φ : Module.Dual k M.V, e.hom.1 φ = φ ∘ₗ M.ρ Sweedler.g :=
  exists_iso_rightDual_leftDual_of_conj hT hT'
    ⟨Sweedler.g, Sweedler.g, Sweedler.g_mul_g, Sweedler.g_mul_g⟩
    (fun a => Sweedler.antipode_antipode a) M

end Sweedler

section Group

variable {k G : Type u} [Field k] [Group G] {V : Type u} [AddCommGroup V] [Module k V]
  [Module.Finite k V]

/-- Link with Mathlib. Over a group algebra `k[G]`, the dual of the object that a representation
`ρ` of `G` defines is the object of Mathlib's dual representation, on which `g` acts by the
transpose of `ρ g⁻¹`. -/
theorem rightDual_asAlgebraHom (ρ : Representation k G V) :
    (instRightRigidCategory.rightDual
      (⟨V, ρ.asAlgebraHom⟩ : FDRep k (MonoidAlgebra k G))).rightDual.ρ = ρ.dual.asAlgebraHom :=
  dualRep_asAlgebraHom ρ

/-- Link with Mathlib. For an object `X` of Mathlib's right rigid category `FDRep k G` of
finite-dimensional representations of a group, the dual of the object that `X` defines over the
group algebra `k[G]` is the object that Mathlib's right dual of `X` defines. -/
theorem rightDual_mathlib (X : _root_.FDRep k G) :
    (instRightRigidCategory.rightDual
        (⟨X, Representation.asAlgebraHom X.ρ⟩ : FDRep k (MonoidAlgebra k G))).rightDual =
      ⟨(Xᘁ : _root_.FDRep k G), Representation.asAlgebraHom (Xᘁ : _root_.FDRep k G).ρ⟩ := by
  -- in Mathlib's category of finite-dimensional vector spaces the mate is the transpose
  have mate : ∀ {U W : FGModuleCat k} (f : U ⟶ W) (φ : Module.Dual k W) (x : U),
      (show Module.Dual k U from
        (fᘁ : (Wᘁ : FGModuleCat k) ⟶ (Uᘁ : FGModuleCat k)).hom.hom φ) x = φ (f.hom.hom x) :=
    fun {U W} f φ x => congrArg
      (fun t : MonoidalCategory.tensorObj (Wᘁ : FGModuleCat k) U ⟶ 𝟙_ (FGModuleCat k) =>
        t.hom.hom (φ ⊗ₜ[k] x))
      (rightAdjointMate_comp_evaluation f)
  -- so Mathlib's right dual carries Mathlib's dual representation
  have key : (Xᘁ : _root_.FDRep k G).ρ = Representation.dual X.ρ := by
    ext g φ
    have h : (Xᘁ : _root_.FDRep k G).ρ g = ((Action.ρ X g⁻¹)ᘁ).hom.hom :=
      congrArg (fun t => t.hom.hom) (Action.rightDual_ρ X g)
    rw [h]
    exact LinearMap.ext fun x => mate _ φ x
  rw [key]
  exact congrArg (fun r => (⟨Module.Dual k X, r⟩ : FDRep k (MonoidAlgebra k G)))
    (rightDual_asAlgebraHom X.ρ)

end Group

end DualSanity

end FDRep

end Hopf
