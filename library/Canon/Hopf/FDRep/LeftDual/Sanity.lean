import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the left duals of finite-dimensional representations

The category is rigid: the right dual is the dual space acted on through the antipode, with
evaluation `φ ⊗ m ↦ φ m`; tensoring with the two duals gives the two adjoints of tensoring.
The left dual of `M` is the dual space on which an element acts through the inverse of the
antipode, so that `S a` acts as the transpose of `a`; the evaluation is `m ⊗ φ ↦ φ m` on
`M ⊗ ᘁM` and the coevaluation sends `1` to `∑ bᵢ* ⊗ bᵢ`. The evaluation forces the action, and
the dual of the left dual gives the object back; tensoring with the left dual is right adjoint to
tensoring with the object. When the square of the antipode is conjugation by a unit, as it is when
there is a universal R-matrix, the two duals are isomorphic; when it is the identity, as in a
commutative Hopf algebra, they agree; and for a group algebra, of a finite group or not, both are
the inverse transpose. Over the functions on a finite group they turn the degree `g` into `g⁻¹`, and
an element of a Lie algebra acts on them as minus its transpose. The representations of every
finite-dimensional Hopf algebra are a rigid category. In Sweedler's four-dimensional algebra, whose
antipode is not an involution, the action on the left dual differs from that on the right dual,
and the evaluation of the right dual in the other order is not a morphism.
-/

namespace Hopf.FDRep.LeftDualSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section General

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
  [hS : Fact (Function.Bijective (antipode k (A := A)))]

/-- Value. On the left dual the element `S a` acts as the transpose of the action of `a`. -/
theorem leftDual_ρ_antipode (M : FDRep k A) (a : A) (φ : Module.Dual k M.V) :
    (rigidCategory.leftDual M).leftDual.ρ (antipode k a) φ = φ ∘ₗ M.ρ a := by
  change φ ∘ₗ M.ρ ((antipodeEquiv (k := k) (A := A)).symm (antipode k a)) = _
  rw [show antipode k a = antipodeEquiv (k := k) a from rfl, LinearEquiv.symm_apply_apply]

/-- Value. An element acts through any left inverse `T` of the antipode. -/
theorem leftDual_ρ_apply {T : A → A} (hT : ∀ a, antipode k (T a) = a) (M : FDRep k A) (a : A)
    (φ : Module.Dual k M.V) :
    (rigidCategory.leftDual M).leftDual.ρ a φ = φ ∘ₗ M.ρ (T a) := by
  conv_lhs => rw [← hT a]
  exact leftDual_ρ_antipode M (T a) φ

/-- Value. The evaluation is `m ⊗ φ ↦ φ m`. -/
theorem evaluation_tmul (M : FDRep k A) (m : M.V) (φ : Module.Dual k M.V) :
    (rigidCategory.leftDual M).exact.evaluation'.1 (m ⊗ₜ[k] φ) = φ m :=
  contractFlip_tmul m φ

/-- Value. The coevaluation is `1 ↦ ∑ bᵢ* ⊗ bᵢ` for every basis `b`. -/
theorem coevaluation_one (M : FDRep k A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k M.V) :
    (rigidCategory.leftDual M).exact.coevaluation'.1 1 = ∑ i, b.coord i ⊗ₜ[k] b i := by
  change TensorProduct.comm k M.V (Module.Dual k M.V) (coevaluation k M.V 1) = _
  have h : coevaluation k M.V 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
    apply LinearMap.tensorDualToEnd_injective (k := k) (V := M.V)
    rw [LinearMap.tensorDualToEnd_coevaluation]
    refine LinearMap.ext fun w => ?_
    rw [map_sum, LinearMap.sum_apply]
    simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
    exact (b.sum_repr w).symm
  rw [h, map_sum]
  rfl

/-- Property. The left dual has the dimension of the object. -/
theorem finrank_leftDual (M : FDRep k A) :
    Module.finrank k (rigidCategory.leftDual M).leftDual.V = Module.finrank k M.V :=
  Subspace.dual_finrank_eq

/-- Property. The evaluation is a morphism: `∑ (a₂ φ) (a₁ m) = ε(a) φ m`. -/
theorem evaluation_equivariant (M : FDRep k A) (a : A) {ι : Type*} (s : Finset ι)
    (l r : ι → A) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = Coalgebra.comul (R := k) a)
    (m : M.V) (φ : Module.Dual k M.V) :
    ∑ i ∈ s, Module.Dual.eval k M.V (M.ρ (l i) m)
        ((rigidCategory.leftDual M).leftDual.ρ (r i) φ) =
      Coalgebra.counit (R := k) a * φ m := by
  have h := LinearMap.congr_fun ((rigidCategory.leftDual M).exact.evaluation'.2 a) (m ⊗ₜ[k] φ)
  change contractFlip k M.V (tensorRep M.ρ (rigidCategory.leftDual M).leftDual.ρ a (m ⊗ₜ φ)) =
    trivialRep k A a (contractFlip k M.V (m ⊗ₜ φ)) at h
  rw [contractFlip_tmul, trivialRep_apply, tensorRep_apply, ← hs] at h
  simp only [map_sum, LinearMap.sum_apply] at h
  refine Eq.trans ?_ h
  refine Eq.symm ((map_sum (contractFlip k M.V) _ s).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact contractFlip_tmul (M.ρ (l i) m) _

/-- Property. The dual of the left dual is the object: `m ↦ (φ ↦ φ m)` commutes with the
action, `S` after `S⁻¹`. -/
theorem dual_leftDual_ρ_eval (M : FDRep k A) (a : A) (m : M.V) :
    (dual (rigidCategory.leftDual M).leftDual).ρ a (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ a m) := by
  refine LinearMap.ext fun φ => ?_
  change Module.Dual.eval k M.V m ((rigidCategory.leftDual M).leftDual.ρ (antipode k a) φ) =
    Module.Dual.eval k M.V (M.ρ a m) φ
  exact congrArg (Module.Dual.eval k M.V m) (leftDual_ρ_antipode M a φ)

/-- Property. Tensoring on the left with the left dual is right adjoint to tensoring on the left
with the object. -/
theorem nonempty_adjunction (M : FDRep k A) :
    Nonempty (tensorLeft M ⊣ tensorLeft (rigidCategory.leftDual M).leftDual) :=
  ⟨@tensorLeftAdjunction _ _ _ _ M (rigidCategory.leftDual M).exact⟩

/-- Property. When the square of the antipode is conjugation by a unit `g`, the map `φ ↦ φ ∘ g`
is an isomorphism from the right dual to the left dual. -/
theorem exists_dual_equiv_leftDual (g : Aˣ)
    (hg : ∀ a : A, antipode k (antipode k a) = ↑g * a * ↑g⁻¹) (M : FDRep k A) :
    ∃ e : Module.Dual k M.V ≃ₗ[k] Module.Dual k M.V, (∀ φ, e φ = φ ∘ₗ M.ρ g) ∧
      ∀ a φ, e ((dual M).ρ a φ) = (rigidCategory.leftDual M).leftDual.ρ a (e φ) := by
  have hu : IsUnit (M.ρ g) := g.isUnit.map M.ρ
  refine ⟨(LinearEquiv.ofBijective (M.ρ g)
    ((Module.End.isUnit_iff _).1 hu)).dualMap, fun φ => rfl, fun a φ => ?_⟩
  obtain ⟨b, rfl⟩ := hS.out.2 a
  refine Eq.trans ?_ (leftDual_ρ_antipode M b _).symm
  change (φ ∘ₗ M.ρ (antipode k (antipode k b))) ∘ₗ M.ρ g = (φ ∘ₗ M.ρ g) ∘ₗ M.ρ b
  rw [hg, LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
  simp [mul_assoc]

/-- Value. The right duals of the rigid structure are the duals by the antipode, with the
evaluation `φ ⊗ m ↦ φ m`, and they act through `S`. -/
theorem rigidCategory_rightDual_values (M : FDRep k A) :
    (∀ (a : A) (φ : Module.Dual k M.V),
      (rigidCategory.rightDual M).rightDual.ρ a φ = φ ∘ₗ M.ρ (antipode k a)) ∧
      ∀ (φ : Module.Dual k M.V) (m : M.V),
        (rigidCategory.rightDual M).exact.evaluation'.1 (φ ⊗ₜ[k] m) = φ m :=
  ⟨fun _ _ => rfl, fun φ m => TensorProduct.lift.tmul φ m⟩

/-- Value. The left duals of the rigid structure act through the inverse of the antipode, with the
evaluation `m ⊗ φ ↦ φ m`. -/
theorem rigidCategory_leftDual_values (M : FDRep k A) :
    (∀ (a : A) (φ : Module.Dual k M.V),
      (rigidCategory.leftDual M).leftDual.ρ (antipode k a) φ = φ ∘ₗ M.ρ a) ∧
      ∀ (m : M.V) (φ : Module.Dual k M.V),
        (rigidCategory.leftDual M).exact.evaluation'.1 (m ⊗ₜ[k] φ) = φ m :=
  ⟨fun a φ => leftDual_ρ_antipode M a φ, fun m φ => evaluation_tmul M m φ⟩

/-- Property. Tensoring on the left has both adjoints, tensoring with the two duals: `M*` on the
left and `M°` on the right. -/
theorem nonempty_adjunctions (M : FDRep k A) :
    Nonempty (tensorLeft (rigidCategory.rightDual M).rightDual ⊣ tensorLeft M) ∧
      Nonempty (tensorLeft M ⊣ tensorLeft (rigidCategory.leftDual M).leftDual) :=
  ⟨⟨@tensorLeftAdjunction _ _ _ _ _ (rigidCategory.rightDual M).exact⟩,
    ⟨@tensorLeftAdjunction _ _ _ _ M (rigidCategory.leftDual M).exact⟩⟩

/-- Property. Each dual undoes the other: the left dual of the right dual is the object, by
`m ↦ (φ ↦ φ m)`. -/
theorem leftDual_rightDual_ρ_eval (M : FDRep k A) (a : A) (m : M.V) :
    (rigidCategory.leftDual (rigidCategory.rightDual M).rightDual).leftDual.ρ a
        (Module.Dual.eval k M.V m) = Module.Dual.eval k M.V (M.ρ a m) := by
  obtain ⟨b, rfl⟩ := hS.out.2 a
  exact ((rigidCategory_leftDual_values _).1 b _).trans
    (LinearMap.ext fun φ =>
      congrArg (fun f : Module.Dual k M.V => f m) ((rigidCategory_rightDual_values M).1 b φ))

/-- Value. The coevaluation of the dual by the antipode is `1 ↦ ∑ bᵢ ⊗ bᵢ*` for every basis `b`. -/
theorem rigidCategory_rightDual_coevaluation_one (M : FDRep k A) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k M.V) :
    (rigidCategory.rightDual M).exact.coevaluation'.1 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply (TensorProduct.comm k M.V (Module.Dual k M.V)).injective
  refine (coevaluation_one M b).trans ?_
  rw [map_sum]
  rfl

/-- Property. The evaluation forces the action on the left dual: an action `σ` of `A` on the dual
space of `M` for which `m ⊗ φ ↦ φ m` is a morphism to the unit is the action through `S⁻¹`. -/
theorem eq_leftDual_ρ_of_isRepHom_contractFlip (M : FDRep k A)
    (σ : A →ₐ[k] Module.End k (Module.Dual k M.V))
    (h : IsRepHom (tensorRep M.ρ σ) (trivialRep k A) (contractFlip k M.V)) :
    σ = (rigidCategory.leftDual M).leftDual.ρ := by
  -- the zigzag composite `N → M° ⊗ M ⊗ N → M°` is a morphism whose linear map is the identity
  let N : FDRep k A := { V := Module.Dual k M.V, ρ := σ }
  let e : M ⊗ N ⟶ 𝟙_ (FDRep k A) := ⟨contractFlip k M.V, h⟩
  let L := (rigidCategory.leftDual M).leftDual
  let g : N ⟶ L := (λ_ N).inv ≫ (rigidCategory.leftDual M).exact.coevaluation' ▷ N ≫
    (α_ L M N).hom ≫ L ◁ e ≫ (ρ_ L).hom
  have hg : g.1 = LinearMap.id := by
    refine LinearMap.ext fun φ => ?_
    have h1 := LinearMap.congr_fun (contractFlip_assoc_coevaluationFlip' (k := k) (V := M.V))
      ((1 : k) ⊗ₜ[k] φ)
    refine (congrArg (TensorProduct.rid k (Module.Dual k M.V)) h1).trans ?_
    change TensorProduct.rid k (Module.Dual k M.V) ((TensorProduct.rid k (Module.Dual k M.V)).symm
      (TensorProduct.lid k (Module.Dual k M.V) ((1 : k) ⊗ₜ[k] φ))) = φ
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]
  have h2 : IsRepHom σ L.ρ g.1 := g.2
  rw [hg] at h2
  exact AlgHom.ext fun a => (LinearMap.id_comp _).symm.trans ((h2 a).trans (LinearMap.comp_id _))

/-- Property. The left dual of a morphism `f : M ⟶ N` is its transpose `φ ↦ φ ∘ f`. -/
theorem leftAdjointMate_val_apply {M N : FDRep k A} (f : M ⟶ N) (φ : Module.Dual k N.V) :
    (@leftAdjointMate _ _ _ M N (rigidCategory.leftDual M) (rigidCategory.leftDual N) f).1 φ =
      φ ∘ₗ f.1 := by
  refine LinearMap.ext fun m => ?_
  exact congrArg (fun t : M ⊗ (rigidCategory.leftDual N).leftDual ⟶ 𝟙_ (FDRep k A) =>
      t.1 (m ⊗ₜ[k] φ))
    (@leftAdjointMate_comp_evaluation _ _ _ M N (rigidCategory.leftDual M)
      (rigidCategory.leftDual N) f)

/-- Value. On the double duals an element acts through the square of the antipode on one side and
through the inverse of this square on the other. -/
theorem double_duals_ρ_eval (M : FDRep k A) (a : A) (m : M.V) :
    (rigidCategory.rightDual (rigidCategory.rightDual M).rightDual).rightDual.ρ a
        (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ (antipode k (antipode k a)) m) ∧
    (rigidCategory.leftDual (rigidCategory.leftDual M).leftDual).leftDual.ρ
        (antipode k (antipode k a)) (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ a m) := by
  refine ⟨rfl, (leftDual_ρ_antipode _ _ _).trans (LinearMap.ext fun φ => ?_)⟩
  exact congrArg (fun f : Module.Dual k M.V => f m) (leftDual_ρ_antipode M a φ)

end General

/-- An involutive antipode, as in a group algebra or an enveloping algebra, is bijective. -/
theorem fact_bijective_of_involutive {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (h : ∀ a : A, antipode k (antipode k a) = a) :
    Fact (Function.Bijective (antipode k (A := A))) :=
  ⟨Function.Involutive.bijective h⟩

/-- The antipode of a group algebra, of a finite group or not, is an involution. -/
theorem monoidAlgebra_antipode_antipode {k : Type u} [Field k] {G : Type v} [Group G]
    (a : MonoidAlgebra k G) : antipode k (antipode k a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c => simp

/-- Example. In the representations of any group, finite or not, an element acts on the left dual
as the transpose of its inverse. -/
theorem monoidAlgebra_leftDual_ρ {k : Type u} [Field k] {G : Type v} [Group G]
    (M : FDRep k (MonoidAlgebra k G)) (g : G) (φ : Module.Dual k M.V) :
    haveI := fact_bijective_of_involutive (monoidAlgebra_antipode_antipode (k := k) (G := G))
    (rigidCategory.leftDual M).leftDual.ρ (MonoidAlgebra.single g 1) φ =
      φ ∘ₗ M.ρ (MonoidAlgebra.single g⁻¹ 1) := by
  have := fact_bijective_of_involutive (monoidAlgebra_antipode_antipode (k := k) (G := G))
  have h : MonoidAlgebra.single g (1 : k) =
      antipode k (MonoidAlgebra.single g⁻¹ (1 : k)) := by simp
  rw [h]
  exact leftDual_ρ_antipode M _ φ

/-- Example. The representations of the infinite cyclic group are left rigid. -/
theorem nonempty_leftRigidCategory_int (k : Type u) [Field k] :
    Nonempty (LeftRigidCategory (FDRep k (MonoidAlgebra k (Multiplicative ℤ)))) :=
  haveI := fact_bijective_of_involutive
    (monoidAlgebra_antipode_antipode (k := k) (G := Multiplicative ℤ))
  ⟨rigidCategory.toLeftRigidCategory⟩

/-- Property. When the antipode is an involution the left dual has the action of the right
dual. -/
theorem leftDual_ρ_eq_dual_of_involutive {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] [Fact (Function.Bijective (antipode k (A := A)))]
    (h : ∀ a : A, antipode k (antipode k a) = a) (M : FDRep k A) (a : A)
    (φ : Module.Dual k M.V) :
    (rigidCategory.leftDual M).leftDual.ρ a φ = (dual M).ρ a φ :=
  leftDual_ρ_apply h M a φ

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_comm {k : Type u} {A : Type v} [Field k] [CommRing A]
    [HopfAlgebra k A] (a : A) : antipode k (antipode k a) = a :=
  AlgHom.congr_fun (congrArg WithConv.ofConv (inv_inv (WithConv.toConv (AlgHom.id k A)))) a

/-- Example. Over a commutative Hopf algebra, such as the functions on a finite group, the two duals
of a representation are the same representation. -/
theorem leftDual_ρ_eq_dual_of_comm {k : Type u} {A : Type v} [Field k] [CommRing A]
    [HopfAlgebra k A] (M : FDRep k A) (a : A) (φ : Module.Dual k M.V) :
    haveI := fact_bijective_of_involutive (antipode_antipode_of_comm (k := k) (A := A))
    (rigidCategory.leftDual M).leftDual.ρ a φ = (dual M).ρ a φ :=
  haveI := fact_bijective_of_involutive (antipode_antipode_of_comm (k := k) (A := A))
  leftDual_ρ_eq_dual_of_involutive antipode_antipode_of_comm M a φ

/-- Property. The antipode of a finite-dimensional Hopf algebra is invertible, so the
finite-dimensional representations of such an algebra are a rigid category. -/
theorem bijective_antipode_of_finiteDimensional {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] [FiniteDimensional k A] :
    Function.Bijective (antipode k (A := A)) ∧ Nonempty (RigidCategory (FDRep k A)) :=
  ⟨antipode_bijective k A, ⟨rigidCategory⟩⟩

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra in
/-- Example. Over the functions on a finite group `G` a representation is a space graded by `G`. On
both duals a function `f` acts as the transpose of `g ↦ f g⁻¹`, so that the part of degree `g` of a
dual is the dual of the part of degree `g⁻¹`. -/
theorem functions_duals_ρ {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (M : FDRep k (G → k)) (f : G → k) (φ : Module.Dual k M.V) :
    (rigidCategory.leftDual M).leftDual.ρ f φ = φ ∘ₗ M.ρ (fun g => f g⁻¹) ∧
      (rigidCategory.rightDual M).rightDual.ρ f φ = φ ∘ₗ M.ρ fun g => f g⁻¹ :=
  ⟨leftDual_ρ_apply (T := fun f g => f g⁻¹) (fun f => funext fun g => congrArg f (inv_inv g)) M f φ,
    rfl⟩

/-- Example. An element `x` of a Lie algebra acts on both duals of a representation as minus the
transpose of its action. -/
theorem enveloping_duals_ρ_ι {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]
    (M : FDRep k (UniversalEnvelopingAlgebra k L)) (x : L) (φ : Module.Dual k M.V) :
    haveI := fact_bijective_of_involutive
      (Hopf.antipode_antipode_of_cocomm (R := k) (A := UniversalEnvelopingAlgebra k L))
    (rigidCategory.leftDual M).leftDual.ρ (UniversalEnvelopingAlgebra.ι k x) φ =
        -(φ ∘ₗ M.ρ (UniversalEnvelopingAlgebra.ι k x)) ∧
      (rigidCategory.rightDual M).rightDual.ρ (UniversalEnvelopingAlgebra.ι k x) φ =
        -(φ ∘ₗ M.ρ (UniversalEnvelopingAlgebra.ι k x)) := by
  have := fact_bijective_of_involutive
    (Hopf.antipode_antipode_of_cocomm (R := k) (A := UniversalEnvelopingAlgebra k L))
  have hx : antipode k (UniversalEnvelopingAlgebra.ι k x) = -UniversalEnvelopingAlgebra.ι k x := by
    change MulOpposite.unop (UniversalEnvelopingAlgebra.lift k
      (UniversalEnvelopingAlgebra.antipodeLieHom k L) (UniversalEnvelopingAlgebra.ι k x)) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have h : (rigidCategory.rightDual M).rightDual.ρ (UniversalEnvelopingAlgebra.ι k x) φ =
      -(φ ∘ₗ M.ρ (UniversalEnvelopingAlgebra.ι k x)) := by
    rw [(rigidCategory_rightDual_values M).1, hx, map_neg, LinearMap.comp_neg]
  exact ⟨(leftDual_ρ_eq_dual_of_involutive Hopf.antipode_antipode_of_cocomm M _ φ).trans h, h⟩

/-- Example. In a Hopf algebra with a universal R-matrix, as for quantum groups, the square of the
antipode is conjugation by the Drinfeld element `u`, so `φ ↦ φ ∘ u` is an isomorphism from the
right dual to the left dual. -/
theorem exists_dual_equiv_leftDual_of_rMatrix {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (M : FDRep k A) :
    haveI : Fact (Function.Bijective (antipode k (A := A))) := ⟨hR.antipode_bijective⟩
    ∃ e : Module.Dual k M.V ≃ₗ[k] Module.Dual k M.V,
      (∀ φ, e φ = φ ∘ₗ M.ρ (drinfeldElement k R)) ∧
        ∀ a φ, e ((dual M).ρ a φ) = (rigidCategory.leftDual M).leftDual.ρ a (e φ) :=
  haveI : Fact (Function.Bijective (antipode k (A := A))) := ⟨hR.antipode_bijective⟩
  exists_dual_equiv_leftDual
    ⟨drinfeldMap k R, drinfeldInvMap k R, hR.drinfeldMap_mul_drinfeldInvMap,
      hR.drinfeldInvMap_mul_drinfeldMap⟩ hR.antipode_antipode_eq M

section Sweedler

variable (k : Type u) [Field k]

/-- The two-dimensional representation of Sweedler's algebra. -/
abbrev plane : FDRep k (Sweedler k) where
  V := Fin 2 → k
  ρ := Sweedler.rep

variable {k}

/-- Example and non-example. In Sweedler's algebra `S x = g * x` and `S (g * x) = -x`, so `x`
acts on the left dual of the plane as minus the transpose of `g * x` and on the right dual as
the transpose of `g * x`; away from characteristic two these differ. -/
theorem plane_leftDual_x_ne_rightDual (h2 : (2 : k) ≠ 0) :
    (rigidCategory.leftDual (plane k)).leftDual.ρ Sweedler.x ≠
      (dual (plane k)).ρ Sweedler.x := by
  intro h
  have h' := LinearMap.congr_fun h (LinearMap.proj 0 : Module.Dual k (Fin 2 → k))
  have hx : (Sweedler.x : Sweedler k) = antipode k (-Sweedler.gx) := by
    rw [map_neg, Sweedler.antipode_gx, neg_neg]
  conv_lhs at h' => rw [hx, leftDual_ρ_antipode]
  change _ = (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∘ₗ
    (plane k).ρ (antipode k Sweedler.x) at h'
  rw [Sweedler.antipode_x] at h'
  have h'' := LinearMap.congr_fun h' (Pi.single 1 1)
  simp only [LinearMap.comp_apply, map_neg, LinearMap.neg_apply, LinearMap.proj_apply] at h''
  have hv : (plane k).ρ Sweedler.gx (Pi.single 1 1) 0 = 1 := by
    change Sweedler.rep Sweedler.gx (Pi.single 1 1) 0 = 1
    rw [Sweedler.rep_apply, Sweedler.repMatrix_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Sweedler.gx]
  change -((plane k).ρ Sweedler.gx (Pi.single 1 1) 0) = (plane k).ρ Sweedler.gx (Pi.single 1 1) 0 at h''
  rw [hv] at h''
  exact h2 (by linear_combination (-1 : k) * h'')

/-- Non-example. On the plane of Sweedler's algebra the evaluation in the other order, `m ⊗ φ ↦ φ m`
on `M ⊗ M*`, is not a morphism when the dual carries the action through the antipode, so the dual
by `S` is no dual on the other side with this evaluation. -/
theorem not_isRepHom_contractFlip_rightDual (h2 : (2 : k) ≠ 0) :
    ¬ IsRepHom (tensorRep (plane k).ρ (rigidCategory.rightDual (plane k)).rightDual.ρ)
      (trivialRep k (Sweedler k)) (contractFlip k (plane k).V) := fun h =>
  plane_leftDual_x_ne_rightDual h2
    (DFunLike.congr_fun (eq_leftDual_ρ_of_isRepHom_contractFlip (plane k) _ h) Sweedler.x).symm

end Sweedler

end Hopf.FDRep.LeftDualSanity
