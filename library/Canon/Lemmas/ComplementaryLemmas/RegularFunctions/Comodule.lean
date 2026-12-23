/-
Algebraic representations of a group with regular functions are comodules.
-/
import Canon.Lemmas.ComplementaryLemmas.ComoduleDerivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative

/-!
# Algebraic representations as comodules

Let `K` be an affine group, given by its regular functions.  An algebraic representation of `K` is
the same as a comodule over the coordinate ring `k[K]`, and its derivative is the action of the Lie
algebra of `K` on that comodule.  So the derivative is determined by the representation, it is a
homomorphism of Lie algebras, and it is equivariant for the adjoint action of `K`.

## Main results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `isAlgebraic_iff_exists_comodule`: algebraic representations and comodules.
* `IsAlgebraic.derivative_unique`: the derivative is determined by the representation.
* `IsAlgebraic.map_lie`, `IsAlgebraic.map_add`, `IsAlgebraic.map_smul`: it is a homomorphism.
* `IsAlgebraic.apply_derivative`: it is equivariant.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- A tensor that a separating family of forms on the right factor kills is zero. -/
theorem eq_of_forall_lTensor {A X : Type*} [AddCommGroup A] [Module k A] (e : X → A →ₗ[k] k)
    (he : ∀ f, (∀ x, e x f = 0) → f = 0) {t u : V ⊗[k] A}
    (h : ∀ x, TensorProduct.rid k V ((e x).lTensor V t) =
      TensorProduct.rid k V ((e x).lTensor V u)) : t = u := by
  have key : ∀ x (z : V ⊗[k] A), TensorProduct.lid k V ((e x).rTensor V
      (TensorProduct.comm k V A z)) = TensorProduct.rid k V ((e x).lTensor V z) := fun x z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v f => simp
    | add y z hy hz => simp only [_root_.map_add, hy, hz]
  rw [← sub_eq_zero]
  refine (TensorProduct.comm k V A).injective ?_
  rw [_root_.map_zero]
  exact eq_zero_of_forall_rTensor e he fun x ↦ by
    rw [key, _root_.map_sub, _root_.map_sub, h, sub_self]

variable {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}

/-- A vector has at most one expansion. -/
theorem IsExpansion.unique {b : PointDerivation k S.Ring → Module.End k V} {v : V}
    {t u : V ⊗[k] S.Ring} (ht : S.IsExpansion ρ a v t) (hu : S.IsExpansion ρ b v u) : t = u :=
  eq_of_forall_lTensor (fun x : K ↦ (S.eval x).toLinearMap)
    (fun _ hf ↦ Ring.ext fun x ↦ (hf x).trans (_root_.map_zero _).symm) fun x ↦ by
      rw [ht.1, hu.1]

/-- The derivative of an algebraic representation is determined by the representation. -/
theorem IsAlgebraic.derivative_unique {b : PointDerivation k S.Ring → Module.End k V}
    (h : S.IsAlgebraic ρ a) (h' : S.IsAlgebraic ρ b) : a = b := by
  refine funext fun ξ ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨t, ht⟩ := h.exists_isExpansion v
  obtain ⟨u, hu⟩ := h'.exists_isExpansion v
  rw [← ht.2, ← hu.2, ht.unique hu]

/-- The value at `(x, y)` of a tensor with two regular functions, when it is a product. -/
theorem eval₂_assoc_tmul (x y : K) (t : V ⊗[k] S.Ring) (f : S.Ring) :
    TensorProduct.rid k V ((S.eval₂ x y).toLinearMap.lTensor V
      (TensorProduct.assoc k V S.Ring S.Ring (t ⊗ₜ f))) =
      S.eval y f • TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w g => simp [mul_smul, smul_comm (S.eval x g)]
  | add t u ht hu => simp only [add_tmul, _root_.map_add, ht, hu, smul_add]

/-- The value at `(x, y)` of the comultiplication of a tensor is its value at `x y`. -/
theorem eval₂_comul_lTensor (x y : K) (t : V ⊗[k] S.Ring) :
    TensorProduct.rid k V ((S.eval₂ x y).toLinearMap.lTensor V
      ((Coalgebra.comul (R := k)).lTensor V t)) =
      TensorProduct.rid k V ((S.eval (x * y)).toLinearMap.lTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w g => simp [eval₂_comul]
  | add t u ht hu => simp only [_root_.map_add, ht, hu]

/-- The comodule over the coordinate ring that an algebraic representation defines: the coaction
sends a vector to its expansion. -/
def IsAlgebraic.comodule (h : S.IsAlgebraic ρ a) : RightComodule k S.Ring V where
  coact :=
    { toFun v := (h.exists_isExpansion v).choose
      map_add' v w := by
        obtain ⟨hv, hv'⟩ := (h.exists_isExpansion v).choose_spec
        obtain ⟨hw, hw'⟩ := (h.exists_isExpansion w).choose_spec
        refine (h.exists_isExpansion (v + w)).choose_spec.unique (b := a) ⟨fun x ↦ ?_, fun ξ ↦ ?_⟩
        · rw [_root_.map_add, _root_.map_add, hv, hw, _root_.map_add]
        · rw [_root_.map_add, _root_.map_add, hv', hw', _root_.map_add]
      map_smul' c v := by
        obtain ⟨hv, hv'⟩ := (h.exists_isExpansion v).choose_spec
        refine (h.exists_isExpansion (c • v)).choose_spec.unique (b := a) ⟨fun x ↦ ?_, fun ξ ↦ ?_⟩
        · rw [RingHom.id_apply, _root_.map_smul, _root_.map_smul, hv, _root_.map_smul]
        · rw [RingHom.id_apply, _root_.map_smul, _root_.map_smul, hv', _root_.map_smul] }
  coassoc := LinearMap.ext fun v ↦ by
    refine eq_of_forall_lTensor (fun x : K × K ↦ (S.eval₂ x.1 x.2).toLinearMap)
      (fun _ hf ↦ eval₂_ext fun x y ↦ (hf (x, y)).trans (_root_.map_zero _).symm) fun ⟨x, y⟩ ↦ ?_
    have key : ∀ (c : V →ₗ[k] V ⊗[k] S.Ring) (_ : ∀ w,
        TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V (c w)) = ρ x w) (t : V ⊗[k] S.Ring),
        TensorProduct.rid k V ((S.eval₂ x y).toLinearMap.lTensor V
          (TensorProduct.assoc k V S.Ring S.Ring (c.rTensor S.Ring t))) =
        ρ x (TensorProduct.rid k V ((S.eval y).toLinearMap.lTensor V t)) := fun c hc t ↦ by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul w f => simp [eval₂_assoc_tmul, hc]
      | add t u ht hu => simp only [_root_.map_add, ht, hu]
    refine (key _ (fun w ↦ (h.exists_isExpansion w).choose_spec.1 x) _).trans ?_
    refine Eq.trans ?_ (eval₂_comul_lTensor x y _).symm
    refine (congrArg (ρ x) ((h.exists_isExpansion v).choose_spec.1 y)).trans ?_
    refine Eq.trans ?_ ((h.exists_isExpansion v).choose_spec.1 (x * y)).symm
    rw [_root_.map_mul, Module.End.mul_apply]
  coact_counit := LinearMap.ext fun v ↦ by
    refine ((h.exists_isExpansion v).choose_spec.1 1).trans ?_
    rw [_root_.map_one, Module.End.one_apply, LinearMap.id_apply]

/-- The coaction of the comodule of an algebraic representation expands the vectors. -/
theorem IsAlgebraic.isExpansion_coact (h : S.IsAlgebraic ρ a) (v : V) :
    S.IsExpansion ρ a v (h.comodule.coact v) :=
  (h.exists_isExpansion v).choose_spec

/-- The derivative of an algebraic representation is the action of the Lie algebra of `K` on its
comodule. -/
theorem IsAlgebraic.lieAction_comodule (h : S.IsAlgebraic ρ a) (ξ : PointDerivation k S.Ring) :
    h.comodule.lieAction ξ = a ξ :=
  LinearMap.ext fun v ↦ (h.isExpansion_coact v).2 ξ

/-- **Algebraic representations are comodules**: the representation `ρ` of `K` is algebraic with
derivative `a` exactly when it comes from a comodule over the coordinate ring, with `a` the action
of the Lie algebra of `K` on this comodule. -/
theorem isAlgebraic_iff_exists_comodule : S.IsAlgebraic ρ a ↔ ∃ P : RightComodule k S.Ring V,
    (∀ x, ρ x = ComoduleDerivative.points P (toConv (S.eval x))) ∧ ∀ ξ, a ξ = P.lieAction ξ :=
  ⟨fun h ↦ ⟨h.comodule, fun x ↦ LinearMap.ext fun v ↦ ((h.isExpansion_coact v).1 x).symm,
    fun ξ ↦ (h.lieAction_comodule ξ).symm⟩, fun ⟨P, hρ, ha⟩ ↦ isAlgebraic_of_forall_exists fun v ↦
      ⟨P.coact v, fun x ↦ by rw [hρ]; rfl, fun ξ ↦ by rw [ha]; rfl⟩⟩

variable (h : S.IsAlgebraic ρ a)
include h

/-- The derivative of an algebraic representation respects brackets. -/
theorem IsAlgebraic.map_lie (ξ η : PointDerivation k S.Ring) : a ⁅ξ, η⁆ = ⁅a ξ, a η⁆ := by
  rw [← h.lieAction_comodule, LieHom.map_lie, h.lieAction_comodule, h.lieAction_comodule]

/-- The derivative of an algebraic representation is additive. -/
theorem IsAlgebraic.map_add (ξ η : PointDerivation k S.Ring) : a (ξ + η) = a ξ + a η := by
  rw [← h.lieAction_comodule, _root_.map_add, h.lieAction_comodule, h.lieAction_comodule]

/-- The derivative of an algebraic representation respects scalar multiples. -/
theorem IsAlgebraic.map_smul (c : k) (ξ : PointDerivation k S.Ring) : a (c • ξ) = c • a ξ := by
  rw [← h.lieAction_comodule, _root_.map_smul, h.lieAction_comodule]

/-- The derivative of an algebraic representation is equivariant: `ρ(x) a(ξ) = a(Ad x ξ) ρ(x)`. -/
theorem IsAlgebraic.apply_derivative (x : K) (ξ : PointDerivation k S.Ring) (v : V) :
    ρ x (a ξ v) = a (PointDerivation.adjoint (S.eval x) ξ) (ρ x v) := by
  have e : ρ x = ComoduleDerivative.points h.comodule (toConv (S.eval x)) :=
    LinearMap.ext fun v ↦ ((h.isExpansion_coact v).1 x).symm
  rw [e, ← h.lieAction_comodule, ← h.lieAction_comodule, ComoduleDerivative.points_lieAction]
  rfl

/-- The derivative of an algebraic representation kills the vectors that `K` fixes. -/
theorem IsAlgebraic.derivative_eq_zero {v : V} (hv : ∀ x, ρ x v = v)
    (ξ : PointDerivation k S.Ring) : a ξ v = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ ↦ ?_
  obtain ⟨f, hf, hf'⟩ := h.hasDerivative ℓ v
  have e : f = ℓ v • 1 := Ring.ext fun x ↦ by
    rw [hf, hv, _root_.map_smul, map_one, smul_eq_mul, mul_one]
  rw [← hf', e, _root_.map_smul, PointDerivation.toForm_one, smul_zero]

/-- A subspace that `K` keeps is kept by the derivative. -/
theorem IsAlgebraic.derivative_mem {W : Submodule k V} (hW : ∀ x, W ≤ W.comap (ρ x))
    (ξ : PointDerivation k S.Ring) : W ≤ W.comap (a ξ) := fun v hv ↦ by
  by_contra hn
  obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_notMem (p := W) (v := a ξ v) hn
  obtain ⟨f, hf, hf'⟩ := h.hasDerivative ℓ v
  have e : f = 0 := Ring.ext fun x ↦ by rw [hf, _root_.map_zero]; exact hle (hW x hv)
  exact hℓ (by rw [← hf', e, _root_.map_zero])

/-- An equivariant map between algebraic representations commutes with the derivatives. -/
theorem IsAlgebraic.map_derivative {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k K W} {b : PointDerivation k S.Ring → Module.End k W}
    (h' : S.IsAlgebraic σ b) (f : V →ₗ[k] W) (hf : ∀ x v, f (ρ x v) = σ x (f v))
    (ξ : PointDerivation k S.Ring) (v : V) : f (a ξ v) = b ξ (f v) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ℓ
  obtain ⟨p, hp, hp'⟩ := h.hasDerivative (ℓ ∘ₗ f) v
  obtain ⟨q, hq, hq'⟩ := h'.hasDerivative ℓ (f v)
  have e : p = q := Ring.ext fun x ↦ by rw [hp, hq, LinearMap.comp_apply, hf]
  rw [_root_.map_sub, ← hq', ← e, hp', LinearMap.comp_apply, sub_self]

end ComplementaryLemmas.RegularFunctions
