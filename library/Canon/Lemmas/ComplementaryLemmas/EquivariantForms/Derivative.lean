import Canon.Lemmas.ComplementaryLemmas.EquivariantForms.Action

/-!
# The derivative of the action on the cochains of a Lie algebra

Let an affine group `K`, given by its regular functions, act algebraically on a finite-dimensional
Lie algebra `L` and on an `L`-module `V`, and let the derivatives be given by a map from the Lie
algebra of `K` to `L`. Then `K` acts algebraically on the forms on `L` with values in `V`, and the
derivative of this action is the Lie derivative.
-/

noncomputable section

open AlternatingMap HopfAlgebra

namespace ComplementaryLemmas

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}

/-- The linear maps from a finite-dimensional algebraic representation to an algebraic one are an
algebraic representation. -/
theorem RegularFunctions.IsAlgebraic.linHom {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] {ρ : Representation k K V}
    {σ : Representation k K W} {a : PointDerivation k S.Ring → Module.End k V}
    {b : PointDerivation k S.Ring → Module.End k W} (h : S.IsAlgebraic ρ a)
    (h' : S.IsAlgebraic σ b) {c : PointDerivation k S.Ring → Module.End k (V →ₗ[k] W)}
    (hc : ∀ ξ f v, c ξ f v = b ξ (f v) - f (a ξ v)) : S.IsAlgebraic (ρ.linHom σ) c := by
  refine (h.dual.tprod h').of_surjective (dualTensorHom k V W)
    (dualTensorHomEquiv k V W).surjective
    (fun x t => LinearMap.congr_fun (Representation.dualTensorHom_comm ρ σ x) t) fun ξ t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul f w =>
    ext v
    rw [hc]
    change -(f (a ξ v)) • w + f v • b ξ w = b ξ (f v • w) - f (a ξ v) • w
    rw [map_smul, neg_smul, neg_add_eq_sub]

namespace EquivariantForms

variable {L V : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [AddCommGroup V]
  [Module k V] [LieRingModule L V] [LieModule k L V] {α : Representation k K L}
  {ρ : Representation k K V} {δ : PointDerivation k S.Ring → L}

/-- The action of `K` on forms is algebraic, and its derivative is the Lie derivative. -/
theorem isAlgebraic_forms (h : S.IsAlgebraic α fun ξ => LieAlgebra.ad k L (δ ξ))
    (h' : S.IsAlgebraic ρ fun ξ => LieModule.toEnd k L V (δ ξ)) (p : ℕ) :
    S.IsAlgebraic (forms α ρ p) fun ξ => lieDerivative V p (δ ξ) := by
  induction p with
  | zero =>
    let e : (L [⋀^Fin 0]→ₗ[k] V) →ₗ[k] V :=
      { toFun := fun θ => θ ![]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine h'.of_injective e (fun θ η h => ClassicalLanglands.DeRhamForm.ext_zero h)
      (fun x θ => ?_) fun ξ θ => lieDerivative_zero_apply (δ ξ) θ
    exact congrArg (fun v => ρ x (θ v)) (Subsingleton.elim _ _)
  | succ p ih =>
    let c : PointDerivation k S.Ring → Module.End k (L →ₗ[k] L [⋀^Fin p]→ₗ[k] V) := fun ξ =>
      { toFun := fun f => lieDerivative V p (δ ξ) ∘ₗ f - f ∘ₗ LieAlgebra.ad k L (δ ξ)
        map_add' := fun f g => by rw [LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
        map_smul' := fun r f => by
          rw [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub] }
    refine (h.linHom ih (c := c) fun _ _ _ => rfl).of_injective curryLeftLinearMap
      (fun θ η h => ext_curryLeft (LinearMap.congr_fun h)) (fun x θ => ?_) fun ξ θ => ?_
    · exact LinearMap.ext fun y => contraction_forms α ρ p x y θ
    · exact LinearMap.ext fun y => (sub_sub_cancel _ _).symm.trans
        (congrArg (_ - ·) (lieDerivative_contraction p (δ ξ) y θ))

end EquivariantForms

end ComplementaryLemmas
