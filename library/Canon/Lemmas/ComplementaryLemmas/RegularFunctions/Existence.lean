/-
Every algebraic representation of a group with regular functions has a derivative.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule

/-!
# The derivative of an algebraic representation exists

Let `K` be an affine group, given by its regular functions.  A representation of `K` that is a union
of finite-dimensional representations and whose matrix coefficients are regular functions has a
derivative (`exists_isAlgebraic`).  It has only one, by `IsAlgebraic.derivative_unique`.  So being
algebraic is a property of a representation.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k K V}

/-- If the vector `v` lies in a finite-dimensional subspace that `K` keeps and its matrix
coefficients are regular, then `ρ(x) v` is the value at `x` of a tensor in `V ⊗ k[K]`. -/
theorem exists_expansion {v : V} {W : Submodule k V} (hv : v ∈ W) [FiniteDimensional k W]
    (hW : ∀ x, W ≤ W.comap (ρ x))
    (h : ∀ ℓ : Module.Dual k V, (fun x ↦ ℓ (ρ x v)) ∈ S.toSubalgebra) :
    ∃ t : V ⊗[k] S.Ring, ∀ x,
      TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V t) = ρ x v := by
  let b := Module.finBasis k W
  choose ℓ hℓ using fun i ↦ (b.coord i).exists_extend
  let f (i) : S.Ring := ⟨_, h (ℓ i)⟩
  refine ⟨∑ i, (b i : V) ⊗ₜ f i, fun x ↦ ?_⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨ρ x v, hW x hv⟩)
  rw [Submodule.coe_sum] at e
  refine Eq.trans ?_ e
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Submodule.coe_smul]
  exact congrArg (· • (b i : V)) (LinearMap.congr_fun (hℓ i) ⟨ρ x v, hW x hv⟩)

/-- A representation of `K` whose vectors lie in finite-dimensional subspaces that `K` keeps and
whose matrix coefficients are regular functions is algebraic, with some derivative. -/
theorem exists_isAlgebraic
    (hfin : ∀ v, ∃ W : Submodule k V, v ∈ W ∧ FiniteDimensional k W ∧ ∀ x, W ≤ W.comap (ρ x))
    (h : ∀ (ℓ : Module.Dual k V) (v : V), (fun x ↦ ℓ (ρ x v)) ∈ S.toSubalgebra) :
    ∃ a, S.IsAlgebraic ρ a := by
  have hexp (v : V) : ∃ t : V ⊗[k] S.Ring, ∀ x,
      TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V t) = ρ x v := by
    obtain ⟨W, hv, _, hW⟩ := hfin v
    exact exists_expansion hv hW fun ℓ ↦ h ℓ v
  choose t ht using hexp
  have huniq {u u' : V ⊗[k] S.Ring} (hu : ∀ x,
      TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V u) =
        TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V u')) : u = u' :=
    eq_of_forall_lTensor (fun x : K ↦ (S.eval x).toLinearMap)
      (fun _ hf ↦ Ring.ext fun x ↦ (hf x).trans (_root_.map_zero _).symm) hu
  let a (ξ : PointDerivation k S.Ring) : Module.End k V :=
    { toFun v := TensorProduct.rid k V ((PointDerivation.toForm k S.Ring ξ).lTensor V (t v))
      map_add' v w := by
        rw [huniq (u := t (v + w)) (u' := t v + t w) fun x ↦ by
          rw [_root_.map_add, _root_.map_add, ht, ht, ht, _root_.map_add],
          _root_.map_add, _root_.map_add]
      map_smul' c v := by
        rw [huniq (u := t (c • v)) (u' := c • t v) fun x ↦ by
          rw [_root_.map_smul, _root_.map_smul, ht, ht, _root_.map_smul],
          _root_.map_smul, _root_.map_smul, RingHom.id_apply] }
  exact ⟨a, isAlgebraic_of_forall_exists fun v ↦ ⟨t v, ht v, fun _ ↦ rfl⟩⟩

end ComplementaryLemmas.RegularFunctions
