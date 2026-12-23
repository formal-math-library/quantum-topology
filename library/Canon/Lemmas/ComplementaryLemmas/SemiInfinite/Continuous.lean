import Canon.Lemmas.ComplementaryLemmas.SemiInfinite.Transition
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuous cochains of a topological Lie algebra

The product of a continuous cochain of an open subalgebra of finite codimension and a volume form on
the quotient is continuous.

## Main results

* `ComplementaryLemmas.SemiInfinite.volumeWedge_mem`: products with a volume form.
-/

open scoped TensorProduct

namespace ComplementaryLemmas.SemiInfinite

/-- A finite sum of locally constant functions is locally constant. -/
theorem isLocallyConstant_sum {X M I : Type*} [TopologicalSpace X] [AddCommMonoid M]
    (s : Finset I) {f : I → X → M} (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
  have h : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := funext fun x => (Finset.sum_apply x s f).symm
  rw [h]
  exact Finset.sum_induction _ IsLocallyConstant (fun _ _ ha hb => ha.add hb)
    (IsLocallyConstant.const 0) hf

/-- A finite family of locally constant functions is locally constant. -/
theorem isLocallyConstant_pi {X Y I : Type*} [TopologicalSpace X] [Finite I] {f : I → X → Y}
    (hf : ∀ i, IsLocallyConstant (f i)) : IsLocallyConstant fun x i => f i x :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (Filter.eventually_all.2 fun i => (hf i).eventually_eq x).mono fun _ h => funext h

section Wedge

variable {k A B Q M : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup Q] [Module k Q] [AddCommGroup M] [Module k M] [TopologicalSpace A]
  [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] {ι : A →ₗ[k] B}
  {π : B →ₗ[k] Q} {d : ℕ}

/-- A retraction onto an open subspace is continuous. -/
theorem continuous_retraction (hι : Topology.IsOpenEmbedding ι) {r : B →ₗ[k] A}
    (hr : ∀ x, r (ι x) = x) : Continuous r := by
  refine continuous_of_continuousAt_zero r.toAddMonoidHom ?_
  have h := (hι.continuousAt_iff (f := ι) (g := r) (x := 0)).1
    (by rw [show r ∘ ι = id from funext hr]; exact continuousAt_id)
  rwa [map_zero] at h

omit [IsTopologicalAddGroup A] in
/-- The projection to the quotient by an open subspace is locally constant. -/
theorem isLocallyConstant_of_exact (hι : Topology.IsOpenEmbedding ι) (hπ : Function.Exact ι π) :
    IsLocallyConstant π := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_
  have h : IsOpen ((fun y => y - b) ⁻¹' Set.range ι) :=
    hι.isOpen_range.preimage (continuous_id.sub continuous_const)
  filter_upwards [h.mem_nhds (show b - b ∈ Set.range ι from ⟨0, by rw [map_zero, sub_self]⟩)]
    with y hy
  exact sub_eq_zero.1 ((map_sub π y b).symm.trans ((hπ _).2 hy))

/-- **The product with a volume form on the quotient** preserves continuity. -/
theorem volumeWedge_mem (hι : Topology.IsOpenEmbedding ι) (hπ : Function.Exact ι π)
    (v : Q [⋀^Fin d]→ₗ[k] k) {p : ℕ} {w : A [⋀^Fin p]→ₗ[k] M} (hw : IsLocallyConstant w) :
    IsLocallyConstant (volumeWedge π hι.injective v p w) := by
  have hr := continuous_retraction hι fun x => LinearMap.congr_fun
    (ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι.injective)).choose_spec x
  set r := (ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι.injective)).choose with h
  show IsLocallyConstant fun u : Fin (d + p) → B => TensorProduct.lid k M
    ((v.compLinearMap π).domCoprod (w.compLinearMap r) (u ∘ finSumFinEquiv))
  simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine isLocallyConstant_sum _ fun σ _ => ?_
  induction σ using Quotient.inductionOn' with | _ σ
  rw [AlternatingMap.domCoprod.summand_mk'']
  show IsLocallyConstant fun u : Fin (d + p) → B => TensorProduct.lid k M (Equiv.Perm.sign σ •
    (v (fun i => π (u (finSumFinEquiv (σ (.inl i))))) ⊗ₜ[k]
      w fun i => r (u (finSumFinEquiv (σ (.inr i))))))
  refine IsLocallyConstant.comp₂ (f := fun u : Fin (d + p) → B => fun i =>
    π (u (finSumFinEquiv (σ (.inl i))))) (isLocallyConstant_pi fun i =>
      (isLocallyConstant_of_exact hι hπ).comp_continuous (continuous_apply _))
    (hw.comp_continuous (continuous_pi fun i => hr.comp (continuous_apply _)))
    fun q m => TensorProduct.lid k M (Equiv.Perm.sign σ • (v q ⊗ₜ[k] m))

end Wedge

end ComplementaryLemmas.SemiInfinite
