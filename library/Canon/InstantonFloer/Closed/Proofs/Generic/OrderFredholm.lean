/-
The equation on bounded paths in an order of the scale is Fredholm if it is in order zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.RegularKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex

/-!
# The Fredholm property in an order

Let `G` solve `v' - (T + σ) v = f` on bounded paths and let the term `B'` be the lift to order
`n` of `B`.  If `1 + B G` is Fredholm, so is `1 + B' G`: a solution with data in the order lies
in it, by the gain of orders.  A shifted eigenbasis gives such a `G`.

## Main results

* `FarTopology.InstantonClosed.exists_isEndOperator_shift`: the Green operator.
* `FarTopology.InstantonClosed.isFredholm_equationMap_of_inclusion`: the transfer.
* `FarTopology.InstantonClosed.bijective_equationMap_of_inclusion`: so passes bijectivity.
-/

open Set Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- The preimage of a subspace of finite codimension has finite codimension. -/
theorem finiteDimensional_quotient_comap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (p : Submodule ℝ W)
    [FiniteDimensional ℝ (W ⧸ p)] : FiniteDimensional ℝ (V ⧸ p.comap f) :=
  have h : LinearMap.ker (p.mkQ ∘ₗ f) = p.comap f := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  Module.Finite.of_injective ((p.comap f).liftQ (p.mkQ ∘ₗ f) h.ge)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ h.le))

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

include hT

/-- **A shift without kernel**: some `σ` gives the shifted operator a Green operator on bounded
paths. -/
theorem exists_isEndOperator_shift : ∃ (σ : ℝ) (G : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)),
    IsEndOperator toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) 0 G := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  obtain ⟨F, hF⟩ := hfin 2
  obtain ⟨σ, hσ, hσF⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset
    (F.image fun k => -lam k)
  have h0 : ∀ k, -(lam k + σ) ≠ 0 := fun k h => by
    rcases em (k ∈ F) with hk | hk
    · exact hσF (Finset.mem_image.2 ⟨k, hk, by linarith⟩)
    · have := hF k hk
      rw [show lam k = -σ by linarith, abs_neg, abs_of_pos hσ.1] at this
      linarith [hσ.2]
  refine ⟨σ, exists_isEndOperator_diagonal (b := b) (e := ev) (lam := fun k => -(lam k + σ))
    (fun k => hb k) (fun k => ?_) (fun φ ψ => ?_) h0 fun N => ?_⟩
  · simp [heig, ← hb, add_smul, Completion.coe_add, Completion.coe_smul, add_comm]
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, toCompletion_apply, inner_neg_left, inner_neg_right, Completion.inner_coe,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hT.isSymmetric φ ψ]
  · obtain ⟨K, hK⟩ := hfin (N + |σ|)
    refine ⟨K, fun k hk => ?_⟩
    have := abs_sub (lam k + σ) σ
    rw [add_sub_cancel_right] at this
    rw [abs_neg]
    linarith [hK k hk]

variable {σ : ℝ} {n : ℕ} {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
  {G : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)}

omit hT in
/-- The shift moved to the term of order zero. -/
theorem isWeak_shift_iff {C : ℝ → Completion S →L[ℝ] Completion S} {f v : ℝ → Completion S} :
    IsWeak toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) C f v ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ T))
        (fun t => C t - σ • ContinuousLinearMap.id ℝ (Completion S)) f v := by
  refine forall₂_congr fun φ t => ?_
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, toCompletion_apply, Completion.coe_add, Completion.coe_smul, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_neg_right, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right]
  constructor <;> refine fun h => h.congr_deriv ?_ <;> ring

variable (hG : IsEndOperator toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) 0 G)
  (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))

include hG hB

omit hG in
/-- A solution in the order is one in order zero. -/
theorem isWeak_inclusion_shift_iff (f v : ℝ →ᵇ Completion S) :
    IsWeak toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B' f v ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B
        (mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n)) f)
        (mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n)) v) :=
  (isWeak_shift_iff).trans ((isWeak_inclusion_pow_iff hT fun t x => by
    rw [sub_apply, sub_apply, map_sub, hB]
    simp).trans isWeak_shift_iff.symm)

omit hG hB in
/-- The inclusion of paths is injective. -/
theorem injective_mulOp_inclusion_pow (k : ℕ) :
    Function.Injective (mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ k))) :=
  fun _ _ h => BoundedContinuousFunction.ext fun t =>
    hT.injective_inclusion_pow k (congrArg (fun u : ℝ →ᵇ Completion S => u t) h)

/-- **The range in an order** is the part in the order of that in order zero. -/
theorem range_equationMap_of_inclusion : (equationMap G B').range = (equationMap G B).range.comap
    (mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))).toLinearMap := by
  set RR := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  rw [range_equationMap hG, range_equationMap hG]
  refine Submodule.ext fun f => ⟨fun ⟨v, hv⟩ =>
    ⟨RR v, (isWeak_inclusion_shift_iff hT hB f v).1 hv⟩, fun ⟨v, hv⟩ => ?_⟩
  set I := BoundedContinuousFunction.const ℝ (σ • ContinuousLinearMap.id ℝ (Completion S))
  have hval : ∀ (D : ℝ →ᵇ (Completion S →L[ℝ] Completion S)) t,
      (D - I) t = D t - σ • ContinuousLinearMap.id ℝ (Completion S) := fun D t => by
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply]
  have hv₂ : IsWeak toCompletion (-(toCompletion ∘ₗ T)) (B - I)
      (fun t => (hT.inclusion ^ n) (f t)) v := by
    convert (isWeak_shift_iff (T := T) (σ := σ)).1 hv using 1
    · exact funext (hval B)
    · exact funext fun t => rfl
  obtain ⟨v', -, h'⟩ := exists_lift_of_solvable hT (n := n) (B := B - I) (B' := B' - I)
    (fun t x => by
      rw [hval, hval, sub_apply, sub_apply, map_sub, hB]
      simp) (f' := f) (v := v) hv₂
  refine ⟨v', isWeak_shift_iff.2 ?_⟩
  convert h' using 1
  exact (funext (hval B')).symm

/-- **Bijectivity passes to an order.** -/
theorem bijective_equationMap_of_inclusion (hb : Function.Bijective (equationMap G B)) :
    Function.Bijective (equationMap G B') := by
  constructor
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun g hg => ?_)
    set v := kerEquiv hG B' ⟨g, hg⟩ with hv
    have hs := (isWeak_inclusion_shift_iff hT hB 0 v).1 v.2
    simp only [map_zero] at hs
    have hw : (kerEquiv hG B).symm ⟨_, hs⟩ = 0 :=
      Subtype.ext (hb.1 (((kerEquiv hG B).symm _).2.trans (map_zero (equationMap G B)).symm))
    have h0 := congrArg (fun u => (kerEquiv hG B u : ℝ →ᵇ Completion S)) hw
    simp only [LinearEquiv.apply_symm_apply, map_zero, Submodule.coe_zero] at h0
    have hv0 : v = 0 :=
      Subtype.ext (injective_mulOp_inclusion_pow hT n (h0.trans (map_zero _).symm))
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 (hv.symm.trans hv0))
  · refine LinearMap.range_eq_top.1 ?_
    rw [range_equationMap_of_inclusion hT hG hB, LinearMap.range_eq_top.2 hb.2, Submodule.comap_top]

/-- **The Fredholm property passes to an order.** -/
theorem isFredholm_equationMap_of_inclusion (hF : (equationMap G B).IsFredholm) :
    (equationMap G B').IsFredholm := by
  set RR := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  refine isFredholm_of_finite_ker_coker ?_ ?_
  · have := hF.finite_ker
    have : FiniteDimensional ℝ (solutions toCompletion
        (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B) := (kerEquiv hG B).finiteDimensional
    have : FiniteDimensional ℝ (solutions toCompletion
        (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B') :=
      Module.Finite.of_injective (RR.toLinearMap.restrict
        (p := solutions toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B')
        (q := solutions toCompletion (-(toCompletion ∘ₗ (T + σ • LinearMap.id))) B) fun v hv => by
          have h := (isWeak_inclusion_shift_iff hT hB 0 v).1 hv
          rw [map_zero] at h
          exact h) fun v w h => Subtype.ext (injective_mulOp_inclusion_pow hT n
            (congrArg Subtype.val h))
    exact (kerEquiv hG B').symm.finiteDimensional
  · have := hF.finite_coker
    rw [range_equationMap_of_inclusion hT hG hB]
    exact finiteDimensional_quotient_comap RR.toLinearMap _

end FarTopology.InstantonClosed

end
