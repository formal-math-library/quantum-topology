import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.IteratedIntegral
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Entire

/-!
# The Knizhnik–Zamolodchikov operator of a half-turn

The operators `t_ab`, the half-turns, the exchanges of factors and the operator of the connection
along a half-turn are the same in `KZ` and in `Canon.FiniteType.KZ`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open Complex Set Function

noncomputable section

namespace Bridge.KZ

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

/-- The two half-turns are the same path. -/
theorem halfTurn_eq (i : Fin (n - 1)) :
    _root_.KZ.halfTurn i = Canon.FiniteType.KZ.halfTurn (n := n) i := by
  funext s k
  simp only [_root_.KZ.halfTurn, Canon.FiniteType.KZ.halfTurn, Canon.BraidGroup.left,
    Canon.BraidGroup.right, Fin.ext_iff, mul_right_comm (Real.pi : ℂ) Complex.I (s : ℂ)]
  split_ifs <;> ring

/-- An operator on one factor, on a pure tensor. -/
theorem legOne_tprod (a : Fin n) (A : Module.End ℂ V) (v : Fin n → V) :
    _root_.KZ.legOne V a A (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (update v a (A (v a))) :=
  IteratedIntegral.mapMultilinear_update_tprod a A v

/-- The operator `t_ab` is the operator of `t` on the two places. -/
theorem leg_eq_pairMap (t : g ⊗[ℂ] g) {a b : Fin n} (h : a ≠ b) :
    _root_.KZ.leg V t a b = Canon.pairMap (Canon.FiniteType.KZ.pairAction V t) h := by
  induction t with
  | zero =>
    simp only [_root_.KZ.leg, map_zero]
    exact PiTensorProduct.ext (MultilinearMap.ext fun v => by simp [Canon.pairMap_tprod])
  | add s s' hs hs' =>
    simp only [_root_.KZ.leg, map_add] at hs hs' ⊢
    rw [hs, hs']
    exact PiTensorProduct.ext (MultilinearMap.ext fun v => by simp [Canon.pairMap_tprod])
  | tmul x y =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [_root_.KZ.leg, legOne_tprod, Module.End.mul_apply, Canon.pairMap_tprod,
      Canon.FiniteType.KZ.pairAction, update_of_ne h, update_comm h]

/-- Exchanging the two places is exchanging the two factors of the tensor. -/
theorem leg_comm (t : g ⊗[ℂ] g) {a b : Fin n} (h : a ≠ b) :
    _root_.KZ.leg V (TensorProduct.comm ℂ g g t) a b = _root_.KZ.leg V t b a := by
  induction t with
  | zero => simp [_root_.KZ.leg]
  | add s s' hs hs' =>
    simp only [_root_.KZ.leg, map_add] at hs hs' ⊢
    rw [hs, hs']
  | tmul x y =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [_root_.KZ.leg, legOne_tprod, Module.End.mul_apply, update_of_ne h, update_of_ne h.symm,
      update_comm h]

variable (V) in
/-- The two exchanges of neighbouring factors are the same. -/
theorem swapLeg_eq_exchange (i : Fin (n - 1)) :
    _root_.KZ.swapLeg V i = Canon.FiniteType.KZ.exchange V i := by
  have h : Canon.BraidGroup.left i ≠ Canon.BraidGroup.right i := by
    simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, _root_.KZ.swapLeg, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, Canon.FiniteType.KZ.exchange, Canon.pairMap_tprod,
    TensorProduct.comm_tmul, Canon.insertPair_tmul]
  congr 1
  rw [Equiv.symm_swap, update_comm h, ← Equiv.comp_swap_eq_update]
  rfl

/-- The points of a half-turn have these velocities. -/
theorem differentiableAt_halfTurn (i : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    DifferentiableAt ℝ (fun u => _root_.KZ.halfTurn i u k) s := by
  rw [halfTurn_eq]
  exact (Canon.FiniteType.KZ.hasDerivAt_halfTurn i k s).differentiableAt

/-- The coefficients of a half-turn are continuous. -/
theorem continuous_pathCoeff_halfTurn (i : Fin (n - 1)) (p : Fin n × Fin n) :
    Continuous (_root_.KZ.pathCoeff (_root_.KZ.halfTurn i) p) := by
  unfold _root_.KZ.pathCoeff
  split_ifs with h
  · exact continuous_const
  have hd : deriv (fun u => _root_.KZ.halfTurn i u p.1) = fun s : ℝ =>
      if p.1 = Canon.BraidGroup.left i then -(exp (Real.pi * s * I) * (Real.pi * I)) / 2
      else if p.1 = Canon.BraidGroup.right i then exp (Real.pi * s * I) * (Real.pi * I) / 2
      else 0 := funext fun s => by
    rw [halfTurn_eq]
    exact (Canon.FiniteType.KZ.hasDerivAt_halfTurn i p.1 s).deriv
  have hc : ∀ k, Continuous fun u => _root_.KZ.halfTurn i u k := fun k =>
    continuous_iff_continuousAt.2 fun s => (differentiableAt_halfTurn i k s).continuousAt
  refine Continuous.div ?_ (continuous_const.mul ((hc p.1).sub (hc p.2))) fun s => ?_
  · rw [hd]
    split_ifs <;> fun_prop
  · refine mul_ne_zero (by simp [Real.pi_ne_zero]) (sub_ne_zero.2 ?_)
    rw [halfTurn_eq]
    exact (Canon.FiniteType.KZ.halfTurn_injective i s).ne h

/-- The operator of a half-turn is continuous, tested on vectors and functionals. -/
theorem continuous_pathOperator (t : g ⊗[ℂ] g) (i : Fin (n - 1)) (v : ⨂[ℂ]^n V)
    (φ : Module.Dual ℂ (⨂[ℂ]^n V)) :
    Continuous fun s => φ (_root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s v) := by
  simp only [_root_.KZ.pathOperator, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun p _ => (continuous_pathCoeff_halfTurn i p).mul continuous_const

/-- A sum over ordered pairs of places with no diagonal part is a sum over increasing pairs. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin n × Fin n → M)
    (hdiag : ∀ a, f (a, a) = 0) :
    ∑ p, f p = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1 + f p.1.swap) := by
  have e : ∀ p, f p = (if p.1 < p.2 then f p else 0) + if p.2 < p.1 then f p else 0 := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  calc ∑ p, f p
      = (∑ p, if p.1 < p.2 then f p else 0) + ∑ p, if p.2 < p.1 then f p else 0 :=
        (Finset.sum_congr rfl fun p _ => e p).trans Finset.sum_add_distrib
    _ = (∑ p, if p.1 < p.2 then f p else 0) +
          ∑ p : Fin n × Fin n, if p.1 < p.2 then f p.swap else 0 := by
        congr 1
        exact (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
          fun p => if p.2 < p.1 then f p else 0).symm
    _ = _ := by
        rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_subtype _ (fun p => by simp) fun p => f p + f p.swap

/-- For a symmetric tensor the operator along a half-turn is the coefficient of the transport. -/
theorem pathOperator_eq_rate {t : g ⊗[ℂ] g} (ht : TensorProduct.comm ℂ g g t = t)
    (i : Fin (n - 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    _root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s =
      Canon.FiniteType.KZ.rate V t (Canon.FiniteType.KZ.halfTurn i) s := by
  have hdiag : ∀ a, _root_.KZ.pathCoeff (_root_.KZ.halfTurn i) (a, a) s •
      _root_.KZ.leg V t a a = 0 := fun a => by simp [_root_.KZ.pathCoeff]
  rw [_root_.KZ.pathOperator, sum_pairs (fun p => _root_.KZ.pathCoeff (_root_.KZ.halfTurn i) p s •
    _root_.KZ.leg V t p.1 p.2) hdiag, Canon.FiniteType.KZ.rate,
    Canon.FiniteType.KZ.connection, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨a, b⟩, hab⟩ -
  have hne : a ≠ b := ne_of_lt hab
  have hsw : _root_.KZ.leg V t b a = _root_.KZ.leg V t a b := by
    rw [← leg_comm t hne, ht]
  simp only [Prod.swap_prod_mk, _root_.KZ.pathCoeff, if_neg hne, if_neg hne.symm, hsw,
    ← add_smul, ← leg_eq_pairMap t hne, smul_smul]
  congr 1
  have hd := ((differentiableAt_halfTurn i a s).hasDerivAt.sub
    (differentiableAt_halfTurn i b s).hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  simp only [halfTurn_eq] at hd ⊢
  rw [show (fun u => Canon.FiniteType.KZ.halfTurn i u a - Canon.FiniteType.KZ.halfTurn i u b) =
    (fun u => Canon.FiniteType.KZ.halfTurn i u a) - fun u => Canon.FiniteType.KZ.halfTurn i u b
    from rfl, hd]
  have h1 : Canon.FiniteType.KZ.halfTurn i s a - Canon.FiniteType.KZ.halfTurn i s b ≠ 0 :=
    sub_ne_zero.2 ((Canon.FiniteType.KZ.halfTurn_injective i s).ne hne)
  have h2 : Canon.FiniteType.KZ.halfTurn i s b - Canon.FiniteType.KZ.halfTurn i s a ≠ 0 :=
    sub_ne_zero.2 ((Canon.FiniteType.KZ.halfTurn_injective i s).ne hne.symm)
  have h3 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

end Bridge.KZ

end
