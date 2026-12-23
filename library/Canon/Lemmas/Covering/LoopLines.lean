/-
Lines over closed curves in a quotient covering and free homotopy.
-/
import Canon.Lemmas.Covering.PeriodicLift
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lines over closed curves

Let `p : X → S` be a quotient covering by a group `G`.  A closed curve `c` of `S` lifts to a line
`L` with `L (t + 1) = γ • L t`; freely homotopic curves have conjugate `γ`, and when `X` is simply
connected curves with lines of one `γ` are freely homotopic.

## Main results

* `IsQuotientCoveringMap.exists_loopLine`: the line of a closed curve.
* `IsQuotientCoveringMap.exists_loopLine_of_homotopic`: freely homotopic curves have lines moved
  by one element.
* `IsQuotientCoveringMap.exists_conj_of_homotopic`: lines over homotopic curves are moved by
  conjugate elements.
* `IsQuotientCoveringMap.homotopic_of_loopLines`: the converse.
-/

open Set Function Topology unitInterval

namespace IsQuotientCoveringMap

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  {p : X → S}

/-- A closed curve lifts to a line. -/
theorem exists_loopLine (hp : IsQuotientCoveringMap p G) (c : C(Circle, S)) :
    ∃ (L : ℝ → X) (γ : G), Continuous L ∧ (∀ t, L (t + 1) = γ • L t) ∧
      ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨e₀, he₀⟩ := hp.surjective (c (Circle.exp (2 * Real.pi * 0)))
  have hc : Continuous fun t : ℝ => c (Circle.exp (2 * Real.pi * t)) := by fun_prop
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨_, hc⟩ 0 e₀ he₀
  have hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := congrFun hL
  obtain ⟨γ, hγ⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := fun t => L (t + 1)) (f₂ := L)
    (L.continuous.comp (continuous_add_const 1)) L.continuous fun t => by
      rw [hLp, hLp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  exact ⟨L, γ, L.continuous, hγ, hLp⟩

/-- A free homotopy carries a line over a closed curve to a line over the other curve, moved by the
same element. -/
theorem exists_loopLine_of_homotopic (hp : IsQuotientCoveringMap p G) {c c' : C(Circle, S)}
    (h : c.Homotopic c') {L : ℝ → X} {γ : G} (hL : Continuous L)
    (hγ : ∀ t, L (t + 1) = γ • L t) (hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t))) :
    ∃ L' : ℝ → X, Continuous L' ∧ (∀ t, L' (t + 1) = γ • L' t) ∧
      ∀ t, p (L' t) = c' (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨F⟩ := h
  let H : ℝ × ℝ → S := fun q => F (projIcc 0 1 zero_le_one q.1, Circle.exp (2 * Real.pi * q.2))
  have hH : Continuous H := by fun_prop
  obtain ⟨H', g, hH', hproj, h0, hg⟩ := hp.exists_lift_periodic_homotopy hH
    (fun u t => by simp only [H, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]) hL
    fun t => by simp [H, hLp, projIcc_left]
  have hgγ : g = γ := by
    have := hp.isCancelSMul
    refine IsCancelSMul.right_cancel _ _ (L 0) ?_
    rw [← h0 0, ← hg, h0, h0, hγ]
  refine ⟨fun t => H' (1, t), hH'.comp (by fun_prop), fun t => hgγ ▸ hg 1 t, fun t => ?_⟩
  rw [hproj]
  simp [H, projIcc_right]

/-- Lines over freely homotopic curves are moved by conjugate elements. -/
theorem exists_conj_of_homotopic (hp : IsQuotientCoveringMap p G) {c c' : C(Circle, S)}
    (h : c.Homotopic c') {L L' : ℝ → X} {γ γ' : G} (hL : Continuous L)
    (hγ : ∀ t, L (t + 1) = γ • L t) (hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)))
    (hL' : Continuous L') (hγ' : ∀ t, L' (t + 1) = γ' • L' t)
    (hL'p : ∀ t, p (L' t) = c' (Circle.exp (2 * Real.pi * t))) :
    ∃ a : G, γ' = a * γ * a⁻¹ := by
  obtain ⟨M, hM, hMγ, hMp⟩ := hp.exists_loopLine_of_homotopic h hL hγ hLp
  obtain ⟨a, ha⟩ := hp.exists_smul_eq_of_comp_eq hL' hM fun t => by rw [hL'p, hMp]
  refine ⟨a, eq_mul_inv_of_mul_eq ?_⟩
  have := hp.isCancelSMul
  refine IsCancelSMul.right_cancel _ _ (M 0) ?_
  rw [mul_smul, mul_smul, ← ha, ← hγ', ← hMγ, ha]

/-- In a simply connected covering, curves with lines moved by one element are freely
homotopic. -/
theorem homotopic_of_loopLines [SimplyConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    {c c' : C(Circle, S)} {L L' : ℝ → X} {γ : G} (hL : Continuous L)
    (hγ : ∀ t, L (t + 1) = γ • L t) (hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)))
    (hL' : Continuous L') (hγ' : ∀ t, L' (t + 1) = γ • L' t)
    (hL'p : ∀ t, p (L' t) = c' (Circle.exp (2 * Real.pi * t))) : c.Homotopic c' := by
  have := hp.toContinuousConstSMul
  have hpc := hp.isCoveringMap.continuous
  let q : Path (L 0) (L' 0) := PathConnectedSpace.somePath _ _
  let A : Path (L 0) (γ • L 0) :=
    { toFun := fun t => L t
      continuous_toFun := hL.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using hγ 0 }
  let B : Path (L' 0) (γ • L' 0) :=
    { toFun := fun t => L' t
      continuous_toFun := hL'.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using hγ' 0 }
  let Q : Path (γ • L 0) (γ • L' 0) := q.map (hp.continuous_const_smul γ)
  have hA : A.Homotopic (q.trans (B.trans Q.symm)) := SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨K⟩ := hA
  have e0 : p (L 0) = p (γ • L 0) := (hp.map_smul γ).symm
  have e0' : p (L' 0) = p (γ • L' 0) := (hp.map_smul γ).symm
  let loop : Path (p (L' 0)) (p (L' 0)) := (B.map hpc).cast rfl e0'
  let q₀ : Path (p (L 0)) (p (L' 0)) := q.map hpc
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap (q₀.trans (loop.trans q₀.symm))
  refine ContinuousMap.Homotopic.trans ?_
    (FundamentalGroup.homotopic_of_conj q₀ loop hℓ fun t => (hL'p t).symm)
  have hval : ∀ t, p ((q.trans (B.trans Q.symm)) t) = (q₀.trans (loop.trans q₀.symm)) t := by
    intro t
    simp only [Path.trans_apply]
    split_ifs
    · rfl
    · rfl
    · simp [Q, q₀, Path.symm_apply, hp.map_smul]
  refine FundamentalGroup.homotopic_of_square ⟨fun st => p (K st), hpc.comp K.continuous⟩
    (fun s => ?_) (fun t => ?_) fun t => ?_
  · simp only [ContinuousMap.coe_mk, K.source, K.target, hp.map_smul]
  · simp only [ContinuousMap.coe_mk, K.apply_zero]
    exact (hLp t).symm
  · simp only [ContinuousMap.coe_mk, K.apply_one]
    exact (hℓ t).trans (hval t).symm

end IsQuotientCoveringMap
