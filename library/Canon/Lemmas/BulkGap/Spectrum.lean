/-
The spectrum of a positive generator and its quadratic form on a core.
-/
import Canon.Lemmas.Checks.Quantum.GeneratorSpectrum
import Canon.Published3.Analysis.CompactResolvent

/-!
# The gap of a positive generator on a core

Let `T` be the positive generator of a unitary group and `S` a set of pairs that is dense in the
graph of `T`.  Every number off `0` and `[γ, ∞)` has a bounded resolvent of `T` exactly when
`γ ⟨x, y⟩ ≤ ‖y‖²` for the pairs `(x, y)` of `S`.

* `ComparisonTheorems.BulkGap.exists_isResolvent_iff_bijective`: the resolvent is the inverse of a
  bijection.
* `ComparisonTheorems.BulkGap.forall_exists_isResolvent_iff`: the gap on a core.
-/

open Complex Filter Topology Published3
open scoped InnerProductSpace

namespace ComparisonTheorems.BulkGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H} {γ : ℝ}

/-- The generator `T` of a unitary group has a bounded resolvent at `z` exactly when `T - z` maps
its domain bijectively onto the space: the generator is closed, so the closed graph theorem
applies. -/
theorem exists_isResolvent_iff_bijective (hU : UnitaryGroup U) (z : ℂ) :
    (∃ R : H →L[ℂ] H, IsResolvent (UnitaryGroup.generator U) z R) ↔
      Function.Bijective fun x : (UnitaryGroup.generator U).domain =>
        UnitaryGroup.generator U x - z • (x : H) := by
  set T := UnitaryGroup.generator U
  constructor
  · rintro ⟨R, h1, h2⟩
    exact ⟨fun x y hxy => Subtype.ext ((h2 x).symm.trans ((congrArg R hxy).trans (h2 y))),
      fun y => (h1 y).elim fun hy e => ⟨⟨R y, hy⟩, e⟩⟩
  · intro hb
    let e : T.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective (T.toFun - z • T.domain.subtype) hb
    have he : ∀ x, e x = T x - z • (x : H) := fun x => rfl
    let f : H →ₗ[ℂ] H := T.domain.subtype ∘ₗ e.symm.toLinearMap
    have hf : ∀ y, T (e.symm y) - z • f y = y := fun y => e.apply_symm_apply y
    refine ⟨⟨f, f.continuous_of_seq_closed_graph fun u x y hu hfu => ?_⟩, fun y => ?_, fun x => ?_⟩
    · have h1 : Tendsto (fun n => I • (u n + z • f (u n))) atTop (𝓝 (I • (x + z • y))) :=
        (hu.add (hfu.const_smul z)).const_smul I
      have h2 := hU.generator_closed (x := fun n => f (u n)) (fun n => ?_) hfu h1
      · obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1
          ((UnitaryGroup.mem_graph_generator y (x + z • y)).2 h2)
        simp only at hw1 hw2
        have h3 : e w = x := by rw [he, hw2, hw1, add_sub_cancel_right]
        rw [← hw1, ← h3]
        exact congrArg Subtype.val (e.symm_apply_apply w).symm
      · rw [← eq_add_of_sub_eq (hf (u n))]
        exact UnitaryGroup.hasDerivAt_generator (U := U) (e.symm (u n))
    · exact ⟨(e.symm y).2, hf y⟩
    · exact congrArg Subtype.val (e.symm_apply_apply x)

/-- **The gap on a core.** Let `T` be the positive generator of a unitary group, `γ > 0` and `S` a
dense part of the graph of `T`.  Every number off `0` and `[γ, ∞)` has a bounded resolvent exactly
when `γ ⟨x, y⟩ ≤ ‖y‖²` for all pairs `(x, y)` of `S`. -/
theorem forall_exists_isResolvent_iff (hU : UnitaryGroup U) (hγ : 0 < γ)
    (hnn : ∀ x : (UnitaryGroup.generator U).domain,
      0 ≤ (⟪(x : H), UnitaryGroup.generator U x⟫_ℂ).re)
    {S : Set (H × H)} (hS : S ⊆ (UnitaryGroup.generator U).graph)
    (hcore : ((UnitaryGroup.generator U).graph : Set (H × H)) ⊆ closure S) :
    (∀ z : ℂ, z ≠ 0 → (∀ r : ℝ, γ ≤ r → z ≠ r) →
        ∃ R : H →L[ℂ] H, IsResolvent (UnitaryGroup.generator U) z R) ↔
      ∀ p ∈ S, γ * (⟪p.1, p.2⟫_ℂ).re ≤ ‖p.2‖ ^ 2 := by
  have hnn' : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re := fun x y h => by
    obtain ⟨w, hw1, hw2⟩ :=
      (LinearPMap.mem_graph_iff _).1 ((UnitaryGroup.mem_graph_generator x y).2 h)
    simp only at hw1 hw2
    rw [← hw1, ← hw2]
    exact hnn w
  simp only [exists_isResolvent_iff_bijective hU]
  constructor
  · exact fun h p hp => Checks.Quantum.mul_re_inner_le_of_bijective hU hγ hnn' h
      ((UnitaryGroup.mem_graph_generator p.1 p.2).1 (hS hp))
  · refine fun h z h0 hz => Checks.Quantum.bijective_generator_sub hU hγ.le hnn' (fun x y hxy => ?_)
      h0 hz
    exact closure_minimal (t := {q : H × H | γ * (⟪q.1, q.2⟫_ℂ).re ≤ ‖q.2‖ ^ 2}) h
      (isClosed_le (by fun_prop) (by fun_prop))
      (hcore ((UnitaryGroup.mem_graph_generator x y).2 hxy))

end ComparisonTheorems.BulkGap
