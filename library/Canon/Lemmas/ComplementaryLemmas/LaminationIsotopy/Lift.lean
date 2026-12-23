/-
Lifts of maps homotopic to the identity to a covering.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps homotopic to the identity lift to equivariant maps

## Main result

* `ComplementaryLemmas.exists_equivariant_lift`: a self-map of the base of a covering by a group action
  that is homotopic to the identity lifts to a map that commutes with the group.
-/

open scoped unitInterval

namespace ComplementaryLemmas

/-- **A map homotopic to the identity lifts to an equivariant map**: the homotopy is lifted from
the identity of the covering space, and its end commutes with the group by uniqueness. -/
theorem exists_equivariant_lift {E Y G : Type*} [TopologicalSpace E] [TopologicalSpace Y] [Group G]
    [MulAction G E] {p : E → Y} (hp : IsQuotientCoveringMap p G) {f : C(Y, Y)}
    (hf : (ContinuousMap.id Y).Homotopic f) :
    ∃ F : C(E, E), (∀ x, p (F x) = f (p x)) ∧ ∀ (g : G) (x : E), F (g • x) = g • F x := by
  obtain ⟨H⟩ := hf
  have := hp.toContinuousConstSMul
  have hc := hp.isCoveringMap
  let K : C(I × E, Y) := ⟨fun q => H (q.1, p q.2), by have := hc.continuous; fun_prop⟩
  have hK : ∀ x, K (0, x) = p (ContinuousMap.id E x) := fun x => H.apply_zero (p x)
  have hlift : ∀ q, p (hc.liftHomotopy K (.id E) hK q) = K q := congrFun (hc.liftHomotopy_lifts ..)
  refine ⟨(hc.liftHomotopy K (.id E) hK).comp ((ContinuousMap.const E 1).prodMk (.id E)),
    fun x => (hlift _).trans (H.apply_one _), fun g x => ?_⟩
  let L : C(I × E, E) := ⟨fun q => g⁻¹ • hc.liftHomotopy K (.id E) hK (q.1, g • q.2), by fun_prop⟩
  have hL : L = hc.liftHomotopy K (.id E) hK := (hc.eq_liftHomotopy_iff' hK L).2
    ⟨funext fun q => ?_, fun a => ?_⟩
  · have := congrArg (fun M : C(I × E, E) => g • M (1, x)) hL
    simpa [L] using this
  · exact (hp.map_smul _).trans ((hlift _).trans (congrArg (fun y => H (q.1, y)) (hp.map_smul g)))
  · exact (congrArg (g⁻¹ • ·) (hc.liftHomotopy_zero K (.id E) hK (g • a))).trans (inv_smul_smul g a)

end ComplementaryLemmas
