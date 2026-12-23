/-
Lifts of periodic curves and of their homotopies to a quotient covering.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of periodic curves and of their homotopies

Let `p : X → S` be the quotient covering map of an action of a group `G` on `X`.

* `IsQuotientCoveringMap.exists_smul_eq_of_comp_eq`: two continuous maps of a connected space
  to `X` with the same composition with `p` differ by one element of `G`.
* `IsQuotientCoveringMap.exists_lift_periodic_homotopy`: a homotopy `H (u, t)` of curves of
  period `1` in `S` lifts, from any lift of the curve `H (0, ·)`, to a homotopy `H'` of lines in
  `X` with `H' (u, t + 1) = g • H' (u, t)` for one element `g` of `G`.
-/

open Set Function

namespace IsQuotientCoveringMap

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  {p : X → S}

/-- Two continuous maps of a connected space to the total space of a quotient covering map
which have the same composition with the covering map differ by one element of the group. -/
theorem exists_smul_eq_of_comp_eq (hp : IsQuotientCoveringMap p G) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {f₁ f₂ : A → X} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (h : ∀ a, p (f₁ a) = p (f₂ a)) : ∃ g : G, ∀ a, f₁ a = g • f₂ a := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨1, fun a => (hA.false a).elim⟩
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (h a₀)
  have hsmul : ∀ x : X, p (g • x) = p x := fun x =>
    hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  refine ⟨g, fun a => congrFun (hp.isCoveringMap.eq_of_comp_eq h₁
    ((hp.continuous_const_smul g).comp h₂) (funext fun a => ?_) a₀ hg.symm) a⟩
  show p (f₁ a) = p (g • f₂ a)
  rw [hsmul, h]

/-- A homotopy `H (u, t)` of curves of period `1` in the base of a quotient covering map
lifts, from any continuous lift `K` of the curve `H (0, ·)`, to a homotopy `H'` of lines in
the total space such that `H' (u, t + 1) = g • H' (u, t)` for one element `g` of the group. -/
theorem exists_lift_periodic_homotopy (hp : IsQuotientCoveringMap p G) {H : ℝ × ℝ → S}
    (hH : Continuous H) (hper : ∀ u t, H (u, t + 1) = H (u, t)) {K : ℝ → X}
    (hK : Continuous K) (hKH : ∀ t, p (K t) = H (0, t)) :
    ∃ (H' : ℝ × ℝ → X) (g : G), Continuous H' ∧ (∀ q, p (H' q) = H q) ∧
      (∀ t, H' (0, t) = K t) ∧ ∀ u t, H' (u, t + 1) = g • H' (u, t) := by
  have cov := hp.isCoveringMap
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨H, hH⟩ (0, 0) (K 0)
    (hKH 0)
  have hFp' : ∀ q, p (F q) = H q := fun q => congrFun hFp q
  have hFK : (fun t : ℝ => F (0, t)) = K :=
    cov.eq_of_comp_eq (F.continuous.comp (Continuous.prodMk_right 0)) hK
      (funext fun t => by simp [hFp', hKH]) 0 hF0
  obtain ⟨g, hg⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := fun q : ℝ × ℝ => F (q.1, q.2 + 1))
    (f₂ := F) (F.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    F.continuous fun q => by rw [hFp', hFp', hper]
  exact ⟨F, g, F.continuous, hFp', fun t => congrFun hFK t, fun u t => hg (u, t)⟩

end IsQuotientCoveringMap
