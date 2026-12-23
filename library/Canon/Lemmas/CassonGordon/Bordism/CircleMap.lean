/-
Maps to the circle with the values of an integral cocycle.
-/
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.Covering.CircleMapRealisation

/-!
# Maps to the circle with the values of an integral cocycle

One cocycle of the circle is pulled back, by a suitable map, to a cocycle with the values on
cycles of any given integral cocycle of a compact space modelled on convex sets.

## Main results

* `Knot.CassonGordon.exists_circleCocycle`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Set
open scoped Real

noncomputable section

namespace Knot.CassonGordon

/-- **The cocycle of the circle.** -/
theorem exists_circleCocycle : ∃ aS : singularCochain Circle ℤ 1,
    aS ∈ singularCocyclesB ℤ Circle ℤ 1 ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F],
      (∀ x : X, ∃ C : Set F, Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source) →
      ∀ a ∈ singularCocyclesB ℤ X ℤ 1, ∃ ε : C(X, Circle), ∀ c, singularChainBoundary X 1 c = 0 →
        Finsupp.linearCombination ℤ aS (IsZeroSurgeryOfLift.chainImage ε c) =
          Finsupp.linearCombination ℤ a c := by
  let _ : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun g t => g.toAdd * (2 * π) + t
      one_smul := fun t => show ((0 : ℤ) : ℝ) * (2 * π) + t = t by simp
      mul_smul := fun g h t => show ((g.toAdd + h.toAdd : ℤ) : ℝ) * (2 * π) + t =
        g.toAdd * (2 * π) + (h.toAdd * (2 * π) + t) by push_cast; ring }
  have hsmul : ∀ (g : Multiplicative ℤ) (t : ℝ), g • t = g.toAdd * (2 * π) + t := fun _ _ => rfl
  let π₀ : C(ℝ, Circle) := ⟨Circle.exp, Circle.exp.continuous⟩
  have hπ : IsQuotientCoveringMap π₀ (Multiplicative ℤ) :=
    { toIsQuotientMap := isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective
      continuous_const_smul := fun g => continuous_const.add continuous_id
      apply_eq_iff_mem_orbit := fun {t t'} => by
        rw [show π₀ t = Circle.exp t from rfl, show π₀ t' = Circle.exp t' from rfl,
          Circle.exp_eq_exp]
        exact ⟨fun ⟨k, hk⟩ => ⟨Multiplicative.ofAdd k, by
          show (k : ℝ) * (2 * π) + t' = t
          rw [hk, add_comm]⟩, fun ⟨g, hg⟩ => ⟨g.toAdd, by
            rw [← hg]
            exact (hsmul g t').trans (add_comm _ _)⟩⟩
      disjoint := fun t => by
        refine ⟨Metric.ball t π, Metric.ball_mem_nhds t Real.pi_pos, fun g hg => ?_⟩
        obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := hg
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs hs'
        simp only [hsmul] at hs'
        have h1 : -1 < (g.toAdd : ℝ) := by nlinarith [Real.pi_pos]
        have h2 : (g.toAdd : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h3 : g.toAdd = 0 := by
          have h1' : -1 < g.toAdd := by exact_mod_cast h1
          have h2' : g.toAdd < 1 := by exact_mod_cast h2
          omega
        exact toAdd_eq_zero.1 h3 }
  obtain ⟨aS, haS, key⟩ := exists_coverCocycle hπ
  refine ⟨aS, haS, fun X _ _ _ F _ _ hX a ha => ?_⟩
  have := locallyPathConnectedSpace_of_convexModel hX
  obtain ⟨E, tE, actE, p, b, hp, hb, hbv⟩ := exists_isCocycleCover ha (exists_primitive_near hX ha)
  let _ : MulAction (Multiplicative ℤ) E := Multiplicative.mulAction
  have hq : IsQuotientCoveringMap p (Multiplicative ℤ) := hp.toMultiplicative
  obtain ⟨u, hu⟩ := Circle.exists_equivariant_height hq
  let G : C(E, ℝ) := ⟨fun e => 2 * π * u e, continuous_const.mul u.continuous⟩
  have hG : ∀ (g : Multiplicative ℤ) e, G (g • e) = g • G e := fun g e => by
    show 2 * π * u (g • e) = g.toAdd * (2 * π) + 2 * π * u e
    rw [hu]
    ring
  have hfac : Function.FactorsThrough (π₀.comp G) p := fun e e' h => by
    obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 h
    show π₀ (G (g • e')) = π₀ (G e')
    rw [hG, hπ.map_smul]
  exact ⟨hq.toIsQuotientMap.lift _ hfac, key E X p a b hq hb (fun g e => hbv g.toAdd e) G _ hG
    fun e => DFunLike.congr_fun (hq.toIsQuotientMap.lift_comp _ hfac) e⟩

end Knot.CassonGordon
