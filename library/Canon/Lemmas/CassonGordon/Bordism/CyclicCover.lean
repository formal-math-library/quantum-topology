/-
The cover of a cocycle of finite order on a closed oriented 3-manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Manifold.Orientation.Pullback

/-!
# The cyclic cover of a cocycle with values in `ℤ/m`

A cocycle of degree one with values in `ℤ/m` on a closed oriented 3-manifold `N` has a cover
which is itself a closed oriented 3-manifold, on which `ℤ/m` acts by diffeomorphisms.

## Main results

* `Knot.CassonGordon.exists_cyclicCover`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open Set Function BordismB

noncomputable section

namespace Knot.CassonGordon

/-- **The cover of a cocycle with values in `ℤ/m`** on a closed oriented 3-manifold. -/
theorem exists_cyclicCover (N : ClosedOrientedManifold 3) {m : ℕ} [NeZero m]
    {a : singularCochain N.carrier (ZMod m) 1}
    (ha : a ∈ singularCocyclesB ℤ N.carrier (ZMod m) 1) :
    ∃ (E : ClosedOrientedManifold 3) (_ : MulAction (Multiplicative (ZMod m)) E.carrier)
      (p : C(E.carrier, N.carrier)) (b : E.carrier → ZMod m),
      IsQuotientCoveringMap p (Multiplicative (ZMod m)) ∧ IsCocycleCover a p b ∧
      (∀ (g : Multiplicative (ZMod m)) e, b (g • e) = g.toAdd + b e) ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧ E.orientation.Preserves N.orientation p ∧
      ∀ g : Multiplicative (ZMod m), ContMDiff (𝓡 3) (𝓡 3) ∞ fun e : E.carrier => g • e := by
  have hX : ∀ x : N.carrier, ∃ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph N.carrier C, x ∈ Φ.source := fun x =>
    ⟨univ, convex_univ, (chartAt (EuclideanSpace ℝ (Fin 3)) x).transHomeomorph
      (Homeomorph.Set.univ _).symm, mem_chart_source _ x⟩
  have := locallyPathConnectedSpace_of_convexModel hX
  obtain ⟨E, tE, actE, p, b, hp, hb, hbv⟩ := exists_isCocycleCover ha (exists_primitive_near hX ha)
  let _ : MulAction (Multiplicative (ZMod m)) E := Multiplicative.mulAction
  have hq : IsQuotientCoveringMap p (Multiplicative (ZMod m)) := hp.toMultiplicative
  have hc : IsCoveringMap p := hq.isCoveringMap
  have : CompactSpace E := hq.compactSpace_of_finite
  have : T2Space E := hc.t2Space
  have hloc : IsLocalHomeomorph p := hc.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) E := hloc.pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ E := hloc.isManifold_pullbackChartedSpace (𝓡 3) ∞
  have hpd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞
  have hp1 : ContMDiff (𝓡 3) (𝓡 3) 1 p := hpd.contMDiff.of_le (by simp)
  have hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) p x) := fun x => by
    rw [← hpd.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact (hpd.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨⟨E, N.orientation.comap p hp1 hbij⟩, inferInstanceAs (MulAction _ E), p, b, hq, hb,
    fun g e => hbv g.toAdd e, hpd, Manifold.Orientation.preserves_comap _ p hp1 hbij, fun g => ?_⟩
  refine (hpd.contMDiff_comp_iff_left (hq.continuous_const_smul g)).1 ?_
  refine hpd.contMDiff.congr fun e => ?_
  exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩

end Knot.CassonGordon
