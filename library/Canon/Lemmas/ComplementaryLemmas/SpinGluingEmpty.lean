/-
A spin bordism that is the image of another one under a gluing map is equivalent to it.
-/
import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory
import Canon.Lemmas.ComplementaryLemmas.OrientationPullback
import Canon.Lemmas.Manifold.CornerInverse

/-!
# Gluing a spin bordism to an empty one

When a spin bordism is glued to an empty one, the gluing map of the first piece is onto.  A gluing
map that is onto is a diffeomorphism, so with the spin structures compared along the gluing map the
result is equivalent to the first piece; a circle keeps its spin structure.

## Main results

* `exists_diffeomorph_of_range_eq_univ`: a gluing map that is onto is a diffeomorphism.
* `equiv_of_range_eq_univ`: the spin bordisms are then equivalent.
-/

open Function Set Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ComplementaryLemmas.SpinGluing

variable {n : ℕ}

/-- A smooth closed embedding between manifolds of one dimension with injective differentials is a
diffeomorphism when it is onto. -/
theorem exists_diffeomorph_of_range_eq_univ {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {j : M → N} (hj : ContMDiff I I ∞ j)
    (hc : Topology.IsClosedEmbedding j) (hd : ∀ x, Injective (mfderiv I I j x))
    (hr : range j = univ) : ∃ φ : Diffeomorph I I M N ∞, ⇑φ = j :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exists_diffeomorph_eq_of_isClosedMap hj ⟨hc.injective, range_eq_univ.1 hr⟩ hc.isClosedMap
    fun x => by
      obtain ⟨A, hA⟩ := OrientationPullback.exists_equiv_eq_mfderiv (I := I) hd x
      exact (funext hA : ⇑A = mfderiv I I j x) ▸ A.bijective

/-- **A spin bordism is equivalent to its image under a gluing map that is onto** and that lifts to
the spin structures, at the two ends as well. -/
theorem equiv_of_range_eq_univ {Y₀ Y₁ : SpinClosedManifold.{u} n} {W W' : SpinCobordism Y₀ Y₁}
    {j : W.toCobordism.W → W'.toCobordism.W}
    (hj : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j)
    (hc : Topology.IsClosedEmbedding j)
    (hd : ∀ x, Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j x))
    (hr : range j = univ) (hin : j ∘ W.toCobordism.inclIn = W'.toCobordism.inclIn)
    (hout : j ∘ W.toCobordism.inclOut = W'.toCobordism.inclOut)
    (h : W.spin.IsHomVia W'.spin j) : W.Equiv W' := by
  obtain ⟨φ, rfl⟩ := exists_diffeomorph_of_range_eq_univ hj hc hd hr
  exact ⟨φ, hin, hout, h⟩

/-- **Gluing to an empty bordism changes nothing.**  Let `W'` be covered by the images of `W` and of
an empty bordism, with the ends matched and the spin structure compared along the gluing map `j` of
`W`.  Then `W'` is equivalent to `W`. -/
theorem equiv_of_isEmpty {Y₀ Y₁ : SpinClosedManifold.{u} n} {W W' : SpinCobordism Y₀ Y₁}
    {V : SpinCobordism Y₁ Y₁} (hV : IsEmpty V.toCobordism.W)
    {j : W.toCobordism.W → W'.toCobordism.W} {j' : V.toCobordism.W → W'.toCobordism.W}
    (hj : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j)
    (hc : Topology.IsClosedEmbedding j)
    (hd : ∀ x, Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j x))
    (hr : range j ∪ range j' = univ) (hin : j ∘ W.toCobordism.inclIn = W'.toCobordism.inclIn)
    {F : W.spin.toSpinStructure.P → W'.spin.toSpinStructure.P}
    (hF : W.spin.toSpinStructure.IsLift W'.spin.toSpinStructure j F)
    (hFin : ∀ x, Cobordism.IsNormal W.toCobordism.inclIn 1 (Y₀.spin.proj x.1).1.1 x.2 →
      F (W.spin.liftIn x) =
        W'.spin.liftIn (x.1, tangentMap ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j x.2)) :
    W.Equiv W' := by
  have hY : IsEmpty Y₁.toClosedOrientedManifold := ⟨fun y => hV.false (V.toCobordism.inclIn y)⟩
  refine equiv_of_range_eq_univ hj hc hd ?_ hin (funext fun y => (hY.false y).elim)
    ⟨F, hF, hFin, fun x _ => (hY.false (Y₁.spin.proj x.1).1.1).elim⟩
  rwa [range_eq_empty j', union_empty] at hr

end ComplementaryLemmas.SpinGluing
