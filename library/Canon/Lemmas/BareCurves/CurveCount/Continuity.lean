/-
The labels of the curves of a manifold of curves are continuous.
-/
import Canon.Lemmas.BareCurves.CurveCount.Basic
import Canon.Lemmas.BareCurves.CurveManifold.Basic
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Labels
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Labels on a manifold of curves

## Main results

* `BareCurves.IsCurveManifold.eventually_of_nearly`: nearby points belong to nearby maps.
* `BareCurves.IsCurveManifold.isManyContinuousAt_value`: the labels are continuous, up to order.
* `BareCurves.IsCurveManifold.isManyContinuousAt_labelDifference`: so is their difference from the
  parameters.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝓜 : Type} [TopologicalSpace 𝓜]

namespace IsCurveManifold

/-- **Nearby points** of the manifold belong to nearby maps. -/
theorem eventually_of_nearly {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J' : P → EndoField E X} {O : Set P} {κ : 𝓜 → OpenPartialHomeomorph 𝓜 P} {c : 𝓜 → P}
    {v : 𝓜 → BareMap (range i)} (h : IsCurveManifold i closes J' O κ c v) {t : ℝ}
    {u : BareMap (range i)} {x : 𝓜} (hx : (v x).IsIsomorphic u)
    (hv : ∀ᶠ y in 𝓝 x, IsNearlyHolomorphic (σ t) (J t) (v y)) {p : ℝ × BareMap (range i) → Prop}
    (hp : ∀ A, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u A, p (q.1, q.2.1)) :
    ∀ᶠ q in 𝓝 (t, x), p (q.1, v q.2) := by
  obtain ⟨A, hA⟩ := h.exists_tendsto x
  obtain ⟨e, he, hue⟩ := hx
  have h1 : Tendsto v (𝓝 x)
      ((nearly (σ t) (J t) u (A.map e.toEquiv.toEmbedding)).map Sigma.fst) := fun S hS => by
    have h2 : ∀ᶠ q in (v x).exactApproach A, IsNearlyHolomorphic (σ t) (J t) q.1 → q.1 ∈ S :=
      (BareMap.tendsto_exactApproach he hue A).eventually (mem_inf_principal.1 hS)
    have h3 : ∀ᶠ w in ((v x).exactApproach A).map Sigma.fst,
        IsNearlyHolomorphic (σ t) (J t) w → w ∈ S :=
      eventually_map.2 h2
    exact ((hA.eventually h3).and hv).mono fun y hy => hy.1 hy.2
  rw [nhds_prod_eq]
  refine (tendsto_id.prodMap h1).eventually (p := p) ?_
  rw [prod_map_right]
  exact eventually_map.2 (hp _)

variable {N m : ℕ} {D : Labels σ J (range i) N (Fin m → ℝ)} {ρ : ℝ → BareMap (range i) → ℝ}
  {J' : ℝ × (Fin m → ℝ) → EndoField E X} {O : Set (ℝ × (Fin m → ℝ))}
  {κ : 𝓜 → OpenPartialHomeomorph 𝓜 (ℝ × (Fin m → ℝ))} {c : 𝓜 → ℝ × (Fin m → ℝ)}
  {v : 𝓜 → BareMap (range i)}

section Value

variable (h : IsCurveManifold i closes J' O κ c v) (hρ : IsMapContinuous σ J (range i) ρ)
  (hD : ∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) {q : ℝ × 𝓜}
  (hq : 0 < ρ q.1 (v q.2)) (hv : ∀ᶠ x in 𝓝 q.2, IsNearlyHolomorphic (σ q.1) (J q.1) (v x))

include h hρ hD hq hv

/-- The labels are continuous, up to order. -/
theorem isManyContinuousAt_value :
    IsManyContinuousAt (fun q : ℝ × 𝓜 => D.value q.1 (v q.2)) q := fun ε hε => by
  have : Nonempty (v q.2).carrier := (h.isFreeCurve q.2).2.nonempty
  have h1 := h.eventually_of_nearly (x := q.2) (u := v q.2)
    ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩ hv
    (p := fun q' => ∃ π : Equiv.Perm (Fin N), ∀ k,
      ‖D.value q'.1 q'.2 (π k) - D.value q.1 (v q.2) k‖ ≤ ε / 2) fun A =>
        (D.eventually_exists_perm_value hρ hD hq A (half_pos hε)).mono fun q hq => hq.2
  exact h1.mono fun q' ⟨π, hπ⟩ => ⟨π, fun k => (hπ k).trans_lt (half_lt_self hε)⟩

/-- The difference between the parameters and the labels is continuous, up to order. -/
theorem isManyContinuousAt_labelDifference :
    IsManyContinuousAt (fun q : ℝ × 𝓜 => labelDifference D c v q.1 q.2) q := by
  refine (h.isManyContinuousAt_value hρ hD hq hv).comp (G := fun y => c y.2.2 - (y.2.1, y.1))
    fun k => .sub ?_ (by fun_prop)
  exact ContinuousAt.comp (x := (D.value q.1 (v q.2) k, q))
    (h.isOrientedAtlas.continuousAt (h.smoothAt q.2)) (continuousAt_snd.comp continuousAt_snd)

end Value

end IsCurveManifold

end BareCurves
