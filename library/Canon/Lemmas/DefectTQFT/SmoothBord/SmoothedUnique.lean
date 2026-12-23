/-
Uniqueness of the smooth dual of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Independence
import Canon.Lemmas.Manifold.ArgmaxDiffeomorph
import Canon.Lemmas.Triangulation.SimplexDimension

/-!
# Uniqueness of the smooth dual

Smoothed barycentric coordinates of one triangulation form a convex set.  So a diffeomorphism that
is isotopic to the identity carries the strata of one choice to those of another one, and it does
not move the points near the boundary when both choices agree there.

## Main results

* `TriangulationB.convex_isSmoothed`
* `DefectTQFT.BordismTriangulation.IsSmoothed.exists_diffeomorph`
-/

open Set Filter Topology
open DefectTQFT (coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

section Convex

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {ε : ℝ}
  {l l' : M → Fin T.numVertices → ℝ} {x : M}

/-- The conditions on smoothed coordinates at a point are convex. -/
theorem IsSmoothedAt.convexComb (h : T.IsSmoothedAt ε l x) (h' : T.IsSmoothedAt ε l' x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : T.IsSmoothedAt ε (a • l + b • l') x where
  norm_sub_lt := by
    have h1 := convex_ball (coordinates T x) ε (mem_ball_iff_norm.2 h.norm_sub_lt)
      (mem_ball_iff_norm.2 h'.norm_sub_lt) ha hb hab
    exact mem_ball_iff_norm.1 h1
  deriv_pos c hc hs hv γ hγ := by
    have h1 := h.deriv_pos c hc hs hv γ hγ
    have h2 := h'.deriv_pos c hc hs hv γ hγ
    have h3 : HasDerivAt (fun r => ∑ v, c v * (a • l + b • l') (γ r) v) _ 0 :=
      (((differentiableAt_of_deriv_ne_zero h1.ne').hasDerivAt.const_mul a).add
        ((differentiableAt_of_deriv_ne_zero h2.ne').hasDerivAt.const_mul b)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring)
    rw [h3.deriv]
    rcases ha.eq_or_lt with rfl | ha
    · rw [show b = 1 by linarith]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)

end Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {T : TriangulationB M}
  {ε : ℝ}

variable (I T ε) in
/-- Smoothed coordinates form a convex set. -/
theorem convex_isSmoothed : Convex ℝ {l | T.IsSmoothed I ε l} :=
  fun _ h _ h' _ _ ha hb hab =>
    ⟨contMDiff_pi_space.2 fun v => (contMDiff_const.mul (contMDiff_pi_space.1 h.contMDiff v)).add
      (contMDiff_const.mul (contMDiff_pi_space.1 h'.contMDiff v)),
      fun x => (h.isSmoothedAt x).convexComb (h'.isSmoothedAt x) ha hb hab⟩

end TriangulationB

namespace DefectTQFT

/-- **Uniqueness of the smooth dual of a triangulated bordism.** Two choices of smoothed coordinates
with the same ends have the same strata, up to a diffeomorphism that keeps the orientation and the
collars up to some height. -/
theorem BordismTriangulation.IsSmoothed.exists_diffeomorph {m : ℕ}
    {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {t : BordismTriangulation W τ₁ τ₂}
    {lX : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
    {lY : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}
    {l l' : W.carrier → Fin t.toTriangulation.numVertices → ℝ}
    (h : t.IsSmoothed (smoothingError m) lX lY l) (h' : t.IsSmoothed (smoothingError m) lX lY l') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
      W.orientation.Preserves W.orientation ψ ∧
      (∃ δ > 0, (∀ p, p.1.1 0 < δ → ψ (W.inCollar p) = W.inCollar p) ∧
        ∀ p, p.1.1 0 < δ → ψ (W.outCollar p) = W.outCollar p) ∧
      (∀ x v, (∀ w, l' (ψ x) w ≤ l' (ψ x) v) ↔ ∀ w, l x w ≤ l x v) ∧
      ∀ x v w, (∀ u, l x u ≤ l x v) → (∀ u, l x u ≤ l x w) →
        ∀ᶠ y in 𝓝 x, l' (ψ y) v - l' (ψ y) w = l y v - l y w := by
  have hε : 0 < smoothingError m := by
    unfold smoothingError
    positivity
  have hcard (s) (hs : s ∈ t.toTriangulation.complex.faces) :
      4 * smoothingError m * s.card ≤ 1 := by
    have h1 := t.isOfClass.card_le_finrank hs
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : (s.card : ℝ) ≤ m + 2 := by exact_mod_cast h1
    unfold smoothingError
    rw [← mul_div_assoc, mul_one, ← div_div, div_self four_ne_zero, one_div, inv_mul_le_one₀]
    exacts [h2, by positivity]
  obtain ⟨δ₁, hδ₁, hi⟩ := h.exists_inCollar
  obtain ⟨δ₂, hδ₂, ho⟩ := h.exists_outCollar
  obtain ⟨δ₃, hδ₃, hi'⟩ := h'.exists_inCollar
  obtain ⟨δ₄, hδ₄, ho'⟩ := h'.exists_outCollar
  have hδ : 0 < min (min δ₁ δ₂) (min δ₃ δ₄) := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  obtain ⟨ψ, h0, h1, h2, h3⟩ := BordismB.exists_diffeomorph_keeping_argmax h.contMDiff h'.contMDiff
    hδ (fun p hp => by
      obtain ⟨⟨h1, -⟩, h3, -⟩ := by simpa only [lt_min_iff] using hp
      rw [hi p h1, hi' p h3]) (fun p hp => by
      obtain ⟨⟨-, h2⟩, -, h4⟩ := by simpa only [lt_min_iff] using hp
      rw [ho p h2, ho' p h4]) fun r hr x =>
      (TriangulationB.convex_isSmoothed _ _ _ h.toIsSmoothed h'.toIsSmoothed (sub_nonneg.2 hr.2)
        hr.1 (sub_add_cancel _ _)).affineIndependent_mfderiv t.isOfClass hε hcard x
  exact ⟨ψ, h0, ⟨_, hδ, h1, h2⟩, h3⟩

end DefectTQFT
