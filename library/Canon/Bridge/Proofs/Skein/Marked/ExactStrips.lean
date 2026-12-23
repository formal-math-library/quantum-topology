/-
Good links which are exactly the standard crossing in a chart.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodParam
import Canon.Bridge.Proofs.Skein.Marked.StraightCurves
import Canon.Bridge.Proofs.Skein.Marked.WideBands

/-!
# Exact strips

Framed curves whose points in a cube of a chart of space are the cores of the two strands of the
standard crossing, framed along the verticals of the chart, are, after a change of parameters,
the axis of a good link whose bands are exactly the two strips of the crossing there.

## Main definitions and results

* `Skein.MarkedBridge.IsExactStrip`: a band which runs exactly along a strip.
* `Skein.MarkedBridge.exists_exactStrips`: the good link.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- One of the bands runs exactly along the strip `σ` seen through `φ`, for parameters in
`[-7/2, 7/2]` and at full width. -/
def IsExactStrip {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧
    ((∃ i, ∀ t ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ s ∈ Icc (-1 : ℝ) 1,
        c i (t₀ + v * t, e * s) = φ (σ (t, s))) ∨
      ∃ j, ∀ t ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ s ∈ Icc (-1 : ℝ) 1,
        t₀ + v * t ∈ Ioo (0 : ℝ) 1 ∧ a j (t₀ + v * t, e * s) = φ (σ (t, s)))

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}

/-- **Exact strips.**  Curves whose only points in an open cube of a chart of space are the cores
of the two strands of the crossing, framed along the verticals of the chart, are, after a change
of parameters, the axis of a good link whose bands are exactly the standard crossing there. -/
theorem exists_exactStrips (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    (T : MarkedCurves F B) {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Function.Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1)
    (hcores : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      ((φ p ∈ (⋃ i, range fun t => (T.loop i t).proj) ∪
          ⋃ j, (fun t => (T.arc j t).proj) '' Icc 0 1) ↔
        ∃ X : ℝ, p = overStrip (X, 0) ∨ p = underStrip (X, 0)))
    (hloop : ∀ i t p, (∀ k, |p k| < 4) → (T.loop i t).proj = φ p →
      ∃ d : ℝ, d ≠ 0 ∧ (T.loop i t).vector =
        d • mfderiv (𝓡 3) thickeningModel φ p Canon.Skein.vertical)
    (harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (∀ k, |p k| < 4) → (T.arc j t).proj = φ p →
      ∃ d : ℝ, d ≠ 0 ∧ (T.arc j t).vector =
        d • mfderiv (𝓡 3) thickeningModel φ p Canon.Skein.vertical) :
    ∃ (loop : Fin T.numLoops → ℝ → FramedPoint F) (arc : Fin T.numArcs → ℝ → FramedPoint F)
      (c : Fin T.numLoops → ℝ × ℝ → F × ℝ) (a : Fin T.numArcs → ℝ × ℝ → F × ℝ),
      IsGoodParam B c a ∧ ∃ hT : IsAxis B c a loop arc,
      T.IsStep ⟨T.numLoops, T.numArcs, loop, arc, hT.1⟩ ∧
      (∀ i, range (loop i) = range (T.loop i)) ∧
      (∀ j, arc j '' Icc 0 1 = T.arc j '' Icc 0 1) ∧
      (∀ j b, (a j (endTime b, 0)).1 ∈ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0)) ∧
      IsExactStrip c a φ overStrip ∧ IsExactStrip c a φ underStrip ∧
      bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  have hlinesT : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint T.loop T.arc k t = φ p → ∃ w X, p = crossStrip w (X, 0) := by
    intro k t ht p hp e
    have hmem : φ p ∈ (⋃ i, range fun t => (T.loop i t).proj) ∪
        ⋃ j, (fun t => (T.arc j t).proj) '' Icc 0 1 := by
      cases k with
      | inl i => exact .inl (mem_iUnion.2 ⟨i, t, e⟩)
      | inr j => exact .inr (mem_iUnion.2 ⟨j, t, ht, e⟩)
    obtain ⟨X, h | h⟩ := (hcores p hp).1 hmem
    exacts [⟨0, X, h⟩, ⟨1, X, h⟩]
  have hmid : ∀ w, ∃ k, ∃ t ∈ coreDom k,
      curvePoint T.loop T.arc k t = φ (crossStrip w (0, 0)) := by
    intro w
    have h := (hcores (crossStrip w (0, 0))
      (abs_crossStrip_lt (by norm_num) (by norm_num) (by simp))).2
      (by
        rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
        exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩])
    rcases h with h | h
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inl i, t, mem_univ _, e⟩
    · obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inr j, t, ht, e⟩
  obtain ⟨loop, arc, hmc, hstep, hrl, hra, ι, τ, v, hW⟩ :=
    exists_straight_curves T hemb hsm hbij hint hlinesT hmid
  -- the straightened curves have the points and the framings of the given ones
  have hback : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), ∀ t ∈ coreDom k, ∃ t' ∈ coreDom k,
      Sum.elim loop arc k t = Sum.elim T.loop T.arc k t' := by
    rintro (i | j) t ht
    · obtain ⟨t', e⟩ : loop i t ∈ range (T.loop i) := hrl i ▸ mem_range_self t
      exact ⟨t', mem_univ _, e.symm⟩
    · obtain ⟨t', ht', e⟩ : arc j t ∈ T.arc j '' Icc 0 1 := hra j ▸ mem_image_of_mem _ ht
      exact ⟨t', ht', e.symm⟩
  have hcp : ∀ {l : Fin T.numLoops → ℝ → FramedPoint F} {r : Fin T.numArcs → ℝ → FramedPoint F}
      (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ),
      curvePoint l r k t = (Sum.elim l r k t).proj ∧
        curveVector l r k t = (Sum.elim l r k t).vector := by
    rintro l r (i | j) t <;> exact ⟨rfl, rfl⟩
  have hlines : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint loop arc k t = φ p → ∃ w X, p = crossStrip w (X, 0) := by
    intro k t ht p hp e
    obtain ⟨t', ht', e'⟩ := hback k t ht
    exact hlinesT k t' ht' p hp (by rw [(hcp k t').1, ← e', ← (hcp k t).1, e])
  have hvert : ∀ w X, |X| ≤ 39 / 10 → ∃ d : ℝ, d ≠ 0 ∧
      curveVector loop arc (ι w) (τ w + v w * X) =
        d • mfderiv (𝓡 3) thickeningModel φ (crossStrip w (X, 0)) Canon.Skein.vertical := by
    intro w X hX
    obtain ⟨t', ht', e'⟩ := hback (ι w) _ (interior_subset (hW.mem w X hX))
    have hp := abs_crossStrip_lt (w := w) (show (1 : ℝ) < 4 by norm_num)
      (hX.trans_lt (by norm_num)) (show |(0 : ℝ)| ≤ 4 by simp)
    have e : (Sum.elim T.loop T.arc (ι w) t').proj = φ (crossStrip w (X, 0)) := by
      rw [← e', ← (hcp _ _).1, hW.core_eq w X hX]
    rw [(hcp _ _).2, e']
    revert ht' e
    cases ι w with
    | inl i => exact fun _ e => hloop i t' _ hp e
    | inr j => exact fun ht' e => harc j t' ht' _ hp e
  -- thin bands, widened on the windows
  obtain ⟨c₀, a₀, hparam, hax, hlev0⟩ := exists_goodParam o hB ⟨_, _, loop, arc, hmc⟩
  obtain ⟨c, a, hg, hT, hproj, hexact, hball⟩ := exists_wide_bands o hparam hax
    (fun j t ht => by rw [hax.2.2.2.1 j t ht, hlev0 j t]) hemb hsm hbij hint hW hlines hvert
  have hends : ∀ j b, (a j (endTime b, 0)).1 ∈ B := fun j b => by
    rw [← hproj j _ (endTime_mem b)]
    exact hT.1.end_mem j b
  have hstrip : ∀ w, IsExactStrip c a φ (crossStrip w) := by
    intro w
    obtain ⟨e, he, hw⟩ := hexact w
    refine ⟨τ w, v w, e, hW.v_ne w, he, ?_⟩
    cases hι : ι w with
    | inl i =>
      refine .inl ⟨i, fun t ht s hs => ?_⟩
      simpa [hι] using hw t s (abs_le.2 ht) (abs_le.2 hs)
    | inr j =>
      refine .inr ⟨j, fun t ht s hs => ⟨?_, by simpa [hι] using hw t s (abs_le.2 ht) (abs_le.2 hs)⟩⟩
      have := hW.mem w t ((abs_le.2 ht).trans (by norm_num))
      rwa [hι, coreDom_inr, interior_Icc] at this
  exact ⟨loop, arc, c, a, hg, hT, hstep, hrl, hra, hends, hproj, hstrip 0, hstrip 1, hball⟩

end Skein.MarkedBridge
