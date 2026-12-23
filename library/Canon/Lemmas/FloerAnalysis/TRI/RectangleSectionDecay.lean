/-
The section of a smooth rectangle is smooth and decays.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartProperty
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFramedSection

/-!
# The decay of the section of a rectangle

The section of a rectangle in a chart family along it is the inverse chart at the rectangle, so it
is smooth off the two punctures; for a rectangle of a family with moved coordinates it tends to zero
exponentially with its derivative in the four ends, as the rectangle converges so at its vertices.

## Main results

* `FloerAnalysis.IsRectangleSection.exists_norm_rep_le`: one bound below the radius everywhere.
* `FloerAnalysis.MultiAnalyticData.exists_hasPuncturedDecay_rectangle`: smoothness and decay.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology Real ENNReal
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Gauge GLUB

/-- Decay on the strip without the punctures at `0` and `h` only depends on the values there. -/
theorem Punctured.HasPuncturedDecay.congr_rectangle {d : ℕ} {h K k : ℝ}
    {f g : ℝ × ℝ → Fin d → ℂ} (hC : IsSpaced ({0, h} : Finset ℝ))
    (hg : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K k g)
    (he : EqOn f g (rectangleStrip h)) :
    Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K k f := by
  have heq : EqOn f g (Punctured.puncturedStrip ({0, h} : Finset ℝ)) := rectangleStrip_eq h ▸ he
  refine ⟨hg.contDiffOn.congr heq, fun x hx hx' => heq hx ▸ hg.edge_mem x hx hx',
    fun x hx hfar => ?_, fun c hc y hy hexp => ?_⟩
  · have hx' : x ∈ rectangleStrip h := rectangleStrip_eq h ▸ hx
    have hev : f =ᶠ[𝓝[HeegaardFloer.strip] x] g := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((Set.toFinite ({0, (0, h)} : Set (ℝ × ℝ))).isClosed.isOpen_compl.mem_nhds hx'.2)]
        with z hz hz'
      exact he ⟨hz, hz'⟩
    rw [heq hx, hev.fderivWithin_eq (he hx')]
    exact hg.main_le x hx hfar
  · have hlt : Real.exp (2 * Real.pi * y.2) < 1 / 12 := hexp.trans_lt (by norm_num)
    have hpt : ∀ {z : ℝ × ℝ}, z ∈ HeegaardFloer.strip → Real.exp (2 * Real.pi * z.2) < 1 / 12 →
        f (holoMap (cornerInv c) z) = g (holoMap (cornerInv c) z) := fun hz hz' =>
      heq (Punctured.cornerInv_closed_point hC ⟨c, hc⟩ hz.1 hz').1
    have hev : (fun w => f (holoMap (cornerInv c) w)) =ᶠ[𝓝[HeegaardFloer.strip] y]
        fun w => g (holoMap (cornerInv c) w) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Punctured.isOpen_deep.mem_nhds hlt)] with z hz hz'
      exact hpt hz hz'
    rw [hpt hy hlt, hev.fderivWithin_eq (hpt hy hlt)]
    exact hg.corner_le c hc y hy hexp

/-- The values of a section of a rectangle stay in a ball of radius less than that of the chart. -/
theorem IsRectangleSection.exists_norm_rep_le {d : ℕ} {X : Type*} {h ρ : ℝ}
    [TopologicalSpace X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {u : C(closedBall (0 : ℂ) 1, X)}
    {hC : IsSpaced ({0, h} : Finset ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ξ : Punctured.PuncturedSections d hC p}
    (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u) (hρ : 0 < ρ) :
    ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  refine ⟨max r 0, max_lt hr hρ, fun q => ?_⟩
  by_cases hq : q ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ)
  · exact (hle q (rectangleStrip_eq h ▸ hq)).trans (le_max_left _ _)
  · rw [Punctured.rep_of_notMem ξ hq, norm_zero]
    exact le_max_right _ _

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
include Δ hij hjl hlo hio

/-- **The section of a smooth rectangle is smooth off the punctures and decays.** -/
theorem exists_hasPuncturedDecay_rectangle
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hs : IsSmoothRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) J x y z v h u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (H : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
    {hC : IsSpaced ({0, h} : Finset ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ξ : Punctured.PuncturedSections D.d hC p}
    (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u) :
    ContDiffOn ℝ ∞ (Punctured.rep ξ) (rectangleStrip h) ∧
      ∃ K k, 0 < k ∧
        Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K k (Punctured.rep ξ) := by
  obtain ⟨hpos, hu, hf⟩ := hs
  have heq : EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u q)) (rectangleStrip h) :=
    fun q hq => (H.inverse_stripForm hξ hq).2.symm
  refine ⟨((H.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hf.contMDiffOn_stripForm)
    fun q hq => (H.inverse_stripForm hξ hq).1).contDiffOn).congr heq, ?_⟩
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have T := he i j hij
  obtain ⟨hx, hv, hy, hz⟩ :=
    Δ.rectangle_moved_bounds hij hjl hlo hio hJ hpos hu hP hf T.contMDiff
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨K, k, -, hk, hdec⟩ := H.exists_decay_of_form T hC hf.contMDiffOn_stripForm
    (fun t => hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
      (re_stripMap_pos_of_re_eq_one (by simp)).le)
    (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_lower t ht.le)
    (fun t ht ht' => by simpa [stripForm, Function.comp_def] using hf.edge_middle t ht.le ht'.le)
    (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_upper t ht.le)
    hx hv hy hz hr fun q hq =>
      ⟨(H.inverse_stripForm hξ hq).1, (H.inverse_stripForm hξ hq).2.symm ▸ hle q hq⟩
  exact ⟨K, k, hk, hdec.congr_rectangle hC heq⟩

end MultiAnalyticData

end FloerAnalysis
