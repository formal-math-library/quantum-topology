/-
Piecewise-linear maps in general position to the zeros of another one.
-/
import Canon.Lemmas.PL.GenericValues
import Canon.Lemmas.StatementNotions.PLTopology.Affine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General position by a translation

Near some of its zeros the piecewise-linear map `f : E → F` moves at unit speed in suitable
directions, the same for all points near the zero.  A piecewise-linear map `h : X → E` can be
translated by a small vector `w` such that `x ↦ f (h x + w)` has such directions as well.

## Main results

* `PLTopology.exists_translation_forall_exists_section`.
-/

open Set Filter Topology MeasureTheory

namespace PLTopology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **General position by a translation.**  A small translation of the map `h` makes the composite
with `f` a coordinate along straight directions, near the points over zeros of this kind. -/
theorem exists_translation_forall_exists_section {f : E → F} (hf : IsPLOn f univ) {h : X → E}
    (hh : IsPLOn h univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E, ‖w‖ < ε ∧ ∀ x, f (h x + w) = 0 →
      (∃ v : F →ₗ[ℝ] E, ∀ᶠ p in 𝓝 (h x + w, (0 : F)), f (p.1 + v p.2) = f p.1 + p.2) →
        ∃ s : F →ₗ[ℝ] X, ∀ᶠ p in 𝓝 (x, (0 : F)),
          f (h (p.1 + s p.2) + w) = f (h p.1 + w) + p.2 := by
  have hfc : Continuous f := continuousOn_univ.1 hf.1
  have hhc : Continuous h := continuousOn_univ.1 hh.1
  -- countably many directions `v` are enough
  let U (v : F →ₗ[ℝ] E) : Set E := {z | ∀ᶠ p in 𝓝 (z, (0 : F)), f (p.1 + v p.2) = f p.1 + p.2}
  have hU (v : F →ₗ[ℝ] E) : IsOpen (U v) :=
    isOpen_setOfPred_eventually_nhds.preimage (by fun_prop : Continuous fun z : E => (z, (0 : F)))
  obtain ⟨D, hD, hDU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  let Θ (v : F →ₗ[ℝ] E) (q : E × X) : E := q.1 - v (f q.1) - h q.2
  have hΘ (v : F →ₗ[ℝ] E) : IsPLOn (Θ v) univ := by
    have h1 := isPLOn_of_isLinearMap (LinearMap.fst ℝ E X).isLinear univ
    have h2 := isPLOn_of_isLinearMap (LinearMap.snd ℝ E X).isLinear univ
    exact (h1.sub ((isPLOn_of_isLinearMap v.isLinear univ).comp (hf.comp h1 fun _ _ => mem_univ _)
      fun _ _ => mem_univ _)).sub (hh.comp h2 fun _ _ => mem_univ _)
  choose T hTc hTt hT using fun v => PL.exists_countable_forall_exists_section
    (continuousOn_univ.1 (hΘ v).1) fun q => by
      obtain ⟨A, hA⟩ := (hΘ v).2
      exact ⟨univ, univ_mem, A, hA⟩
  -- a general translation
  have hdense : Dense {w : E | ∀ L ∈ ⋃ v ∈ D, T v, w ∉ L} := by
    borelize E
    refine Measure.dense_of_ae (μ := (Measure.addHaar : Measure E)) ?_
    refine (ae_ball_iff (hD.biUnion fun v _ => hTc v)).2 fun L hL => ?_
    obtain ⟨v, -, hL⟩ := mem_iUnion₂.1 hL
    exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_affineSubspace _ L (hTt v L hL))
  obtain ⟨w, hw, hwd⟩ := Metric.dense_iff.1 hdense 0 ε hε
  refine ⟨w, by simpa using hw, fun x hx hv => ?_⟩
  obtain ⟨v, hvD, hv⟩ := mem_iUnion₂.1 (hDU.ge (mem_iUnion.2 hv))
  obtain ⟨V, hV⟩ := hT v (h x + w, x) fun L hL => by
    have h1 : Θ v (h x + w, x) = w := by simp [Θ, hx]
    rw [h1]
    exact hwd L (mem_iUnion₂.2 ⟨v, hvD, hL⟩)
  refine ⟨-(LinearMap.snd ℝ E X ∘ₗ V ∘ₗ v), ?_⟩
  have hVc : Continuous V := V.continuous_of_finiteDimensional
  have hvc : Continuous v := v.continuous_of_finiteDimensional
  -- the point of the graph over a given one
  let y (p : X × F) : E := h p.1 + w + (V (-v p.2)).1
  have h1 : Tendsto (fun p : X × F => ((h p.1 + w, p.1), -v p.2)) (𝓝 (x, 0))
      (𝓝 ((h x + w, x), 0)) := by
    have h : Continuous fun p : X × F => ((h p.1 + w, p.1), -v p.2) := by fun_prop
    simpa using h.tendsto (x, 0)
  have h2 : Tendsto (fun p : X × F => (y p, f (h p.1 + w) + p.2 - f (y p))) (𝓝 (x, 0))
      (𝓝 (h x + w, 0)) := by
    have h : Continuous fun p : X × F => (y p, f (h p.1 + w) + p.2 - f (y p)) := by
      simp only [y]
      fun_prop
    simpa [y] using h.tendsto (x, 0)
  filter_upwards [h1.eventually hV, h2.eventually hv] with p hp hp'
  have h3 : h (p.1 + (-(LinearMap.snd ℝ E X ∘ₗ V ∘ₗ v)) p.2) + w =
      y p + v (f (h p.1 + w) + p.2 - f (y p)) := by
    have h4 : (-(LinearMap.snd ℝ E X ∘ₗ V ∘ₗ v)) p.2 = (V (-v p.2)).2 := by simp
    have h5 : y p - v (f (y p)) - h (p.1 + (V (-v p.2)).2) =
      h p.1 + w - v (f (h p.1 + w)) - h p.1 + -v p.2 := hp
    rw [h4, map_sub, map_add, eq_sub_iff_add_eq.2 (sub_eq_iff_eq_add'.1 h5).symm]
    abel
  rw [h3, hp', add_sub_cancel]

end PLTopology
