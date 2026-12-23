/-
Critical connections of a word of layers on a collar.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerHolonomy
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerStack

/-!
# Critical connections of layers

A connection is critical for a word of layers with times when `*F_A` plus the times times the
gradients of the layers vanishes.  Then it is flat off the discs of radius `1/2` of the layers, so
on the first side with the collar below the height `1/2` and on the second side above the last
layer.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.IsLayerCritical`: critical connections.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.IsLayerCritical.starCurvature_eq_zero`.
-/

noncomputable section

open Set Metric Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}

/-- The points of the collar whose height is in the set `J`. -/
def heights (C : CollarLayers o g) (J : Set ℝ) : Set M :=
  C.collar '' (univ ×ˢ J)

variable [MeasurableSpace M] [BorelSpace M] (C : CollarLayers o g)
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o') {N : ℕ}

/-- The connection `A` is critical for the layers of the word `T` with the times `s`. -/
def IsLayerCritical (T : Fin N → SU2Rep.TwistCurve g) (s : Fin N → ℝ) (A : Form M) : Prop :=
  IsConnection A ∧ ∃ ν : Fin N → Form M,
    (∀ k : Fin N, IsGradient e
      ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k)) ∧
    ∀ a x, starCurvature e A a x + ∑ k, s k • ν k a x = 0

omit [MeasurableSpace M] [BorelSpace M] in
/-- A point at a height is in the collar at one height only. -/
theorem collar_mem_heights {J : Set ℝ} {p : C.surface} {h : ℝ} :
    C.collar (p, h) ∈ C.heights J ↔ h ∈ J :=
  ⟨fun ⟨_, hq, he⟩ => by obtain rfl := C.injective he; exact hq.2,
    fun h' => ⟨(p, h), ⟨mem_univ p, h'⟩, rfl⟩⟩

variable {C e} {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ} {A : Form M}

variable [T2Space M] [CompactSpace M]

/-- Off the discs of the layers a critical connection is flat. -/
theorem IsLayerCritical.starCurvature_eq_zero (hA : C.IsLayerCritical e T s A) {x : M}
    (hx : ∀ k : Fin N, x ∉ C.heights (Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)))
    (a : Fin 3) : starCurvature e A a x = 0 := by
  obtain ⟨hAc, ν, hν, he⟩ := hA
  have h0 : ∀ k, ν k a x = 0 := fun k =>
    (C.isLayer_layerMap e (T k) _).gradient_eq_zero hAc (hν k) (fun hm => by
      obtain ⟨p, h, rfl, hh⟩ := C.exists_height_of_mem e _ _ hm
      exact hx k (C.collar_mem_heights.2 hh)) a
  simpa [h0] using he a x

/-- The first side with the collar below the first layer. -/
theorem IsLayerCritical.starCurvature_eq_zero_below (hA : C.IsLayerCritical e T s A) {x : M}
    (hx : x ∈ C.U ∪ C.heights (Iio (1 / 2))) (a : Fin 3) : starCurvature e A a x = 0 := by
  refine hA.starCurvature_eq_zero (fun k hk => ?_) a
  obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := hk
  have h1 : 1 / 2 ≤ h := by
    have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    simp only [layerHeight, mem_Icc] at hh
    linarith [hh.1]
  rcases hx with hx | hx
  · linarith [(C.collar_mem_left p h).1 hx]
  · linarith [mem_Iio.1 (C.collar_mem_heights.1 hx)]

/-- The second side above the last layer. -/
theorem IsLayerCritical.starCurvature_eq_zero_above (hA : C.IsLayerCritical e T s A) {x : M}
    (hx : x ∉ C.U ∪ C.heights (Icc 0 (2 * N - 1 / 2))) (a : Fin 3) :
    starCurvature e A a x = 0 := by
  refine hA.starCurvature_eq_zero (fun k hk => hx (Or.inr ?_)) a
  obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := hk
  have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  simp only [layerHeight, mem_Icc] at hh
  exact C.collar_mem_heights.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end
