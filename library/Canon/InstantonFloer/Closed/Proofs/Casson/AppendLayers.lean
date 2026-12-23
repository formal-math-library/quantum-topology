/-
Layers with further layers of time zero above them.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerCritical
import Canon.InstantonFloer.Closed.Proofs.Casson.SpaceChange
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists

/-!
# Appending layers of time zero

The layers of a word keep their heights when further letters follow it.  So a connection is
critical for a word with times exactly when it is critical for the longer word with the further
times zero, and the elements of the first terms of spaces with those layers as first data have the
same gradient.  Thus the times of a word may be read in a space that has more layers.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.isLayerCritical_append_zero_iff`: the same
  critical connections.
* `FarTopology.InstantonClosed.Casson.CollarLayers.gradient_firstTerms_append_zero`: the same
  gradients, as the change of the space of perturbations asks.
-/

noncomputable section

open InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o') {N L : ℕ}
  (T : Fin N → SU2Rep.TwistCurve g) (T₂ : Fin L → SU2Rep.TwistCurve g) (s : Fin N → ℝ)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The data of the letter `k` depend on its curve and place alone. -/
private theorem datum_congr {T₀ T₁ : SU2Rep.TwistCurve g} (h : T₀ = T₁) (c : ℝ) :
    (C.isLayer_layerMap e T₀ c).datum = (C.isLayer_layerMap e T₁ c).datum := by
  subst h
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- A letter of the first word keeps its layer in the longer word. -/
theorem datum_append_left (k : Fin N) :
    (C.isLayer_layerMap e (Fin.append T T₂ (k.castAdd L)) (layerHeight (k.castAdd L))).datum =
      (C.isLayer_layerMap e (T k) (layerHeight k)).datum :=
  C.datum_congr e (Fin.append_left T T₂ k) _

variable [T2Space M] [CompactSpace M]

/-- **Further layers of time zero do not change the critical connections.** -/
theorem isLayerCritical_append_zero_iff {A : Form M} :
    C.IsLayerCritical e (Fin.append T T₂) (Fin.append s 0) A ↔ C.IsLayerCritical e T s A := by
  refine and_congr_right fun hA => ⟨fun ⟨ν, hν, he⟩ => ?_, fun ⟨ν, hν, he⟩ => ?_⟩
  · refine ⟨fun k => ν (k.castAdd L), fun k => ?_, fun a x => ?_⟩
    · rw [← C.datum_append_left e T T₂ k]
      exact hν _
    · simpa [Fin.sum_univ_add] using he a x
  · have hex : ∀ j : Fin L, ∃ μ, IsGradient e ((C.isLayer_layerMap e
        (Fin.append T T₂ (j.natAdd N)) (layerHeight (j.natAdd N))).datum.eval e) A μ := fun j => by
      obtain ⟨Q, hQ⟩ := exists_perturbationSpace e (C.isLayer_layerMap e
        (Fin.append T T₂ (j.natAdd N)) (layerHeight (j.natAdd N))).datum
      exact ⟨Q.grad 0 A, hQ ▸ Q.isGradient 0 A hA⟩
    choose μ hμ using hex
    refine ⟨Fin.append ν μ, fun k => ?_, fun a x => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left ν μ, C.datum_append_left e T T₂ i]
        exact hν i
      · rw [Fin.append_right ν μ]
        exact hμ j
    · simpa [Fin.sum_univ_add] using he a x

omit [T2Space M] in
/-- **The same gradients in two spaces**: first terms of spaces whose first data are the layers
of a word and of a longer one, the further times zero, have the same gradient. -/
theorem gradient_firstTerms_append_zero {P Q : PerturbationFamily e}
    (hP : ∀ k : Fin N, P.data k = (C.isLayer_layerMap e (T k) (layerHeight k)).datum)
    (hQ : ∀ k : Fin (N + L),
      Q.data k = (C.isLayer_layerMap e (Fin.append T T₂ k) (layerHeight k)).datum)
    {A : Form M} (hA : IsConnection A) :
    P.gradient (firstTerms P N s) A = Q.gradient (firstTerms Q (N + L) (Fin.append s 0)) A :=
  gradient_firstTerms_eq_of_data (fun i hi =>
    (hP ⟨i, hi⟩).trans <| (C.datum_append_left e T T₂ ⟨i, hi⟩).symm.trans
      (hQ (Fin.castAdd L ⟨i, hi⟩)).symm) s hA

end FarTopology.InstantonClosed.Casson.CollarLayers

end
