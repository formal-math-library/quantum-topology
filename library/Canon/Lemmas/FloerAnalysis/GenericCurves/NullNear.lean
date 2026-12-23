/-
Null sets of parameters near a point of a space of solutions.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular

/-!
# Null sets of parameters near a solution

Sets of exceptional solutions for the parameters of a normed space: near a solution finitely many
directions make the parameters null that have an exceptional solution nearby.

## Main definitions

* `FloerAnalysis.GenericCurves.IsNullNear`: this property.

## Main results

* `FloerAnalysis.GenericCurves.IsNullNear.union`: it is inherited by unions.
* `FloerAnalysis.GenericCurves.IsNullNear.preimage`: and by inverse images.
-/

open Filter MeasureTheory Set Topology

namespace FloerAnalysis.GenericCurves

variable {P X Y ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace X]
  [TopologicalSpace Y] {E : ι → P} {c : P} {Z : Set X} {B B' : P → Set X} {o : X}

/-- Near the point `o`, at the points of `Z`, finitely many of the directions `E i` make the
parameters near `c` null for which there are points of `B` nearby. -/
def IsNullNear (E : ι → P) (c : P) (Z : Set X) (B : P → Set X) (o : X) : Prop :=
  ∃ Ys : Finset ι, ∃ O ∈ 𝓝 o, ∀ {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] P),
    (∀ i ∈ Ys, E i ∈ L.range) → ∀ v ∈ O ∩ Z, ∃ N ∈ 𝓝 v, ∃ δ > 0,
      volume {t | ‖t‖ < δ ∧ (B (c + L t) ∩ N).Nonempty} = 0

/-- It is enough to look at parameters near `c` and at points near `o`. -/
theorem IsNullNear.mono (h : IsNullNear E c Z B o)
    (hB : ∀ᶠ a in 𝓝 (c, o), a.2 ∈ B' a.1 → a.2 ∈ B a.1) : IsNullNear E c Z B' o := by
  obtain ⟨Ys, O, hO, h⟩ := h
  rw [nhds_prod_eq] at hB
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.1 hB
  refine ⟨Ys, O ∩ interior W, inter_mem hO (interior_mem_nhds.2 hW), fun {m} L hL v hv => ?_⟩
  obtain ⟨N, hN, δ, hδ, h0⟩ := h L hL v ⟨hv.1.1, hv.2⟩
  have hc : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), c + L t ∈ V :=
    (by fun_prop : Continuous fun t => c + L t).continuousAt.eventually_mem (by simpa using hV)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hc
  refine ⟨N ∩ interior W, inter_mem hN (isOpen_interior.mem_nhds hv.1.2), min δ ε,
    lt_min hδ hε, measure_mono_null (fun t ht => ?_) h0⟩
  obtain ⟨w, hw, hwN, hwW⟩ := ht.2
  exact ⟨ht.1.trans_le (min_le_left _ _), w, hVW (mk_mem_prod (hsub (mem_ball_zero_iff.2
    (ht.1.trans_le (min_le_right _ _)))) (interior_subset hwW)) hw, hwN⟩

/-- The union of two such families of sets is one. -/
theorem IsNullNear.union (h : IsNullNear E c Z B o) (h' : IsNullNear E c Z B' o) :
    IsNullNear E c Z (fun a => B a ∪ B' a) o := by
  classical
  obtain ⟨Ys, O, hO, h⟩ := h
  obtain ⟨Ys', O', hO', h'⟩ := h'
  refine ⟨Ys ∪ Ys', O ∩ O', inter_mem hO hO', fun {m} L hL v hv => ?_⟩
  obtain ⟨N, hN, δ, hδ, h0⟩ := h L (fun i hi => hL i (Finset.mem_union_left _ hi)) v
    ⟨hv.1.1, hv.2⟩
  obtain ⟨N', hN', δ', hδ', h0'⟩ := h' L (fun i hi => hL i (Finset.mem_union_right _ hi)) v
    ⟨hv.1.2, hv.2⟩
  refine ⟨N ∩ N', inter_mem hN hN', min δ δ', lt_min hδ hδ',
    measure_mono_null (fun t ht => ?_) (measure_union_null h0 h0')⟩
  obtain ⟨w, hw | hw, hwN⟩ := ht.2
  · exact .inl ⟨ht.1.trans_le (min_le_left _ _), w, hw, hwN.1⟩
  · exact .inr ⟨ht.1.trans_le (min_le_right _ _), w, hw, hwN.2⟩

/-- The inverse images under a map that is continuous near the point. -/
theorem IsNullNear.preimage {Z : Set Y} {B : P → Set Y} {f : X → Y}
    (h : IsNullNear E c Z B (f o)) (hf : ∀ᶠ x in 𝓝 o, ContinuousAt f x) :
    IsNullNear E c (f ⁻¹' Z) (fun a => f ⁻¹' B a) o := by
  obtain ⟨Ys, O, hO, h⟩ := h
  refine ⟨Ys, _, inter_mem (hf.self_of_nhds.preimage_mem_nhds hO) hf, fun {m} L hL v hv => ?_⟩
  obtain ⟨N, hN, δ, hδ, h0⟩ := h L hL (f v) ⟨hv.1.1, hv.2⟩
  refine ⟨_, hv.1.2.preimage_mem_nhds hN, δ, hδ, measure_mono_null (fun t ht => ?_) h0⟩
  obtain ⟨w, hw⟩ := ht.2
  exact ⟨ht.1, f w, hw⟩

end FloerAnalysis.GenericCurves
