/-
The part of a handle order below its lower level is a part of the dotted model.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEndMap
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowOrder
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowPart
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelSystem
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Transfer

/-!
# The lower part of a handle order as a part of the dotted model

The filling below the lower level of a handle order is carried to the part of the dotted model
coming from its pole and its saddles, one for each saddle of index one of the order.

## Main results

* `BordismPresentation.Signature.exists_model_iso`: the filling in the model.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Canon hiding ClosedOrientedManifold
open Canon.DottedModel (field flow lowPair)

noncomputable section

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [CompactSpace X] {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → X → X} {a b : ℝ}

/-- The filling below the lower level of a handle order is isomorphic to a filling by the low part
of the dotted model, whose pole and saddles lie in the compact part off the slice. -/
theorem exists_model_iso (h : IsHandleOrder f V φ a b) {o : Manifold.Orientation (𝓡 4) X}
    {Y : BordismB.ClosedOrientedManifold 3} [Nonempty Y.carrier] {κ : Y.carrier → X}
    (hr : range κ = f ⁻¹' {a})
    (hA : IsFlowEnd φ V o (sublevelOrbits f φ a) {x | f x ≤ a} κ) :
    ∃ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin 4))) (κ' : Y.carrier → EuclideanSpace ℝ (Fin 4))
      (hA' : IsFlowEnd (flow k) (field k) (Manifold.Orientation.euclidean 4)
        (lowBasin (flow k) 0 fun j : Fin k => lowPair j) K κ'),
      (∀ j : Fin k, lowPair j ∈ K \ range κ') ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∈ K \ range κ' ∧
      Nonempty (Filling.Iso hA.filling hA'.filling) := by
  obtain ⟨p, hp, -⟩ := h.existsUnique_source
  have := h.finite_saddles
  obtain ⟨k, ⟨ι⟩⟩ := Finite.exists_equiv_fin {q // IsLinearZero V q 1}
  set v : Fin k → X := fun u => ι.symm u
  have hsys : IsLowSystem V φ p v :=
    { isFlow := h.isFlow
      contMDiff_field := h.isGradientLike.1
      source := hp
      saddle := fun u => (ι.symm u).2
      injective := Subtype.val_injective.comp ι.symm.injective
      branch := fun u => (h.isLowSystem hp).branch (ι.symm u) }
  have hlow : lowBasin φ p v = sublevelOrbits f φ a := by
    rw [sublevelOrbits, ← h.lowBasin_eq hp]
    ext x
    exact or_congr_right
      ⟨fun ⟨u, hu⟩ => ⟨ι.symm u, hu⟩, fun ⟨q, hq⟩ => ⟨ι q, by simpa [v] using hq⟩⟩
  have hp0 : f p < a := h.index_low p 0 hp zero_le_one
  have hv : ∀ u, f (v u) < a := fun u => h.index_low _ 1 (ι.symm u).2 le_rfl
  obtain ⟨e, e', N, ⟨he, he', hl, hl'⟩, -, hed, hed', he0, hev, ⟨-, -, hN, -⟩, hflow, -⟩ :=
    hsys.exists_diffeo (m := 3) (by norm_num) (DottedModel.isLowSystem k) o.toOther
      (standardOrientation 4)
      ((isOpen_lt h.isMorse.1.continuous continuous_const).mem_nhds
        (show p ∈ {x | f x < a} from hp0))
  rw [hlow] at he he' hl hed hflow
  set B := lowBasin (flow k) 0 fun j : Fin k => lowPair j
  have hB : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨Ψ, hxΨ, hΨ⟩ := (hed _ (he' hx)).1
    rw [← hl' hx, hΨ hxΨ]
    refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.map_nhds_eq hxΨ).ge (image_mem_map
      (inter_mem (hA.isOpen.mem_nhds (he' hx)) (Ψ.open_source.mem_nhds hxΨ)))) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_of_eq_of_mem (hΨ hz.2).symm (he hz.1)
  have hinv : ∀ x ∈ B, ∀ t, flow k t x ∈ B := fun x hx t =>
    have hlim : ∀ z, Tendsto (fun s => flow k s x) atBot (𝓝 z) →
        Tendsto (fun s => flow k s (flow k t x)) atBot (𝓝 z) := fun z H =>
      (H.comp (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun s =>
        DottedModel.flow_add k s t x
    hx.imp (hlim 0) (Exists.imp fun u => hlim _)
  have hκ : ∀ y, f (κ y) = a := fun y => hr.subset (mem_range_self y)
  obtain ⟨hA', hiso⟩ := hA.exists_iso_map (o' := Manifold.Orientation.euclidean 4)
    (DottedModel.isFlowOf_flow k) hB hinv ⟨he, he', hl, hl'⟩
    (fun x hx => ⟨(hed x hx).1, (Manifold.Orientation.preservesAt_iff_other _ _ e x).2 (by
      have := (hed x hx).2
      rw [← Manifold.Orientation.toOther_euclidean] at this
      exact this)⟩)
    fun y t ht => hflow _ (hA.mem y) (fun hy => (hκ y).not_lt (hN hy)) t ht
  have hmem : ∀ z ∈ sublevelOrbits f φ a, f z < a →
      e z ∈ e '' {x | f x ≤ a} \ range (e ∘ κ) := fun z hz hlt => by
    refine ⟨mem_image_of_mem e (show f z ≤ a from hlt.le), ?_⟩
    rintro ⟨y, hy⟩
    exact hlt.ne ((congrArg f (hl.injOn (hA.mem y) hz hy)).symm.trans (hκ y))
  refine ⟨k, _, _, hA', fun j => ?_, ?_, hiso⟩
  · exact hev j ▸ hmem (v j) ⟨0, by rw [h.isFlow.map_zero]; exact hv j⟩ (hv j)
  · exact he0 ▸ hmem p ⟨0, by rw [h.isFlow.map_zero]; exact hp0⟩ hp0

end BordismPresentation.Signature

end
