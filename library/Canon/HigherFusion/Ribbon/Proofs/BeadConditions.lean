import Canon.HigherFusion.Ribbon.Proofs.BeadCrossing
import Canon.HigherFusion.Ribbon.Proofs.BeadLevels
import Canon.HigherFusion.Ribbon.Proofs.PointwiseLocality
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# No beads or upright: two open conditions that cover the members upright at their beads

That the point over a time is no bead and that its label is upright are open conditions along
families, kept by new intervals, and they hold vacuously on the circles.  At a bead a label of a
member upright at its beads is upright, so at every time one of them holds.  When such families
move to thin position, those without beads and those with upright labels together include
locally in all.

## Main results

* `HigherFusion.Bead.isOpenAlongFamilies_beadCondition`
* `HigherFusion.Bead.isLocal_union_unbeadedSub_uprightSub_of_motions`
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (PathSpace regridLabels)
open TangleGeneral.Local (Sub IsLocal)
open CobordismLow (totalSet)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {c : ℕ}

/-- The upright labels form an open set. -/
theorem isOpen_setOf_isUpright : IsOpen ({z | IsUpright z} : Set (PathSpace (beadPlane S))) := by
  let A : Set (PathSpace (beadPlane S) × I) := {p | (p.1.1.2 p.2).1 verticalVector = verticalVector}
  have hγ : Continuous fun p : PathSpace (beadPlane S) × I ↦ p.1.1.2 p.2 :=
    continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd)
  have hA : IsClosed A :=
    isClosed_eq ((continuous_subtype_val.comp hγ).clm_apply continuous_const) continuous_const
  have h : ({z | IsUpright z} : Set (PathSpace (beadPlane S))) = (Prod.fst '' A)ᶜ := by
    ext z
    exact ⟨fun hz ⟨p, hp, hpz⟩ ↦ hz p.2 (hpz ▸ hp), fun hz τ hτ ↦ hz ⟨(z, τ), hτ, rfl⟩⟩
  rw [h]
  exact (isClosedMap_fst_of_compactSpace A hA).isOpen_compl

/-- The two conditions on the labels: no middle, and upright. -/
def beadGood (c : ℕ) (b : Bool) : Set (PathSpace (beadPlane S)) :=
  cond b {z | IsUpright z} {z | ¬ IsMiddle c z.1.1.2}

/-- Both are open. -/
theorem isOpen_beadGood (b : Bool) : IsOpen (beadGood (S := S) c b) := by
  cases b
  · exact (isClosed_setOf_isMiddle c).isOpen_compl.preimage
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  · exact isOpen_setOf_isUpright

/-- The conditions on the points of members: the label, if there is one, is good. -/
def beadCondition (b : Bool) {K : Fin (2 + 1) → ℕ} (μ : (uprightBeadModel S c).Member K)
    (e : Canon.Bordism.Ambient (2 + 1)) : Prop :=
  ∀ z ∈ TangMember.label μ e, z ∈ beadGood c b

/-- New intervals keep the conditions at the points inside them. -/
theorem isReadInBoxes_beadCondition :
    IsReadInBoxes (M := uprightBeadModel S c) fun b {_} μ e ↦ beadCondition b μ e :=
  fun b {_ _} _ _ μ _ he ↦ iff_of_eq (congrArg
    (fun o : Option (PathSpace (beadPlane S)) ↦ ∀ z ∈ o, z ∈ beadGood c b)
    (Labels.label_regridLabels_of_mem μ he))

/-- The conditions are open along families. -/
theorem isOpenAlongFamilies_beadCondition :
    IsOpenAlongFamilies (M := uprightBeadModel S c) fun b {_} μ e ↦ beadCondition b μ e := by
  intro b K l v p hp hq
  obtain ⟨w, hw, hwv⟩ := v.2.1.isTangFamily.exists_label
  have hU : IsOpen (w ⁻¹' beadGood c b) := (isOpen_beadGood b).preimage hw
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  -- near a point of the tangle by the label, near a point of a circle for lack of labels
  by_cases hp0 : p.1.1 = 0
  · have hp' : p ∈ totalSet (fun s ↦ (v.1 s).base) := by
      rcases hp with h | h
      · exact mem_iUnion.2 ⟨0, h⟩
      · exact absurd hp0 (fst_ne_zero_of_mem_beadCircle h.1)
    have hpV : p ∈ V := by
      have h : (⟨p, hp'⟩ : totalSet (fun s ↦ (v.1 s).base)) ∈ Subtype.val ⁻¹' V := by
        rw [hVU]
        exact hq _ (hwv ⟨p, hp'⟩).1
      exact h
    filter_upwards [hV.mem_nhds hpV] with q hqV _ z hz
    have hq' : q ∈ totalSet (fun s ↦ (v.1 s).base) := v.2.1.isTangFamily.mem_union hz
    have h : (⟨q, hq'⟩ : totalSet (fun s ↦ (v.1 s).base)) ∈ w ⁻¹' beadGood c b := by
      rw [← hVU]
      exact hqV
    obtain rfl := Option.some_injective _ ((hwv ⟨q, hq'⟩).1.symm.trans hz)
    exact h
  · filter_upwards [((isClosed_eq (continuous_fst.comp continuous_fst)
      continuous_const).isOpen_compl).mem_nhds hp0] with q hq0 _ z hz
    exact absurd (v.2.1.isTangFamily.fst_eq_zero _ _ (v.2.1.isTangFamily.mem_union hz)) hq0

/-- At every time one of the conditions holds on all points over it. -/
theorem exists_beadCondition {d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ}
    (v : ((uprightBeadModel S c).diagram.obj d) _⦋0⦌) (t : Fin (2 + 1) → ℝ) :
    ∃ b, ∀ e ∈ ((uprightBeadModel S c).base (v.1 (stdSimplex.vertex 0))).part 0,
      e.2 = t → beadCondition b (v.1 (stdSimplex.vertex 0)) e := by
  set s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  have key : ∀ {e : Canon.Bordism.Ambient (2 + 1)} {z}, TangMember.label (v.1 s₀) e = some z →
      e.2 = t → e = (0, t) := fun hz het ↦
    Prod.ext (v.2.1.isTangFamily.fst_eq_zero s₀ _ (v.2.1.isTangFamily.mem_union hz)) het
  by_cases h : ∀ z ∈ TangMember.label (v.1 s₀) (0, t), z ∈ beadGood c false
  · exact ⟨false, fun e _ het z hz ↦ h z (key hz het ▸ hz)⟩
  · push Not at h
    obtain ⟨z₀, hz₀, hm⟩ := h
    refine ⟨true, fun e _ het z hz ↦ ?_⟩
    obtain rfl := key hz het
    obtain rfl := Option.some_injective _ (hz₀.symm.trans hz)
    exact v.2.2 s₀ _ _ hz₀ (not_not.1 hm)

/-- A member meets a condition when all its labels are good. -/
theorem meetsAt_beadCondition_iff {P : Type} [TopologicalSpace P] {K : Fin (2 + 1) → ℕ}
    {v : P → TangMember (beadPlane S) K} (hv : (uprightBeadModel S c).IsFamily v) (b : Bool)
    (s : P) : MeetsAt (M := uprightBeadModel S c) (fun b {_} μ e ↦ beadCondition b μ e) b (v s) ↔
      ∀ e z, (v s).label e = some z → z ∈ beadGood c b := by
  refine ⟨fun h e z hz ↦ h e (Or.inl ?_) z hz, fun h e _ z hz ↦ h e z hz⟩
  have := hv.1.isTangFamily.mem_union hz
  rwa [Labels.union_eq_part] at this

/-- **No beads or upright, locally.** When families upright at their beads move to thin position,
those without beads and those with upright labels together include locally in all. -/
theorem isLocal_union_unbeadedSub_uprightSub_of_motions
    (hmove : HasThinningMotions (uprightBeadModel S c)) :
    IsLocal (Sub.union (unbeadedSub S c) (uprightSub S c)).ι := by
  have h := isLocal_iUnion_pointwiseSub isReadInBoxes_beadCondition
    isOpenAlongFamilies_beadCondition (kanComplex_uprightBeadModel S c) hmove
    exists_beadCondition
  have e : Sub.iUnion (pointwiseSub (isReadInBoxes_beadCondition (S := S) (c := c))) =
      Sub.union (unbeadedSub S c) (uprightSub S c) := by
    refine Sub.ext fun {d L} z ↦ ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inl fun s ↦ (meetsAt_beadCondition_iff z.2 false s).1 (hb s)
      · exact Or.inr fun s ↦ (meetsAt_beadCondition_iff z.2 true s).1 (hb s)
    · rintro (hz | hz)
      · exact ⟨false, fun s ↦ (meetsAt_beadCondition_iff z.2 false s).2 (hz s)⟩
      · exact ⟨true, fun s ↦ (meetsAt_beadCondition_iff z.2 true s).2 (hz s)⟩
  rwa [e] at h

end HigherFusion.Bead

end
