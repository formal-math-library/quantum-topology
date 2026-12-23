/-
The fundamental group of the complement after one finger move.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Basic
import Canon.Lemmas.SimplyConnectedFour.Position.FingerMove
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift

/-!
# Loops in the complement of a pushed set

Let a closed set be the two planes of the model finger in a chart in an open set `W`, and a second
closed set the first plane and the graph, equal to the first off the box.  The complements in `W`
are those of two pairs of closed sets, one on each side of the plane `x = 1/2` of the chart, so
the loops off the first set map onto those off the second, keeping the free loops off the box,
and the two meridians get commuting images.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_hom_of_push`.
-/

open Set Topology
open SimplyConnectedFour.Finger (offBox box openBox corner_mem meridianFst meridianSnd plane graph
  fingerProfile IsFingerChart isProfile_fingerProfile fingerProfile_zero openBox_subset_box
  isOpen_openBox isCompact_box)
open FundamentalGroup (fromPath RepresentsLoop)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {M : Type*} [TopologicalSpace M] {W S S' : Set M} {e : ℂ × ℂ → M}

/-- Outside the open box the graph is the plane. -/
theorem mem_graph_iff_of_notMem {z : ℂ × ℂ} (hz : z ∉ openBox) : z ∈ graph ↔ z ∈ plane := by
  have hk := abs_le.1 (isProfile_fingerProfile.abs_le z.1.im z.2.im)
  refine and_congr_right fun h2 => ?_
  by_cases h : 3 ≤ |z.1.im| ∨ 3 ≤ |z.2.im|
  · rw [SimplyConnectedFour.Finger.fingerProfile_eq_one h]
  simp only [not_or, not_le] at h
  refine iff_of_false (fun h1 => hz ?_) fun h1 => hz ?_ <;>
    refine ⟨?_, by linarith [h.1], by simp [h2], by linarith [h.2]⟩
  · rw [h1, abs_lt]
    constructor <;> linarith
  · rw [h1]
    norm_num

/-- **Loops after a push.**  The loops off the first set map onto those off the pushed one. -/
theorem exists_hom_of_push [T2Space M] [LocallyPathConnectedSpace M] (hW : IsOpen W)
    (hSc : IsClosed S) (he : IsOpenEmbedding e) (heW : range e ⊆ W)
    (hS : IsPathConnected (W \ S)) (hin : ∀ z, e z ∈ S ↔ z.1 = 0 ∨ z ∈ plane)
    (hin' : ∀ z, e z ∈ S' ↔ z.1 = 0 ∨ z ∈ graph) (hout : S' \ e '' box = S \ e '' box)
    (f : C(offBox, ↥(W \ S))) (hf : ∀ z, (f z : M) = e z) :
    IsPathConnected (W \ S') ∧ ∃ (y' : ↥(W \ S'))
      (φ : FundamentalGroup ↥(W \ S) (f ⟨_, corner_mem⟩) →* FundamentalGroup ↥(W \ S') y'),
      Function.Surjective φ ∧ KeepsLoops (e '' box) φ ∧
      Commute (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
          (fromPath (Path.Homotopic.Quotient.mk meridianFst))))
        (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
          (fromPath (Path.Homotopic.Quotient.mk meridianSnd)))) := by
  have hco : Continuous fun z : ℂ × ℂ => z.1.re := Complex.continuous_re.comp continuous_fst
  have hm : ∀ (P : Set (ℂ × ℂ)) (z : ℂ × ℂ), e z ∈ e '' P ↔ z ∈ P := fun P z =>
    he.injective.mem_set_image
  set L := e '' {z | z.1.re < 1 / 2}
  set R := e '' {z | 1 / 2 < z.1.re}
  have hLR : Disjoint L R := disjoint_image_of_injective he.injective
    (disjoint_left.2 fun z (h1 : z.1.re < 1 / 2) (h2 : 1 / 2 < z.1.re) => by linarith)
  have hLo : IsOpen L := he.isOpenMap _ (isOpen_lt hco continuous_const)
  have hRo : IsOpen R := he.isOpenMap _ (isOpen_lt continuous_const hco)
  have hSe : IsClosed (Wᶜ ∪ S) := hW.isClosed_compl.union hSc
  set A := (Wᶜ ∪ S) \ R
  set B := (Wᶜ ∪ S) \ L
  set B' := B \ e '' openBox ∪ e '' (graph ∩ box)
  have hWS : ∀ z, e z ∈ Wᶜ ∪ S ↔ z.1 = 0 ∨ z ∈ plane := fun z => by
    simp [hin z, heW ⟨z, rfl⟩]
  have hB : ∀ z, e z ∈ B ↔ z ∈ plane := fun z => by
    simp only [B, L, mem_sdiff, hWS, hm, mem_ofPred_eq]
    refine ⟨fun h => h.1.resolve_left fun h0 => h.2 (by rw [h0]; norm_num), fun h => ?_⟩
    exact ⟨Or.inr h, by rw [h.2]; norm_num⟩
  have hB' : ∀ z, e z ∈ B' ↔ z ∈ graph := fun z => by
    simp only [B', mem_union, mem_sdiff, hm, hB, mem_inter_iff]
    by_cases hz : z ∈ openBox
    · simp [hz, openBox_subset_box hz]
    · simpa [hz, mem_graph_iff_of_notMem hz] using fun h _ => h
  have hk : IsFingerChart A B B' fingerProfile e :=
    ⟨he, isProfile_fingerProfile, fun y hy => fingerProfile_zero (by linarith), fun z => by
      simp only [A, R, mem_sdiff, hWS, hm, mem_ofPred_eq]
      refine ⟨fun h => h.1.resolve_right fun hp => h.2 (by rw [hp.2]; norm_num),
        fun h => ⟨Or.inl h, by rw [h]; norm_num⟩⟩, hB, hB', fun x hx => ?_⟩
  swap
  · have h1 : x ∉ e '' openBox := fun h => hx (image_mono openBox_subset_box h)
    have h2 : x ∉ e '' (graph ∩ box) := fun h => hx (image_mono inter_subset_right h)
    simp [B', h1, h2]
  have hAB : A ∪ B = Wᶜ ∪ S := by
    refine Subset.antisymm (union_subset sdiff_subset sdiff_subset) fun x hx => ?_
    by_cases h : x ∈ R
    · exact Or.inr ⟨hx, disjoint_right.1 hLR h⟩
    · exact Or.inl ⟨hx, h⟩
  have hAB' : A ∪ B' = Wᶜ ∪ S' := by
    ext x
    by_cases hb : x ∈ e '' box
    · obtain ⟨z, -, rfl⟩ := hb
      simp [hk.mem_fst z, hB' z, hin' z, heW ⟨z, rfl⟩]
    · have h1 : x ∈ A ∪ B' ↔ x ∈ A ∪ B := or_congr_right (hk.mem_iff_of_notMem x hb)
      rw [h1, hAB]
      exact or_congr_right ⟨fun h => (hout.superset ⟨h, hb⟩).1, fun h => (hout.subset ⟨h, hb⟩).1⟩
  have hTT : W \ S = (A ∪ B)ᶜ ∧ W \ S' = (A ∪ B')ᶜ := by
    simp [hAB, hAB', sdiff_eq]
  suffices key : ∀ T T' : Set M, T = (A ∪ B)ᶜ → T' = (A ∪ B')ᶜ → IsPathConnected T →
      ∀ f : C(offBox, T), (∀ z, (f z : M) = e z) → IsPathConnected T' ∧
        ∃ (y' : T') (φ : FundamentalGroup T (f ⟨_, corner_mem⟩) →* FundamentalGroup T' y'),
          Function.Surjective φ ∧ KeepsLoops (e '' box) φ ∧
          Commute (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
              (fromPath (Path.Homotopic.Quotient.mk meridianFst))))
            (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
              (fromPath (Path.Homotopic.Quotient.mk meridianSnd)))) from
    key _ _ hTT.1 hTT.2 hS f hf
  rintro T T' rfl rfl hT f hf
  obtain ⟨hUc, hC', -, φ, hφs, hφi, hcomm⟩ :=
    hk.exists_surjective_hom (hSe.sdiff hRo) (hSe.sdiff hLo) hT
  obtain rfl : f = (ContinuousMap.inclusion sdiff_subset).comp hk.outsideMap :=
    ContinuousMap.ext fun z => Subtype.ext (hf z)
  refine ⟨hC', _, φ, hφs, ?_, hcomm⟩
  intro g γ γ' hγ hγK hg
  let γ₀ : C(Circle, SimplyConnectedFour.Finger.outside A B e) :=
    ⟨fun z => ⟨γ z, (γ z).2, hγK z⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have : PathConnectedSpace (SimplyConnectedFour.Finger.outside A B e) :=
    isPathConnected_iff_pathConnectedSpace.1 hUc
  obtain ⟨g₀, hg₀⟩ := FundamentalGroup.exists_representsLoop (hk.outsideMap ⟨_, corner_mem⟩) γ₀
  have h1 : RepresentsLoop (FundamentalGroup.map (ContinuousMap.inclusion
      (sdiff_subset : SimplyConnectedFour.Finger.outside A B e ⊆ (A ∪ B)ᶜ)) _ g₀) γ := by
    have h := hg₀.map (ContinuousMap.inclusion
      (sdiff_subset : SimplyConnectedFour.Finger.outside A B e ⊆ (A ∪ B)ᶜ))
    exact h
  have h2 : RepresentsLoop (φ (FundamentalGroup.map (ContinuousMap.inclusion
      (sdiff_subset : SimplyConnectedFour.Finger.outside A B e ⊆ (A ∪ B)ᶜ)) _ g₀)) γ' := by
    have h := hg₀.map (ContinuousMap.inclusion hk.outside_subset)
    rw [show (ContinuousMap.inclusion hk.outside_subset).comp γ₀ = γ' from
      ContinuousMap.ext fun z => Subtype.ext (hγ z).symm] at h
    exact (congrArg (RepresentsLoop · γ') (hφi g₀)).mpr h
  exact h2.iff_isConj.2 (φ.map_isConj (h1.isConj hg))

end DiscEmbedding.PlumbedDiscs
