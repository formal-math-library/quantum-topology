/-
Removing closed curves from a crossingless tangle diagram.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Crossingless
import Canon.Lemmas.TopManifold.FullDimensionClopen

/-!
# The closed curves of a crossingless tangle diagram

A tangle diagram without crossings has finitely many components.  If some of the closed curves are
removed, the others and the arcs are still a tangle diagram.

## Main definitions

* `BarNatan.TanglePicture.erase`: a crossingless tangle diagram without some of its closed curves.

## Main results

* `BarNatan.TanglePicture.components_properties`: the components are closed curves off the boundary
  and arcs that reach it.
* `BarNatan.TanglePicture.components_erase`: the components that are left.
-/

open Set Metric Topology

noncomputable section

namespace BarNatan

variable {k : ℕ}

namespace TanglePicture

variable {D D' : TanglePicture k} {O O' : Smoothing k}

/-- A tangle diagram is the union of its components. -/
theorem sUnion_components (D : TanglePicture k) : ⋃₀ D.components = D.curve := by
  refine Subset.antisymm (sUnion_subset ?_) fun z hz =>
    ⟨_, mem_image_of_mem _ hz, mem_connectedComponentIn hz⟩
  rintro _ ⟨z, -, rfl⟩
  exact connectedComponentIn_subset _ _

/-- Different components are disjoint. -/
theorem pairwiseDisjoint_components (D : TanglePicture k) : D.components.PairwiseDisjoint id := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne
  refine disjoint_left.2 fun x hx hx' => hne ?_
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

/-- A crossingless tangle diagram has finitely many components.  They are compact, and either closed
curves off the boundary or arcs that reach it. -/
theorem components_properties (hD : D.crossings = ∅) : D.components.Finite ∧
    ∀ A ∈ D.components, IsClosed A ∧ IsConnected A ∧ (Jordan.IsJordanCurve A → A ⊆ ball 0 1) ∧
      (¬ Jordan.IsJordanCurve A → (A ∩ sphere 0 1).Nonempty) := by
  obtain ⟨T, P, ψ, hψ, hd, h1, hc, hx, -⟩ := D.exists_drawing
  have : IsEmpty T.Crossing := range_eq_empty_iff.1 (image_eq_empty.1 (hx.trans hD))
  have hs : D.components = (ψ '' ·) '' P.arcs := by
    rw [← P.components_picture, components, components, ← hc, image_image, image_image]
    exact image_congr fun z hz => (ψ.image_connectedComponentIn hz).symm
  have hb : ψ '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, ψ.image_interior, hd]
  refine ⟨hs ▸ P.finite_arcs.image _, hs ▸ ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨h2, h3⟩ := P.isClosed_of_mem_arcs hA
  refine ⟨ψ.isClosedMap _ h2, h3.image _ ψ.continuous.continuousOn, fun hJ => ?_, fun hJ => ?_⟩
  · have h4 : Jordan.IsJordanCurve A := by simpa [← image_comp] using hJ.image ψ.symm
    rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
    exacts [hb ▸ image_mono (h.2.trans sdiff_subset), absurd h (h4.not_isArc _ _)]
  · rcases P.closed_or_ends A hA with h | ⟨q | y, _, h, -⟩
    · exact absurd (h.1.image ψ) hJ
    · have h4 : P.mark (.inl q) ∈ sphere 0 1 := by
        rw [P.mark_inl]
        simp
      have h5 : ψ '' sphere 0 1 = sphere 0 1 := by
        rw [← closedBall_sdiff_ball, image_sdiff ψ.injective, hd, hb]
      exact ⟨_, mem_image_of_mem ψ h.left_mem, h5 ▸ mem_image_of_mem ψ h4⟩
    · exact isEmptyElim y.1

/-- Closed curves run off the boundary. -/
theorem loops_subset_ball (hD : D.crossings = ∅) {K : Set ℂ} (hK : K ∈ D.loops) : K ⊆ ball 0 1 :=
  ((components_properties hD).2 K hK.1).2.2.1 hK.2

/-- The points off some of the components are the union of the others. -/
theorem sUnion_components_sdiff {S : Set (Set ℂ)} (hS : S ⊆ D.components) :
    ⋃₀ (D.components \ S) = D.curve \ ⋃₀ S := by
  have h : (D.components ∪ S).PairwiseDisjoint id := by
    rw [union_eq_self_of_subset_right hS]
    exact D.pairwiseDisjoint_components
  have h' := biUnion_sdiff_biUnion_eq h
  simp only [id, ← sUnion_eq_biUnion, sUnion_components] at h'
  exact h'.symm

/-- The crossingless tangle diagram `D` without some of its closed curves. -/
def erase (D : TanglePicture k) (hD : D.crossings = ∅) {S : Set (Set ℂ)} (hS : S ⊆ D.loops) :
    TanglePicture k :=
  have h := D.components_properties hD
  have hS' : S ⊆ D.components := hS.trans fun K hK => hK.1
  have hcl : IsClosed (⋃₀ S) := by
    rw [sUnion_eq_biUnion]
    exact (h.1.subset hS').isClosed_biUnion fun K hK => (h.2 K (hS' hK)).1
  { curve := D.curve \ ⋃₀ S
    crossings := ∅
    overpasses := ∅
    isClosed_curve := by
      rw [← sUnion_components_sdiff hS', sUnion_eq_biUnion]
      exact h.1.sdiff.isClosed_biUnion fun K hK => (h.2 K hK.1).1
    curve_subset := sdiff_subset.trans D.curve_subset
    encard_ends := by
      rw [← D.encard_ends, sdiff_eq, inter_right_comm]
      refine congrArg encard (inter_eq_left.2 ?_)
      rintro z ⟨-, hz⟩ ⟨K, hK, hzK⟩
      exact (mem_ball.1 (loops_subset_ball hD (hS hK) hzK)).ne hz
    one_notMem_curve := fun h => D.one_notMem_curve h.1
    finite_crossings := finite_empty
    crossings_subset := empty_subset _
    hasFlatChartAt := fun p hp _ =>
      (D.hasFlatChartAt p ⟨hp.1.1, hp.2⟩ (by simp [hD])).of_inter_eq hcl.isOpen_compl hp.1.2 (by
        rw [sdiff_eq, inter_assoc, inter_self])
    exists_axes := fun p hp => absurd hp (notMem_empty p)
    exists_halfAxis := fun p hp => by
      obtain ⟨e, he, h0, h⟩ := D.exists_halfAxis p ⟨hp.1.1, hp.2⟩
      exact ⟨e.restrOpen (⋃₀ S)ᶜ hcl.isOpen_compl, ⟨he, hp.1.2⟩, h0, fun z hz =>
        ⟨(h z hz.1).1, (and_iff_left hz.2).trans (h z hz.1).2⟩⟩ }

variable {S : Set (Set ℂ)}

/-- The components that are left. -/
theorem components_erase (hD : D.crossings = ∅) (hS : S ⊆ D.loops) :
    (D.erase hD hS).components = D.components \ S := by
  have h := D.components_properties hD
  have h1 : (D.erase hD hS).curve = ⋃₀ (D.components \ S) :=
    (sUnion_components_sdiff (hS.trans fun K hK => hK.1)).symm
  rw [components, h1]
  exact image_connectedComponentIn_sUnion h.1.sdiff (fun A hA =>
    ⟨(h.2 A hA.1).1, (h.2 A hA.1).2.1⟩)
    (D.pairwiseDisjoint_components.subset sdiff_subset)

/-- The component of a point that is left. -/
theorem connectedComponentIn_erase (hD : D.crossings = ∅) (hS : S ⊆ D.loops) {z : ℂ}
    (hz : z ∈ D.curve) (hz' : z ∉ ⋃₀ S) :
    connectedComponentIn (D.erase hD hS).curve z = connectedComponentIn D.curve z := by
  have h : connectedComponentIn (D.erase hD hS).curve z ∈ D.components \ S :=
    components_erase hD hS ▸ mem_image_of_mem _ ⟨hz, hz'⟩
  exact D.pairwiseDisjoint_components.elim_set h.1 (mem_image_of_mem _ hz) z
    (mem_connectedComponentIn ⟨hz, hz'⟩) (mem_connectedComponentIn hz)

/-- The closed curves that are left. -/
theorem loops_erase (hD : D.crossings = ∅) (hS : S ⊆ D.loops) :
    (D.erase hD hS).loops = D.loops \ S := by
  rw [loops, components_erase]
  ext K
  exact and_right_comm

end TanglePicture

end BarNatan
