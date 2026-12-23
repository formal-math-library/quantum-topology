/-
Tangles that pass the circle at depth one clearly.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Separation

/-!
# Clear passages of the circle at depth one

A tangle passes the circle at depth one clearly when finitely many of its points lie over it, no
two over one point of the surface, on arcs with immersed shadow there.

## Main definitions

* `Skein.MarkedBridge.IsClear`
* `Skein.MarkedBridge.overInner`: the points of a tangle over the circle.

## Main results

* `Skein.MarkedBridge.IsBoundaryStrip.mem_outerCircle_iff_of_sameBoundaryEdge`: ends that slide
  along edges stay on their boundary circle.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

variable (π) in
/-- The points of a tangle over the circle at depth one. -/
def overInner (T : Tangle S.punctured) : Set (S.punctured × ℝ) :=
  {y ∈ T.image | (y.1 : S.carrier) ∈ innerCircle π}

variable (π) in
/-- The tangle meets the circle at depth one in finitely many points with distinct shadows, on
arcs with immersed shadow. -/
structure IsClear (T : Tangle S.punctured) : Prop where
  finite : (overInner π T).Finite
  injOn : InjOn Prod.fst (overInner π T)
  loop_notMem : ∀ i t, ((T.loop i t).proj.1 : S.carrier) ∉ innerCircle π
  immersed : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((T.arc i t).proj.1 : S.carrier) ∈ innerCircle π →
    shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0

/-- The part of the boundary in a collar is closed under moving along boundary edges. -/
lemma IsBoundaryStrip.mem_outerCircle_of_sameBoundaryEdge (hπ : IsBoundaryStrip S π)
    {x y : S.punctured} (h : SameBoundaryEdge x y) (hx : (x : S.carrier) ∈ outerCircle π) :
    (y : S.carrier) ∈ outerCircle π := by
  set E := Subtype.val '' connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x
  have hEb : E ⊆ S.boundary := image_subset_iff.2 fun z hz =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) x hz)
  have hEc : IsPreconnected E :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  have hsub : E ⊆ π '' (univ ×ˢ Ico (0 : ℝ) 1) := by
    refine hEc.subset_left_of_subset_union (v := (closedCollar π)ᶜ) hπ.isOpen_collar_lt_one
      hπ.isClosed_closedCollar.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono (prod_mono_right Ico_subset_Icc_self)))
      (fun z hz => ?_) ⟨x, mem_image_of_mem _ (mem_connectedComponentIn h.mem_boundary),
        image_mono (prod_mono_right (singleton_subset_iff.2 (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from
            ⟨le_rfl, one_pos⟩))) hx⟩
    by_cases hc : z ∈ closedCollar π
    · exact .inl (image_mono (prod_mono_right (singleton_subset_iff.2 (show (0 : ℝ) ∈ Ico (0 : ℝ) 1
        from ⟨le_rfl, one_pos⟩)))
        (hπ.mem_outerCircle_iff.2 ⟨hc, hEb hz⟩))
    · exact .inr hc
  have hy : (y : S.carrier) ∈ E := mem_image_of_mem _ h
  exact hπ.mem_outerCircle_iff.2
    ⟨image_mono (prod_mono_right Ico_subset_Icc_self) (hsub hy), hEb hy⟩

/-- Points of one boundary edge lie on the circle of a collar together. -/
lemma IsBoundaryStrip.mem_outerCircle_iff_of_sameBoundaryEdge (hπ : IsBoundaryStrip S π)
    {x y : S.punctured} (h : SameBoundaryEdge x y) :
    (y : S.carrier) ∈ outerCircle π ↔ (x : S.carrier) ∈ outerCircle π :=
  ⟨hπ.mem_outerCircle_of_sameBoundaryEdge h.symm, hπ.mem_outerCircle_of_sameBoundaryEdge h⟩

/-- Points of the boundary are off the circle at depth one. -/
lemma IsBoundaryStrip.notMem_innerCircle (hπ : IsBoundaryStrip S π) {x : S.carrier}
    (hx : x ∈ S.boundary) : x ∉ innerCircle π := fun ⟨p, hp, e⟩ =>
  one_ne_zero (hp.2.symm.trans ((hπ.mem_boundary_iff p
    ⟨trivial, by rw [hp.2]; exact zero_le_one, by rw [hp.2]; exact one_lt_two⟩).1 (e ▸ hx)))

end Skein.MarkedBridge
