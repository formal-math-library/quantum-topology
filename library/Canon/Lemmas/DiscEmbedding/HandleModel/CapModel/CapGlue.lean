/-
Gluing the planar part and the bodies of the model of a cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapChild

/-!
# The map of the model of a cap

An embedding of the planar part of a cap and embeddings of the copies of the rest of its twisted
handles with their collars, equal on the halved circles and apart elsewhere, make an embedding
of the handle less the children.

## Main results

* `DiscEmbedding.CapModel.capPlace_mem_outer_iff`: the pieces meet over the halved circles.
* `DiscEmbedding.CapModel.exists_capGlue`: the glued map.
-/

open Set Metric Function Complex

noncomputable section

namespace DiscEmbedding

namespace CapModel

open StageHandle

variable {N : ℕ} {n : Fin N → ℤ} {φ : Fin N → ℂ → ℂ}

/-- A point of a copy of the handle is over the planar part only on the rim of the copy. -/
theorem capPlace_mem_outer_iff (j : Fin N) {u : ℂ × ℂ} (hu : u ∈ closedBall (0 : ℂ × ℂ) 1) :
    capPlace N j u ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1 ↔ ‖u.1‖ = 1 := by
  have hh : ‖(1 / 2 : ℝ) • u.1‖ = 1 / 2 * ‖u.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  constructor
  · rintro ⟨ho, -⟩
    refine (handle_bound hu).1.antisymm (not_lt.1 fun hlt => ho.2 j ⟨_, ?_, rfl⟩)
    rw [mem_ball_zero_iff]
    show ‖(1 / 2 : ℝ) • u.1‖ < 1 / 2
    linarith
  · intro h1
    refine ⟨⟨mem_closedBall_zero_iff.2 (norm_parallelDisc_lt j ?_).le, fun i => ?_⟩,
      mem_closedBall_zero_iff.2 (handle_bound hu).2⟩
    · show ‖(1 / 2 : ℝ) • u.1‖ ≤ 1
      linarith
    rintro ⟨a, ha, he⟩
    rw [mem_ball_zero_iff] at ha
    obtain rfl : i = j := by_contra fun hij =>
      parallelDisc_ne hij (by linarith) (b := (1 / 2 : ℝ) • u.1) (by linarith) he
    rw [parallelDisc_injective i he] at ha
    change ‖(1 / 2 : ℝ) • u.1‖ < 1 / 2 at ha
    linarith

/-- **The glued map.** -/
theorem exists_capGlue (hn : ∀ j, n j = 1 ∨ n j = -1) (hφ : ∀ j, IsDiscTurn (φ j))
    {X : Type*} [TopologicalSpace X] {E : ℂ × ℂ → X} {B : Fin N → ℂ × ℂ → X}
    (hEc : ContinuousOn E (outerDisc N ×ˢ closedBall 0 1))
    (hEi : InjOn E (outerDisc N ×ˢ closedBall 0 1))
    (hBc : ∀ j, ContinuousOn (B j) (collaredBody (n j)))
    (hBi : ∀ j, InjOn (B j) (collaredBody (n j)))
    (hglue : ∀ j, ∀ u ∈ collaredBody (n j), ‖u.1‖ = 1 → B j u = E (capPlace N j u))
    (hmeet : ∀ j, ∀ u ∈ collaredBody (n j), ∀ z ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1,
      E z = B j u → ‖u.1‖ = 1)
    (hsib : Pairwise (Disjoint on fun j => B j '' collaredBody (n j))) :
    ∃ H : ℂ × ℂ → X, ContinuousOn H (handleModel (capChild n φ)) ∧
      InjOn H (handleModel (capChild n φ)) ∧ EqOn H E (outerDisc N ×ˢ closedBall 0 1) ∧
      ∀ j, EqOn (H ∘ capPlace N j) (B j) (collaredBody (n j)) := by
  classical
  have hinj : ∀ j, InjOn (capPlace N j) (closedBall 0 1) := fun j =>
    (isLevelled_capPlace j).isHandleMap.injOn
  have hcont : ∀ j, ContinuousOn (capPlace N j) (closedBall 0 1) := fun j =>
    (isLevelled_capPlace j).isHandleMap.continuousOn
  have hsub := fun j => collaredBody_subset hn (n := n) j
  let H : ℂ × ℂ → X := fun z =>
    if z ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1 then E z
    else if h : ∃ j, z ∈ capPlace N j '' collaredBody (n j) then
      B h.choose (invFunOn (capPlace N h.choose) (closedBall 0 1) z)
    else E z
  have hout : EqOn H E (outerDisc N ×ˢ closedBall 0 1) := fun z hz => if_pos hz
  have hin : ∀ j, EqOn (H ∘ capPlace N j) (B j) (collaredBody (n j)) := fun j u hu => by
    by_cases ho : capPlace N j u ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1
    · rw [comp_apply, hout ho, hglue j u hu ((capPlace_mem_outer_iff j (hsub j hu)).1 ho)]
    · have hex : ∃ i, capPlace N j u ∈ capPlace N i '' collaredBody (n i) := ⟨j, u, hu, rfl⟩
      show H (capPlace N j u) = _
      simp only [H, if_neg ho, dif_pos hex]
      obtain ⟨v, hv, hvu⟩ := hex.choose_spec
      have hc : hex.choose = j := by_contra fun hij => parallelDisc_ne hij
        (handle_bound (isHandleMap_halfHandle.mapsTo (hsub _ hv))).1
        (handle_bound (isHandleMap_halfHandle.mapsTo (hsub _ hu))).1 (Prod.ext_iff.1 hvu).1
      rw [hc, (hinj j).leftInvOn_invFunOn (hsub j hu)]
  have hbody : ∀ j, IsCompact (collaredBody (n j)) := fun j =>
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset (isClosed_levelBody (n j))
      fun _ h => h.1).union
    (((isCompact_closedBall (0 : ℂ × ℂ) 1).inter_right
      (isClosed_le continuous_const continuous_fst.norm)).image_of_continuousOn
        ((continuousOn_levelKink (n j)).mono inter_subset_left))
  have hcl : ∀ j, IsClosed (capPlace N j '' collaredBody (n j)) := fun j =>
    ((hbody j).image_of_continuousOn ((hcont j).mono (hsub j))).isClosed
  have hHc : ∀ j, ContinuousOn H (capPlace N j '' collaredBody (n j)) := fun j => by
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    obtain ⟨v, hv, he⟩ := continuousOn_iff_isClosed.1 ((hBc j).congr (hin j)) t ht
    refine ⟨capPlace N j '' (v ∩ collaredBody (n j)),
      (((hbody j).inter_left hv).image_of_continuousOn
        ((hcont j).mono fun _ hu => hsub j hu.2)).isClosed, ?_⟩
    rw [← he, inter_eq_left.2 (image_mono inter_subset_right)]
    ext z
    constructor
    · rintro ⟨hzt, u, hu, rfl⟩
      exact ⟨u, ⟨hzt, hu⟩, rfl⟩
    · rintro ⟨u, ⟨hut, hu⟩, rfl⟩
      exact ⟨hut, u, hu, rfl⟩
  refine ⟨H, ?_, ?_, hout, hin⟩ <;> rw [handleModel_capChild hn hφ]
  · exact (hEc.congr hout).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion hcl hHc)
      (isCompact_outerDisc.isClosed.prod isClosed_closedBall) (isClosed_iUnion_of_finite hcl)
  have hmix : ∀ j, ∀ u ∈ collaredBody (n j), ∀ z ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1,
      E z = B j u → z = capPlace N j u := fun j u hu z hz he => by
    have h1 := hmeet j u hu z hz he
    exact hEi hz ((capPlace_mem_outer_iff j (hsub j hu)).2 h1) (he.trans (hglue j u hu h1))
  rintro z (hz | hz) w (hw | hw) he
  · rw [hout hz, hout hw] at he
    exact hEi hz hw he
  all_goals simp only [mem_iUnion, mem_image] at *
  · obtain ⟨j, v, hv, rfl⟩ := hw
    rw [hout hz, show H (capPlace N j v) = B j v from hin j hv] at he
    exact hmix j v hv z hz he
  · obtain ⟨i, u, hu, rfl⟩ := hz
    rw [hout hw, show H (capPlace N i u) = B i u from hin i hu] at he
    exact (hmix i u hu w hw he.symm).symm
  · obtain ⟨i, u, hu, rfl⟩ := hz
    obtain ⟨j, v, hv, rfl⟩ := hw
    rw [show H (capPlace N i u) = B i u from hin i hu,
      show H (capPlace N j v) = B j v from hin j hv] at he
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hsib hij) ⟨u, hu, rfl⟩ ⟨v, hv, he.symm⟩
    rw [hBi i hu hv he]

end CapModel

end DiscEmbedding
