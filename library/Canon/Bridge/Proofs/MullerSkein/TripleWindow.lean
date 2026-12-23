/-
Moves of the square of a planar window as moves of the whole marked surface.
-/
import Canon.Bridge.Proofs.MullerSkein.TriplePlane
import Canon.Bridge.Proofs.MullerSkein.Window
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Skein.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore

/-!
# Moves inside a window

A move of the square, carried by a planar window and continued by the identity, is a smooth
family of embeddings of the marked surface into itself.  Hence it carries every tangle to an
isotopic one.

## Main definitions and results

* `Canon.MarkedSurface.windowMove φ F`: the family on the surface;
* `Canon.MarkedSurface.IsPlanarWindow.isMarkedEmbedding_windowMove`: its members are embeddings
  of the marked surface;
* `Canon.MarkedSurface.IsPlanarWindow.comp_move`: a window after a move is a window.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
  {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A family of maps of the plane carried by a window and continued by the identity. -/
def windowMove (φ : EuclideanSpace ℝ (Fin 2) → S.carrier)
    (F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : S.carrier) :
    S.carrier :=
  extend φ (fun z => φ (F s z)) id x

/-- The support of a move is compact. -/
lemma isCompact_moveSupport : IsCompact moveSupport := by
  have h : moveSupport = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      univ.pi fun _ => Icc (-(7 / 8)) (7 / 8) := by
    ext q
    simp only [moveSupport, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The support lies in the open square. -/
lemma moveSupport_subset : moveSupport ⊆ modelSquare := fun _ hz i => (hz i).trans_lt (by norm_num)

namespace IsSquareMove

variable (h : IsSquareMove F)
include h

/-- Off the image of the support nothing moves. -/
lemma windowMove_of_notMem (s : ℝ) {x : S.carrier}
    (hφ : Injective φ) (hx : x ∉ φ '' moveSupport) : windowMove φ F s x = x := by
  by_cases hr : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hr
    rw [windowMove, hφ.extend_apply, h.fixed s z fun hz => hx (mem_image_of_mem φ hz)]
  · rw [windowMove, extend_apply' _ _ _ fun ⟨z, hz⟩ => hr ⟨z, hz⟩, id]

/-- Outside the square nothing moves. -/
lemma windowMove_of_notMem_square (s : ℝ) {x : S.carrier} (hφ : Injective φ)
    (hx : x ∉ φ '' modelSquare) : windowMove φ F s x = x :=
  h.windowMove_of_notMem s hφ fun hm => hx (image_mono moveSupport_subset hm)

/-- A member of a move is onto. -/
lemma surjective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Surjective (F s) := by
  have hfix : ∀ z : EuclideanSpace ℝ (Fin 2), 2 ≤ ‖z‖ → F s z = z := fun z hz =>
    h.fixed s z fun hm => by
      have h0 := hm 0
      have h1 := hm 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.le_sqrt (by norm_num) (by positivity),
        Real.norm_eq_abs, Real.norm_eq_abs] at hz
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have hrange : range (F s) =
      F s '' Metric.closedBall 0 2 ∪ {z | 2 ≤ ‖z‖} := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun z hz => ⟨z, hfix z hz⟩)
    rintro _ ⟨z, rfl⟩
    rcases le_total ‖z‖ 2 with hz | hz
    · exact .inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
    · exact .inr (by rw [hfix z hz]; exact hz)
  have hclosed : IsClosed (range (F s)) := hrange ▸
    (((isCompact_closedBall _ _).image (h.contDiff_apply s).continuous).isClosed.union
      (isClosed_le continuous_const continuous_norm))
  have hopen : IsOpenMap (F s) := isOpenMap_of_bijective_mfderiv
    ((h.contDiff_apply s).contMDiff.of_le (by simp)) fun z => by
      rw [mfderiv_eq_fderiv]
      have hdet : LinearMap.det (fderiv ℝ (F s) z).toLinearMap ≠ 0 := (h.det_pos s hs z).ne'
      exact (LinearMap.equivOfDetNeZero _ hdet).bijective
  exact range_eq_univ.1
    ((isClopen_iff.1 ⟨hclosed, hopen.isOpen_range⟩).resolve_left (range_nonempty _).ne_empty)

end IsSquareMove

namespace IsPlanarWindow

variable (hφ : IsPlanarWindow S φ) (h : IsSquareMove F)
include hφ h

omit h in
/-- The family on the surface is the given one in the coordinates of the window. -/
lemma windowMove_apply (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    windowMove φ F s (φ z) = φ (F s z) := by
  rw [windowMove, hφ.2.1.extend_apply]

/-- The family on the surface is smooth. -/
theorem contMDiff_windowMove :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.carrier => windowMove φ F q.1 q.2 := by
  rintro ⟨s, x⟩
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    have hinv : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : ℝ × S.carrier => invFun φ q.2) (s, φ z) :=
      (hφ.contMDiffAt_invFun z).comp (s, φ z) contMDiffAt_snd
    have hg : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun q : ℝ × S.carrier => φ (F q.1 (invFun φ q.2))) (s, φ z) :=
      (hφ.1 _).comp (s, φ z) (h.contDiff.contMDiff.contMDiffAt.comp (s, φ z)
        (contMDiffAt_fst.prodMk_space hinv))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [(hφ.isOpenMap.isOpen_range.preimage continuous_snd).mem_nhds
      (show ((s, φ z) : ℝ × S.carrier).2 ∈ range φ from mem_range_self z)] with q ⟨w, hw⟩
    rw [← hw, hφ.windowMove_apply, leftInverse_invFun hφ.2.1 w]
  · have hcl : IsClosed (φ '' moveSupport) :=
      (isCompact_moveSupport.image hφ.1.continuous).isClosed
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
      (show ((s, x) : ℝ × S.carrier).2 ∈ (φ '' moveSupport)ᶜ from
        fun hm => hx (image_subset_range _ _ hm))] with q hq
    exact h.windowMove_of_notMem q.1 hφ.2.1 hq

/-- A member of the family is smooth. -/
lemma contMDiff_windowMove_apply (s : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (windowMove φ F s) :=
  (hφ.contMDiff_windowMove h).comp (contMDiff_const.prodMk contMDiff_id)

/-- A member of the family is injective. -/
lemma injective_windowMove {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Injective (windowMove φ F s) := by
  have hr : ∀ x, windowMove φ F s x ∈ range φ ↔ x ∈ range φ := fun x => by
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      rw [hφ.windowMove_apply]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    · rw [h.windowMove_of_notMem s hφ.2.1 fun hm => hx (image_subset_range _ _ hm)]
  intro x y e
  by_cases hx : x ∈ range φ
  · obtain ⟨w, rfl⟩ : y ∈ range φ := (hr y).1 (e ▸ (hr x).2 hx)
    obtain ⟨z, rfl⟩ := hx
    rw [hφ.windowMove_apply, hφ.windowMove_apply] at e
    rw [h.injective s hs (hφ.2.1 e)]
  · have hy : y ∉ range φ := fun hy => hx ((hr x).1 (e ▸ (hr y).2 hy))
    rwa [h.windowMove_of_notMem s hφ.2.1 fun hm => hx (image_subset_range _ _ hm),
      h.windowMove_of_notMem s hφ.2.1 fun hm => hy (image_subset_range _ _ hm)] at e

/-- The map of the plane keeps the orientation of the window. -/
lemma preservesAt_comp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt
      (Manifold.Orientation.ofOther S.orientation) (fun z => φ (F s z)) z :=
  Manifold.Orientation.PreservesAt.comp (f := F s) (g := φ) (hφ.preserves _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (h.det_pos s hs z))
    ((hφ.1 _).mdifferentiableAt (by simp))
    ((h.contDiff_apply s).contMDiff.mdifferentiableAt (by simp))

/-- A member of the family preserves the orientation. -/
theorem preserves_windowMove {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Manifold.Orientation.ofOther S.orientation).Preserves
      (Manifold.Orientation.ofOther S.orientation) (windowMove φ F s) := by
  intro x
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    refine Manifold.Orientation.PreservesAt.of_comp_right (hφ.preserves z) ?_
      ((hφ.contMDiff_windowMove_apply h s).mdifferentiableAt (by simp))
      ((hφ.1 z).mdifferentiableAt (by simp))
    exact (hφ.preservesAt_comp h hs z).congr_of_eventuallyEq
      (.of_eq (funext fun w => (hφ.windowMove_apply s w).symm))
  · refine Manifold.Orientation.preservesAt_of_eventuallyEq_id _ ?_
    filter_upwards [(isCompact_moveSupport.image hφ.1.continuous).isClosed.isOpen_compl.mem_nhds
      fun hm => hx (image_subset_range _ _ hm)] with y hy
    exact h.windowMove_of_notMem s hφ.2.1 hy

/-- **The family consists of embeddings of the marked surface.** -/
theorem isMarkedEmbedding_windowMove {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    _root_.Skein.IsMarkedEmbedding (Manifold.Orientation.ofOther S.orientation)
      (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) S.marked
      (windowMove φ F s) := by
  have hfix : ∀ x, (x ∈ (𝓡∂ 2).boundary S.carrier ∨ x ∈ S.marked) →
      windowMove φ F s x = x := by
    intro x hx
    refine h.windowMove_of_notMem s hφ.2.1 ?_
    rintro ⟨z, -, rfl⟩
    rcases hx with hb | hm
    · exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hφ.2.2 z).1
    · exact (hφ.2.2 z).2.1 hm
  exact ⟨hφ.contMDiff_windowMove_apply h s, hφ.injective_windowMove h hs,
    hφ.preserves_windowMove h hs, fun x hx => (hfix x (.inl hx)).symm ▸ hx,
    fun x hx => (hfix x (.inr hx)).symm ▸ hx,
    fun x hx y hy e => by rwa [hfix x (.inr hx), hfix y (.inr hy)] at e⟩

/-- The family starts at the identity. -/
lemma windowMove_zero (x : S.carrier) : windowMove φ F 0 x = x := by
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    rw [hφ.windowMove_apply, h.zero]
  · exact h.windowMove_of_notMem 0 hφ.2.1 fun hm => hx (image_subset_range _ _ hm)

/-- A window after a member of a move is a window. -/
theorem comp_move {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IsPlanarWindow S (φ ∘ F s) := by
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (φ ∘ F s) := hφ.1.comp (h.contDiff_apply s).contMDiff
  refine ⟨hψ, hφ.2.1.comp (h.injective s hs), fun z => ⟨(hφ.2.2 _).1, (hφ.2.2 _).2.1, ?_⟩⟩
  have hp : (Manifold.Orientation.euclidean 2).PreservesAt
      (Manifold.Orientation.ofOther S.orientation) (φ ∘ F s) z := hφ.preservesAt_comp h hs z
  rw [← Manifold.Orientation.ofOther_toOther (Manifold.Orientation.euclidean 2),
    Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preservesAt_iff_other] at hp
  refine (isPositiveFrame_iff_preservesOrientationAt ?_).2 hp
  obtain ⟨A, hA, -⟩ := hφ.preservesAt_comp h hs z
  intro v w e
  exact A.injective ((hA v).trans (e.trans (hA w).symm))

end IsPlanarWindow

/-- **A move in a window gives isotopic tangles.** -/
theorem IsPlanarWindow.isotopicB_windowMove (hφ : IsPlanarWindow S φ) (h : IsSquareMove F)
    (T : _root_.Skein.StatedTangle (𝓡∂ 2) (S.marked : Set S.carrier) Unit) :
    T.IsotopicB (T.mapEmbedding
      (hφ.isMarkedEmbedding_windowMove h (right_mem_Icc.2 zero_le_one))) :=
  T.isotopicB_mapEmbedding_of_family (hφ.contMDiff_windowMove h)
    (fun _ ht => hφ.isMarkedEmbedding_windowMove h ht) (hφ.windowMove_zero h)

end Canon.MarkedSurface
