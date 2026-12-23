/-
The places on a surface where a round upper circle can grow fingers.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersPlane
import Canon.Lemmas.ComparisonTheorems.HatHomology.RoundPair
import Canon.Lemmas.FloerAnalysis.BP.SidedFingerStart
import Canon.Lemmas.Manifold.MovePoints

/-!
# The places of two fingers around a tube

The upper circle of a round pair separates the new basepoint from the old one of the ring.  On the
side of the new one the lower circle of the pair cuts off the tip, on the other side the half moon.
What is left of both sides stays connected, and with a small box about the leftmost and the
rightmost point of the upper circle it forms two disjoint connected sets off the lower circle.

## Main definitions

* `ComparisonTheorems.HatHomology.leftPlace`, `ComparisonTheorems.HatHomology.rightPlace`: the two sets.

## Main results

* `ComparisonTheorems.HatHomology.IsRoundPair.isPreconnected_places`: they are connected.
* `ComparisonTheorems.HatHomology.IsRoundPair.disjoint_places`: they are disjoint.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

section Ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : ℂ → S}

/-- Open parts of a ring are open in the surface. -/
theorem IsRing.isOpen_image (hφ : IsRing φ) {V : Set ℂ} (hV : IsOpen V)
    (h : V ⊆ closedBall 0 2 \ {0}) : IsOpen (φ '' V) :=
  let ⟨_, hO, hφ⟩ := hφ
  hφ.isOpen_image hV (h.trans (sdiff_subset_sdiff_left hO))

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The map of a ring is continuous. -/
theorem IsRing.continuousOn (hφ : IsRing φ) : ContinuousOn φ (closedBall 0 2 \ {0}) :=
  let ⟨_, hO, hφ⟩ := hφ
  hφ.contMDiffOn.continuousOn.mono (sdiff_subset_sdiff_left hO)

/-- A connected open set stays connected without a closed part of a ring, if in the ring this only
takes away a part of an open set that stays connected. -/
theorem IsRing.isPreconnected_diff_image [T2Space S] (hφ : IsRing φ) {K : Set S}
    (hK : IsPreconnected K) {V Q : Set ℂ} (hV : IsOpen V) (hVφ : V ⊆ closedBall 0 2 \ {0})
    (hVK : φ '' V ⊆ K) (hQ : IsCompact Q) (hQφ : Q ⊆ closedBall 0 2 \ {0})
    (hKQ : ∀ v ∈ Q, φ v ∈ K → v ∈ V) (hVQ : IsPreconnected (V \ Q)) :
    IsPreconnected (K \ φ '' Q) := by
  refine hK.diff_of_pieces (N := fun _ : Unit => φ '' V)
    (hQ.image_of_continuousOn (hφ.continuousOn.mono hQφ)).isClosed
    (fun _ => hφ.isOpen_image hV hVφ) (fun _ => hVK) (fun i i' h => absurd rfl h) ?_ fun _ => ?_
  · rintro _ ⟨hx, v, hv, rfl⟩
    exact mem_iUnion.2 ⟨(), mem_image_of_mem φ (hKQ v hv hx)⟩
  · have he : φ '' V \ φ '' Q = φ '' (V \ Q) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨v, hv, rfl⟩, hn⟩
        exact ⟨v, ⟨hv, fun hQ => hn (mem_image_of_mem φ hQ)⟩, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨mem_image_of_mem φ hv.1, fun hn =>
          hv.2 ((hφ.injOn.mem_image_iff hQφ (hVφ hv.1)).1 hn)⟩
    rw [he]
    exact hVQ.image φ (hφ.continuousOn.mono (sdiff_subset.trans hVφ))

end Ring

variable {D : PointedDiagram} {Z : Set D.Surface} {P : PairData D} {φ : ℂ → D.Surface}

/-- The component of a point off the upper circles and the new one. -/
abbrev upperSide (P : PairData D) (q : D.Surface) : Set D.Surface :=
  connectedComponentIn (range P.b ∪ ⋃ i, range (D.upper i))ᶜ q

/-- A component off the upper circles holds at most one basepoint. -/
theorem eq_of_mem_upperSide (P : PairData D) {m n : Fin (D.k + 1)} {x : D.Surface}
    (hm : x ∈ upperSide P ((Fin.cons P.p D.w : Fin (D.k + 1) → D.Surface) m))
    (hn : x ∈ upperSide P ((Fin.cons P.p D.w : Fin (D.k + 1) → D.Surface) n)) : m = n := by
  have hself : ∀ {q : D.Surface}, x ∈ upperSide P q → q ∈ upperSide P x := fun {q} hq =>
    (connectedComponentIn_eq hq).le
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hq⟩))
  exact (P.upper_component x (connectedComponentIn_subset _ _ hm)).unique (hself hm) (hself hn)

/-- The place of the finger from the leftmost point of the upper circle: a box about this point and
the side of the new basepoint without the tip and without the points of `M`. -/
def leftPlace (P : PairData D) (φ : ℂ → D.Surface) (M : Set D.Surface) : Set D.Surface :=
  (upperSide P (φ 1) \ φ '' (closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1)) \ M ∪ φ '' leftBox

/-- The place of the finger from the rightmost point of the upper circle: a box about this point and
the side of the old basepoint without the half moon and without the points of `M`. -/
def rightPlace (P : PairData D) (φ : ℂ → D.Surface) (M : Set D.Surface) : Set D.Surface :=
  (upperSide P (φ (-1)) \ φ '' (closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1)) \ M ∪ φ '' rightBox

namespace IsRoundPair

/-- The circles of the diagram in the ring of a round pair. -/
theorem mem_iff (h : IsRoundPair Z P φ) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 2 \ {0}) :
    (φ v ∈ range P.a ↔ v ∈ sphere (-(1 / 2) : ℂ) 1) ∧
      (φ v ∈ range P.b ↔ v ∈ sphere (1 / 2 : ℂ) 1) ∧
      (φ v ∉ ⋃ i, range (D.lower i)) ∧ (φ v ∉ ⋃ i, range (D.upper i)) ∧ φ v ∉ Z ∧
      ∀ m, φ v = D.w m → v = -1 := by
  have hv' : v ∈ closedBall (0 : ℂ) 2 \ {0} := ⟨ball_subset_closedBall hv.1, hv.2⟩
  have hs : ∀ c : ℂ, ‖c‖ = 1 / 2 → sphere c 1 ⊆ closedBall (0 : ℂ) 2 \ {0} := fun c hc =>
    (sphere_subset_ring hc).trans (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hn := disjoint_left.1 h.disjoint (mem_image_of_mem φ hv')
  refine ⟨?_, ?_, fun hn' => hn (Or.inl (Or.inl (Or.inl hn'))),
    fun hn' => hn (Or.inl (Or.inl (Or.inr hn'))), fun hn' => hn (Or.inr hn'), fun m hm => ?_⟩
  · rw [h.a_eq, range_discCircle]
    exact h.isRing.injOn.mem_image_iff (hs _ (by simp)) hv'
  · rw [h.b_eq, range_discCircle]
    exact h.isRing.injOn.mem_image_iff (hs _ (by simp)) hv'
  · by_contra hne
    exact hn (Or.inl (Or.inr ⟨⟨m, hm.symm⟩, fun he =>
      hne (h.isRing.injOn hv' (by simp) (mem_singleton_iff.1 he))⟩))

/-- The upper circle of a round pair separates the two basepoints of the ring. -/
theorem disjoint_upperSide (h : IsRoundPair Z P φ) :
    Disjoint (upperSide P (φ 1)) (upperSide P (φ (-1))) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨j, hj⟩ := h.mem_range_w
  have he := eq_of_mem_upperSide P (m := 0) (n := j.succ) (x := x)
    (by rwa [Fin.cons_zero, h.p_eq]) (by rwa [Fin.cons_succ, hj])
  exact Fin.succ_ne_zero j he.symm

/-- The two sides of the upper circle in the ring. -/
theorem mem_upperSide_iff (h : IsRoundPair Z P φ) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 2 \ {0}) :
    (φ v ∈ upperSide P (φ 1) ↔ v ∈ ball (1 / 2 : ℂ) 1) ∧
      (φ v ∈ upperSide P (φ (-1)) ↔ v ∉ closedBall (1 / 2 : ℂ) 1) := by
  have hin := isPreconnected_ball_diff_singleton (c := 1 / 2) (by simp)
  have hout := isPreconnected_diff_closedBall (c := 1 / 2) (by simp)
    (convex_ball (0 : ℂ) 2).isPreconnected subset_rfl
  have hb : ball (1 / 2 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := ball_subset_ball' (by simp; norm_num)
  have hout' : ball (0 : ℂ) 2 \ closedBall (1 / 2) 1 ⊆ ball (0 : ℂ) 2 \ {0} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.2 (by simp; norm_num))
  have key : ∀ T ⊆ ball (0 : ℂ) 2 \ {0}, IsPreconnected T → (∀ u ∈ T, u ∉ sphere (1 / 2 : ℂ) 1) →
      ∀ u ∈ T, ∀ w ∈ T, φ w ∈ upperSide P (φ u) := by
    intro T hT hTc hTs u hu w hw
    refine (hTc.image φ (h.isRing.continuousOn.mono (hT.trans
      (sdiff_subset_sdiff_left ball_subset_closedBall)))).subset_connectedComponentIn
      (mem_image_of_mem φ hu) ?_ (mem_image_of_mem φ hw)
    rintro _ ⟨x, hx, rfl⟩ (hn | hn)
    · exact hTs x hx ((h.mem_iff (hT hx)).2.1.1 hn)
    · exact (h.mem_iff (hT hx)).2.2.2.1 hn
  have h1 : v ∈ ball (1 / 2 : ℂ) 1 → φ v ∈ upperSide P (φ 1) := fun hvb =>
    key _ (sdiff_subset_sdiff_left hb) hin (fun u hu hs => by
      rw [mem_sphere] at hs
      exact (mem_ball.1 hu.1).ne hs) 1
      ⟨by rw [mem_ball_iff_norm]; norm_num, one_ne_zero⟩ v ⟨hvb, hv.2⟩
  have h2 : v ∉ closedBall (1 / 2 : ℂ) 1 → φ v ∈ upperSide P (φ (-1)) := fun hvb =>
    key _ hout' hout (fun u hu hs => hu.2 (sphere_subset_closedBall hs)) (-1)
      ⟨by simp, by rw [mem_closedBall_iff_norm]; norm_num⟩ v ⟨hv.1, hvb⟩
  have hd := h.disjoint_upperSide
  refine ⟨⟨fun hn => ?_, h1⟩, ⟨fun hn hvb => ?_, h2⟩⟩
  · by_contra hvb
    by_cases hvs : v ∈ closedBall (1 / 2 : ℂ) 1
    · exact connectedComponentIn_subset _ _ hn
        (Or.inl ((h.mem_iff hv).2.1.2 (le_antisymm hvs (not_lt.1 hvb))))
    · exact disjoint_left.1 hd hn (h2 hvs)
  · by_cases hvs : v ∈ ball (1 / 2 : ℂ) 1
    · exact disjoint_left.1 hd (h1 hvs) hn
    · exact connectedComponentIn_subset _ _ hn
        (Or.inl ((h.mem_iff hv).2.1.2 (le_antisymm hvb (not_lt.1 hvs))))

/-- The places in the ring. -/
theorem mem_parts_of_mem_places (h : IsRoundPair Z P φ) {M : Set D.Surface} {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) 2 \ {0}) :
    (φ v ∈ leftPlace P φ M → v ∈ leftPart) ∧ (φ v ∈ rightPlace P φ M → v ∈ rightPart) := by
  have hsub : ball (0 : ℂ) 2 \ {0} ⊆ closedBall 0 2 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  obtain ⟨h1, h2⟩ := h.mem_upperSide_iff hv
  constructor
  · rintro (⟨⟨hs, hn⟩, -⟩ | hn)
    · have hb := h1.1 hs
      exact Or.inl ⟨by_contra fun hb' =>
        hn (mem_image_of_mem φ ⟨ball_subset_closedBall hb, hb'⟩), hb⟩
    · exact Or.inr ((h.isRing.injOn.mem_image_iff (boxes_spec.1.2.2.trans hsub) (hsub hv)).1 hn)
  · rintro (⟨⟨hs, hn⟩, -⟩ | hn)
    · have hb := h2.1 hs
      exact Or.inl fun hb' => hb'.elim hb fun hb' => hn (mem_image_of_mem φ ⟨hb', fun hb'' =>
        hb (ball_subset_closedBall hb'')⟩)
    · exact Or.inr ((h.isRing.injOn.mem_image_iff (boxes_spec.2.2.2.trans hsub) (hsub hv)).1 hn)

/-- The places miss the lower circle of the pair. -/
theorem notMem_places_of_mem_sphere (h : IsRoundPair Z P φ) {M : Set D.Surface} {v : ℂ}
    (hv : v ∈ sphere (-(1 / 2) : ℂ) 1) : φ v ∉ leftPlace P φ M ∪ rightPlace P φ M :=
  fun hn => hn.elim
    (fun hn => (mem_parts_of_mem_sphere.1 hv).1
      ((h.mem_parts_of_mem_places (sphere_subset_ring (by simp) hv)).1 hn))
    fun hn => (mem_parts_of_mem_sphere.1 hv).2
      ((h.mem_parts_of_mem_places (sphere_subset_ring (by simp) hv)).2 hn)

/-- The places hold no marked point, no point of an old upper circle and none of the lower circle of
the pair. -/
theorem notMem_places (h : IsRoundPair Z P φ) {M : Set D.Surface}
    (hM : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ M → v = 1 ∨ v = -1) {x : D.Surface}
    (hx : x ∈ M ∨ (x ∈ ⋃ i, range (D.upper i)) ∨ x ∈ range P.a) :
    x ∉ leftPlace P φ M ∪ rightPlace P φ M := by
  rcases hx with hx | hx | hx
  · have hbox : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v = x → v ∉ leftBox ∧ v ∉ rightBox := by
      rintro v hv rfl
      rcases hM v hv hx with rfl | rfl <;>
        exact ⟨fun hn => by norm_num [leftBox, Complex.mem_reProdIm] at hn,
          fun hn => by norm_num [rightBox, Complex.mem_reProdIm] at hn⟩
    rintro ((hn | ⟨v, hv, hvx⟩) | (hn | ⟨v, hv, hvx⟩))
    exacts [hn.2 hx, (hbox v (boxes_spec.1.2.2 hv) hvx).1 hv, hn.2 hx,
      (hbox v (boxes_spec.2.2.2 hv) hvx).2 hv]
  · rintro ((hn | ⟨v, hv, rfl⟩) | (hn | ⟨v, hv, rfl⟩))
    exacts [connectedComponentIn_subset _ _ hn.1.1 (Or.inr hx),
      (h.mem_iff (boxes_spec.1.2.2 hv)).2.2.2.1 hx,
      connectedComponentIn_subset _ _ hn.1.1 (Or.inr hx),
      (h.mem_iff (boxes_spec.2.2.2 hv)).2.2.2.1 hx]
  · rw [h.a_eq, range_discCircle] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact h.notMem_places_of_mem_sphere hv

/-- **The two places are disjoint.** -/
theorem disjoint_places (h : IsRoundPair Z P φ) (M : Set D.Surface) :
    Disjoint (leftPlace P φ M) (rightPlace P φ M) := by
  have hbox : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ leftPlace P φ M → φ v ∉ rightPlace P φ M :=
    fun v hv h1 h2 => disjoint_left.1 disjoint_parts ((h.mem_parts_of_mem_places hv).1 h1)
      ((h.mem_parts_of_mem_places hv).2 h2)
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases id hx with ⟨⟨hs, -⟩, -⟩ | ⟨v, hv, rfl⟩
  · rcases id hx' with ⟨⟨hs', -⟩, -⟩ | ⟨v, hv, rfl⟩
    · exact disjoint_left.1 h.disjoint_upperSide hs hs'
    · exact hbox v (boxes_spec.2.2.2 hv) hx hx'
  · exact hbox v (boxes_spec.1.2.2 hv) hx hx'

/-- **The two places are open and connected**, for a finite set of points that holds of the ring
only the two basepoints. -/
theorem isPreconnected_places (h : IsRoundPair Z P φ) {M : Set D.Surface} (hM : M.Finite)
    (hMφ : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ M → v = 1 ∨ v = -1) :
    (IsOpen (leftPlace P φ M) ∧ IsPreconnected (leftPlace P φ M)) ∧
      IsOpen (rightPlace P φ M) ∧ IsPreconnected (rightPlace P φ M) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hsub : ball (0 : ℂ) 2 \ {0} ⊆ closedBall 0 2 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  have hF : IsOpen (range P.b ∪ ⋃ i, range (D.upper i))ᶜ :=
    (P.isClosed_range.2.union (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      ).isOpen_compl
  have key : ∀ (q : D.Surface) (V Q B : Set ℂ), IsOpen V → V ⊆ ball (0 : ℂ) 2 \ {0} →
      φ '' V ⊆ upperSide P q → IsCompact Q → Q ⊆ ball (0 : ℂ) 2 \ {0} →
      (∀ v ∈ Q, φ v ∈ upperSide P q → v ∈ V) → IsPreconnected (V \ Q) → IsOpen B →
      IsPreconnected B → B ⊆ ball (0 : ℂ) 2 \ {0} →
      (∃ v ∈ B, v ∈ V \ Q ∧ v ≠ 1 ∧ v ≠ -1) →
      IsOpen ((upperSide P q \ φ '' Q) \ M ∪ φ '' B) ∧
        IsPreconnected ((upperSide P q \ φ '' Q) \ M ∪ φ '' B) := by
    intro q V Q B hV hVs hVK hQ hQs hKQ hVQ hB hBc hBs ⟨v, hvB, ⟨hvV, hvQ⟩, hv1, hv2⟩
    have hQc : IsClosed (φ '' Q) :=
      (hQ.image_of_continuousOn (h.isRing.continuousOn.mono (hQs.trans hsub))).isClosed
    have hKo : IsOpen (upperSide P q \ φ '' Q) := hF.connectedComponentIn.sdiff hQc
    refine ⟨(hKo.sdiff hM.isClosed).union (h.isRing.isOpen_image hB (hBs.trans hsub)), ?_⟩
    refine IsPreconnected.union (φ v) ⟨⟨hVK (mem_image_of_mem φ hvV), fun hn => hvQ
      ((h.isRing.injOn.mem_image_iff (hQs.trans hsub) (hsub (hBs hvB))).1 hn)⟩, fun hn =>
        (hMφ v (hBs hvB) hn).elim hv1 hv2⟩ (mem_image_of_mem φ hvB) ?_
      (hBc.image φ (h.isRing.continuousOn.mono (hBs.trans hsub)))
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; norm_num) hKo
      (h.isRing.isPreconnected_diff_image isPreconnected_connectedComponentIn hV (hVs.trans hsub)
        hVK hQ (hQs.trans hsub) hKQ hVQ)
      (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) hM
  have hb : ball (1 / 2 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := ball_subset_ball' (by simp; norm_num)
  constructor
  · refine key (φ 1) (ball (1 / 2) 1 \ {0}) _ leftBox (isOpen_ball.sdiff isClosed_singleton)
      (sdiff_subset_sdiff_left hb) ?_ IsFingerDisc.closed_pieces.1.2 closed_pieces_subset.1 ?_
      isPreconnected_rests.1 boxes_spec.1.1 boxes_spec.1.2.1 boxes_spec.1.2.2 ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (h.mem_upperSide_iff ⟨hb hv.1, hv.2⟩).1.2 hv.1
    · exact fun v hv hvK => ⟨(h.mem_upperSide_iff (closed_pieces_subset.1 hv)).1.1 hvK,
        (closed_pieces_subset.1 hv).2⟩
    · refine ⟨((-(7 / 16) : ℝ) : ℂ), ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, fun hn => hn.2 ?_⟩, ?_, ?_⟩
      · simp only [mem_preimage, Complex.ofReal_re]; norm_num
      · simp only [mem_preimage, Complex.ofReal_im]; norm_num
      · rw [mem_discs_iff.1.1, Complex.ofReal_re, Complex.ofReal_im]; norm_num
      · rw [mem_singleton_iff, Complex.ofReal_eq_zero]; norm_num
      · rw [mem_discs_iff.2.1, Complex.ofReal_re, Complex.ofReal_im]; norm_num
      · exact_mod_cast (by norm_num : (-(7 / 16) : ℝ) ≠ 1)
      · exact_mod_cast (by norm_num : (-(7 / 16) : ℝ) ≠ -1)
  · have hs : ball (0 : ℂ) 2 \ closedBall (1 / 2) 1 ⊆ ball (0 : ℂ) 2 \ {0} :=
      sdiff_subset_sdiff_right (singleton_subset_iff.2 (by simp; norm_num))
    refine key (φ (-1)) (ball 0 2 \ closedBall (1 / 2) 1) _ rightBox
      (isOpen_ball.sdiff isClosed_closedBall) hs ?_ IsFingerDisc.closed_pieces.1.1
      closed_pieces_subset.2 ?_ isPreconnected_rests.2 boxes_spec.2.1 boxes_spec.2.2.1
      boxes_spec.2.2.2 ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (h.mem_upperSide_iff (hs hv)).2.2 hv.2
    · exact fun v hv hvK => ⟨(closed_pieces_subset.2 hv).1,
        (h.mem_upperSide_iff (closed_pieces_subset.2 hv)).2.1 hvK⟩
    · refine ⟨((25 / 16 : ℝ) : ℂ), ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, fun hn => ?_⟩, ?_, ?_⟩
      · simp only [mem_preimage, Complex.ofReal_re]; norm_num
      · simp only [mem_preimage, Complex.ofReal_im]; norm_num
      · rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
      · rw [mem_discs_iff.1.2.1, Complex.ofReal_re, Complex.ofReal_im]; norm_num
      · have := mem_discs_iff.2.2.1.1 hn.1
        rw [Complex.ofReal_re, Complex.ofReal_im] at this
        norm_num at this
      · exact_mod_cast (by norm_num : (25 / 16 : ℝ) ≠ 1)
      · exact_mod_cast (by norm_num : (25 / 16 : ℝ) ≠ -1)

end IsRoundPair

end ComparisonTheorems.HatHomology
