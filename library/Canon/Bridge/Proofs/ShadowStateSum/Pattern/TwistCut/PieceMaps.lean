/-
Maps of the six pieces of the boundary of a cone.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Pieces
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Semicircle

/-!
# Maps piece by piece

A homeomorphism of the boundary that carries pieces to pieces is one map of the ball in each
chart.  Motions of the circles of the slots that keep their semicircles extend to motions of the
boundary that keep every piece: cones piece by piece.  A map that keeps every piece and fixes
the circles is the end of such a motion, by the Alexander trick in each piece.

## Main results

* `Canon.CraneYetter.exists_chartMap`: a piece in its charts;
* `Canon.CraneYetter.exists_circleMotion`: the motion of given motions of the circles;
* `Canon.CraneYetter.exists_rimFixedMotion`: the motion to a map fixed on the circles.
-/

open Set Function Metric
open unitInterval

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

private abbrev Ball : Type := closedBall (0 : ℂ) 1

private abbrev Circ : Type := sphere (0 : ℂ) 1

/-- A point of the circle as one of the ball. -/
def rimBall (u : Circ) : Ball := ⟨u, sphere_subset_closedBall u.2⟩

theorem norm_rimBall (u : Circ) : ‖(rimBall u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2

theorem continuous_rimBall : Continuous rimBall := continuous_subtype_val.subtype_mk _

theorem isClosedEmbedding_piece (i : Bool ⊕ Fin 4) :
    Topology.IsClosedEmbedding fun z : Ball => piecePoint (i, z) :=
  (continuous_piecePoint.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    fun _ _ h => piecePoint_inj h

/-- A piece carried onto a piece, in the charts. -/
theorem exists_chartMap (F : Shell ≃ₜ Shell) {i j : Bool ⊕ Fin 4}
    (h : ∀ x : Shell, (F x : ℂ × ℝ) ∈ pieceSet j ↔ (x : ℂ × ℝ) ∈ pieceSet i) :
    ∃ χ : Ball ≃ₜ Ball, ∀ z, F (piecePoint (i, z)) = piecePoint (j, χ z) := by
  choose χ hχ using fun z : Ball => exists_piecePoint (i := j)
    (x := F (piecePoint (i, z))) ((h _).2 (piecePoint_mem i z))
  have hc : Continuous χ := by
    refine (isClosedEmbedding_piece j).isInducing.continuous_iff.2 ?_
    exact (F.continuous.comp (isClosedEmbedding_piece i).continuous).congr fun z => (hχ z).symm
  have hb : Bijective χ := by
    refine ⟨fun z w e => piecePoint_inj (i := i) (F.injective (by rw [← hχ, ← hχ, e])), fun w => ?_⟩
    obtain ⟨z, hz⟩ := exists_piecePoint (i := i) (x := F.symm (piecePoint (j, w)))
      ((h _).1 (by rw [F.apply_symm_apply]; exact piecePoint_mem j w))
    exact ⟨z, piecePoint_inj (i := j) (by rw [hχ, hz, F.apply_symm_apply])⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc,
    fun z => (hχ z).symm⟩

/-- A map given in charts, with the pieces in their places, carries piece onto piece. -/
theorem mem_pieceSet_iff_of_chart {π : Bool ⊕ Fin 4 → Bool ⊕ Fin 4} (F : Shell ≃ₜ Shell)
    (φ : Bool ⊕ Fin 4 → Ball ≃ₜ Ball)
    (h : ∀ i z, F (piecePoint (i, z)) = piecePoint (π i, φ i z)) (i : Bool ⊕ Fin 4) (x : Shell) :
    (F x : ℂ × ℝ) ∈ pieceSet (π i) ↔ (x : ℂ × ℝ) ∈ pieceSet i := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨w, hw⟩ := exists_piecePoint hx
    have : F (piecePoint (i, (φ i).symm w)) = F x := by rw [h, (φ i).apply_symm_apply, hw]
    rw [← F.injective this]
    exact piecePoint_mem i _
  · obtain ⟨z, rfl⟩ := exists_piecePoint hx
    rw [h]
    exact piecePoint_mem (π i) _

theorem slotCoord_mem_circle {m : Fin 4} {x : ℂ × ℝ} (hx : x ∈ slotCircle m) :
    slotCoord m x ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨e, he, rfl⟩ := mem_slotCircle_iff.1 hx
  rw [slotCoord_slotPoint, mem_sphere_zero_iff_norm, he]

theorem isClosed_slotCircle (m : Fin 4) : IsClosed (slotCircle m) :=
  (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_eq (continuous_fst.sub continuous_const).norm continuous_const)

theorem isClosed_coneHalf (b : Bool) : IsClosed (coneHalf b) := by
  rw [← (bijOn_nodeCoord_half b).image_eq, ← (bijOn_nodeChart ∅).image_eq]
  exact (((isCompact_closedBall (0 : ℂ) 1).image (continuous_nodeChart ∅)).image
    (continuous_usedNodeCoord ∅ b)).isClosed

open Classical in
/-- A map of the circles of the slots, and the identity elsewhere. -/
def circleMove (k : Fin 4 → Circ ≃ₜ Circ) (x : Shell) : Shell :=
  if h : ∃ m, (x : ℂ × ℝ) ∈ slotCircle m then
    piecePoint (.inr h.choose, rimBall (k h.choose ⟨_, slotCoord_mem_circle h.choose_spec⟩))
  else x

theorem circleMove_circle (k : Fin 4 → Circ ≃ₜ Circ) (m : Fin 4) (u : Circ) :
    circleMove k (piecePoint (.inr m, rimBall u)) = piecePoint (.inr m, rimBall (k m u)) := by
  have hu : (piecePoint (.inr m, rimBall u) : ℂ × ℝ) ∈ slotCircle m :=
    mem_slotCircle_iff.2 ⟨u, norm_rimBall u, rfl⟩
  have h : ∃ n, (piecePoint (.inr m, rimBall u) : ℂ × ℝ) ∈ slotCircle n := ⟨m, hu⟩
  have hm : h.choose = m :=
    eq_of_mem_slotDisc (slotCircle_subset _ h.choose_spec) (slotCircle_subset m hu)
  have key : ∀ n (hn : (piecePoint (.inr m, rimBall u) : ℂ × ℝ) ∈ slotCircle n), n = m →
      piecePoint (.inr n, rimBall (k n ⟨_, slotCoord_mem_circle hn⟩)) =
        piecePoint (.inr m, rimBall (k m u)) := by
    rintro n hn rfl
    congr
    exact slotCoord_slotPoint n u
  rw [circleMove, dif_pos h]
  exact key _ h.choose_spec hm

theorem circleMove_off (k : Fin 4 → Circ ≃ₜ Circ) {x : Shell}
    (h : ∀ m, (x : ℂ × ℝ) ∉ slotCircle m) : circleMove k x = x :=
  dif_neg fun ⟨m, hm⟩ => h m hm

theorem exists_rim_of_circle {m : Fin 4} {x : Shell} (h : (x : ℂ × ℝ) ∈ slotCircle m) :
    ∃ u, x = piecePoint (.inr m, rimBall u) :=
  ⟨⟨_, slotCoord_mem_circle h⟩, Subtype.ext (slotPoint_slotCoord (slotCircle_subset m h)).symm⟩

theorem circleMove_symm (k : Fin 4 → Circ ≃ₜ Circ) (x : Shell) :
    circleMove (fun m => (k m).symm) (circleMove k x) = x := by
  by_cases h : ∃ m, (x : ℂ × ℝ) ∈ slotCircle m
  · obtain ⟨m, hm⟩ := h
    obtain ⟨u, rfl⟩ := exists_rim_of_circle hm
    rw [circleMove_circle, circleMove_circle, Homeomorph.symm_apply_apply]
  · simp only [not_exists] at h
    rw [circleMove_off k h, circleMove_off _ h]

/-- The maps of the circles that keep semicircles keep the nodes and fix where they meet. -/
def KeepsSemicircles (k : Circ ≃ₜ Circ) : Prop :=
  ∀ u : Circ, (0 ≤ (u : ℂ).im → 0 ≤ (k u : ℂ).im) ∧ ((u : ℂ).im ≤ 0 → (k u : ℂ).im ≤ 0) ∧
    ((u : ℂ).im = 0 → k u = u)

theorem KeepsSemicircles.symm {k : Circ ≃ₜ Circ} (h : KeepsSemicircles k) :
    KeepsSemicircles k.symm := fun u => by
  obtain ⟨h1, h2, h3⟩ := h (k.symm u)
  rw [k.apply_symm_apply] at h1 h2 h3
  refine ⟨fun hu => ?_, fun hu => ?_, fun hu => by rw [k.symm_apply_eq, (h u).2.2 hu]⟩
  · by_contra! hlt
    have h0 : (u : ℂ).im = 0 := le_antisymm (h2 hlt.le) hu
    rw [show k.symm u = u by rw [k.symm_apply_eq, (h u).2.2 h0], h0] at hlt
    exact lt_irrefl _ hlt
  · by_contra! hlt
    have h0 : (u : ℂ).im = 0 := le_antisymm hu (h1 hlt.le)
    rw [show k.symm u = u by rw [k.symm_apply_eq, (h u).2.2 h0], h0] at hlt
    exact lt_irrefl _ hlt

theorem circleMove_mem_half {k : Fin 4 → Circ ≃ₜ Circ} (hk : ∀ m, KeepsSemicircles (k m))
    {x : Shell} {b : Bool} (hx : (x : ℂ × ℝ) ∈ coneHalf b) :
    (circleMove k x : ℂ × ℝ) ∈ coneHalf b := by
  by_cases h : ∃ m, (x : ℂ × ℝ) ∈ slotCircle m
  · obtain ⟨m, hm⟩ := h
    obtain ⟨u, rfl⟩ := exists_rim_of_circle hm
    rw [circleMove_circle]
    have h1 := (slotPoint_mem_half_iff m (norm_rimBall u).le b).1 hx
    refine (slotPoint_mem_half_iff m (norm_rimBall (k m u)).le b).2 ?_
    obtain ⟨h2, h3, -⟩ := hk m u
    cases b <;> simp [sideSign, rimBall] at h1 ⊢
    · exact h3 h1
    · exact h2 h1
  · simp only [not_exists] at h
    rwa [circleMove_off k h]

/-- The points where a node meets the rest. -/
def nodeRing (b : Bool) : Set Shell :=
  {x | (x : ℂ × ℝ) ∈ pieceSet (.inl b) ∧
    ((x : ℂ × ℝ) ∈ coneHalf (!b) ∨ ∃ m, (x : ℂ × ℝ) ∈ slotCircle m)}

theorem circleMove_mem_ring {k : Fin 4 → Circ ≃ₜ Circ} (hk : ∀ m, KeepsSemicircles (k m))
    {x : Shell} {b : Bool} (hx : x ∈ nodeRing b) : circleMove k x ∈ nodeRing b := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hb, hh⟩ := (sideHoles_eq_inter Finset.univ b).subset hx1
  by_cases h : ∃ m, (x : ℂ × ℝ) ∈ slotCircle m
  · obtain ⟨m, hm⟩ := h
    obtain ⟨u, rfl⟩ := exists_rim_of_circle hm
    have hb' := circleMove_mem_half hk hb
    rw [circleMove_circle] at hb' ⊢
    have hc : (piecePoint (.inr m, rimBall (k m u)) : ℂ × ℝ) ∈ slotCircle m :=
      mem_slotCircle_iff.2 ⟨_, norm_rimBall (k m u), rfl⟩
    exact ⟨(sideHoles_eq_inter Finset.univ b).symm.subset ⟨hb', slotCircle_subset_holes m hc⟩,
      .inr ⟨m, hc⟩⟩
  · simp only [not_exists] at h
    rw [circleMove_off k h]
    exact ⟨hx1, hx2⟩

theorem continuousOn_circleMove {k : I → Fin 4 → Circ ≃ₜ Circ}
    (hc : ∀ m, Continuous fun q : I × Circ => k q.1 m q.2)
    (hk : ∀ t m, KeepsSemicircles (k t m)) :
    ContinuousOn (fun q : I × Shell => circleMove (k q.1) q.2)
      {q | ((q.2 : ℂ × ℝ) ∈ coneHalf true ∧ (q.2 : ℂ × ℝ) ∈ coneHalf false) ∨
        ∃ m, (q.2 : ℂ × ℝ) ∈ slotCircle m} := by
  let P : Option (Fin 4) → Set (I × Shell) := fun o => o.elim
    {q | (q.2 : ℂ × ℝ) ∈ coneHalf true ∧ (q.2 : ℂ × ℝ) ∈ coneHalf false}
    fun m => {q | (q.2 : ℂ × ℝ) ∈ slotCircle m}
  have hv : Continuous fun q : I × Shell => (q.2 : ℂ × ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hsub : {q : I × Shell | ((q.2 : ℂ × ℝ) ∈ coneHalf true ∧ (q.2 : ℂ × ℝ) ∈ coneHalf false) ∨
      ∃ m, (q.2 : ℂ × ℝ) ∈ slotCircle m} ⊆ ⋃ o, P o := by
    rintro q (h | ⟨m, hm⟩)
    exacts [mem_iUnion.2 ⟨none, h⟩, mem_iUnion.2 ⟨some m, hm⟩]
  refine ContinuousOn.mono ?_ hsub
  refine (locallyFinite_of_finite P).continuousOn_iUnion ?_ ?_
  · rintro (_ | m)
    · exact ((isClosed_coneHalf true).preimage hv).inter ((isClosed_coneHalf false).preimage hv)
    · exact (isClosed_slotCircle m).preimage hv
  rintro (_ | m)
  · refine continuousOn_snd.congr fun q hq => ?_
    by_cases h : ∃ m, (q.2 : ℂ × ℝ) ∈ slotCircle m
    · obtain ⟨m, hm⟩ := h
      obtain ⟨u, hu⟩ := exists_rim_of_circle hm
      obtain ⟨h1, h2⟩ := hq
      rw [hu] at h1 h2 ⊢
      have e1 := (slotPoint_mem_half_iff m (norm_rimBall u).le true).1 h1
      have e2 := (slotPoint_mem_half_iff m (norm_rimBall u).le false).1 h2
      simp [sideSign, rimBall] at e1 e2
      rw [circleMove_circle, (hk q.1 m u).2.2 (le_antisymm e2 e1)]
    · simp only [not_exists] at h
      exact circleMove_off _ h
  · rw [continuousOn_iff_continuous_domRestrict]
    let r : P (some m) → I × Circ := fun q => (q.1.1, ⟨_, slotCoord_mem_circle q.2⟩)
    have hr : Continuous r := (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_slotCoord m).comp (hv.comp continuous_subtype_val)).subtype_mk _)
    have hconst : Continuous fun _ : P (some m) => (Sum.inr m : Bool ⊕ Fin 4) := continuous_const
    refine (continuous_piecePoint.comp (hconst.prodMk
      (continuous_rimBall.comp ((hc m).comp hr)))).congr fun q => ?_
    obtain ⟨u, hu⟩ := exists_rim_of_circle (m := m) q.2
    show piecePoint (.inr m, rimBall (k q.1.1 m (r q).2)) = circleMove (k q.1.1) q.1.2
    rw [hu, circleMove_circle]
    have : (r q).2 = u := Subtype.ext <| by
      show slotCoord m (q.1.2 : ℂ × ℝ) = u
      rw [hu]
      exact slotCoord_slotPoint m u
    rw [this]

/-- **Motions of the circles** keeping semicircles extend, keeping every piece. -/
theorem exists_circleMotion (k : I → Fin 4 → Circ ≃ₜ Circ)
    (hc : ∀ m, Continuous fun q : I × Circ => k q.1 m q.2)
    (hk : ∀ t m, KeepsSemicircles (k t m)) (h0 : ∀ m u, k 0 m u = u) :
    ∃ Q : I → Shell ≃ₜ Shell, (Continuous fun q : I × Shell => Q q.1 q.2) ∧
      (∀ x, Q 0 x = x) ∧
      (∀ t i x, (Q t x : ℂ × ℝ) ∈ pieceSet i ↔ (x : ℂ × ℝ) ∈ pieceSet i) ∧
      ∀ t m u, Q t (piecePoint (.inr m, rimBall u)) = piecePoint (.inr m, rimBall (k t m u)) := by
  have hring : ∀ b (u : Circ), piecePoint (.inl b, rimBall u) ∈ nodeRing b := fun b u =>
    ⟨piecePoint_mem _ _,
      (node_cases (S := Finset.univ) (norm_rimBall u)).imp_right fun ⟨m, _, hm⟩ => ⟨m, hm⟩⟩
  have hback : ∀ b x, x ∈ nodeRing b → ∃ u, piecePoint (.inl b, rimBall u) = x := fun b x hx => by
    obtain ⟨z, rfl⟩ := exists_piecePoint hx.1
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_node (S := Finset.univ) (hx.2.imp_right ?_))⟩, rfl⟩
    exact fun ⟨m, hm⟩ => ⟨m, Finset.mem_univ m, slotCircle_subset m hm⟩
  have hk' : ∀ t m, KeepsSemicircles ((k t m).symm) := fun t m => (hk t m).symm
  -- the maps of the circles of the pieces
  choose Φ hΦ using fun (t : I) (b : Bool) (u : Circ) =>
    hback b _ (circleMove_mem_ring (hk t) (hring b u))
  have hΦb : ∀ t b, Bijective (Φ t b) := fun t b => by
    refine ⟨fun u v e => ?_, fun w => ?_⟩
    · have e' : circleMove (k t) (piecePoint (.inl b, rimBall u)) =
          circleMove (k t) (piecePoint (.inl b, rimBall v)) := by rw [← hΦ, ← hΦ, e]
      have := congrArg (circleMove fun m => (k t m).symm) e'
      rw [circleMove_symm, circleMove_symm] at this
      exact Subtype.ext (congrArg Subtype.val (piecePoint_inj this) :)
    · obtain ⟨u, hu⟩ := hback b _ (circleMove_mem_ring (hk' t) (hring b w))
      refine ⟨u, Subtype.ext (congrArg Subtype.val (piecePoint_inj (i := .inl b)
        (z := rimBall (Φ t b u)) (w := rimBall w) ?_) :)⟩
      rw [hΦ, hu]
      simpa using circleMove_symm (fun m => (k t m).symm) (piecePoint (.inl b, rimBall w))
  have hΦc : ∀ b, Continuous fun q : I × Circ => Φ q.1 b q.2 := fun b => by
    have hemb : Topology.IsClosedEmbedding fun u : Circ => piecePoint (.inl b, rimBall u) :=
      ((isClosedEmbedding_piece (.inl b)).continuous.comp continuous_rimBall).isClosedEmbedding
        fun u v e => Subtype.ext (congrArg Subtype.val (piecePoint_inj e) :)
    refine hemb.isInducing.continuous_iff.2 ?_
    have h : Continuous fun q : I × Circ =>
        circleMove (k q.1) (piecePoint (.inl b, rimBall q.2)) := by
      refine (continuousOn_circleMove hc hk).comp_continuous
        (continuous_fst.prodMk (hemb.continuous.comp continuous_snd)) fun q => ?_
      obtain ⟨hm, h' | h'⟩ := hring b q.2
      · have hb := ((sideHoles_eq_inter _ _).subset hm).1
        cases b
        exacts [.inl ⟨h', hb⟩, .inl ⟨hb, h'⟩]
      · exact .inr h'
    exact h.congr fun q => (hΦ q.1 b q.2).symm
  -- the cones
  let e : I → Bool ⊕ Fin 4 → Circ ≃ₜ Circ := fun t => Sum.elim
    (fun b => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hΦb t b))
      ((hΦc b).comp (continuous_const.prodMk continuous_id)))
    (k t)
  let φ : I → Bool ⊕ Fin 4 → Ball ≃ₜ Ball := fun t i =>
    Homeomorph.SphereCone.coneHomeomorph (e t i)
  have hec : ∀ i, Continuous fun q : I × Circ => e q.1 i q.2 := by
    rintro (b | m)
    exacts [hΦc b, hc m]
  have hφ : ∀ i, Continuous fun q : I × Ball => φ q.1 i q.2 := fun i =>
    Continuous.subtype_mk ((Homeomorph.SphereCone.continuous_cone_family (hec i)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have hrim : ∀ t i u, φ t i (rimBall u) = rimBall (e t i u) := fun t i u =>
    Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _ (norm_rimBall u))
  have hsk : ∀ t i u, piecePoint (i, φ t i (rimBall u)) =
      circleMove (k t) (piecePoint (i, rimBall u)) := by
    rintro t (b | m) u <;> rw [hrim]
    exacts [hΦ t b u, (circleMove_circle (k t) m u).symm]
  obtain ⟨Q, hQc, hQ⟩ := exists_pieceMap bijective_id φ hφ fun t q q' h1 h2 => by
    obtain ⟨i, z⟩ := q
    obtain ⟨j, w⟩ := q'
    obtain ⟨u, rfl⟩ : ∃ u, rimBall u = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, rimBall v = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩
    simp only [id_eq, hsk]
    refine ⟨fun h => ?_, congrArg _⟩
    have h' := congrArg (circleMove fun m => (k t m).symm) h
    rwa [circleMove_symm, circleMove_symm] at h'
  refine ⟨Q, hQc, fun x => ?_, fun t i x => ?_, fun t m u => ?_⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := surjective_piecePoint x
    rw [hQ]
    refine congrArg piecePoint (Prod.ext rfl (Subtype.ext ?_))
    show Homeomorph.SphereCone.cone (e 0 i) (z : ℂ) = z
    have hid : (e 0 i : Circ → Circ) = id := funext fun u => by
      rcases i with b | m
      · show Φ 0 b u = u
        refine Subtype.ext (congrArg Subtype.val (piecePoint_inj (i := .inl b)
          (z := rimBall (Φ 0 b u)) (w := rimBall u) ?_) :)
        rw [hΦ]
        have hid : k 0 = fun _ => Homeomorph.refl _ :=
          funext fun m => Homeomorph.ext (h0 m)
        rw [hid]
        by_cases h : ∃ m, (piecePoint (.inl b, rimBall u) : ℂ × ℝ) ∈ slotCircle m
        · obtain ⟨m, hm⟩ := h
          obtain ⟨v, hv⟩ := exists_rim_of_circle hm
          rw [hv, circleMove_circle]
          rfl
        · simp only [not_exists] at h
          exact circleMove_off _ h
      · exact h0 m u
    rw [hid, Homeomorph.SphereCone.cone_id]
  · exact mem_pieceSet_iff_of_chart (π := id) (Q t) (φ t) (fun i z => hQ t (i, z)) i x
  · rw [hQ]
    exact congrArg piecePoint (Prod.ext rfl (hrim t (.inr m) u))

/-- **A map keeping every piece and fixing the circles** is the end of a motion of that kind. -/
theorem exists_rimFixedMotion (ψ : Bool ⊕ Fin 4 → Ball ≃ₜ Ball)
    (hψ : ∀ i (z : Ball), ‖(z : ℂ)‖ = 1 → ψ i z = z) :
    ∃ A : I → Shell ≃ₜ Shell, (Continuous fun q : I × Shell => A q.1 q.2) ∧
      (∀ x, A 0 x = x) ∧ (∀ i z, A 1 (piecePoint (i, z)) = piecePoint (i, ψ i z)) ∧
      (∀ t i x, (A t x : ℂ × ℝ) ∈ pieceSet i ↔ (x : ℂ × ℝ) ∈ pieceSet i) ∧
      ∀ t i (z : Ball), ‖(z : ℂ)‖ = 1 → A t (piecePoint (i, z)) = piecePoint (i, z) := by
  choose F hF0 hF1 hFh hFs using fun i => (ψ i).exists_isotopy_of_forall_norm_eq_one (hψ i)
  obtain ⟨A, hAc, hA⟩ := exists_pieceMap bijective_id (fun t i => (hFh i t).homeomorph _)
    (fun i => (F i).continuous) fun t q q' h1 h2 => by
      simp only [IsHomeomorph.homeomorph_apply, id_eq, hFs q.1 t _ h1, hFs q'.1 t _ h2]
  refine ⟨A, hAc, fun x => ?_, fun i z => ?_, fun t i x => ?_, fun t i z hz => ?_⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := surjective_piecePoint x
    rw [hA]
    simp only [IsHomeomorph.homeomorph_apply, id_eq, hF0]
  · rw [hA]
    simp only [IsHomeomorph.homeomorph_apply, id_eq, hF1]
  · exact mem_pieceSet_iff_of_chart (π := id) (A t) (fun i => (hFh i t).homeomorph _)
      (fun i z => hA t (i, z)) i x
  · rw [hA]
    simp only [IsHomeomorph.homeomorph_apply, id_eq, hFs i t z hz]

end Canon.CraneYetter

end
