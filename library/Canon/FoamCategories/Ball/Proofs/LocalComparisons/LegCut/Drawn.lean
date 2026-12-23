/-
Leg cuts exist and are moved onto drawings of the same link.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Assembly
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Basic
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Diagram
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Slide

/-!
# Leg cuts and drawings

The leg at a corner on the rim can be cut near the corner, and the new corner moves inside the disc
onto the segment of the crossing, where the cut diagram is drawn on the same link by the same
chart and has one corner fewer on the rim.

## Main results

* `FloerLinks.InnerMoves.isLegCut_legCut`: leg cuts.
* `FloerLinks.InnerMoves.draws_legCut`: cuts on the segment are drawn by the same chart.
* `FloerLinks.InnerMoves.exists_legCut_drawn`: the leg cut, the drawing and the moves between.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink
open TraceMatching hiding corners
open scoped Manifold

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {h : CrossingEnd D} {v w : ℝ × ℝ}

section Disc

variable (hD : AgreeOutside D D U m) (hA : CrossingsApart D) (hv : IsLegPoint D h v)
  (hc : m ≤ (h.crossing : ℕ))
include hD hc

/-- The quadrilateral and the new point lie in the disc. -/
theorem hull_crossing_subset : convexHull ℝ (corners D h.crossing) ⊆ U := by
  obtain ⟨⟨a, b⟩, a', b'⟩ := hD.2.2.2.2.2.1.2.2.2 h.crossing hc
  exact convexHull_min (by rintro y (rfl | rfl | rfl | rfl) <;> assumption) hD.1.convex

/-- The cut segment and the new one lie in the disc. -/
theorem inDisc_legCut_new :
    InDisc (legCut hA hv) U h.edge.castSucc ∧ InDisc (legCut hA hv) U (Fin.last _) := by
  have hsub := hull_crossing_subset hD hc
  have hvU : v ∈ U := hsub (interior_subset hv.mem)
  have hfar : h.corner - h.inward ∈ U :=
    hsub (subset_convexHull ℝ _ h.corner_sub_inward_mem.1)
  have hcor : h.corner ∈ U := hsub (subset_convexHull ℝ _ h.corner_mem_corners)
  constructor
  · have hsubU : ({legTail D h v h.edge.castSucc, legHead D h v h.edge.castSucc} : Set _) ⊆ U := by
      rw [(leg_ends_edge h v).1]
      exact insert_subset hvU (singleton_subset_iff.2 hfar)
    exact ⟨hsubU (mem_insert _ _), hsubU (mem_insert_of_mem _ rfl)⟩
  · have hsubU : ({legTail D h v (Fin.last _), legHead D h v (Fin.last _)} : Set _) ⊆ U := by
      rw [leg_ends_last]
      exact insert_subset hcor (singleton_subset_iff.2 hvU)
    exact ⟨hsubU (mem_insert _ _), hsubU (mem_insert_of_mem _ rfl)⟩

/-- The segments outside are kept. -/
theorem not_inDisc_legCut (x : Fin (D.numEdges + 1)) (hx : ¬InDisc (legCut hA hv) U x) :
    ∃ a, ¬InDisc D U a ∧ x = a.castSucc ∧ legTail D h v x = D.tail a ∧
      legHead D h v x = D.head a := by
  induction x using Fin.lastCases with
  | last => exact absurd (inDisc_legCut_new hD hA hv hc).2 hx
  | cast a =>
    rcases eq_or_ne a h.edge with rfl | ha
    · exact absurd (inDisc_legCut_new hD hA hv hc).1 hx
    · obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v ha
      refine ⟨a, fun hin => hx ⟨?_, ?_⟩, rfl, t, t'⟩
      exacts [show legTail D h v _ ∈ U from t.symm ▸ hin.1,
        show legHead D h v _ ∈ U from t'.symm ▸ hin.2]

/-- A segment outside is none of the crossing. -/
theorem leg_not_inDisc {a : Fin D.numEdges} (ha : ¬InDisc D U a) :
    ¬InDisc (legCut hA hv) U a.castSucc ∧ legTail D h v a.castSucc = D.tail a ∧
      legHead D h v a.castSucc = D.head a := by
  have hne : a ≠ h.edge := by
    rintro rfl
    have hsub := hull_crossing_subset hD hc
    refine ha ⟨?_, ?_⟩ <;> refine hsub (subset_convexHull ℝ _ ?_) <;>
      obtain ⟨c | c, b⟩ := h <;> simp [corners, CrossingEnd.edge, CrossingEnd.crossing]
  obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v hne
  exact ⟨fun ⟨i₁, i₂⟩ => ha ⟨t.subst (motive := (· ∈ U)) i₁, t'.subst (motive := (· ∈ U)) i₂⟩,
    t, t'⟩

/-- **The cut diagram is the same outside.** -/
theorem agreeOutside_legCut : AgreeOutside D (legCut hA hv) U m := by
  obtain ⟨hU, hcpt, hne, hu, -, hf, -, -, -⟩ := id hD
  have hold : ∀ c : Fin D.numCrossings, (c : ℕ) < m →
      legTail D h v (D.overEdge c).castSucc = D.tail (D.overEdge c) ∧
      legHead D h v (D.overEdge c).castSucc = D.head (D.overEdge c) ∧
      legTail D h v (D.underEdge c).castSucc = D.tail (D.underEdge c) ∧
      legHead D h v (D.underEdge c).castSucc = D.head (D.underEdge c) := fun c hcm => by
    have hcc : c ≠ h.crossing := fun e => (e ▸ hcm).not_ge hc
    obtain ⟨o₁, o₂⟩ := leg_castSucc_of_ne h v fun e => hcc (h.eq_crossing (.inl e.symm))
    obtain ⟨u₁, u₂⟩ := leg_castSucc_of_ne h v fun e => hcc (h.eq_crossing (.inr e.symm))
    exact ⟨o₁, o₂, u₁, u₂⟩
  refine ⟨hU, hcpt, hne, hu, isUncoloured_legCut hA hv hu, hf,
    ⟨hf.1, fun x => ?_, fun c hcm => ?_, fun c hcm => ?_⟩, ?_, fun c c' hcc hcm => ?_⟩
  · refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨a, ha, -, t, t'⟩ := not_inDisc_legCut hD hA hv hc x hx
    show segment ℝ (legTail D h v x) (legHead D h v x) ∩ interior U = ∅
    rw [t, t']
    exact (hf.2.1 a).resolve_left ha
  · have e := legCorners_of_ne (D := D) h v (c := c)
      fun e => (e ▸ hcm : (h.crossing : ℕ) < m).not_ge hc
    exact (congrArg (fun S => convexHull ℝ S ∩ interior U) e).trans (hf.2.2.1 c hcm)
  · have key : ∀ a : Fin D.numEdges, InDisc D U a → InDisc (legCut hA hv) U a.castSucc :=
      fun a ha => by
        rcases eq_or_ne a h.edge with rfl | hne
        · exact (inDisc_legCut_new hD hA hv hc).1
        · obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v hne
          exact ⟨show legTail D h v _ ∈ U from t.symm ▸ ha.1,
            show legHead D h v _ ∈ U from t'.symm ▸ ha.2⟩
    exact (hf.2.2.2 c hcm).imp (key _) (key _)
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hn, t, t'⟩ := leg_not_inDisc hD hA hv hc ha
      exact ⟨a.castSucc, hn, Prod.ext t.symm t'.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, -, t, t'⟩ := not_inDisc_legCut hD hA hv hc x hx
      exact ⟨a, ha, Prod.ext t t'⟩
  · obtain rfl : c = c' := Fin.ext hcc
    obtain ⟨a, b, a', b'⟩ := hold c hcm
    exact ⟨a.symm, b.symm, a'.symm, b'.symm⟩

/-- **The cut diagram reaches the rim at ends alone.** -/
theorem touchesRimAtEnds_legCut (hrim : TouchesRimAtEnds D U) :
    TouchesRimAtEnds (legCut hA hv) U := by
  have hvU : v ∈ interior U := interior_mono (hull_crossing_subset hD hc) hv.mem
  intro x hx
  have hpar : InDisc D U (legParent D h x) := by
    induction x using Fin.lastCases with
    | last =>
      have hsub := hull_crossing_subset hD hc
      simp only [legParent, Fin.snoc_last]
      constructor <;> refine hsub (subset_convexHull ℝ _ ?_) <;>
        obtain ⟨c | c, b⟩ := h <;> simp [corners, CrossingEnd.edge, CrossingEnd.crossing]
    | cast a =>
      simp only [legParent, Fin.snoc_castSucc, id_eq]
      by_contra ha
      exact (leg_not_inDisc hD hA hv hc ha).1 hx
  obtain ⟨ht, hh⟩ := legTail_parent (h := h) (v := v) x
  refine ⟨?_, ?_⟩
  · show legTail D h v x ∈ interior U ∨ _
    rcases ht with ⟨e, -⟩ | e
    · exact .inl (e.symm ▸ hvU)
    · refine ((hrim _ hpar).1).imp (fun hi => e.symm ▸ hi) ?_
      rintro ⟨a, ha, hae⟩
      obtain ⟨hn, -, t'⟩ := leg_not_inDisc hD hA hv hc ha
      exact ⟨a.castSucc, hn, t'.trans (hae.trans e.symm)⟩
  · show legHead D h v x ∈ interior U ∨ _
    rcases hh with ⟨e, -⟩ | e
    · exact .inl (e.symm ▸ hvU)
    · refine ((hrim _ hpar).2).imp (fun hi => e.symm ▸ hi) ?_
      rintro ⟨a, ha, hae⟩
      obtain ⟨hn, t, -⟩ := leg_not_inDisc hD hA hv hc ha
      exact ⟨a.castSucc, hn, t.trans (hae.trans e.symm)⟩

/-- **One corner on the rim fewer.** -/
theorem ncard_rimCorners_legCut (hrimc : h.corner ∉ interior U) :
    (LocalMaps.rimCorners (legCut hA hv) U m).ncard <
      (LocalMaps.rimCorners D U m).ncard := by
  have hvU : v ∈ interior U := interior_mono (hull_crossing_subset hD hc) hv.mem
  obtain ⟨k, hk, hkn⟩ := D.exists_corner h.crossing h.corner_mem_corners
  refine ncard_lt_ncard (t := LocalMaps.rimCorners D U m) ?_ (toFinite _)
  refine (ssubset_iff_of_subset ?_).2 ⟨(h.crossing, k), ⟨hc, hk, hkn.symm ▸ hrimc⟩, ?_⟩
  · rintro ⟨d, j⟩ ⟨hd, hj, hn⟩
    obtain ⟨g, -, hg, hg', -⟩ := exists_end_node hA hv d hj
    refine ⟨hd, hj, ?_⟩
    change (legCut hA hv).node d j ∉ interior U at hn
    rw [hg', legEnd_eq hA] at hn
    split_ifs at hn
    exacts [absurd hvU hn, hg.symm ▸ hn]
  · rintro ⟨-, -, hn⟩
    obtain ⟨g, -, hg, hg', -⟩ := exists_end_node hA hv h.crossing hk
    change (legCut hA hv).node h.crossing k ∉ interior U at hn
    rw [hg', legEnd_eq hA, if_pos (hg.symm.trans hkn)] at hn
    exact hn hvU

end Disc

/-- **A cut on the leg is a leg cut.** -/
theorem isLegCut_legCut (hA : CrossingsApart D) (hv : IsLegPoint D h v) {k : Fin 8} (hk : k < 4)
    (hn : D.node h.crossing k = h.corner)
    (hmem : v ∈ openSegment ℝ (D.node h.crossing k) (D.node h.crossing (k + 4))) :
    IsLegCut D (legCut hA hv) h.crossing k v where
  index_lt := hk
  numCrossings_eq := rfl
  positive d d' e := by
    obtain rfl : d = d' := Fin.ext e
    exact isPositive_legCut hA hv d
  corner d d' e j hj := by
    obtain rfl : d = d' := Fin.ext e
    obtain ⟨g, hgd, hg, hg', -⟩ := exists_end_node hA hv d hj
    rw [hg', legEnd_eq hA, hg]
    by_cases hjk : d = h.crossing ∧ j = k
    · rw [if_pos hjk, if_pos]
      rw [← hg, hjk.1, hjk.2, hn]
    · rw [if_neg hjk, if_neg fun e' => hjk ?_]
      obtain rfl := CrossingEnd.corner_injective hA e'
      subst hgd
      exact ⟨rfl, D.node_injective _ (hg.trans hn.symm)⟩
  plain := by
    obtain ⟨g, -, hg, -, hlow⟩ := exists_end_node hA hv h.crossing hk
    obtain rfl := CrossingEnd.corner_injective hA (hg.symm.trans hn)
    obtain ⟨hlast, hcast⟩ := isPlain_legCut hA hv
    have hpair : legPair k (D.node g.crossing k) v =
        (legTail D g v (Fin.last _), legHead D g v (Fin.last _)) := by
      obtain ⟨z, b⟩ := g
      unfold legPair
      rw [hn]
      cases b
      · rw [if_pos (hlow.2 rfl)]
        simp [legTail, legHead]
      · rw [if_neg fun hlt => Bool.noConfusion (hlow.1 hlt)]
        simp [legTail, legHead]
    rw [hpair]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      induction x using Fin.lastCases with
      | last => exact mem_insert _ _
      | cast a =>
        have ha := (hcast a).1 hx
        obtain ⟨t, t'⟩ := leg_castSucc_of_ne g v (x := a) fun e => g.not_isPlain_edge (e ▸ ha)
        exact mem_insert_of_mem _ ⟨a, ha, Prod.ext t t'⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨Fin.last _, hlast, rfl⟩
      · obtain ⟨t, t'⟩ := leg_castSucc_of_ne g v (x := a) fun e => g.not_isPlain_edge (e ▸ ha)
        exact ⟨a.castSucc, (hcast a).2 ha, Prod.ext t.symm t'.symm⟩
  mem := hmem

/-- **Cuts on the segment of the crossing are drawn by the same chart.** -/
theorem draws_legCut (hA : CrossingsApart D) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hv : IsLegPoint D h (point D h.edge q))
    {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L φ) : Draws (legCut hA hv) L φ := by
  classical
  let α : Fin (D.numEdges + 1) → ℝ := Fin.snoc (α := fun _ => ℝ)
    (fun a => bif h.2 then 0 else if a = h.edge then q else 0) (bif h.2 then q else 0)
  let β : Fin (D.numEdges + 1) → ℝ := Fin.snoc (α := fun _ => ℝ)
    (fun a => bif h.2 then if a = h.edge then q else 1 else 1) (bif h.2 then 1 else q)
  have hpts : ∀ x, legTail D h (point D h.edge q) x = point D (legParent D h x) (α x) ∧
      legHead D h (point D h.edge q) x = point D (legParent D h x) (β x) ∧
      0 ≤ α x ∧ α x < β x ∧ β x ≤ 1 := by
    intro x
    induction x using Fin.lastCases with
    | last =>
      obtain ⟨z, b⟩ := h
      cases b <;>
        simp [α, β, legTail, legHead, legParent, CrossingEnd.corner, hq.1, hq.2, hq.1.le,
          hq.2.le]
    | cast a =>
      rcases eq_or_ne a h.edge with rfl | hne
      · obtain ⟨z, b⟩ := h
        cases b <;> simp [α, β, legTail, legHead, legParent, hq.1, hq.2, hq.1.le, hq.2.le]
      · obtain ⟨t, t'⟩ := leg_castSucc_of_ne h (point D h.edge q) hne
        rw [t, t']
        cases hb : h.2 <;> simp [α, β, legParent, hne, hb]
  have hcar : IsCarriedInto D (legCut hA hv) φ φ (legParent D h)
      (fun x => lineMap (α x) (β x)) (Equiv.refl _) := by
    refine ⟨fun x => lineMap_continuous.continuousOn, fun x a _ b _ hab => ?_,
        fun x t ht => ?_, fun x t _ => congrArg φ ?_, fun x x' hf => ?_, fun a s hs => ?_,
        fun c => ?_, fun c => ?_⟩
    · simp only [lineMap_apply_module', smul_eq_mul]
      linarith [mul_lt_mul_of_pos_right hab (sub_pos.2 (hpts x).2.2.2.1)]
    · obtain ⟨-, -, h0, hlt, h1⟩ := hpts x
      show lineMap (α x) (β x) t ∈ Icc (0 : ℝ) 1
      simp only [lineMap_apply_module', smul_eq_mul]
      constructor <;> nlinarith [ht.1, ht.2]
    · show lineMap (legTail D h _ x) (legHead D h _ x) t = _
      rw [(hpts x).1, (hpts x).2.1]
      exact ((lineMap (D.tail _) (D.head _) : ℝ →ᵃ[ℝ] ℝ × ℝ).apply_lineMap _ _ t).symm
    · change legTail D h (point D h.edge q) x' = legHead D h (point D h.edge q) x at hf
      obtain ⟨ta, -, a0, -, -⟩ := hpts x'
      obtain ⟨-, tb, -, -, b1⟩ := hpts x
      simp only [lineMap_apply_zero, lineMap_apply_one]
      rcases (legTail_parent (v := point D h.edge q) x').1 with ⟨h₁, p₁⟩ | h₁ <;>
        rcases (legTail_parent (v := point D h.edge q) x).2 with ⟨h₂, p₂⟩ | h₂
      · refine .inl ⟨p₁.trans p₂.symm, point_injective (D := D) h.edge ?_⟩
        rw [p₁] at ta
        rw [p₂] at tb
        exact (ta.symm.trans (hf.trans tb))
      · exact absurd (h₁.symm.trans (hf.trans h₂)) (hv.ne_end _).2
      · exact absurd (h₂.symm.trans (hf.symm.trans h₁)) (hv.ne_end _).1
      · refine .inr ⟨h₁.symm.trans (hf.trans h₂), point_injective (D := D) (legParent D h x) ?_,
          point_injective (D := D) (legParent D h x') ?_⟩
        · rw [point_one]; exact tb.symm.trans h₂
        · rw [point_zero]; exact ta.symm.trans h₁
    · have inside : ∀ x, legParent D h x = a → s ∈ Icc (α x) (β x) →
          ∃ x, ∃ r ∈ Icc (0 : ℝ) 1, legParent D h x = a ∧ lineMap (α x) (β x) r = s := by
        intro x hp hsx
        rw [← segment_eq_Icc (hsx.1.trans hsx.2), segment_eq_image_lineMap] at hsx
        obtain ⟨r, hr, hrs⟩ := hsx
        exact ⟨x, r, hr, hp, hrs⟩
      rcases eq_or_ne a h.edge with rfl | hne
      · rcases le_total s q with hle | hle <;> obtain ⟨z, _ | _⟩ := h
        · exact inside (Fin.last _) (by simp [legParent]) (by simp [α, β, hle, hs.1])
        · exact inside (CrossingEnd.edge (z, true)).castSucc (by simp [legParent])
            (by simp [α, β, hle, hs.1])
        · exact inside (CrossingEnd.edge (z, false)).castSucc (by simp [legParent])
            (by simp [α, β, hle, hs.2])
        · exact inside (Fin.last _) (by simp [legParent]) (by simp [α, β, hle, hs.2])
      · refine inside a.castSucc (by simp [legParent]) ?_
        obtain ⟨z, _ | _⟩ := h <;>
          simp [α, β, hne, hs.1, hs.2]
    · show legParent D h (D.overEdge c).castSucc = D.overEdge c
      simp [legParent]
    · show legParent D h (D.underEdge c).castSucc = D.underEdge c
      simp [legParent]
  exact hcar.draws hd.1 hd

/-- Repositioning the cut diagram moves the new point. -/
theorem exists_reposition_legCut (hA : CrossingsApart D) (hv : IsLegPoint D h v)
    (hw : IsLegPoint D h w) :
    ∃ hT : IsPosition (legCut hA hv) (legTail D h w),
      reposition (legCut hA hv) (legTail D h w) hT = legCut hA hw := by
  have hsucc : ∀ x, legTail D h w ((legCut hA hv).succEdge x) = legHead D h w x := fun x => by
    exact (leg_eq_update hv w _).1.trans
      ((congrArg _ ((legCut hA hv).tail_succEdge x)).trans (leg_eq_update hv w x).2.symm)
  have hT : IsPosition (legCut hA hv) (legTail D h w) :=
    { injective := legTail_injective hw
      crosses := fun c => by
        rw [hsucc, hsucc]
        exact (legCut hA hw).crosses c
      meet := fun x x' hne hc => by
        simp only [movedSegment, hsucc]
        exact (legCut hA hw).meet x x' hne hc
      quad_edge := fun c x h₁ h₂ => by
        simp only [movedSegment, movedCorners, hsucc]
        exact (legCut hA hw).quad_edge c x h₁ h₂
      quad_quad := fun c c' hne => by
        simp only [movedCorners, hsucc]
        exact (legCut hA hw).quad_quad c c' hne }
  refine ⟨hT, ?_⟩
  have hhead : (fun x => legTail D h w ((legCut hA hv).succEdge x)) = legHead D h w :=
    funext hsucc
  simp only [reposition, legCut]
  congr 1

/-- **The leg cut, the drawing on the same chart, and the moves between them.** -/
theorem exists_legCut_drawn {L : Canon.Link} {A : LocalMaps.Drawn L}
    (hA : AgreeOutside A.diagram A.diagram U m) (hrim : TouchesRimAtEnds A.diagram U)
    {c : Fin A.diagram.numCrossings} (hc : m ≤ (c : ℕ)) {k : Fin 8} (hk : k < 4)
    (ha : A.diagram.node c k ∉ interior U) {η : ℝ} (hη : 0 < η) :
    ∃ (A' : DrawnDiagram) (v : ℝ × ℝ) (A'' : LocalMaps.Drawn L) (s s' : ℝ × ℝ → ℝ × ℝ),
      IsLegCut A.diagram A' c k v ∧ ‖v - A.diagram.node c k‖ < η ∧
      AgreeOutside A.diagram A' U m ∧ TouchesRimAtEnds A' U ∧ CrossingsApart A' ∧
      A''.chart = A.chart ∧ AgreeOutside A.diagram A''.diagram U m ∧
      TouchesRimAtEnds A''.diagram U ∧
      (LocalMaps.rimCorners A''.diagram U m).ncard <
        (LocalMaps.rimCorners A.diagram U m).ncard ∧
      InnerChain U m A' A''.diagram s ∧
      (∀ x ∈ plainSupport A.diagram, JoinedIn (freeSupport A''.diagram) (s x) x) ∧
      (∀ x ∈ plainSupport A.diagram, JoinedIn (freeSupport A') (s' x) x) ∧
      InnerChain U m A''.diagram A' s' ∧
      (∀ x ∈ freeSupport A''.diagram, JoinedIn (freeSupport A''.diagram) (s (s' x)) x) := by
  classical
  obtain ⟨hD, hap⟩ := And.intro A.uncoloured A.apart
  obtain ⟨h, rfl, hn⟩ := exists_crossingEnd (D := A.diagram) (c := c) (z := A.diagram.node c k)
    (node_mem_corners hk)
  set H := convexHull ℝ (corners A.diagram h.crossing)
  obtain ⟨ε, hε, hleg⟩ := exists_isLegPoint h
  have hgood : ∀ w ∈ interior H ∩ Metric.ball h.corner ε, IsLegPoint A.diagram h w :=
    fun w hw => hleg w hw.1 hw.2
  have hconv : Convex ℝ (interior H ∩ Metric.ball h.corner ε) :=
    (convex_convexHull ℝ _).interior.inter (convex_ball _ _)
  -- a point of the leg and a point of the segment near the corner
  have hnear : ∀ z : ℝ × ℝ, z ∈ interior H → ∀ δ > 0,
      ∃ t ∈ Ioo (0 : ℝ) 1, lineMap h.corner z t ∈ openSegment ℝ h.corner z ∧
        lineMap h.corner z t ∈ interior H ∧ ‖lineMap h.corner z t - h.corner‖ < δ := by
    intro z hz δ hδ
    have hlim : Tendsto (fun t : ℝ => lineMap h.corner z t) (𝓝 0) (𝓝 h.corner) :=
      lineMap_continuous.tendsto' 0 h.corner (lineMap_apply_zero _ _)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), lineMap h.corner z t ∈ Metric.ball h.corner δ :=
      hlim.mono_left nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
    obtain ⟨t, ht, hball⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))) hev).exists
    have hop : lineMap h.corner z t ∈ openSegment ℝ h.corner z := by
      rw [openSegment_eq_image_lineMap]
      exact mem_image_of_mem _ ht
    exact ⟨t, ht, hop, (convex_convexHull ℝ _).openSegment_self_interior_subset_interior
      (subset_convexHull ℝ _ h.corner_mem_corners) hz hop, by rwa [← dist_eq_norm]⟩
  obtain ⟨t, -, hvop, hvint, hvn⟩ := hnear _ (node_mem_interior h.crossing
    (k := k + 4) (by fin_cases k <;> first | decide | exact absurd hk (by decide)))
    (min η ε) (lt_min hη hε)
  set v := lineMap h.corner (A.diagram.node h.crossing (k + 4)) t with hvdef
  -- the double point, as a parameter of the cut segment
  obtain ⟨a₀, ha₀, hX⟩ : ∃ a₀ ∈ Ioo (0 : ℝ) 1,
      h.corner - a₀ • h.inward ∈ interior H := by
    have hXi := crossing_mem_interior (D := A.diagram) h.crossing
    have key : ∀ p ∈ Ioo (0 : ℝ) 1, ∃ a₀ ∈ Ioo (0 : ℝ) 1,
        h.corner - a₀ • h.inward = point A.diagram h.edge p := fun p hp => by
      refine ⟨bif h.2 then 1 - p else p, ?_, ?_⟩
      · cases h.2 <;> constructor <;> simp <;> linarith [hp.1, hp.2]
      · rw [← h.point_edge]
        cases h.2 <;> simp
    rcases (partner_spec h).2 with ⟨he, -⟩ | ⟨he, -⟩
    · obtain ⟨a₀, h₁, h₂⟩ := key _ (overParam_mem h.crossing)
      exact ⟨a₀, h₁, by rw [h₂, he]; exact hXi⟩
    · obtain ⟨a₀, h₁, h₂⟩ := key _ (underParam_mem h.crossing)
      exact ⟨a₀, h₁, by rw [h₂, he, ← point_overParam]; exact hXi⟩
  obtain ⟨t', ht', -, hqint, hqn⟩ := hnear _ hX ε hε
  set a := t' * a₀ with hadef
  have haI : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos ht'.1 ha₀.1, lt_of_le_of_lt (mul_le_of_le_one_left ha₀.1.le ht'.2.le) ha₀.2⟩
  set q : ℝ := bif h.2 then 1 - a else a
  have hqI : q ∈ Ioo (0 : ℝ) 1 := by
    simp only [q]
    cases h.2 <;> constructor <;> simp <;> linarith [haI.1, haI.2]
  have hqeq : point A.diagram h.edge q = lineMap h.corner (h.corner - a₀ • h.inward) t' := by
    rw [h.point_edge, lineMap_apply_module', hadef, mul_smul]
    module
  rw [← hqeq] at hqint hqn
  have hvlp := hgood v ⟨hvint, mem_ball_iff_norm.2 (hvn.trans_le (min_le_right _ _))⟩
  have hqlp := hgood (point A.diagram h.edge q) ⟨hqint, mem_ball_iff_norm.2 hqn⟩
  let A'' : LocalMaps.Drawn L :=
    { diagram := legCut hap hqlp
      uncoloured := isUncoloured_legCut hap hqlp hD
      apart := crossingsApart_legCut hap hqlp
      chart := A.chart
      draws := draws_legCut hap hqI hqlp A.draws }
  -- the path of the new corner
  let T : ℝ → Fin (legCut hap hvlp).numEdges → ℝ × ℝ := fun τ =>
    legTail A.diagram h (lineMap v (point A.diagram h.edge q) τ)
  have hpath : ∀ τ ∈ Icc (0 : ℝ) 1, IsLegPoint A.diagram h
      (lineMap v (point A.diagram h.edge q) τ) := fun τ hτ =>
    hgood _ (hconv.segment_subset ⟨hvint, mem_ball_iff_norm.2 (hvn.trans_le (min_le_right _ _))⟩
      ⟨hqint, mem_ball_iff_norm.2 hqn⟩
      (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hτ))
  have hrep := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => exists_reposition_legCut hap hvlp (hpath τ hτ)
  have hTc : Continuous T := by
    refine continuous_pi fun x => ?_
    refine Continuous.congr ?_ fun τ => ((leg_eq_update hvlp _ x).1).symm
    simp only [Function.update_apply]
    split_ifs
    exacts [lineMap_continuous, continuous_const]
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hagree : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      AgreeOutside A.diagram (legCut hap (hpath τ hτ)) U m :=
    fun τ hτ => agreeOutside_legCut hA hap (hpath τ hτ) hc
  have hcast : ∀ w (hw : IsLegPoint A.diagram h w) (hw' : IsLegPoint A.diagram h v),
      w = v → legCut hap hw = legCut hap hw' := fun w hw hw' e => by subst e; rfl
  have hcast' : ∀ w (hw : IsLegPoint A.diagram h w),
      w = point A.diagram h.edge q → legCut hap hw = legCut hap hqlp :=
    fun w hw e => by subst e; rfl
  have e0 := hcast _ (hpath 0 h0) hvlp (lineMap_apply_zero _ _)
  have e1 := hcast' _ (hpath 1 h1) (lineMap_apply_one _ _)
  obtain ⟨s, s', hs, hs', hm, hm', hinv, hfix⟩ :=
    exists_slides (hrep 0 h0).fst (hrep 1 h1).fst
  have r0 : reposition (legCut hap hvlp) (T 0) (hrep 0 h0).fst = legCut hap hvlp :=
    (hrep 0 h0).snd.trans e0
  have r1 : reposition (legCut hap hvlp) (T 1) (hrep 1 h1).fst = legCut hap hqlp :=
    (hrep 1 h1).snd.trans e1
  have hapv := crossingsApart_legCut hap hvlp
  have hto : InnerChain U m (legCut hap hvlp) (legCut hap hqlp) s := by
    have key := InnerChain.move (U := U) (m := m) T (fun τ hτ => (hrep τ hτ).fst) s hapv
      hTc.continuousOn (fun τ hτ => by
        rw [(hrep 0 h0).snd, (hrep τ hτ).snd]
        exact (hagree 0 h0).symm.trans (hagree τ hτ))
      (fun τ hτ => by
        rw [(hrep τ hτ).snd]
        exact touchesRimAtEnds_legCut hA hap (hpath τ hτ) hc hrim) hs hm
    rwa [r0, r1] at key
  have hfro : InnerChain U m (legCut hap hqlp) (legCut hap hvlp) s' := by
    have key : ∀ (Z : ℝ → Fin (legCut hap hvlp).numEdges → ℝ × ℝ)
        (hZ : ∀ τ ∈ Icc (0 : ℝ) 1, IsPosition (legCut hap hvlp) (Z τ)),
        Z = (fun τ => T (1 - τ)) →
        InnerChain U m (reposition (legCut hap hvlp) (Z 0) (hZ 0 h0))
          (reposition (legCut hap hvlp) (Z 1) (hZ 1 h1)) s' →
        InnerChain U m (legCut hap hqlp) (legCut hap hvlp) s' := by
      rintro Z hZ rfl hch
      have hch' : InnerChain U m (reposition (legCut hap hvlp) (T 1) (hrep 1 h1).fst)
          (reposition (legCut hap hvlp) (T 0) (hrep 0 h0).fst) s' := by simpa using hch
      rwa [r1, r0] at hch'
    refine key _ (fun τ hτ => (hrep _ (hI τ hτ)).fst) rfl (InnerChain.move (fun τ => T (1 - τ))
      (fun τ hτ => (hrep _ (hI τ hτ)).fst) s' hapv (hTc.comp (by fun_prop)).continuousOn
      (fun τ hτ => ?_) (fun τ hτ => ?_) ?_ ?_)
    · rw [(hrep _ (hI 0 h0)).snd, (hrep _ (hI τ hτ)).snd]
      exact (hagree _ (hI 0 h0)).symm.trans (hagree _ (hI τ hτ))
    · rw [(hrep _ (hI τ hτ)).snd]
      exact touchesRimAtEnds_legCut hA hap (hpath _ (hI τ hτ)) hc hrim
    · simpa [T] using hs'
    · simpa [T] using hm'
  -- the plain points of the first drawing stay
  have hplain : ∀ x ∈ plainSupport A.diagram,
      (s x = x ∧ s' x = x) ∧ ∀ w (hw : IsLegPoint A.diagram h w),
        x ∈ freeSupport (legCut hap hw) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    have hbe : b ≠ h.edge := fun e => h.not_isPlain_edge (e ▸ hb)
    refine ⟨?_, fun w hw => ?_⟩
    · have key : ∀ τ, T τ b.castSucc = A.diagram.tail b ∧
          ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
            T τ ((legCut hap hvlp).succEdge b.castSucc) = A.diagram.head b := fun τ =>
        ⟨(leg_castSucc_of_ne h _ hbe).1, fun _ =>
          (leg_eq_update hvlp _ _).1.trans
            ((congrArg _ ((legCut hap hvlp).tail_succEdge b.castSucc)).trans
              ((leg_eq_update hvlp _ b.castSucc).2.symm.trans (leg_castSucc_of_ne h _ hbe).2))⟩
      refine hfix b.castSucc (((isPlain_legCut hap hvlp).2 b).2 hb)
        ((key 0).1.trans (key 1).1.symm) (((key 0).2 h0).trans ((key 1).2 h1).symm) x ?_
      show x ∈ segment ℝ (T 0 b.castSucc) (T 0 ((legCut hap hvlp).succEdge b.castSucc))
      rw [(key 0).1, (key 0).2 h0]
      exact hxb
    · have hxw : x ∈ segment ℝ ((legCut hap hw).tail b.castSucc)
          ((legCut hap hw).head b.castSucc) := by
        show x ∈ segment ℝ (legTail _ h w b.castSucc) (legHead _ h w b.castSucc)
        rwa [(leg_castSucc_of_ne h w hbe).1, (leg_castSucc_of_ne h w hbe).2]
      refine ⟨mem_iUnion.2 ⟨_, hxw⟩, fun d hd => ?_⟩
      obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint (D := legCut hap hw) d
      obtain rfl := Placement.crossPoint_unique hd hp
      exact (mem_ends_of_isPlain (((isPlain_legCut hap hw).2 b).2 hb)
        (not_isPlain (.inl rfl)) hxw hp.1).elim h₁ h₂
  refine ⟨legCut hap hvlp, v, A'', s, s',
    isLegCut_legCut hap hvlp hk hn.symm (by rw [← hn]; exact hvop), ?_,
    agreeOutside_legCut hA hap hvlp hc, touchesRimAtEnds_legCut hA hap hvlp hc hrim, hapv, rfl,
    agreeOutside_legCut hA hap hqlp hc, touchesRimAtEnds_legCut hA hap hqlp hc hrim,
    ncard_rimCorners_legCut hA hap hqlp hc (hn ▸ ha), hto, fun x hx => ?_, fun x hx => ?_, hfro,
    fun x hx => ?_⟩
  · rw [← hn]
    exact hvn.trans_le (min_le_left _ _)
  · rw [(hplain x hx).1.1]
    exact JoinedIn.refl ((hplain x hx).2 _ hqlp)
  · rw [(hplain x hx).1.2]
    exact JoinedIn.refl ((hplain x hx).2 _ hvlp)
  · have hx' : x ∈ diagramSupport (reposition (legCut hap hvlp) (T 1) (hrep 1 h1).fst) := by
      rw [r1]
      exact hx.1
    rw [hinv x hx']
    exact JoinedIn.refl hx

end FloerLinks.InnerMoves

end
