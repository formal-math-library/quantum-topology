/-
The colourings of a planar piece with one coupon and no horizontal point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponTarget
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponReads

/-!
# Colourings of a coupon piece

The trace of a piece with lanes consists of the ribbons that pass, each a component, and the coupon
with its legs, one more component. So there is one colouring with given colours at the faces when
the passing ribbons keep theirs and the legs have one colour, and none otherwise.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.card_colourings`: the number of colourings.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

/-- A locally constant function on a set is constant on a preconnected part. -/
theorem apply_eq_of_preconnected_subset {T K : Set (ℝ × ℝ)} {f : T → Bool}
    (hf : IsLocallyConstant f) (hK : _root_.IsPreconnected K) (hKT : K ⊆ T) {x y : ℝ × ℝ}
    (hx : x ∈ K)
    (hy : y ∈ K) : f ⟨x, hKT hx⟩ = f ⟨y, hKT hy⟩ := by
  refine hf.apply_eq_of_isPreconnected (s := Subtype.val ⁻¹' K) ?_ hx hy
  refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hKT]
  exact hK

namespace CouponLanes

variable (L : CouponLanes D)

open Classical in
/-- The component of a ribbon: itself when it passes, the coupon when it is a leg. -/
def component (r : Fin D.graph.ribbons) : Option (Fin D.graph.ribbons) :=
  if r ∈ L.lefts ++ L.rights then some r else none

/-- The points of a component. -/
def componentSet : Option (Fin D.graph.ribbons) → Set (ℝ × ℝ)
  | some r => {x | r ∈ L.lefts ++ L.rights ∧ x ∈ (fun s => (D.strand r s).2) '' Icc 0 1}
  | none => (fun q => (D.plaque L.coupon q).2) '' unitSquare ∪
      ⋃ r ∈ {r | r ∈ L.below ++ L.above}, (fun s => (D.strand r s).2) '' Icc 0 1

/-- Passing ribbons are no legs. -/
theorem notMem_legs {r : Fin D.graph.ribbons} (hr : r ∈ L.lefts ++ L.rights) :
    r ∉ L.below ++ L.above := by
  have hn := L.nodup
  simp only [List.nodup_append, List.mem_append] at hn hr ⊢
  rintro (h | h) <;> rcases hr with hr | hr
  exacts [hn.1.1.2.2 r hr r h rfl, hn.1.2.2 r (Or.inr h) r hr rfl,
    hn.2.2 r (Or.inl (Or.inl hr)) r h rfl, hn.2.2 r (Or.inr hr) r h rfl]

/-- A ribbon lies in its component. -/
theorem image_strand_subset (r : Fin D.graph.ribbons) :
    (fun s => (D.strand r s).2) '' Icc 0 1 ⊆ L.componentSet (L.component r) := by
  intro x hx
  by_cases h : r ∈ L.lefts ++ L.rights
  · rw [component, if_pos h]
    exact ⟨h, hx⟩
  · rw [component, if_neg h]
    refine Or.inr (mem_iUnion₂.2 ⟨r, ?_, hx⟩)
    have := L.mem_all r
    simp only [List.mem_append, mem_ofPred_eq] at this h ⊢
    tauto

/-- The trace is the union of the components. -/
theorem planarTrace_eq : planarTrace D = ⋃ i, L.componentSet i := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro (hx | hx)
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨_, L.image_strand_subset r hr⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨none, Or.inl (L.unique c ▸ hc)⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases i with _ | r
    · rcases hi with h | h
      · exact Or.inr (mem_iUnion.2 ⟨_, h⟩)
      · obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion.2 ⟨r, hr⟩)
    · exact Or.inl (mem_iUnion.2 ⟨r, hi.2⟩)

/-- A component is closed and preconnected. -/
theorem isClosed_and_isPreconnected_componentSet (i : Option (Fin D.graph.ribbons)) :
    IsClosed (L.componentSet i) ∧ _root_.IsPreconnected (L.componentSet i) := by
  have hK : ∀ r, IsCompact ((fun s => (D.strand r s).2) '' Icc 0 1) := fun r =>
    isCompact_Icc.image (D.strand_contDiff r).continuous.snd
  have hKc : ∀ r, _root_.IsPreconnected ((fun s => (D.strand r s).2) '' Icc 0 1) := fun r =>
    isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.snd.continuousOn
  have hR : IsCompact ((fun q => (D.plaque L.coupon q).2) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff _).continuous.snd
  have hRc : _root_.IsPreconnected ((fun q => (D.plaque L.coupon q).2) '' unitSquare) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (D.plaque_contDiff _).continuous.snd.continuousOn
  rcases i with _ | r
  · refine ⟨hR.isClosed.union ((toFinite _).isClosed_biUnion fun r _ => (hK r).isClosed), ?_⟩
    have hmeet : ∀ r ∈ L.below ++ L.above, ∃ x, x ∈ (fun s => (D.strand r s).2) '' Icc 0 1 ∧
        x ∈ (fun q => (D.plaque L.coupon q).2) '' unitSquare := by
      intro r hr
      have hw : 0 < L.right - L.left := sub_pos.2 L.left_lt_right
      have hq : ∀ y ∈ Ioo L.left L.right, ∀ top : Bool,
          (y, if top then L.top else L.bot) ∈
            (fun q => (D.plaque L.coupon q).2) '' unitSquare := by
        intro y hy top
        have hm : (((y - L.left) / (L.right - L.left), level top) : ℝ × ℝ) ∈ unitSquare :=
          ⟨⟨div_nonneg (by linarith [hy.1]) hw.le, (div_le_one hw).2 (by linarith [hy.2])⟩,
            by cases top <;> simp [level]⟩
        refine ⟨_, hm, ?_⟩
        simp only [L.plaque_eq _ hm, mul_div_cancel₀ _ hw.ne']
        cases top <;> simp [level]
      rcases List.mem_append.1 hr with h | h
      · refine ⟨(L.pos r L.bot, L.bot), ⟨1, by simp, ?_⟩,
          by simpa using hq _ (L.below_mem r h) false⟩
        simp only [L.strand_eq r 1 (by simp), (L.below_ends r h).2]
      · refine ⟨(L.pos r L.top, L.top), ⟨0, by simp, ?_⟩,
          by simpa using hq _ (L.above_mem r h) true⟩
        simp only [L.strand_eq r 0 (by simp), (L.above_ends r h).1]
    refine isPreconnected_of_forall ((D.plaque L.coupon (0, 0)).2) fun y hy => ?_
    have h0 : (D.plaque L.coupon (0, 0)).2 ∈
        (fun q => (D.plaque L.coupon q).2) '' unitSquare := ⟨(0, 0), by simp [unitSquare], rfl⟩
    rcases hy with hy | hy
    · exact ⟨_, subset_union_left, h0, hy, hRc⟩
    · obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy
      obtain ⟨x, hx, hx'⟩ := hmeet r hr
      exact ⟨_, union_subset_union subset_rfl fun z hz => mem_iUnion₂.2 ⟨r, hr, hz⟩,
        Or.inl h0, Or.inr hyr, hRc.union x hx' hx (hKc r)⟩
  · by_cases h : r ∈ L.lefts ++ L.rights
    · have e : L.componentSet (some r) = (fun s => (D.strand r s).2) '' Icc 0 1 := by
        ext
        simp only [componentSet, mem_ofPred_eq, h, true_and]
      rw [e]
      exact ⟨(hK r).isClosed, hKc r⟩
    · have e : L.componentSet (some r) = ∅ := by
        ext
        simp only [componentSet, mem_ofPred_eq, h, false_and, mem_empty_iff_false]
      rw [e]
      exact ⟨isClosed_empty, isPreconnected_empty⟩

/-- The components are disjoint. -/
theorem component_unique (hD : IsUprightDiagram D) {i j : Option (Fin D.graph.ribbons)}
    {x : ℝ × ℝ} (hi : x ∈ L.componentSet i) (hj : x ∈ L.componentSet j) : i = j := by
  have key : ∀ (r : Fin D.graph.ribbons) {x : ℝ × ℝ}, r ∈ L.lefts ++ L.rights →
      x ∈ (fun s => (D.strand r s).2) '' Icc 0 1 → x ∉ L.componentSet none := by
    rintro r _ hr ⟨s, hs, rfl⟩ (⟨q, hq, e⟩ | h)
    · have h1 : D.strand r s = D.plaque L.coupon q := Prod.ext
        ((hD.inPlane r s hs).1.trans (by rw [L.plaque_eq q hq])) e.symm
      obtain ⟨b, top, hm, -⟩ := D.strand_plaque r L.coupon s q hs hq h1
      refine L.notMem_legs hr (List.mem_append.2 ?_)
      cases top
      · rw [L.legs_false] at hm
        obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
        obtain rfl : r' = r := congrArg Prod.fst e'
        exact Or.inl hr'
      · rw [L.legs_true] at hm
        obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
        obtain rfl : r' = r := congrArg Prod.fst e'
        exact Or.inr hr'
    · obtain ⟨r', hr', s', hs', e⟩ := mem_iUnion₂.1 h
      have h1 : D.strand r' s' = D.strand r s :=
        Prod.ext ((hD.inPlane r' s' hs').1.trans (hD.inPlane r s hs).1.symm) e
      obtain ⟨rfl, -⟩ := D.strand_injective r' r s' s hs' hs h1
      exact L.notMem_legs hr hr'
  rcases i with _ | r <;> rcases j with _ | r'
  · rfl
  · exact absurd hi (key r' hj.1 hj.2)
  · exact absurd hj (key r hi.1 hi.2)
  · obtain ⟨-, s, hs, rfl⟩ := hi
    obtain ⟨-, s', hs', e⟩ := hj
    rw [(D.strand_injective r' r s' s hs' hs
      (Prod.ext ((hD.inPlane r' s' hs').1.trans (hD.inPlane r s hs).1.symm) e)).1]

/-- The edge points of a face are the ends of its lanes. -/
theorem ofFn_edgePoints (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (top : Bool) : List.ofFn (edgePoints (if top then Y else X) top) =
      (L.face top).map fun r => (L.pos r (level top), level top) := by
  have e : List.ofFn (edgePoints (if top then Y else X) top) =
      (if top then Y else X).pointList.map fun a => (a.1.2, level top) := by
    refine List.ext_getElem (by simp [Boundary.colWord]) fun n h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_map]
    rfl
  rw [e, L.pointList_face hD hX hY top, List.map_map]
  rfl

/-- The end of a lane on a face is in its component. -/
theorem face_point_mem {top : Bool} {r : Fin D.graph.ribbons} (hr : r ∈ L.face top) :
    (L.pos r (level top), level top) ∈ L.componentSet (L.component r) := by
  obtain ⟨e, he⟩ := (L.mem_face_iff top r).1 hr
  have hlev : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  refine L.image_strand_subset r ⟨level e, hlev, ?_⟩
  simp only [L.strand_eq r _ hlev, he]

open Classical in
/-- **The colourings of a coupon piece.** -/
theorem card_colourings (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (h : Fin X.colWord.length → Bool) (g : Fin Y.colWord.length → Bool) :
    Nat.card (colourings (planarTrace D)
      (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim h g)) =
      if CouponAdmits L.lefts.length L.below.length L.above.length (List.ofFn h) (List.ofFn g)
        then 1 else 0 := by
  set T := planarTrace D with hTdef
  have hT : T = ⋃ i, L.componentSet i := L.planarTrace_eq
  have hsub : ∀ i, L.componentSet i ⊆ T := fun i => hT ▸ subset_iUnion _ i
  have hS := L.isClosed_and_isPreconnected_componentSet
  -- the colours read along the faces
  have hread : ∀ (F : ℝ × ℝ → Bool) (c : Option (Fin D.graph.ribbons) → Bool),
      (∀ i, ∀ x ∈ L.componentSet i, F x = c i) → ∀ top,
        (List.ofFn fun j => F (edgePoints (if top then Y else X) top j)) =
          (L.face top).map fun r => c (L.component r) := by
    intro F c hF top
    rw [show (fun j => F (edgePoints (if top then Y else X) top j)) =
        F ∘ edgePoints (if top then Y else X) top from rfl, ← List.map_ofFn,
      L.ofFn_edgePoints hD hX hY top, List.map_map]
    exact List.map_congr_left fun r hr => hF _ _ (L.face_point_mem hr)
  have hedge : ∀ top j, edgePoints (if top then Y else X) top j ∈ T := by
    intro top j
    obtain ⟨r, hr, he⟩ := List.mem_map.1
      (L.ofFn_edgePoints hD hX hY top ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
    exact he ▸ hsub _ (L.face_point_mem hr)
  -- colours of components from colourings
  have hcol : ∀ f ∈ colourings T (Sum.elim (edgePoints X false) (edgePoints Y true))
      (Sum.elim h g), ∃ c : Option (Fin D.graph.ribbons) → Bool,
        (∀ i x (hx : x ∈ L.componentSet i), f ⟨x, hsub i hx⟩ = c i) ∧
        List.ofFn h = (L.face false).map (fun r => c (L.component r)) ∧
        List.ofFn g = (L.face true).map fun r => c (L.component r) := by
    intro f hf
    let c : Option (Fin D.graph.ribbons) → Bool := fun i =>
      if hi : (L.componentSet i).Nonempty then f ⟨hi.some, hsub i hi.some_mem⟩ else false
    have hc : ∀ i x (hx : x ∈ L.componentSet i), f ⟨x, hsub i hx⟩ = c i := fun i x hx => by
      simp only [c, dif_pos (show (L.componentSet i).Nonempty from ⟨x, hx⟩)]
      exact apply_eq_of_preconnected_subset hf.1 (hS i).2 (hsub i) hx (Nonempty.some_mem _)
    let F : ℝ × ℝ → Bool := fun x => if hx : x ∈ T then f ⟨x, hx⟩ else false
    have hF : ∀ i, ∀ x ∈ L.componentSet i, F x = c i := fun i x hx => by
      simp only [F, dif_pos (hsub i hx), hc i x hx]
    refine ⟨c, hc, ?_, ?_⟩
    · rw [← hread F c hF false]
      exact congrArg List.ofFn (funext fun j =>
        ((dif_pos (hedge false j)).trans (hf.2 (Sum.inl j) (hedge false j))).symm)
    · rw [← hread F c hF true]
      exact congrArg List.ofFn (funext fun j =>
        ((dif_pos (hedge true j)).trans (hf.2 (Sum.inr j) (hedge true j))).symm)
  have hthrough : ∀ r ∈ L.lefts ++ L.rights, L.component r = some r := fun r hr => if_pos hr
  have hlegs : ∀ r ∈ L.below ++ L.above, L.component r = none := fun r hr =>
    if_neg fun h' => L.notMem_legs h' hr
  have hface : ∀ (c : Option (Fin D.graph.ribbons) → Bool) (top : Bool),
      (L.face top).map (fun r => c (L.component r)) = L.lefts.map (fun r => c (some r)) ++
        (List.replicate (if top then L.above else L.below).length (c none) ++
          L.rights.map fun r => c (some r)) := by
    intro c top
    simp only [face, List.map_append, List.append_assoc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun r hr => by
      rw [hthrough r (List.mem_append_left _ hr)]) (congrArg₂ (· ++ ·) ?_
        (List.map_congr_left fun r hr => by rw [hthrough r (List.mem_append_right _ hr)]))
    refine List.eq_replicate_iff.2 ⟨List.length_map _, fun b hb => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    refine congrArg c (hlegs r ?_)
    cases top
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ hr
  split
  · next hA =>
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨f, hf⟩ ⟨f', hf'⟩ => ?_⟩, ?_⟩
    · -- a colouring is determined by the faces
      obtain ⟨c, hc, h1, h2⟩ := hcol f hf
      obtain ⟨c', hc', h1', h2'⟩ := hcol f' hf'
      have hagree : ∀ top, ∀ r ∈ L.face top, c (L.component r) = c' (L.component r) := by
        intro top
        cases top
        · exact List.map_inj_left.1 (h1.symm.trans h1')
        · exact List.map_inj_left.1 (h2.symm.trans h2')
      have hnone : c none = c' none := by
        obtain ⟨r, hr⟩ : ∃ r, r ∈ L.below ++ L.above := by
          refine List.exists_mem_of_ne_nil _ fun h0 => ?_
          obtain ⟨top, hne⟩ := hD.legs_ne L.coupon
          obtain ⟨h0b, h0a⟩ := List.append_eq_nil_iff.1 h0
          cases top
          · exact hne (by rw [L.legs_false, h0b]; rfl)
          · exact hne (by rw [L.legs_true, h0a]; rfl)
        rcases List.mem_append.1 hr with h' | h'
        · simpa [hlegs r hr] using hagree false r (by simp [face, h'])
        · simpa [hlegs r hr] using hagree true r (by simp [face, h'])
      refine Subtype.ext (funext fun ⟨x, hx⟩ => ?_)
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hT ▸ hx)
      show f ⟨x, hx⟩ = f' ⟨x, hx⟩
      rw [hc i x hi, hc' i x hi]
      rcases i with _ | r
      · exact hnone
      · have hmem : r ∈ L.face false := by
          have := hi.1
          simp only [face, List.mem_append] at this ⊢
          tauto
        simpa [hthrough r hi.1] using hagree false r hmem
    · -- a colouring from the colours
      obtain ⟨Lc, Rc, x, hl, hα, hβ⟩ := hA
      have hn : (L.lefts ++ L.rights).Nodup :=
        L.nodup.sublist (((List.sublist_append_left _ _).append_right _).trans
          (List.sublist_append_left _ _))
      have hlen : X.colWord.length = (L.face false).length := by
        simpa using congrArg List.length (L.colWord_face hD hX hY false)
      have hR : Rc.length = L.rights.length := by
        have := congrArg List.length hα
        simp [hl, hlen, face] at this
        omega
      obtain ⟨c', hc'⟩ := exists_map_eq hn (m := Lc ++ Rc) (by simp [hl, hR])
      rw [List.map_append] at hc'
      obtain ⟨hcl, hcr⟩ := List.append_inj hc' (by simp [hl])
      let c : Option (Fin D.graph.ribbons) → Bool := fun i => i.elim x c'
      let F : ℝ × ℝ → Bool := fun p => if hp : ∃ i, p ∈ L.componentSet i then c hp.choose else x
      have hF : ∀ i, ∀ p ∈ L.componentSet i, F p = c i := fun i p hp => by
        have hp' : ∃ i, p ∈ L.componentSet i := ⟨i, hp⟩
        simp only [F, dif_pos hp', L.component_unique hD hp'.choose_spec hp]
      refine ⟨⟨fun p => F p.1, ⟨?_, ?_⟩⟩⟩
      · refine (IsLocallyConstant.iff_continuous _).2 (continuous_discrete_rng.2 fun b => ?_)
        rw [← isClosed_compl_iff]
        have e : ((fun p : T => F p.1) ⁻¹' {b})ᶜ =
            Subtype.val ⁻¹' ⋃ i ∈ {i | c i ≠ b}, L.componentSet i := by
          ext ⟨p, hp⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hT ▸ hp)
          simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, hF i p hi,
            exists_prop, mem_ofPred_eq]
          exact ⟨fun hne => ⟨i, hne, hi⟩,
            fun ⟨i', hne, hi'⟩ => L.component_unique hD hi hi' ▸ hne⟩
        rw [e]
        exact ((toFinite _).isClosed_biUnion fun i _ => (hS i).1).preimage continuous_subtype_val
      · have e0 := (hread F c hF false).trans (hface c false)
        have e1 := (hread F c hF true).trans (hface c true)
        simp only [c, Option.elim, hcl, hcr, Bool.false_eq_true, if_false, if_true] at e0 e1
        rintro (j | j) -
        · exact congrFun (List.ofFn_injective (e0.trans hα.symm)) j
        · exact congrFun (List.ofFn_injective (e1.trans hβ.symm)) j
  · next hA =>
    have : IsEmpty (colourings T (Sum.elim (edgePoints X false) (edgePoints Y true))
        (Sum.elim h g)) := ⟨fun ⟨f, hf⟩ => by
      obtain ⟨c, -, h1, h2⟩ := hcol f hf
      rw [hface c false] at h1
      rw [hface c true] at h2
      exact hA ⟨_, _, c none, List.length_map _, h1, h2⟩⟩
    exact Nat.card_of_isEmpty

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
