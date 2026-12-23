import Canon.Bridge.Proofs.ShadowStateSum.Traced.RowCaps
import Canon.Bridge.Proofs.ShadowStateSum.Traced.SortSlices

/-!
# The word of the used link of a row

Below the height `25` a traced word is given; above it the used strands are sorted and closed
round their meridians. Labelled by their components, this is a numbered diagram of the used link.

## Main definitions

* `Canon.ShadowRow.usedEnds`: the bundle of used strands of a pair, labelled.

## Main result

* `Canon.ShadowRow.RowArcs.IsUsedLink.isNumberedDiagram_usedRow`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set SlicedTangle Link
open CraneYetter (IsPairedRow rowStrand rowInterval rowRadius_mem strandPlace legStrand_eq_rowStrand
  isStrandPlacement_strandPlace)
open ChainMail (archHeight archRadius archRadius_mem stepStart twentyFive_le_stepStart sortBundles
  meridianHeight meridianHeight_mem meridianPath ringedPoint pairMeridian meetPoint meetPointBelow)

attribute [local instance high] instBEqOfDecidableEq

universe u

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} {κ : Type u}

/-- The bundle of the used strands of a pair, labelled. -/
def usedEnds (used : σ → Finset (Fin 4)) (dir : σ → Fin 4 → Bool) (lab : σ × Fin 4 → κ) (c : σ) :
    List (TangleEnd κ) :=
  (usedStrands used (c, true)).map fun m => (lab (c, m), dir c m)

/-- Nested maxima have no crossing. -/
theorem crossingLabels_capsWord :
    ∀ s : List (TangleEnd κ),
      (capsWord (Coupon := NoCoupon κ) s).filterMap Slice.crossingLabels = []
  | [] => rfl
  | a :: s => by
    rw [capsWord, List.filterMap_append, crossingLabels_whisker, crossingLabels_capsWord s]
    rfl

/-- The labels at the crossings of the closed bundles. -/
theorem crossingLabels_caps (ends : σ → List (TangleEnd κ)) (dc : σ → κ) :
    ∀ cs : List σ, (caps (Coupon := NoCoupon κ) ends dc cs).slices.filterMap Slice.crossingLabels =
      cs.flatMap fun c =>
        ((ends c).reverse.map fun a => (a.1, dc c)) ++ (ends c).map fun a => (dc c, a.1)
  | [] => rfl
  | c :: cs => by
    simp only [caps, jointCaps, nestedCaps, SlicedTangle.tensor, slices_comp, slices_copy,
      slices_whiskerLeft, slices_whiskerRight, List.filterMap_append, crossingLabels_whisker,
      crossingLabels_meridian, crossingLabels_capsWord, crossingLabels_caps ends dc cs,
      List.append_nil, List.flatMap_cons]

/-- A row of bundles is that of the entries with strands. -/
theorem subRow_filter {β : Type*} {n : ℕ} (S : β → List (Fin n)) (R : List β) :
    subRow S (R.filter fun y => !(S y).isEmpty) = subRow S R := by
  induction R with
  | nil => rfl
  | cons y R ih =>
    rcases h : S y with _ | ⟨m, l⟩ <;> simp [subRow, h] at ih ⊢ <;> simp [ih]

variable [DecidableEq σ] {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool} {ι : Type*}
  {B : RowArcs L L' dir ι} {used : σ → Finset (Fin 4)} {K : Link}

namespace RowArcs.IsUsedLink

variable (hK : B.IsUsedLink used K) (h : IsPairedRow L L')
  {lab : σ × Fin 4 → Fin K.numComponents} {dc : σ → Fin K.numComponents}
  (hlab : ∀ x, ∀ m ∈ sideUsed used x,
    rowStrand L L' x m 25 ∈ range (K.curve (lab (pairSlot x m))))
  (hdc : ∀ c, (used c).Nonempty →
    ∃ θ, pairMeridian L' (L'.idxOf (c, true)) θ ∈ range (K.curve (dc c)))
include hK h hlab

omit [DecidableEq σ] hK h hlab in
private theorem sideEnds_usedEnds (x : σ × Bool) :
    sideEnds (usedEnds used dir lab) x =
      (usedStrands used x).map fun m => (lab (pairSlot x m), pairDir dir x m) :=
  sideEnds_usedStrands (e := fun a : (σ × Bool) × Fin 4 =>
    (lab (pairSlot a.1 a.2), pairDir dir a.1 a.2))
    (fun c m => by simp [pairSlot, pairDir, TangleEnd.flip]) x

omit h in
/-- At a meeting with its meridian a used strand is on its component. -/
theorem ringedPoint_mem_range {x : σ × Bool} {m : Fin 4} (hm : m ∈ sideUsed used x) (θ : ℝ) :
    ringedPoint strandPlace L L' x θ m ∈ range (K.curve (lab (pairSlot x m))) := by
  obtain ⟨b₀, b₁⟩ := meridianHeight_mem (L' := L') θ
  obtain ⟨-, r1⟩ := rowRadius_mem (L' := L') x m
  have h25 := twentyFive_le_stepStart L'.length
  rw [ringedPoint, legStrand_eq_rowStrand x m (by linarith)]
  refine (hK.follows_leg hm).mem_range isPreconnected_Ioo ?_ ?_ (hlab x m hm)
  · exact ⟨by norm_num, by simp only [archHeight]; linarith⟩
  · exact ⟨by linarith, by simp only [archHeight]; linarith⟩

include hdc

omit hlab h in
/-- A meridian is on its component. -/
theorem meridianPath_mem_range {c : σ} (hc : (used c).Nonempty) (θ : ℝ) :
    meridianPath L' (c, true) θ ∈ range (K.curve (dc c)) := by
  obtain ⟨φ, hφ⟩ := hdc c hc
  exact (hK.follows_meridian hc).mem_range isPreconnected_univ (mem_univ φ) (mem_univ (-θ)) hφ

omit h in
/-- The labels at the crossings of the pairs name their components. -/
theorem labelsCrossing_usedCaps : ∀ cs : List σ, (∀ c ∈ cs, (used c).Nonempty) →
    List.Forall₂ (LabelsCrossing K)
      ((caps (Coupon := NoCoupon _) (usedEnds used dir lab) dc cs).slices.filterMap
        Slice.crossingLabels)
      (cs.flatMap fun c => subPairCrossings (usedStrands used) strandPlace L L' (c, true))
  | [], _ => .nil
  | c :: cs, hcs => by
    rw [crossingLabels_caps, List.flatMap_cons, List.flatMap_cons, ← crossingLabels_caps]
    refine List.rel_append ?_ (labelsCrossing_usedCaps cs fun c' hc' =>
      hcs c' (List.mem_cons_of_mem _ hc'))
    have hc := hcs c List.mem_cons_self
    have key : ∀ m ∈ usedStrands used (c, true), ∀ θ θ',
        ringedPoint strandPlace L L' (c, true) θ m ∈ range (K.curve (lab (c, m))) ∧
          meridianPath L' (c, true) θ' ∈ range (K.curve (dc c)) := fun m hm θ θ' =>
      ⟨hK.ringedPoint_mem_range hlab (mem_usedStrands.1 hm) θ,
        hK.meridianPath_mem_range hdc hc θ'⟩
    simp only [subPairCrossings, braidCrossings, usedEnds, if_pos, ← List.map_eq_flatMap,
      List.map_cons, List.map_nil, List.reverse_singleton, List.flatMap_singleton,
      ← List.map_reverse, List.map_map]
    refine List.rel_append ?_ ?_ <;>
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] <;> intro m hm
    · exact key m (List.mem_reverse.1 hm) _ _
    · exact (key m hm _ _).symm

/-- **The word of the used link.** A word traced along the used arcs below the height `25`, the
sorting of the used strands and their closing round meridians together are a numbered diagram of
the used link with the blackboard framing. -/
theorem isNumberedDiagram_usedRow (himm : ∀ i t, deriv (K.shadow i) t ≠ 0) {cs : List σ}
    (hcs : ∀ c, c ∈ cs ↔ (used c).Nonempty) (hnd : cs.Nodup)
    (hcap : L'.filter (fun x => !(usedStrands used x).isEmpty) = cs.flatMap jointSides)
    {wb : List (Slice (Fin K.numComponents) (NoCoupon (Fin K.numComponents)))}
    {Xb : List (E × E)}
    (hwb : Traced K wb []
      ((subRow (usedStrands used) L).map fun a => rowStrand L L' a.1 a.2 25) Xb)
    (hlow : ∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
      ∃ z ∈ Xb, q = z.1 ∨ q = z.2)
    (hnodup : (Xb.map fun z => groundPoint z.1).Nodup)
    (hbelow : ∀ z ∈ Xb, (groundPoint z.1).2 < 25)
    (hlabels : List.Forall₂ (LabelsCrossing K) (wb.filterMap Slice.crossingLabels) Xb)
    {d : SlicedTangle (Fin K.numComponents) (NoCoupon (Fin K.numComponents)) [] []}
    (hd : d.slices = wb ++
      ((sortBundles (sideEnds (usedEnds used dir lab)) L L' h.perm).slices ++
        (caps (usedEnds used dir lab) dc cs).slices)) :
    IsNumberedDiagram (F := K.blackboard himm) d := by
  have hD := isStrandPlacement_strandPlace
  have hS := pairwise_usedStrands used
  have hne : ∀ c ∈ cs, (used c).Nonempty := fun c hc => (hcs c).1 hc
  have he := sideEnds_usedEnds (used := used) (dir := dir) (lab := lab)
  have hzero : ∀ a : (σ × Bool) × Fin 4, subLinePoint (usedStrands used) strandPlace L L' 0 a =
      rowStrand L L' a.1 a.2 25 := fun a => by
    rw [subLinePoint, subLineHeight, show stepStart 0 = 25 by simp [stepStart],
      legStrand_eq_rowStrand _ _ le_rfl]
  have hfib := hK.exists_eq_usedLeg_of_ground h
  have hfollow : ∀ a : (σ × Bool) × Fin 4, a.1 ∈ L → a.2 ∈ usedStrands used a.1 →
      K.Follows (lab (pairSlot a.1 a.2), pairDir dir a.1 a.2).2
        (ChainMail.legStrand strandPlace L L' a.1 a.2) (Icc 25 (stepStart L'.length)) :=
    fun a _ hm => (hK.follows_legStrand (mem_usedStrands.1 hm)).mono fun u hu => by
      have hr := (archRadius_mem (L'.idxOf a.1) (hD.abs_fst_le a.2)).2
      exact ⟨hu.1, by simp only [archHeight]; linarith [hu.2]⟩
  have hsort := traced_subLegs hD h.perm h.nodup hfib hfollow hS he
  set Xs := subSortCrossings (usedStrands used) L L' (meetPoint strandPlace L L')
    (meetPointBelow strandPlace L L') 0 with hXs
  have hcaps := hK.traced_usedCaps h
    (e := fun a : (σ × Bool) × Fin 4 => (lab (pairSlot a.1 a.2), pairDir dir a.1 a.2))
    (fun _ => rfl) (fun c m => by simp [pairSlot, pairDir, TangleEnd.flip]) dc cs hne
  set Xc := cs.flatMap fun c => subPairCrossings (usedStrands used) strandPlace L L' (c, true)
    with hXc
  have hmid : subRow (usedStrands used) L' = subRow (usedStrands used) (cs.flatMap jointSides) := by
    rw [← hcap, subRow_filter]
  rw [← hmid] at hcaps
  have hsortLabels : List.Forall₂ (LabelsCrossing K)
      ((sortBundles (Coupon := NoCoupon _) (sideEnds (usedEnds used dir lab)) L L'
        h.perm).slices.filterMap Slice.crossingLabels) Xs := by
    refine (labelsCrossing_of_traced hsort (SlicedTangle.isPath _)
      (gen_ne_cup_of_mem_sortBundles _ L L' h.perm) ?_).1
    rw [← map_subRow (S := usedStrands used)
      (e := fun a : (σ × Bool) × Fin 4 => (lab (pairSlot a.1 a.2), pairDir dir a.1 a.2)) he]
    simp only [LabelsLine, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same,
      hzero]
    exact fun a ha => hlab a.1 a.2 (mem_usedStrands.1 (mem_subRow.1 ha).2)
  have hxs : cs.flatMap (fun c => subPairCrossings (usedStrands used) strandPlace L L' (c, true)) =
      (cs.map fun c => (c, true)).flatMap (subPairCrossings (usedStrands used) strandPlace L L') := by
    rw [List.flatMap_map]
  obtain ⟨hs₁, hs₂⟩ := subLegCrossings_nodup hD h.perm h.nodup hS
  obtain ⟨hc₁, hc₂⟩ := subPairCrossings_nodup (L := L) hD h.perm hS
    (xs := cs.map fun c => (c, true)) (hnd.map fun a b e => congrArg Prod.fst e)
    (fun x _ => h.mem_cap x)
  rw [← hxs] at hc₁ hc₂
  refine isNumberedDiagram_of_labelledTrace (X := Xb ++ (Xs ++ Xc)) ?_ himm ?_ ?_
    (hK.exists_isDoublePoint h) ?_
  · rw [hd]
    refine hwb.append ?_
    simp only [← hzero]
    exact hsort.append hcaps
  · simp only [List.map_append, List.nodup_append]
    refine ⟨hnodup, ⟨hs₁, hc₁, fun p hp₁ p' hp₂ e => ?_⟩, fun p hp₁ p' hp₂ e => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hp₂
      have := (hs₂ z hz).2
      rw [e] at this
      linarith [hc₂ z' hz']
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      have h₁ := hbelow z hz
      rw [e] at h₁
      rcases List.mem_append.1 hp₂ with hm | hm <;> obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hm
      · linarith [(hs₂ z' hz').1]
      · linarith [hc₂ z' hz', twentyFive_le_stepStart L'.length]
  · intro i u hdp
    have hq : K.curve i u ∈ K.image := mem_iUnion.2 ⟨i, u, rfl⟩
    have hns : ¬K.IsSimplePoint (K.curve i u) := fun hs => hs i u rfl hdp
    simp only [List.mem_append]
    rcases lt_or_ge (groundPoint (K.curve i u)).2 25 with h25 | h25
    · obtain ⟨z, hz, e⟩ := hlow _ hq h25 hns
      exact ⟨z, .inl hz, e⟩
    rcases le_total (groundPoint (K.curve i u)).2 (stepStart L'.length) with htop | htop
    · obtain ⟨a, ha, haS, hq'⟩ := hK.exists_eq_usedLeg h _ hq h25 htop
      rw [hq'] at hns ⊢
      obtain ⟨z, hz, e⟩ :=
        exists_mem_subLegCrossings hD h.perm h.nodup hfib ha haS ⟨h25, htop⟩ hns
      exact ⟨z, .inr (.inl hz), e⟩
    · obtain ⟨⟨c, b⟩, -, hx2, hne', z, hz, e⟩ := exists_mem_subPairCrossings hD h.perm
        (hK.exists_usedPair h) hq htop hns
      obtain rfl : b = true := by
        cases b
        · exact absurd hx2 (h.odd c)
        · rfl
      exact ⟨z, .inr (.inr (List.mem_flatMap.2
        ⟨c, (hcs c).2 ((usedStrands_ne_nil_iff c).1 hne'), hz⟩)), e⟩
  · show List.Forall₂ (LabelsCrossing K) (d.slices.filterMap Slice.crossingLabels) _
    rw [hd, List.filterMap_append, List.filterMap_append]
    exact List.rel_append hlabels (List.rel_append hsortLabels
      (hK.labelsCrossing_usedCaps hlab hdc cs hne))

end RowArcs.IsUsedLink

end Canon.ShadowRow

end
