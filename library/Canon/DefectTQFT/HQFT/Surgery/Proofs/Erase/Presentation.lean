/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Meridians
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Rows
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Segments
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube

/-!
# The presentation of a filling inside one of a refinement

A presentation of a refinement without link components gives a presentation of the filling: its
word is that of the kept strands, its page of coupons that of the kept segments, and the sphere is
moved by a diffeomorphism that carries the kept strands to their drawing.

## Main results

* `ShortProofs.SurgeryHQFT.exists_erasedPresentation`: the presentation, with its data.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT Braid
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A kept entry of a list is, among the kept ones, at the number of kept ones before it. -/
theorem getElem?_filter_countP {α : Type*} (f : α → Bool) : ∀ (T : List α) (p : ℕ) (a : α),
    T[p]? = some a → f a → (T.filter f)[(T.take p).countP f]? = some a
  | [], _, _, h, _ => by simp at h
  | b :: T, 0, a, h, hf => by
    obtain rfl : b = a := by simpa using h
    simp [hf]
  | b :: T, p + 1, a, h, hf => by
    have ih := getElem?_filter_countP f T p a (by simpa using h) hf
    cases hb : f b <;> simpa [List.take_succ_cons, hb] using ih

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  {ρ : Refinement P} (Q : SurgeryPresentation ρ.toFilling)

/-- The degree of a label of the part is that of its image. -/
theorem degree_liftLabel (b : P.graph.Arc ⊕ Fin Q.components) :
    Sum.elim ρ.colouring.degree Q.linkDegree (liftLabel ρ.image b) =
      Sum.elim P.colouring.degree Q.linkDegree b := by
  rcases b with a | c
  · exact degree_image ρ.image a
  · rfl

/-- Dropped labels have the degree `1`. -/
theorem degree_of_dropped (b : ρ.graph.Arc ⊕ Fin Q.components)
    (h : keptLabel ρ.image b = false) : Sum.elim ρ.colouring.degree Q.linkDegree b = 1 := by
  rcases b with a | c
  · exact ρ.degree_eq_one a (by simpa [keptLabel] using h)
  · simp [keptLabel] at h

/-- Along a kept coupon the ranks grow one by one. -/
theorem slotRank_coupon (c : Fin P.graph.coupons) : ∀ i, i ≤ P.graph.size c →
    slotRank (keptStrands ρ.image Q)
        (ρ.toFilling.firstSlot Q.segments (ρ.image.index c) + i) =
      slotRank (keptStrands ρ.image Q) (ρ.toFilling.firstSlot Q.segments (ρ.image.index c)) + i
  | 0, _ => rfl
  | i + 1, h => by
    have hk := keptStrands_slot ρ.image Q ⟨c, i, h⟩
    have hs : (Q.slot (arcImage ρ.image ⟨c, i, h⟩)).val =
        ρ.toFilling.firstSlot Q.segments (ρ.image.index c) + i := Q.slot_eq _
    rw [← Nat.add_assoc, ← hs, slotRank_succ _ (Q.slot (arcImage ρ.image ⟨c, i, h⟩)), if_pos hk,
      hs, slotRank_coupon c i (by omega), Nat.add_assoc]

/-- A kept coupon begins at the rank of its first slot. -/
theorem slotRank_firstSlot (c : Fin P.graph.coupons) :
    slotRank (keptStrands ρ.image Q) (ρ.toFilling.firstSlot Q.segments (ρ.image.index c)) =
      P.firstSlot (keptSegments ρ.image Q.segments) c := by
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.1
    (Q.segments_perm.mem_iff.2 (List.mem_finRange (ρ.image.index c)))
  rw [Sum.getLeft?_eq_some_iff] at e
  have hs : (Q.slot ⟨ρ.image.index c, ⟨0, ρ.graph.size_pos _⟩⟩).val =
      ρ.toFilling.firstSlot Q.segments (ρ.image.index c) + 0 := Q.slot_eq _
  have hlt := (Q.slot ⟨ρ.image.index c, ⟨0, ρ.graph.size_pos _⟩⟩).isLt
  have hle : ρ.toFilling.firstSlot Q.segments (ρ.image.index c) ≤ Q.slots := by omega
  exact (slotRank_eq_countP (fun b => keptLabel ρ.image b.2) _ Q.length_eq _ hle).trans
    (countP_take_firstSlot ρ.image Q.shift c Q.segments (e ▸ ho))

variable (hQ : Q.components = 0)

include hQ in
/-- **The presentation of the filling**: the word of the kept strands and the kept segments, with
the shifts and degrees of the presentation of the refinement. -/
theorem exists_erasedPresentation :
    ∃ (Q' : SurgeryPresentation P) (hc : Q'.components = Q.components),
      slotRank (keptStrands ρ.image Q) Q.slots = Q'.slots ∧
      Q'.word = dropWord Q'.slots Q.word (keptStrands ρ.image Q) ∧
      Q'.segments.map (Sum.map id (Prod.map id (Sum.map id (Fin.cast hc)))) =
        keptSegments ρ.image Q.segments ∧
      (∀ c, Q'.shift c = Q.shift (ρ.image.index c)) ∧
      ∀ c, Q'.linkDegree c = Q.linkDegree (Fin.cast hc c) := by
  classical
  have he : IsEmpty (Fin Q.components) := hQ ▸ inferInstance
  set K := keptStrands ρ.image Q with hK
  set n' := slotRank K Q.slots with hn'
  have hinv := keptStrands_strandPerm ρ.image Q hQ
  obtain ⟨slot, hval, hks, hend, hbetween, hcover⟩ :=
    exists_keptSlot_data ρ.image Q hQ (n' := n') rfl
  obtain ⟨Ξ, hΞo, hΞhigh, hΞarc, hΞcoupon, hΞdisc, hΞpage⟩ :=
    exists_sphereDiffeo_dropWord (n' := n') Q.word (K := K) rfl hinv
  obtain ⟨g, H, hhigh, hview⟩ :=
    exists_viewed_erased ρ.image continuous_id Q hQ Q.surgery fun _ => rfl
  have hfirst := slotRank_firstSlot Q
  have hslot : ∀ a, (slot a).val = P.firstSlot (keptSegments ρ.image Q.segments) a.1 + a.2 :=
    fun a => by
      rw [hval, ← hfirst, ← slotRank_coupon Q a.1 a.2 a.2.isLt.le]
      exact congrArg (slotRank K) (Q.slot_eq _)
  have hks' : ∀ a, (keptSlot (K := K) rfl (slot a)).val =
      ρ.toFilling.firstSlot Q.segments (ρ.image.index a.1) + a.2 :=
    fun a => (congrArg Fin.val (hks a)).trans (Q.slot_eq _)
  have hT : ∀ i : Fin Q.slots,
      ((layerTop ρ.toFilling.drawnInputs Q.shift Q.segments)[i.val]?.map
        fun b => keptLabel ρ.image b.2) = some (K i) := fun i => by
    rw [List.getElem?_eq_getElem (Q.length_eq.symm ▸ i.isLt)]
    rfl
  have htop := layerTop_keptSegments ρ.image Q.shift Q.segments
  have hlen : (layerTop P.drawnInputs (Q.shift ∘ ρ.image.index)
      (keptSegments ρ.image Q.segments)).length = n' := by
    have h := congrArg List.length htop
    rw [List.length_map] at h
    rw [h, ← List.countP_eq_length_filter, hn', hK]
    refine Eq.trans ?_ (slotRank_eq_countP (fun b => keptLabel ρ.image b.2) _ Q.length_eq _
      le_rfl).symm
    rw [List.take_of_length_le Q.length_eq.le]
  have hrow : wordRow (Sum.elim P.colouring.degree Q.linkDegree) (dropWord n' Q.word K)
      (layerBottom P.drawnOutputs (Q.shift ∘ ρ.image.index) (keptSegments ρ.image Q.segments)) =
        layerTop P.drawnInputs (Q.shift ∘ ρ.image.index) (keptSegments ρ.image Q.segments) := by
    refine (List.map_injective_iff.2
      (Function.injective_id.prodMap (liftLabel_injective ρ.image))) ?_
    have hlenB : (layerBottom ρ.toFilling.drawnOutputs Q.shift Q.segments).length = Q.slots := by
      rw [← DefectTQFT.SurgeryHQFT.length_wordRow (d := Sum.elim ρ.colouring.degree Q.linkDegree)
        Q.word]
      exact (congrArg List.length Q.row_eq).trans Q.length_eq
    rw [wordRow_map_labels (d := Sum.elim ρ.colouring.degree Q.linkDegree) (liftLabel ρ.image)
        (degree_liftLabel Q), layerBottom_keptSegments, htop,
      ← wordRow_filter (fun b => keptLabel ρ.image b) (degree_of_dropped Q) Q.word _ hlenB K
        (fun i => (congrArg (fun r => r[i.val]?.map fun b => keptLabel ρ.image b.2) Q.row_eq).trans
          (hT i)) rfl]
    exact congrArg (List.filter _) Q.row_eq
  let T : Knot.Tube Q.link.toSphere := (Q.tube.mapDiffeo Ξ).copy _ fun i => isEmptyElim i
  refine ⟨{
    slots := n'
    components := Q.components
    word := dropWord n' Q.word K
    segments := keptSegments ρ.image Q.segments
    segments_perm := keptSegments_perm ρ.image Q.segments_perm
    shift := Q.shift ∘ ρ.image.index
    linkDegree := Q.linkDegree
    length_eq := hlen
    row_eq := hrow
    slot := slot
    slot_eq := hslot
    turns := fun a => Q.turns (arcImage ρ.image a)
    turns_pos := fun a => Q.turns_pos _
    turns_end := hend
    turns_between := fun a i h₀ h₁ => hbetween a i h₀ h₁
    componentSlot := isEmptyElim
    componentSlot_label := isEmptyElim
    componentSlot_unique := isEmptyElim
    cover := fun i => Or.inl (hcover i)
    link := Q.link
    link_eq := isEmptyElim
    tube := T
    framing_eq := isEmptyElim
    surgery := Q.surgery ∘ Ξ.symm
    isSurgeryMap := DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm Q.isSurgeryMap Ξ
      hΞo.diffeomorph_symm hΞo T fun i => isEmptyElim i
    coupon_eq := fun c q hq => ?_
    arc_eq := fun a q hq => ?_
    viewed := g
    homotopy := H
    viewed_high := fun p hp => ?_
    meridian := fun i => ?_
    shift_eq := fun c => ?_ }, rfl, rfl, rfl, ?_, fun c => rfl, fun c => rfl⟩
  · have hi := hslot ⟨c, 0, P.graph.size_pos c⟩
    simp only [Nat.add_zero] at hi
    have hk := hks' ⟨c, 0, P.graph.size_pos c⟩
    simp only [Nat.add_zero] at hk
    have h := hΞcoupon (slot ⟨c, 0, P.graph.size_pos c⟩) (P.graph.size c) (P.graph.size_pos c)
      (fun i hi' => by
        have h1 := hslot ⟨c, i, hi'⟩
        have h2 := (slot ⟨c, i, hi'⟩).isLt
        simp only at h1
        refine ⟨by omega, ?_⟩
        rw [hk, ← hks' ⟨c, i, hi'⟩]
        congr 2
        exact Fin.ext (by simp only; omega)) q hq
    rw [hk, hi] at h
    rw [← h, Function.comp_apply, Diffeomorph.symm_apply_apply, ρ.image.size_eq c]
    exact (ρ.image.coupon_eq c q hq).symm.trans (Q.coupon_eq _ q hq)
  · have h := hΞarc (slot a) (Q.turns (arcImage ρ.image a)) q hq
    rw [hks a] at h
    rw [← h, Function.comp_apply, Diffeomorph.symm_apply_apply]
    exact (ρ.image.arc_eq a q hq).symm.trans (Q.arc_eq _ q hq)
  · have e : (Q.surgery ∘ Ξ.symm) (Knot.stereoInv p) = Q.surgery (Knot.stereoInv p) := by
      rw [Function.comp_apply]
      conv_lhs => rw [← hΞhigh p hp, Diffeomorph.symm_apply_apply]
    intro h
    simp only [e] at h ⊢
    exact hhigh p hp h
  · obtain ⟨pu, b, hb, hpu, hdeg⟩ := Q.meridian (keptSlot rfl i)
    obtain ⟨p, hp, hcl⟩ :=
      exists_meridian_erased Q hQ hhigh hview (hn := rfl) hΞdisc hΞpage i hpu
    have hkb : keptLabel ρ.image b.2 = true := by
      have h := hT (keptSlot rfl i)
      rw [hb] at h
      exact (Option.some_injective _ h).trans (keptSlot_kept rfl i)
    have hf := getElem?_filter_countP (fun b => keptLabel ρ.image b.2) _ _ b hb hkb
    rw [← slotRank_eq_countP (fun b => keptLabel ρ.image b.2) _ Q.length_eq _
      (keptSlot (K := K) rfl i).isLt.le] at hf
    change (List.filter _ _)[slotRank K (keptSlot (K := K) rfl i)]? = some b at hf
    rw [slotRank_keptSlot, ← htop, List.getElem?_map] at hf
    obtain ⟨a, ha, hab⟩ := Option.map_eq_some_iff.1 hf
    refine ⟨p, a, ha, hp, ?_⟩
    rw [hcl, hdeg, ← hab]
    simp only [strandDegree, Prod.map_fst, Prod.map_snd, id, degree_liftLabel Q]
  · obtain ⟨pu, hpu, hdeg⟩ := Q.shift_eq (ρ.image.index c)
    have hr : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
    have hsz : (ρ.graph.size (ρ.image.index c) : ℝ) = P.graph.size c := by
      exact_mod_cast (ρ.image.size_eq c).symm
    set last : P.graph.Arc := ⟨c, P.graph.size c - 1, by have := P.graph.size_pos c; omega⟩
    have hm₀ : (ρ.toFilling.firstSlot Q.segments (ρ.image.index c) : ℝ) + P.graph.size c ≤
        Q.slots := by
      have h1 := hks' last
      have h2 := (keptSlot (K := K) rfl (slot last)).isLt
      simp only [last] at h1 h2
      exact_mod_cast (show ρ.toFilling.firstSlot Q.segments (ρ.image.index c) + P.graph.size c ≤
        Q.slots by omega)
    have hm : (P.firstSlot (keptSegments ρ.image Q.segments) c : ℝ) + P.graph.size c ≤ n' := by
      have h1 := hslot last
      have h2 := (slot last).isLt
      simp only [last] at h1 h2
      exact_mod_cast (show P.firstSlot (keptSegments ρ.image Q.segments) c + P.graph.size c ≤ n' by
        omega)
    have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hpt : ∀ (m r f : ℕ),
        drawnCoupon m f r ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) = spacePoint m
          ((((f : ℝ) - 3 / 8 + ((r : ℝ) - 1 / 4) / 2 : ℝ) : ℂ) -
            ((1 / 8 : ℝ) : ℂ) * Complex.I) 0 := fun m r f => by
      simp only [drawnCoupon]
      rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, mul_zero,
        show (1 / 2 : ℝ) * ((r : ℝ) - 1 / 4) = ((r : ℝ) - 1 / 4) / 2 by ring]
    have hi := hslot ⟨c, 0, P.graph.size_pos c⟩
    simp only [Nat.add_zero] at hi
    have hk := hks' ⟨c, 0, P.graph.size_pos c⟩
    simp only [Nat.add_zero] at hk
    have hΞb := hΞcoupon (slot ⟨c, 0, P.graph.size_pos c⟩) (P.graph.size c) (P.graph.size_pos c)
      (fun i hi' => by
        have h1 := hslot ⟨c, i, hi'⟩
        have h2 := (slot ⟨c, i, hi'⟩).isLt
        simp only at h1
        refine ⟨by omega, ?_⟩
        rw [hk, ← hks' ⟨c, i, hi'⟩]
        congr 2
        exact Fin.ext (by simp only; omega)) _ hb
    rw [hk, hi, hpt, hpt] at hΞb
    have hbase := Q.coupon_eq (ρ.image.index c) _ hb
    rw [hpt] at hbase
    simp only [hsz] at hpu hbase
    obtain ⟨p, hp, hcl⟩ := exists_shift_erased Q hQ hhigh hview hΞpage c
      (m₀ := (ρ.toFilling.firstSlot Q.segments (ρ.image.index c) : ℝ) - 3 / 8 +
        ((P.graph.size c : ℝ) - 1 / 4) / 2)
      (m := (P.firstSlot (keptSegments ρ.image Q.segments) c : ℝ) - 3 / 8 +
        ((P.graph.size c : ℝ) - 1 / 4) / 2)
      (by linarith) (by linarith) hbase hΞb hpu
    exact ⟨p, hp, (congrArg φ hcl).trans hdeg⟩
  · refine (List.map_congr_left fun o _ => ?_).trans (List.map_id _)
    rcases o with c | ⟨g₀, a | i⟩ <;> rfl

end ShortProofs.SurgeryHQFT
