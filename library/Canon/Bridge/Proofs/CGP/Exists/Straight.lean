import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.ColumnWord
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingBoxes
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# A drawn closed graph shows its word in the column

A closed graph in space that a word of slices draws shows the word, seen by the identity, in the
column between the heights `-1` and `1`, with nothing near the two faces.

## Main results

* `RibbonSkein.OtherBridge.isColumnWord_of_isDrawing`
-/

universe u v

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle)
open Canon.Skein (RibbonPicture SpacePicture IsFramedLeft IsDrawing columnBox)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- Seen by the identity of space a graph shows its picture. -/
theorem spacePicture_id : spacePicture id G = RibbonPicture.ofGraph G.1 := by
  refine Prod.ext (Set.ext fun d => ?_) rfl
  show mapPoint (I := 𝓡 3) (id : EuclideanSpace ℝ (Fin 3) → _) d ∈
    (RibbonPicture.ofGraph G.1).ribbons ↔ d ∈ (RibbonPicture.ofGraph G.1).ribbons
  have e : (tangentMap (𝓡 3) (𝓡 3) (id : EuclideanSpace ℝ (Fin 3) → _)) = id := tangentMap_id
  rw [show mapPoint (I := 𝓡 3) (id : EuclideanSpace ℝ (Fin 3) → _) d = d by
    simp only [mapPoint, e, id_eq]]

/-- Flattening changes nothing in a picture framed to the left. -/
theorem flatten_eq_self {P : SpacePicture κ Coupon} (h : ∀ d ∈ P.ribbons, IsFramedLeft d) :
    flatten P = P := by
  have e : ∀ d ∈ P.ribbons, flattenPoint d = d := fun d hd => by
    refine Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl
    show (!₂[_, _, 0] : EuclideanSpace ℝ (Fin 3)) = _
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact (h d hd).1.symm
  exact Prod.ext ((image_congr e).trans (image_id' _)) rfl

/-- **A closed graph drawn by a word shows the word in the column.** -/
theorem isColumnWord_of_isDrawing {d : SlicedTangle κ Coupon [] []}
    (h : IsDrawing (RibbonPicture.ofGraph G.1) d) :
    IsColumnWord id G d.slices [] [] (-1) 1 := by
  have himg : ∀ z ∈ G.1.image, |z 0| < 1 ∧ |z 1| < 1 ∧ |z 2| < 1 := fun z hz => by
    rw [← RibbonPicture.points_ofGraph] at hz
    exact ⟨(h.1 z hz).1, Canon.Skein.RibbonLevel.abs_lt_of_isDrawing h hz, (h.1 z hz).2.2⟩
  have hleft : ∀ e ∈ (RibbonPicture.ofGraph G.1).ribbons, IsFramedLeft e := fun e he =>
    Canon.Skein.RibbonLevel.isFramedLeft_of_isWordPicture h.2.1 e he
      (abs_le.1 (h.1 _ (.inl ⟨e, he, rfl⟩)).2.1)
  have hslab : slabPicture id G (-1) 1 = RibbonPicture.ofGraph G.1 := by
    rw [slabPicture, spacePicture_id, Canon.Skein.RibbonPicture.restrict_eq_self fun z hz => ?_,
      flatten_eq_self hleft]
    exact ⟨(h.1 z hz).1.le, (h.1 z hz).2.2.le, abs_le.1 (h.1 z hz).2.1⟩
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r, 0 < r ∧ r < 1 ∧ ∀ z ∈ G.1.image, |z 1| < r := by
    obtain ⟨r, hr, hlt⟩ : ∃ r < 1, ∀ z ∈ G.1.image, |z 1| < r := by
      rcases G.1.image.eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, fun z hz => absurd (he ▸ hz) (notMem_empty z)⟩
      · obtain ⟨z, hz, hmax⟩ := G.1.isCompact_image.exists_isMaxOn hne
          (f := fun z : EuclideanSpace ℝ (Fin 3) => |z 1|) (by fun_prop)
        refine ⟨(|z 1| + 1) / 2, by linarith [(himg z hz).2.1], fun w hw => ?_⟩
        linarith [(himg z hz).2.1, show |w 1| ≤ |z 1| from hmax hw]
    exact ⟨max r (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hr (by norm_num),
      fun z hz => (hlt z hz).trans_le (le_max_left _ _)⟩
  have hempty : ∀ a b : ℝ, (∀ y ∈ Icc a b, r ≤ |y|) → IsNestRow id G [] a b := fun a b hab => by
    have hout : ∀ z ∈ (RibbonPicture.ofGraph G.1).points, z ∉ columnBox a b := fun z hz hm => by
      rw [RibbonPicture.points_ofGraph] at hz
      exact absurd (hr z hz) (not_lt.2 (hab _ hm.2.2))
    have hflat : slabPicture id G a b = flatten ((RibbonPicture.ofGraph G.1).restrict
        (columnBox a b)) := by rw [slabPicture, spacePicture_id]
    refine ⟨fun i => i.elim0, fun i => i.elim0, eq_empty_of_forall_notMem fun c hc => ?_,
      fun i => i.elim0, fun e he _ => ?_⟩
    · obtain ⟨p, hp⟩ := hc.2
      rw [hflat] at hc
      exact hout _ (.inr (mem_biUnion hc.1.1 ⟨p, rfl⟩)) hp
    · rw [hflat] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact (hout _ (.inl ⟨e₀, he₀.1, rfl⟩) he₀.2).elim
  exact {
    lt := by norm_num
    isPath := d.isPath
    word := hslab ▸ h.2.1
    strand := fun q hq _ => ⟨(himg q (.inl hq)).1, (himg q (.inl hq)).2.2⟩
    coupon := fun c _ p hp =>
      ⟨_, let hm := himg _ (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))
        ⟨hm.1, hm.2.2, abs_lt.1 hm.2.1⟩, rfl⟩
    left := hslab ▸ hleft
    straight := ⟨(1 - r) / 2, by linarith, by linarith,
      hempty _ _ fun y hy => by
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.2],
      hempty _ _ fun y hy => by
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.1]⟩ }

end RibbonSkein.OtherBridge

end
