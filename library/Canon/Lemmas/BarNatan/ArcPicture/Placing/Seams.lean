/-
The arcs of pictures that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Basic
import Canon.Lemmas.BarNatan.ArcPicture.Strung

/-!
# Seams

Pictures `E i` are placed into the holes of a picture `D`, marked points on marked points.  Then the
arcs between marked points are joined at these seams and have no other common points.

## Main definitions and results

* `BarNatan.ArcPicture.arcAt`: the arc at a marked point.
* `BarNatan.ArcPicture.seamMark`, `BarNatan.ArcPicture.seamArc`: the marked points and the arcs of
  all the pictures.
* `BarNatan.ArcPicture.isArc_seamArc`, `BarNatan.ArcPicture.seamArc_substArc`,
  `BarNatan.ArcPicture.seamMark_substSeam`, `BarNatan.ArcPicture.eq_or_of_seamMark_mem`,
  `BarNatan.ArcPicture.seamArc_inter_subset`: how they meet.
-/

open Set Metric Jordan

noncomputable section

namespace BarNatan

namespace ArcPicture

section Arcs

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}

/-- A point of an arc is an inner point or a marked point. -/
theorem mem_inner_or_exists_mark {A : Set ℂ} (hA : A ∈ P.arcs) {z : ℂ} (hz : z ∈ A) :
    z ∈ P.inner ∨ ∃ x, P.mark x = z := by
  rcases P.closed_or_ends A hA with h | ⟨x, y, -, h⟩
  · exact Or.inl (h.2 hz)
  · by_cases hz' : z = P.mark x ∨ z = P.mark y
    · exact Or.inr (hz'.elim (fun h => ⟨x, h.symm⟩) fun h => ⟨y, h.symm⟩)
    · exact Or.inl (h ⟨hz, hz'⟩)

variable (P) in
/-- The arc at a marked point. -/
def arcAt (x : ArcEnd ι ks k) : Set ℂ := (P.exists_arc x).choose

theorem arcAt_mem (x : ArcEnd ι ks k) : P.arcAt x ∈ P.arcs := (P.exists_arc x).choose_spec.1

theorem mark_mem_arcAt (x : ArcEnd ι ks k) : P.mark x ∈ P.arcAt x :=
  (P.exists_arc x).choose_spec.2

theorem arcAt_eq {A : Set ℂ} (hA : A ∈ P.arcs) {x : ArcEnd ι ks k} (hx : P.mark x ∈ A) :
    P.arcAt x = A :=
  P.disjoint_arcs.elim_set (arcAt_mem x) hA _ (mark_mem_arcAt x) hx

variable {G : ArcDiagram ι ks k}
  (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (G.pair x)))
include hG

theorem isArc_arcAt (x : ArcEnd ι ks k) : IsArc (P.arcAt x) (P.mark x) (P.mark (G.pair x)) := by
  obtain ⟨A, hA, h⟩ := hG x
  rwa [arcAt_eq hA h.left_mem]

theorem arcAt_pair (x : ArcEnd ι ks k) : P.arcAt (G.pair x) = P.arcAt x :=
  arcAt_eq (arcAt_mem x) (isArc_arcAt hG x).right_mem

theorem eq_or_of_mark_mem_arcAt {x y : ArcEnd ι ks k} (h : P.mark x ∈ P.arcAt y) :
    y = x ∨ y = G.pair x := by
  have h₁ := isArc_arcAt hG x
  rw [arcAt_eq (arcAt_mem y) h] at h₁
  exact ((isArc_arcAt hG y).left_eq_or h₁).imp (fun e => P.mark_injective e)
    fun e => P.mark_injective e

end Arcs

section Seams

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
  (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i))

/-- The marked points of `D` and of the pictures `E i` in the holes of `D`. -/
def seamMark : ArcDiagram.SubstEnd ι ks k κ ls → ℂ :=
  Sum.elim D.mark fun y => D.inHole y.1 (E y.1).toHoledDisc ((E y.1).mark y.2)

/-- The arcs at the marked points of `D` and of the pictures `E i` in the holes of `D`. -/
def seamArc : ArcDiagram.SubstEnd ι ks k κ ls → Set ℂ :=
  Sum.elim D.arcAt fun y => D.inHole y.1 (E y.1).toHoledDisc '' (E y.1).arcAt y.2

section Pairing

variable {D E} {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
  (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
  (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x)))
include hG hK

theorem isArc_seamArc (z : ArcDiagram.SubstEnd ι ks k κ ls) :
    IsArc (seamArc D E z) (seamMark D E z) (seamMark D E (ArcDiagram.substArc G K z)) := by
  rcases z with x | ⟨i, x⟩
  · exact isArc_arcAt hG x
  · exact (isArc_arcAt (hK i) x).image (D.isHomeomorph_inHole i _).continuous.continuousOn
      ((D.isHomeomorph_inHole i _).injective).injOn

theorem seamArc_substArc (z : ArcDiagram.SubstEnd ι ks k κ ls) :
    seamArc D E (ArcDiagram.substArc G K z) = seamArc D E z := by
  rcases z with x | ⟨i, x⟩
  · exact arcAt_pair hG x
  · exact congrArg (D.inHole i (E i).toHoledDisc '' ·) (arcAt_pair (hK i) x)

end Pairing

variable {D E} (hθ : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩))
include hθ

theorem inHole_mark (i : ι) (p : Fin (ks i)) :
    D.inHole i (E i).toHoledDisc ((E i).mark (Sum.inl p)) = D.mark (Sum.inr ⟨i, p⟩) := by
  change D.inHole i _ ((E i).point none ((E i).angle (Sum.inl p))) = D.point (some i) _
  rw [D.inHole_point_none, hθ]

theorem seamMark_substSeam (z : ArcDiagram.SubstEnd ι ks k κ ls) :
    seamMark D E (ArcDiagram.substSeam z) = seamMark D E z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · rfl
  · exact inHole_mark hθ i p
  · exact (inHole_mark hθ i p).symm
  · rfl

/-- The arcs of `D` and of the pictures in its holes meet in the marked points of the holes. -/
theorem exists_mark_of_inHole_mem {i : ι} {A B : Set ℂ} (hA : A ∈ D.arcs) (hB : B ∈ (E i).arcs)
    {z : ℂ} (hz : z ∈ B) (hz' : D.inHole i (E i).toHoledDisc z ∈ A) :
    ∃ p, (E i).mark (Sum.inl p) = z := by
  have h₂ := (D.inHole_mem_closedBall i (E i).toHoledDisc).2
    ((E i).sUnion_arcs_subset ⟨_, hB, hz⟩).1
  rcases mem_inner_or_exists_mark hA hz' with h | ⟨x, hx⟩
  · exact absurd (mem_iUnion.2 ⟨i, h₂⟩) h.2
  · obtain ⟨p, rfl⟩ := exists_endOn (D.eq_of_mem_plate
      (D.range_subset_plate _ (D.mark_mem x)) (c' := some i) (hx ▸ h₂))
    exact ⟨p, (D.isHomeomorph_inHole i _).injective ((inHole_mark hθ i p).trans hx)⟩

variable {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
  (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
  (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x)))
include hG hK

/-- Different arcs have marked points in common only. -/
theorem seamArc_inter_subset (z w : ArcDiagram.SubstEnd ι ks k κ ls) :
    w = z ∨ w = ArcDiagram.substArc G K z ∨
      seamArc D E z ∩ seamArc D E w ⊆ range (seamMark D E) := by
  have key : ∀ x i y, D.arcAt x ∩ D.inHole i (E i).toHoledDisc '' (E i).arcAt y ⊆
      range (seamMark D E) := by
    rintro x i y _ ⟨h, z, hz, rfl⟩
    obtain ⟨p, rfl⟩ := exists_mark_of_inHole_mem hθ (arcAt_mem x) (arcAt_mem y) hz h
    exact ⟨Sum.inr ⟨i, Sum.inl p⟩, rfl⟩
  rcases z with x | ⟨i, x⟩ <;> rcases w with y | ⟨j, y⟩
  · by_cases h : D.arcAt y = D.arcAt x
    · exact (eq_or_of_mark_mem_arcAt hG (h.symm ▸ mark_mem_arcAt x)).imp (congrArg Sum.inl)
        fun e => Or.inl (congrArg Sum.inl e)
    · exact Or.inr (Or.inr fun z hz =>
        ((D.disjoint_arcs (arcAt_mem y) (arcAt_mem x) h).le_bot hz.symm).elim)
  · exact Or.inr (Or.inr (key x j y))
  · exact Or.inr (Or.inr (inter_comm _ _ ▸ key y i x))
  · by_cases hij : i = j
    · subst hij
      by_cases h : (E i).arcAt y = (E i).arcAt x
      · exact (eq_or_of_mark_mem_arcAt (hK i) (h.symm ▸ mark_mem_arcAt x)).imp (fun e => by rw [e])
          fun e => Or.inl (by rw [e]; rfl)
      · refine Or.inr (Or.inr ?_)
        rintro _ ⟨⟨z, hz, rfl⟩, w, hw, hzw⟩
        rw [(D.isHomeomorph_inHole i _).injective hzw] at hw
        exact (((E i).disjoint_arcs (arcAt_mem y) (arcAt_mem x) h).le_bot ⟨hw, hz⟩).elim
    · refine Or.inr (Or.inr ?_)
      rintro _ ⟨⟨z, hz, rfl⟩, w, hw, hzw⟩
      refine ((D.pairwise_disjoint hij).le_bot ⟨(D.inHole_mem_closedBall i _).2
        ((E _).sUnion_arcs_subset ⟨_, arcAt_mem x, hz⟩).1, hzw ▸ (D.inHole_mem_closedBall j _).2
          ((E _).sUnion_arcs_subset ⟨_, arcAt_mem y, hw⟩).1⟩).elim

/-- A marked point lies on the arcs that end there only. -/
theorem eq_or_of_seamMark_mem (z w : ArcDiagram.SubstEnd ι ks k κ ls)
    (h : seamMark D E z ∈ seamArc D E w) : w = z ∨ w = ArcDiagram.substArc G K z ∨
      w = ArcDiagram.substSeam z ∨ w = ArcDiagram.substArc G K (ArcDiagram.substSeam z) := by
  have hD : ∀ x y, D.mark x ∈ D.arcAt y → (Sum.inl y : ArcDiagram.SubstEnd ι ks k κ ls) =
      Sum.inl x ∨ Sum.inl y = ArcDiagram.substArc G K (Sum.inl x) := fun x y h =>
    (eq_or_of_mark_mem_arcAt hG h).imp (congrArg _) (congrArg _)
  have hE : ∀ i x y, (E i).mark x ∈ (E i).arcAt y → (Sum.inr ⟨i, y⟩ : ArcDiagram.SubstEnd ι ks k κ
      ls) = Sum.inr ⟨i, x⟩ ∨ Sum.inr ⟨i, y⟩ = ArcDiagram.substArc G K (Sum.inr ⟨i, x⟩) :=
    fun i x y h => (eq_or_of_mark_mem_arcAt (hK i) h).imp (fun e => by rw [e])
      fun e => by rw [e]; rfl
  rcases z with x | ⟨i, x⟩ <;> rcases w with y | ⟨j, y⟩
  · exact (hD x y h).imp id Or.inl
  · obtain ⟨z, hz, hzx⟩ := h
    obtain ⟨p, rfl⟩ := exists_mark_of_inHole_mem hθ (arcAt_mem x) (arcAt_mem y) hz
      (hzx ▸ mark_mem_arcAt x)
    obtain rfl : Sum.inr ⟨j, p⟩ = x := D.mark_injective ((inHole_mark hθ j p).symm.trans hzx)
    exact Or.inr (Or.inr (hE j (Sum.inl p) y hz))
  · obtain ⟨p, hp⟩ := exists_mark_of_inHole_mem hθ (arcAt_mem y) (arcAt_mem x) (mark_mem_arcAt x) h
    obtain rfl := (E i).mark_injective hp
    exact Or.inr (Or.inr (hD (Sum.inr ⟨i, p⟩) y (inHole_mark hθ i p ▸ h)))
  · obtain ⟨z, hz, hzx⟩ : ∃ z ∈ (E j).arcAt y, D.inHole j (E j).toHoledDisc z =
        D.inHole i (E i).toHoledDisc ((E i).mark x) := h
    obtain rfl : j = i := by
      by_contra hij
      exact (D.pairwise_disjoint hij).le_bot ⟨(D.inHole_mem_closedBall j _).2
        ((E _).sUnion_arcs_subset ⟨_, arcAt_mem y, hz⟩).1, hzx ▸ (D.inHole_mem_closedBall i _).2
          ((E _).sUnion_arcs_subset ⟨_, arcAt_mem x, mark_mem_arcAt x⟩).1⟩
    exact (hE j x y ((D.isHomeomorph_inHole j _).injective hzx ▸ hz)).imp id Or.inl

end Seams

end ArcPicture

end BarNatan
