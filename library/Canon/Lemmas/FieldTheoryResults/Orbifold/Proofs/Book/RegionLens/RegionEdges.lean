/-
The corners and the edges of the triangles of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PagePattern
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straightened

/-!
# The edges of a region

A triangle of a region has a pole, the left end of a slit and the right end of a slit as corners,
increasing in this order above and with the pole least below.  An edge is named by the opposite
corner: it is shared with one other triangle of the region or it is outer, on a slit or next to
the triangles outside.  Exactly the open points of the shared edges are inside the region.

## Main definitions

* `FieldTheoryResults.Orbifold.regionAcross`: the triangle on the other side of an edge.

## Main results

* `FieldTheoryResults.Orbifold.regionAcross_of_share`: triangles that share an edge.
* `FieldTheoryResults.Orbifold.regionPoint_notMem_of_outer`, `regionPoint_mem_of_inner`: which points of
  edges are inside.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (number row rowStage rowTable rowTable_number rowClockwise slots gapLeft gapRight turnover
    anticlockwise anticlockwise_rowTable after bookFlips)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g : ℕ}

/-- The pole among the three corners: the least below, the greatest above. -/
def poleIdx (b : Bool) : Fin 3 :=
  bif b then 2 else 0

/-- The left end among the three corners. -/
def leftIdx (b : Bool) : Fin 3 :=
  bif b then 0 else 1

/-- The right end among the three corners. -/
def rightIdx (b : Bool) : Fin 3 :=
  bif b then 1 else 2

/-- The pole above or below. -/
def poleVertex (b : Bool) : Vertex n :=
  bif b then .top else .bottom

/-- The increasing corners of a triangle between a left end, a right end and a pole. -/
def endCorners (b : Bool) (i j : Fin n) : Fin 3 → Vertex n :=
  bif b then ![.leftEnd i, .rightEnd j, .top] else ![.bottom, .leftEnd i, .rightEnd j]

/-- The three corners are the pole, the left end and the right end. -/
theorem idx_cases (b : Bool) (l : Fin 3) : l = poleIdx b ∨ l = leftIdx b ∨ l = rightIdx b := by
  cases b <;> fin_cases l <;> simp [poleIdx, leftIdx, rightIdx]

/-- The corners by their kinds. -/
theorem endCorners_idx (b : Bool) (i j : Fin n) :
    endCorners b i j (poleIdx b) = poleVertex b ∧ endCorners b i j (leftIdx b) = .leftEnd i ∧
      endCorners b i j (rightIdx b) = .rightEnd j := by
  cases b <;> simp [endCorners, poleIdx, leftIdx, rightIdx, poleVertex]

/-- The kinds of corners are different. -/
theorem idx_ne (b : Bool) :
    leftIdx b ≠ poleIdx b ∧ rightIdx b ≠ poleIdx b ∧ rightIdx b ≠ leftIdx b := by
  cases b <;> simp [poleIdx, leftIdx, rightIdx]

/-- The triangles of the row at a slot, with increasing corners. -/
theorem rowTable_slot (K : Fin n) (b : Bool) :
    (rowTable n (number n (.inl (K, b)))).1 = endCorners b K K := by
  simp only [rowTable_number]
  funext l
  cases b <;> fin_cases l <;> simp [endCorners, rowClockwise, turnover, row, Equiv.swap_apply_def]

/-- The triangles of the row at a gap between two slots, with increasing corners. -/
theorem rowTable_gap {i j : Fin n} (hij : (i : ℕ) = j + 1) (b : Bool) :
    (rowTable n (number n (.inr (.inl (⟨i, i.2.trans n.lt_succ_self⟩, b))))).1 =
      endCorners b i j := by
  have hR : gapRight (n := n) ⟨i, i.2.trans n.lt_succ_self⟩ = .leftEnd i := by
    rw [gapRight, dif_neg (fun e => i.2.ne (congrArg Fin.val e))]
    rfl
  have hL : gapLeft (n := n) ⟨i, i.2.trans n.lt_succ_self⟩ = .rightEnd j := by
    rw [gapLeft, dif_neg (fun e => by simp [Fin.ext_iff] at e; omega)]
    exact congrArg _ (Fin.ext (by simp; omega))
  simp only [rowTable_number]
  funext l
  cases b <;> fin_cases l <;>
    simp [endCorners, rowClockwise, turnover, row, hL, hR, Equiv.swap_apply_def]

/-- Whether a triangle of a region is above. -/
def regionAbove : RegionIndex g → Bool
  | .inl (_, b) => b
  | .inr (_, b) => b

/-- Whether the increasing order of the corners of a triangle of a region runs clockwise. -/
def regionClockwise : RegionIndex g → Bool
  | .inl (_, b) => !b
  | .inr (_, b) => b

/-- The gap before the left end of a triangle of a region. -/
def leftGap : RegionIndex g → Fin (g + 1)
  | .inl (k, _) => k.castSucc
  | .inr (k, _) => k

/-- The gap after the right end of a triangle of a region. -/
def rightGap : RegionIndex g → Fin (g + 1)
  | .inl (k, _) => k.succ
  | .inr (k, _) => k

/-- The increasing order of a triangle of a region does not depend on the row. -/
theorem rowTable_regionTri_snd {a : ℕ} (h : a + g ≤ n) (x : RegionIndex g) :
    (rowTable n (regionTri h x)).2 = regionClockwise x := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp [regionTri, rowTable_number, regionClockwise, rowClockwise]

/-- The corners of the triangles of the region in the shortest row. -/
def regionCorner (x : RegionIndex g) : Fin 3 → Vertex (g + 2) :=
  endCorners (regionAbove x) (leftGap x).succ (rightGap x).castSucc

/-- The corners of a region are its increasing corners in the row. -/
theorem rowTable_regionCorner (h : 1 + g ≤ g + 2) (x : RegionIndex g) :
    (rowTable (g + 2) (regionTri h x)).1 = regionCorner x := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · rw [regionTri, rowTable_slot]
    simp only [regionCorner, regionAbove, leftGap, rightGap]
    congr 1 <;> ext <;> simp <;> omega
  · have e := rowTable_gap (n := g + 2) (i := k.succ) (j := k.castSucc) (by simp) b
    simp only [regionTri, regionCorner, regionAbove, leftGap, rightGap]
    rw [← e]
    simp [add_comm]

/-- A left end names its gap, a right end too, a pole its side. -/
theorem regionCorner_cases (x : RegionIndex g) (l : Fin 3) :
    (l = poleIdx (regionAbove x) ∧ regionCorner x l = poleVertex (regionAbove x)) ∨
    (l = leftIdx (regionAbove x) ∧ regionCorner x l = .leftEnd (leftGap x).succ) ∨
    (l = rightIdx (regionAbove x) ∧ regionCorner x l = .rightEnd (rightGap x).castSucc) := by
  obtain ⟨h₁, h₂, h₃⟩ := endCorners_idx (regionAbove x) (leftGap x).succ (rightGap x).castSucc
  rcases idx_cases (regionAbove x) l with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, h₁⟩
  · exact Or.inr (Or.inl ⟨rfl, h₂⟩)
  · exact Or.inr (Or.inr ⟨rfl, h₃⟩)

/-- The corners of a triangle of a region are distinct. -/
theorem regionCorner_injective (x : RegionIndex g) : Injective (regionCorner x) := by
  intro l m e
  unfold regionCorner at e
  cases hb : regionAbove x <;> rw [hb] at e <;> fin_cases l <;> fin_cases m <;>
    simp [endCorners] at e ⊢

/-- The triangle on the other side of an edge, with the name the edge has there. -/
def regionAcross : RegionIndex g → Fin 3 → Option (RegionIndex g × Fin 3)
  | .inl (k, b), l =>
    if l = poleIdx b then none
    else if l = leftIdx b then some (.inr (k.succ, b), l) else some (.inr (k.castSucc, b), l)
  | .inr (k, b), l =>
    if l = poleIdx b then some (.inr (k, !b), poleIdx (!b))
    else if l = leftIdx b then
      if h : 0 < (k : ℕ) then some (.inl (⟨k - 1, by omega⟩, b), l) else none
    else if h : (k : ℕ) < g then some (.inl (⟨k, h⟩, b), l) else none

/-- Edges are shared mutually. -/
theorem regionAcross_symm {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) : regionAcross x' l' = some (x, l) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross] at h <;> split_ifs at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;>
    first
      | (simp_all [regionAcross, Fin.ext_iff]; done)
      | (simp_all [regionAcross, Fin.ext_iff]; omega)

/-- An edge is shared with another triangle. -/
theorem regionAcross_ne {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) : x' ≠ x := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross] at h <;> split_ifs at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;> simp

/-- A shared edge has the same ends in the same order. -/
theorem regionCorner_across {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) (j : Fin 2) :
    regionCorner x (l.succAbove j) = regionCorner x' (l'.succAbove j) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross] at h <;> split_ifs at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;>
    cases b <;> fin_cases l <;> fin_cases j <;>
    simp_all [regionCorner, regionAbove, leftGap, rightGap, endCorners, poleIdx, leftIdx,
      Fin.succAbove, Fin.ext_iff] <;> omega

/-- A shared edge is run through in opposite senses. -/
theorem regionClockwise_across {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) :
    (regionClockwise x == (l == 1)) = !(regionClockwise x' == (l' == 1)) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross] at h <;> split_ifs at h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;>
    cases b <;> fin_cases l <;> simp_all [regionClockwise, poleIdx, leftIdx]

/-- **Two triangles that share an edge** are neighbours across it or lie at one slit. -/
theorem regionAcross_of_share {x x' : RegionIndex g} {l : Fin 3}
    (hm : ∀ m, m ≠ l → regionCorner x m ∈ range (regionCorner x')) :
    x' = x ∨ (∃ l', regionAcross x l = some (x', l')) ∨
      (∃ k b, x = .inl (k, b) ∧ x' = .inl (k, !b) ∧ l = poleIdx b) := by
  obtain ⟨n₁, n₂, n₃⟩ := idx_ne (regionAbove x)
  have hpole : ∀ b, poleVertex b ∈ range (regionCorner x') → regionAbove x' = b := by
    rintro b ⟨m, hm'⟩
    rcases regionCorner_cases x' m with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hm' <;>
      cases b <;> cases h : regionAbove x' <;> simp [poleVertex, h] at hm' ⊢
  have hleft : ∀ i, .leftEnd i ∈ range (regionCorner x') → (leftGap x').succ = i := by
    rintro i ⟨m, hm'⟩
    rcases regionCorner_cases x' m with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hm' <;>
      cases h : regionAbove x' <;> simp [poleVertex, h] at hm' <;> exact hm'
  have hright : ∀ j, .rightEnd j ∈ range (regionCorner x') → (rightGap x').castSucc = j := by
    rintro j ⟨m, hm'⟩
    rcases regionCorner_cases x' m with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hm' <;>
      cases h : regionAbove x' <;> simp [poleVertex, h] at hm' <;> exact hm'
  obtain ⟨p₁, p₂, p₃⟩ := endCorners_idx (regionAbove x) (leftGap x).succ (rightGap x).castSucc
  have hc₁ : regionCorner x (poleIdx (regionAbove x)) = _ := p₁
  have hc₂ : regionCorner x (leftIdx (regionAbove x)) = _ := p₂
  have hc₃ : regionCorner x (rightIdx (regionAbove x)) = _ := p₃
  have hP := fun hl => hpole _ (hc₁ ▸ hm (poleIdx (regionAbove x)) hl)
  have hL := fun hl => Fin.succ_injective _ (hleft _ (hc₂ ▸ hm (leftIdx (regionAbove x)) hl))
  have hR := fun hl => Fin.castSucc_injective _ (hright _ (hc₃ ▸ hm (rightIdx (regionAbove x)) hl))
  rcases idx_cases (regionAbove x) l with rfl | rfl | rfl
  · have h₁ := hL n₁
    have h₂ := hR n₂
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> rcases x' with ⟨k', b'⟩ | ⟨k', b'⟩ <;>
      simp only [leftGap, rightGap, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    · obtain rfl : k' = k := Fin.ext h₁
      cases b <;> cases b' <;> simp [regionAbove]
    · omega
    · omega
    · obtain rfl : k' = k := Fin.ext h₁
      cases b <;> cases b' <;> simp [regionAcross, regionAbove]
  · have h₁ := hP n₁.symm
    have h₂ := hR n₃
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> rcases x' with ⟨k', b'⟩ | ⟨k', b'⟩ <;>
      simp only [regionAbove, rightGap, Fin.ext_iff, Fin.val_succ] at h₁ h₂ <;>
      subst h₁
    · obtain rfl : k' = k := Fin.ext (by omega)
      simp
    · obtain rfl : k' = k.succ := Fin.ext (by simpa using h₂)
      simp [regionAcross, regionAbove, (idx_ne b').1]
    · obtain rfl : k = k'.succ := Fin.ext (by simpa using h₂.symm)
      simp [regionAcross, regionAbove, (idx_ne b').1, Fin.ext_iff]
    · obtain rfl : k' = k := Fin.ext h₂
      simp
  · have h₁ := hP n₂.symm
    have h₂ := hL n₃.symm
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> rcases x' with ⟨k', b'⟩ | ⟨k', b'⟩ <;>
      simp only [regionAbove, leftGap, Fin.ext_iff, Fin.val_castSucc] at h₁ h₂ <;>
      subst h₁
    · obtain rfl : k' = k := Fin.ext h₂
      simp
    · obtain rfl : k' = k.castSucc := Fin.ext (by simpa using h₂)
      simp [regionAcross, regionAbove, (idx_ne b').2.1, (idx_ne b').2.2]
    · obtain rfl : k = k'.castSucc := Fin.ext (by simpa using h₂.symm)
      simp [regionAcross, regionAbove, (idx_ne b').2.1, (idx_ne b').2.2, Fin.ext_iff, k'.2]
    · obtain rfl : k' = k := Fin.ext h₂
      simp

variable (h : 1 + g ≤ g + 2)

/-- The straight point of a point of a face, by the corners of the face. -/
theorem regionPoint_map {m : ℕ} (x : RegionIndex g) (f : Fin m → Fin 3)
    (r : stdSimplex ℝ (Fin m)) : regionPoint h x (stdSimplex.map f r) =
      ∑ j, r j • position (slots (g + 2)) (regionCorner x (f j)) := by
  unfold regionPoint point
  simp only [rowTable_regionCorner]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f
    fun j => r j • position (slots (g + 2)) (regionCorner x (f j))]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- Shared edges have the same straight points. -/
theorem regionPoint_across {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) (r : stdSimplex ℝ (Fin 2)) :
    regionPoint h x (stdSimplex.map l.succAbove r) =
      regionPoint h x' (stdSimplex.map l'.succAbove r) := by
  simp only [regionPoint_map, regionCorner_across hx]

/-- The weight of a corner of a triangle of a region. -/
theorem rowPointWeight_regionCorner (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) (l : Fin 3) :
    rowPointWeight (regionTri h x) q (regionCorner x l) = q l := by
  simp [rowPointWeight, weight, rowTable_regionCorner, (regionCorner_injective x).eq_iff]

/-- Where straight points agree, corners of positive weight are shared. -/
theorem mem_range_regionCorner {x x' : RegionIndex g} {q q' : stdSimplex ℝ (Fin 3)}
    (e : regionPoint h x q = regionPoint h x' q') {m : Fin 3} (hm : q m ≠ 0) :
    ∃ m', regionCorner x' m' = regionCorner x m ∧ q' m' = q m := by
  have hw : rowPointWeight (regionTri h x') q' (regionCorner x m) = q m := by
    rw [regionPoint_eq_rowPoint, regionPoint_eq_rowPoint, rowPoint_eq_iff []] at e
    rw [← e, rowPointWeight_regionCorner]
  by_cases hr : ∃ m', regionCorner x' m' = regionCorner x m
  · obtain ⟨m', hm'⟩ := hr
    exact ⟨m', hm', by rw [← hw, ← hm', rowPointWeight_regionCorner]⟩
  · push Not at hr
    refine absurd ?_ hm
    rw [← hw]
    refine Finset.sum_eq_zero fun l _ => if_neg fun h' => hr l ?_
    simpa only [rowTable_regionCorner] using h'

/-- A straight point is a point of one place in each triangle. -/
theorem regionPoint_injective (x : RegionIndex g) : Injective (regionPoint h x) := fun q q' e =>
  Subtype.ext <| funext fun l => by
    rw [regionPoint_eq_rowPoint, rowPoint_eq_iff []] at e
    exact (rowPointWeight_regionCorner h x q l).symm.trans ((congrFun e _).trans
      (rowPointWeight_regionCorner h x q' l))

/-- A weight of zero allows another corner there. -/
theorem rowPoint_congr {i i' : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (he : ∀ m, q m ≠ 0 → (rowTable n i).1 m = (rowTable n i').1 m) :
    rowPoint i q = rowPoint i' q := by
  unfold rowPoint point
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (q m) 0 with h0 | h0
  · simp [h0]
  · simp [he m h0]

/-- **The outer edges are off the inside.** -/
theorem regionPoint_notMem_of_outer {x : RegionIndex g} {l : Fin 3}
    (hx : regionAcross x l = none) {q : stdSimplex ℝ (Fin 3)} (hq : q l = 0) :
    regionPoint h x q ∉ regionInside h := by
  have slot : ∀ (K : Fin (g + 2)) (b : Bool), (∀ k : Fin g, (K : ℕ) ≠ 1 + k) →
      (∀ m, q m ≠ 0 → regionCorner x m = endCorners b K K m) →
      regionPoint h x q ∉ regionInside h := fun K b hK he => by
    rw [regionPoint_eq_rowPoint, rowPoint_congr (i' := number (g + 2) (.inl (K, b)))
      fun m hm => by rw [rowTable_regionCorner, rowTable_slot, he m hm]]
    refine rowPoint_notMem_regionInside [] ?_ q
    rintro ⟨x', hx'⟩
    rcases x' with ⟨k, b'⟩ | ⟨k, b'⟩ <;> simp [regionTri, Fin.ext_iff] at hx'
    exact hK k hx'.1.symm
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross] at hx
  · have hl : l = poleIdx b := by
      by_contra hl
      rw [if_neg hl] at hx
      split_ifs at hx
    subst hl
    intro hin
    refine hin.2.2 ⟨1 + k, by omega⟩ ⟨q (leftIdx b), q (rightIdx b), stdSimplex.zero_le q _,
      stdSimplex.zero_le q _, ?_, ?_⟩
    · have := sum_simplex q
      cases b <;> simp [poleIdx, leftIdx, rightIdx] at hq ⊢ <;> linarith
    · simp only [regionPoint, point, rowTable_regionCorner, Fin.sum_univ_three]
      cases b <;> simp [regionCorner, regionAbove, leftGap, rightGap, endCorners, poleIdx,
        leftIdx, rightIdx] at hq ⊢ <;> simp [hq] <;>
      · congr 4 <;> ext <;> simp <;> omega
  · have hl : ¬ l = poleIdx b := fun hl => by rw [if_pos hl] at hx; exact Option.some_ne_none _ hx
    rw [if_neg hl] at hx
    obtain ⟨p₁, p₂, p₃⟩ := endCorners_idx b k.succ k.castSucc
    split_ifs at hx with h₁ h₂ h₂
    · subst h₁
      refine slot ⟨0, by omega⟩ b (fun k' => by simp; omega) fun m hm => ?_
      obtain ⟨r₁, r₂, r₃⟩ := endCorners_idx (n := g + 2) b ⟨0, by omega⟩ ⟨0, by omega⟩
      rcases idx_cases b m with rfl | rfl | rfl
      · exact p₁.trans r₁.symm
      · exact absurd hq hm
      · refine p₃.trans (Eq.trans ?_ r₃.symm)
        exact congrArg Vertex.rightEnd (Fin.ext (show (k : ℕ) = 0 by omega))
    · obtain rfl : l = rightIdx b := ((idx_cases b l).resolve_left hl).resolve_left h₁
      refine slot ⟨g + 1, by omega⟩ b (fun k' => by simp; omega) fun m hm => ?_
      obtain ⟨r₁, r₂, r₃⟩ := endCorners_idx (n := g + 2) b ⟨g + 1, by omega⟩ ⟨g + 1, by omega⟩
      rcases idx_cases b m with rfl | rfl | rfl
      · exact p₁.trans r₁.symm
      · refine p₂.trans (Eq.trans ?_ r₂.symm)
        exact congrArg Vertex.leftEnd (Fin.ext (show (k : ℕ) + 1 = g + 1 by omega))
      · exact absurd hq hm

/-- The area forms of the edges, by the increasing corners. -/
theorem edgeCross_rowStage (x : RegionIndex g) (l : Fin 3) (y : ℂ) :
    edgeCross (position (slots (g + 2))) (rowStage (g + 2)) (regionTri h x)
        (turnover (regionClockwise x) l) y =
      (bif regionClockwise x == (l == 1) then 1 else -1) *
        cross (position (slots (g + 2)) (regionCorner x (l.succAbove 0)))
          (position (slots (g + 2)) (regionCorner x (l.succAbove 1))) y := by
  have e : ∀ m, rowStage (g + 2) (regionTri h x) m =
      regionCorner x (turnover (regionClockwise x) m) := fun m => by
    rw [← anticlockwise_rowTable, anticlockwise, comp_apply, rowTable_regionTri_snd,
      rowTable_regionCorner]
  simp only [edgeCross, e]
  cases regionClockwise x <;> fin_cases l <;>
    simp [turnover, Equiv.swap_apply_def, Fin.succAbove] <;> exact cross_swap _ _ _

/-- A straight point by the anticlockwise corners. -/
theorem regionPoint_turnover (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    regionPoint h x (stdSimplex.map (turnover (regionClockwise x)) q) =
      point (position (slots (g + 2))) (rowStage (g + 2)) (regionTri h x) q := by
  rw [regionPoint_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← anticlockwise_rowTable, anticlockwise, comp_apply, rowTable_regionTri_snd,
    rowTable_regionCorner]

/-- A point not outside any edge of a triangle is a point of the triangle. -/
theorem mem_range_regionPoint {x : RegionIndex g} {y : ℂ}
    (hy : ∀ l, 0 ≤ edgeCross (position (slots (g + 2))) (rowStage (g + 2)) (regionTri h x) l y) :
    y ∈ range (regionPoint h x) := by
  have hpos : 0 < area (position (slots (g + 2))) (rowStage (g + 2)) (regionTri h x) := by
    have := (triangulates_first (n := g + 2) []).area_pos (regionTri h x)
    simpa only [List.take_zero, after, List.foldl_nil, anticlockwise_rowTable] using this
  obtain ⟨q, hq⟩ := exists_point_eq_of_nonneg _ _ hpos hy
  exact ⟨_, (regionPoint_turnover h x q).trans hq⟩

/-- A shared edge is no edge of the rim and no slit. -/
theorem shared_edge_ne {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) {u v : Vertex (g + 2)}
    (huv : (u, v) ∈ rimEdges (g + 2) ∨ ∃ K, u = .leftEnd K ∧ v = .rightEnd K)
    (hm : ∀ m, m ≠ l → regionCorner x m = u ∨ regionCorner x m = v) : False := by
  obtain ⟨n₁, n₂, n₃⟩ := idx_ne (regionAbove x)
  obtain ⟨p₁, p₂, p₃⟩ := endCorners_idx (regionAbove x) (leftGap x).succ (rightGap x).castSucc
  have hP := hm (poleIdx (regionAbove x))
  have hL := hm (leftIdx (regionAbove x))
  have hR := hm (rightIdx (regionAbove x))
  simp only [regionCorner, p₁, p₂, p₃] at hP hL hR
  rcases huv with he | ⟨K, rfl, rfl⟩
  · simp only [rimEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at he
    rcases idx_cases (regionAbove x) l with rfl | rfl | rfl
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa using hL n₁
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa using hR n₃
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa using hL n₃.symm
  · have hl : l = poleIdx (regionAbove x) := by
      by_contra hl
      have := hP (Ne.symm hl)
      cases hb : regionAbove x <;> simp [hb, poleVertex] at this
    subst hl
    have h₁ := hL n₁
    have h₂ := hR n₂
    simp at h₁ h₂
    rcases x with ⟨k, b⟩ | ⟨k, b⟩
    · simp [regionAcross, regionAbove] at hx
    · exact (Fin.castSucc_lt_succ (i := k)).ne (h₂.trans h₁.symm)

/-- The open points of a shared edge are off the slits and inside the hexagon. -/
theorem regionPoint_mem_straightDomain {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, m ≠ l → 0 < q m) :
    regionPoint h x q ∈ Cell.straightDomain (slots (g + 2)) := by
  rw [regionPoint_eq_rowPoint, rowPoint_eq_stage []]
  refine Cell.point_mem_straightDomain (triangulates_first []) fun hb => ?_
  set i := regionTri h x
  set σ := turnover (after (rowTable (g + 2)) ((bookFlips ([] : List _)).take 0) i).2
  have hσ : ∀ m, (stdSimplex.map σ q : stdSimplex ℝ (Fin 3)) (σ m) = q m := fun m => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, σ.injective.eq_iff]
  have corner : ∀ {u v : Vertex (g + 2)}, u ≠ v →
      OnEdge (fun i => anticlockwise (after (rowTable (g + 2))
        ((bookFlips ([] : List _)).take 0) i)) i (stdSimplex.map σ q) u v →
      ∀ m, m ≠ l → regionCorner x m = u ∨ regionCorner x m = v :=
    fun huv he m hm => by
      have := he.corner_eq huv (l := σ m) (by rw [hσ]; exact (hq m hm).ne')
      rw [Stages.anticlockwise_turnover] at this
      rw [← rowTable_regionCorner h x]
      exact this
  rcases hb with ⟨e, he, hon⟩ | ⟨K, hon⟩
  · exact shared_edge_ne hx (Or.inl he) (corner (ne_of_mem_rimEdges he) hon)
  · exact shared_edge_ne hx (Or.inr ⟨K, rfl, rfl⟩) (corner (by simp) hon)

/-- **The open points of the shared edges are inside.** -/
theorem regionPoint_mem_of_inner {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) {q : stdSimplex ℝ (Fin 3)} (hl : q l = 0)
    (hq : ∀ m, m ≠ l → 0 < q m) : regionPoint h x q ∈ regionInside h := by
  refine ⟨?_, regionPoint_mem_straightDomain h hx hq⟩
  obtain ⟨r, rfl⟩ := stdSimplex.exists_map_succAbove_eq l q hl
  set P := position (slots (g + 2))
  set E := fun y (m : Fin 3) z => edgeCross P (rowStage (g + 2)) (regionTri h y)
    (turnover (regionClockwise y) m) z
  set U : Set ℂ := {z | (∀ m, m ≠ l → 0 < E x m z) ∧ ∀ m, m ≠ l' → 0 < E x' m z}
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)).inter
      (isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (continuous_edgeCross _ _ _ _))
  have hval : ∀ y (m : Fin 3) (p : stdSimplex ℝ (Fin 3)), E y m (regionPoint h y p) =
      p m * area P (rowStage (g + 2)) (regionTri h y) := fun y m p => by
    have hw : (stdSimplex.map (turnover (regionClockwise y)) p : stdSimplex ℝ (Fin 3))
        (turnover (regionClockwise y) m) = p m := by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      simp [Finset.sum_filter, (turnover _).injective.eq_iff]
    rw [← hw, ← edgeCross_point P (rowStage (g + 2))]
    refine congrArg (edgeCross P _ _ _) ?_
    rw [← regionPoint_turnover, stdSimplex.map_comp_apply,
      show ⇑(turnover (regionClockwise y)) ∘ ⇑(turnover (regionClockwise y)) = id from
        funext (Stages.turnover_turnover _), stdSimplex.map_id_apply]
  have hpos : ∀ y, 0 < area P (rowStage (g + 2)) (regionTri h y) := fun y => by
    have := (triangulates_first (n := g + 2) []).area_pos (regionTri h y)
    simpa only [List.take_zero, after, List.foldl_nil, anticlockwise_rowTable] using this
  have hr : ∀ j, 0 < r j := fun j => by
    have := hq _ (Fin.succAbove_ne l j)
    rwa [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single j
      (fun i hi hij => absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hi).2) hij)
      (by simp)] at this
  have hq' : ∀ m, m ≠ l' → 0 < (stdSimplex.map l'.succAbove r : stdSimplex ℝ (Fin 3)) m := by
    intro m hm
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single j
      (fun i hi hij => absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hi).2) hij)
      (by simp)]
    exact hr j
  refine interior_maximal ?_ hU ⟨fun m hm => ?_, fun m hm => ?_⟩
  · intro z ⟨hz, hz'⟩
    have hopp : E x' l' z = -E x l z := by
      simp only [E, P, edgeCross_rowStage, regionCorner_across hx, regionClockwise_across hx]
      cases regionClockwise x' == (l' == 1) <;> simp
    have aux : ∀ (y : RegionIndex g) (m₀ : Fin 3), (∀ m, m ≠ m₀ → 0 < E y m z) →
        0 ≤ E y m₀ z → z ∈ regionSet h := fun y m₀ ha hb => by
      refine mem_iUnion.2 ⟨y, mem_range_regionPoint h fun m => ?_⟩
      rw [← Stages.turnover_turnover (regionClockwise y) m]
      rcases eq_or_ne (turnover (regionClockwise y) m) m₀ with e | e
      · rw [e]; exact hb
      · exact (ha _ e).le
    rcases le_total 0 (E x l z) with hs | hs
    · exact aux x l hz hs
    · exact aux x' l' hz' (by rw [hopp]; linarith)
  · rw [hval]
    exact mul_pos (hq m hm) (hpos x)
  · rw [regionPoint_across h hx, hval]
    exact mul_pos (hq' m hm) (hpos x')

end FieldTheoryResults.Orbifold

end
