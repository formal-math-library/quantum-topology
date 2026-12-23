/-
The marks of two rows around trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Connected
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.RegionEdges

/-!
# The marks of two rows around trees

The marks in the two rows around a tree are the points of lines, the new vertices on the edges of
walls that leave the larger tree, and those on the edges of walls that leave the smaller one.

## Main results

* `DefectTQFT.RTDefect.IsRing.isWallEdge_iff_of_mem`: the edges of walls that are not cut.
* `DefectTQFT.RTDefect.AreRings.mem_rowMarks_iff`: the marks in both rows.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y p q : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u m : ℕ × ℕ → ℕ}

theorem mem_lowerRow : q ∈ lowerRow S t c l ↔ ∃ e ∈ c, q = l e ∨
    q = e.1 ∧ (∃ x, S.label {e.1} = some ⟨1, x⟩) ∧ S.orient {e.1} ≠ 1 ∧ e.2 = t e.1 := by
  rw [lowerRow, List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h, or_comm]

theorem mem_upperRow : q ∈ upperRow S d u ↔ ∃ e ∈ d, q = u e ∨
    q = e.2 ∧ (∃ x, S.label {e.2} = some ⟨1, x⟩) ∧ S.orient {e.2} = 1 := by
  rw [upperRow, List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h, or_comm]

section Ring

variable (h : IsRing S S' c m)
include h

/-- The old vertices keep their labels. -/
theorem IsRing.label_eq (hp : p ∈ S.vertices) : S'.label {p} = S.label {p} := by
  have h' := label_of_isEdgeCut h.isEdgeCut (u := p) (v := p)
    (by rwa [Finset.pair_eq_singleton]) (absurd rfl)
  simpa using h'

theorem IsRing.mem_vertices (hp : p ∈ S.vertices) : p ∈ S'.vertices :=
  (h.mem_vertices_iff p).2 (.inl hp)

/-- An edge of a wall between old vertices is one that is not cut. -/
theorem IsRing.isWallEdge_iff_of_mem (hp : p ∈ S.vertices) (hq : q ∈ S.vertices) :
    IsWallEdge S' p q ↔ IsWallEdge S p q ∧ ∀ e ∈ c, ({p, q} : Finset ℕ) ≠ {e.1, e.2} := by
  by_cases hc : ∀ e ∈ c, ({p, q} : Finset ℕ) ≠ {e.1, e.2}
  · rw [and_iff_left hc, IsWallEdge, h.label_pair p hp q hq hc, IsWallEdge]
  · refine iff_of_false (fun h' => hc fun e he e' => h.notMem_faces e he ?_) fun h' => hc h'.2
    obtain ⟨-, w, hw⟩ := h'
    exact e' ▸ mem_faces.2 (by rw [hw]; rfl)

end Ring

section Rings

variable (h : AreRings S I A B a x y t S₁ c l S₂ d u)
include h

theorem AreRings.mem_right (hp : p ∈ A) : p ∈ B :=
  (h.mem_iff p).2 (.inl hp)

/-- The edges of walls from the smaller tree are cut at the lower vertices. -/
theorem AreRings.mem_upper {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hA : e.1 ∈ A)
    (hw : IsWallEdge S e.1 e.2) : (e.1, l e) ∈ d ∧ IsWallEdge S₁ e.1 (l e) := by
  have hw' : IsWallEdge S₁ (l e) e.1 := (h.lower.isWallEdge_iff e he e.1).2 ⟨.inl rfl, hw⟩
  have hw₁ : IsWallEdge S₁ e.1 (l e) := ⟨hw'.1.symm, Finset.pair_comm (l e) e.1 ▸ hw'.2⟩
  refine ⟨?_, hw₁⟩
  have hd := (h.upper_contour.mem_iff (e.1, l e)).2 ⟨hA, fun h' => h.lower.notMem e he
    (h.left.mem_vertices h'), mem_faces.2 (by rw [hw₁.2.choose_spec]; rfl)⟩
  have key {z : ℕ} (hz : (a, z) ∈ (a, y) :: c ++ [(a, x)])
      (hr : ∃ c, S.label {a, z} = some ⟨3, c⟩) : (e.1, l e) ≠ (a, l (a, z)) := fun h' => by
    obtain rfl := h.lower.injOn he hz (Prod.mk.inj h').2
    obtain ⟨c, hc⟩ := hr
    obtain ⟨-, w, hw⟩ := hw
    simp [hc] at hw
  simpa [key (z := y) (by simp) h.exists_region_right, key (z := x) (by simp) h.exists_region_left]
    using hd

/-- The edges of walls that leave the smaller tree after the first cuts. -/
theorem AreRings.exists_of_mem_upper {e : ℕ × ℕ} (he : e ∈ d) (hw : IsWallEdge S₁ e.1 e.2) :
    ∃ g ∈ (a, y) :: c ++ [(a, x)], IsWallEdge S g.1 g.2 ∧ e = (g.1, l g) := by
  obtain ⟨h₁, h₂, h₃⟩ := (h.upper_contour.mem_iff e).1 (by simp [he])
  have h₁' := h.left.mem_vertices h₁
  rcases (h.lower.mem_vertices_iff e.2).1 (mem_vertices_of_mem h₃ (by simp)) with h' | ⟨g, hg, h'⟩
  · obtain ⟨hw, hc⟩ := (h.lower.isWallEdge_iff_of_mem h₁' h').1 hw
    have hB : e.2 ∉ B := fun hB => h.not_isWallEdge _ (h.mem_right h₁) _ hB hw
    exact absurd rfl (hc e ((h.lower_contour.mem_iff e).2 ⟨h.mem_right h₁, hB,
      mem_faces.2 (by rw [hw.2.choose_spec]; rfl)⟩))
  · obtain ⟨h'', hw⟩ := (h.lower.isWallEdge_iff g hg e.1).1
      (h' ▸ ⟨hw.1.symm, Finset.pair_comm e.1 e.2 ▸ hw.2⟩)
    refine ⟨g, hg, hw, Prod.ext (h''.resolve_right fun h₀ => ?_) h'.symm⟩
    exact ((h.lower_contour.mem_iff g).1 hg).2.1 (h₀ ▸ h.mem_right h₁)

/-- All points of lines are in the rows. -/
theorem AreRings.mem_row_of_line {z : LineLabel P E} (hq : S.label {q} = some ⟨1, z⟩) :
    q ∈ upperRow S d u ∨ q ∈ lowerRow S t ((a, y) :: c ++ [(a, x)]) l := by
  obtain ⟨b, hb, -, h', -⟩ := h.exists_leaf q z hq
  have hqS : q ∈ S.vertices := mem_faces.2 (by rw [hq]; rfl)
  have hqA : q ∉ A := fun hA => h.notMem q hA z hq
  have hqB : q ∈ B := (h.mem_iff q).2 (.inr ⟨z, hq⟩)
  have hbB := h.mem_right hb
  have hqb : {q, b} ∈ S.faces := (h' b hbB (ne_of_mem_of_not_mem hb hqA)).2 rfl
  by_cases ho : S.orient {q} = 1
  · refine .inl (mem_upperRow.2 ⟨(b, q), ?_, .inr ⟨rfl, ⟨z, hq⟩, ho⟩⟩)
    have hbq : {b, q} ∈ S₁.faces := by
      rw [mem_faces, h.lower.label_pair b (h.left.mem_vertices hb) q hqS fun e he h' => ?_]
      · exact Finset.pair_comm q b ▸ mem_faces.1 hqb
      · have h₂ := ((h.lower_contour.mem_iff e).1 he).2.1
        have h₃ : e.2 ∈ ({b, q} : Finset ℕ) := h' ▸ by simp
        rcases Finset.mem_insert.1 h₃ with h₃ | h₃
        exacts [h₂ (h₃ ▸ hbB), h₂ (Finset.mem_singleton.1 h₃ ▸ hqB)]
    have hne {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) : (b, q) ≠ (a, l e) := fun h' =>
      h.lower.notMem e he ((Prod.mk.inj h').2 ▸ hqS)
    simpa [hne (e := (a, y)) (by simp), hne (e := (a, x)) (by simp)] using
      (h.upper_contour.mem_iff (b, q)).2 ⟨hb, hqA, hbq⟩
  · obtain ⟨w, h₁, h₂, -, r, hr⟩ := h.exists_isTri q z hq b hb hqb
    have hqt : {q, t q} ∈ S.faces := mem_faces.2 (by rw [hr]; rfl)
    refine .inr (mem_lowerRow.2 ⟨(q, t q), (h.lower_contour.mem_iff _).2 ⟨hqB, fun hB => ?_, hqt⟩,
      .inr ⟨rfl, ⟨z, hq⟩, ho, rfl⟩⟩)
    have hn : t q ≠ q := by
      intro e
      have := h₂.1
      simp [e] at this
    have h₃ : IsTri S (-1) q b w := (h' (t q) hB hn).1 hqt ▸ h₂.swap
    exact absurd (h₁.2.2.symm.trans h₃.2.2) (by decide)

/-- The marks are the points of lines and the new vertices on edges of walls. -/
theorem AreRings.mem_rowMarks_iff : q ∈ (rowMarks S₂ fun b => if b then upperRow S d u else
      lowerRow S t ((a, y) :: c ++ [(a, x)]) l) ↔ (∃ x, S.label {q} = some ⟨1, x⟩) ∨
        ∃ e ∈ (a, y) :: c ++ [(a, x)], IsWallEdge S e.1 e.2 ∧
          (q = l e ∨ e.1 ∈ A ∧ q = u (e.1, l e)) := by
  constructor
  · rintro ⟨⟨b, hb⟩, hq⟩
    cases b
    · obtain ⟨e, he, rfl | ⟨rfl, hx, -⟩⟩ := mem_lowerRow.1 hb
      · obtain ⟨h₁, h₂, h₃⟩ := (h.lower_contour.mem_iff e).1 he
        refine .inr ⟨e, he, (isWallEdge_or_exists_region (D := higherData P E)
          (ne_of_mem_of_not_mem h₁ h₂) h₃).resolve_right fun ⟨r, hr⟩ => hq r ?_, .inl rfl⟩
        exact (h.upper.label_eq ((h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩))).trans
          ((h.lower.label_new e he).1.trans hr)
      · exact .inl hx
    · obtain ⟨e, he, rfl | ⟨rfl, hx, -⟩⟩ := mem_upperRow.1 hb
      · have he' : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))] := by simp [he]
        obtain ⟨h₁, h₂, h₃⟩ := (h.upper_contour.mem_iff e).1 he'
        obtain ⟨g, hg, hw, rfl⟩ := h.exists_of_mem_upper he ((isWallEdge_or_exists_region
          (D := higherData P E) (ne_of_mem_of_not_mem h₁ h₂) h₃).resolve_right fun ⟨r, hr⟩ =>
            hq r ((h.upper.label_new e he').1.trans hr))
        exact .inr ⟨g, hg, hw, .inr ⟨h₁, rfl⟩⟩
      · exact .inl hx
  · rintro (⟨z, hq⟩ | ⟨e, he, hw, rfl | ⟨hA, rfl⟩⟩)
    · have hqS : q ∈ S.vertices := mem_faces.2 (by rw [hq]; rfl)
      refine ⟨(h.mem_row_of_line hq).elim (⟨true, ·⟩) (⟨false, ·⟩), fun r hr => ?_⟩
      rw [h.upper.label_eq (h.lower.mem_vertices hqS), h.lower.label_eq hqS, hq] at hr
      simp at hr
    · refine ⟨⟨false, mem_lowerRow.2 ⟨e, he, .inl rfl⟩⟩, fun r hr => ?_⟩
      obtain ⟨-, w, hw⟩ := hw
      rw [h.upper.label_eq ((h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩)),
          (h.lower.label_new e he).1, hw] at hr
      simp at hr
    · obtain ⟨hd, -, w, hw⟩ := h.mem_upper he hA hw
      refine ⟨⟨true, mem_upperRow.2 ⟨_, hd, .inl rfl⟩⟩, fun r hr => ?_⟩
      rw [(h.upper.label_new (e.1, l e) (by simp [hd])).1, hw] at hr
      simp at hr

end Rings

end DefectTQFT.RTDefect
