import Canon.Lemmas.BordismPresentation.StringNet.Marked.CornerSide

/-!
# The lower corners of a loop round a marked point

In the bent coordinates of a disc round a marked point, the parts on the right and on the left of
the marked point of a loop that is joined to a strand below it have the colours of its lower corners
as values.

## Main results

* `BordismPresentation.StringNets.IsLowerSplit.hasValue_right`: the right part.
* `BordismPresentation.StringNets.IsLowerSplit.hasValue_left`: the left part.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {g : ℂ → S} {α β : ℝ} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {G : ColouredGraph C σ U} {a : C × Bool} {i r : C}
  {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
  {w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]}

/-- **The part on the right of the marked point** has the colour of the right lower corner as
value. -/
theorem IsLowerSplit.hasValue_right (hG : IsLowerSplit G.toGraphData g α β a i r u w)
    (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun G.toGraphData g ⟨1 / 2 + α, 1 / 2 + β⟩ ⟨1 / 2, 1 / 2 + β⟩ i)
    (hs : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ G.support → z.re = 1 / 2 ∨ z ∈ boxRim α β)
    (hv : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range G.vertex → z.re = 1 / 2) :
    HasValue G.toGraphData (bentDisc g) (Icc (1 / 2 + β / 2) 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (r, false)⟩, ⟨⟨1, 3 / 4⟩, a⟩,
        ⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩] u := by
  obtain ⟨v, hst, he, rfl⟩ := hG.right
  have h₂ : IsRun G.toGraphData g (cond a.2 ⟨1 / 2 + α, 1 / 2 - β⟩ ⟨1, 1 / 4⟩)
      (cond a.2 ⟨1, 1 / 4⟩ ⟨1 / 2 + α, 1 / 2 - β⟩) a.1 := by
    obtain ⟨A, _ | _⟩ := a
    · exact .of_isStar_in hst (i := 1) rfl (by rw [he]; rfl)
    · exact .of_isStar_out hst (i := 1) rfl (by rw [he]; rfl)
  have h₃ := mul_pos (show 0 < α - 3 * β / 2 by linarith) (show 0 < 1 / 4 - β by linarith)
  have h₄ := mul_pos (show 0 < α - 3 * β / 2 by linarith) hβ
  refine (isSide_right ⟨hβ, by linarith⟩).hasValue hd hβ hβα hα hs hv
    (R := lowerBox β ∩ {z | 1 / 2 ≤ z.re})
    (fun z hz hzI => ⟨hz, (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + β / 2).trans hzI.1⟩) hst
    (fun z hz => by simpa using hz) (d := false) (fun j e hj => ?_)
    (IsRun.of_isStar_in hst (i := 0) rfl (by rw [he]; rfl)) h₂ hrun
    (L := [⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (r, false)⟩, ⟨⟨1, 3 / 4⟩, a⟩,
      ⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩]) (fun x => by simp)
    (.cons (List.pairwise_pair.2 (.inr (.inr ⟨?_, ?_⟩))) (.cons (List.pairwise_singleton _ _)
      (List.triplewise_singleton _ _))) ?_ he (s := [false, a.2, true]) rfl ?_
  · have h := congrArg (·[j]?) he
    simp only [GraphData.ends, List.getElem?_map, hj, Option.map_some] at h
    match j with
    | 0 => exact ⟨_, rfl, .inl rfl⟩
    | 1 => exact ⟨_, rfl, .inr rfl⟩
    | 2 => simp at h
    | j + 3 => simp at h
  · simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith
  · simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, Complex.mk.injEq, not_and]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun h => by linarith, id, List.nodup_nil⟩
  · cases a.2 <;> decide

/-- **The part on the left of the marked point** has the colour of the left lower corner as
value. -/
theorem IsLowerSplit.hasValue_left (hG : IsLowerSplit G.toGraphData g α β a i r u w)
    (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun G.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2 - α, 1 / 2 + β⟩ i)
    (hs : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ G.support → z.re = 1 / 2 ∨ z ∈ boxRim α β)
    (hv : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range G.vertex → z.re = 1 / 2) :
    HasValue G.toGraphData (bentDisc g) (Icc 0 (1 / 2 - β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, false)⟩, ⟨⟨0, 3 / 4⟩, opposite a⟩,
        ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, (r, true)⟩] w := by
  obtain ⟨v, hst, he, rfl⟩ := hG.left
  have h₂ : IsRun G.toGraphData g (cond (!a.2) ⟨1 / 2 - α, 1 / 2 - β⟩ ⟨0, 1 / 4⟩)
      (cond (!a.2) ⟨0, 1 / 4⟩ ⟨1 / 2 - α, 1 / 2 - β⟩) a.1 := by
    obtain ⟨A, _ | _⟩ := a
    · exact .of_isStar_out hst (i := 1) rfl (by rw [he]; rfl)
    · exact .of_isStar_in hst (i := 1) rfl (by rw [he]; rfl)
  have h₃ := mul_pos (show 0 < α - 3 * β / 2 by linarith) (show 0 < 1 / 4 - β by linarith)
  have h₄ := mul_pos (show 0 < α - 3 * β / 2 by linarith) hβ
  refine (isSide_left ⟨hβ, by linarith⟩).hasValue hd hβ hβα hα hs hv
    (R := lowerBox β ∩ {z | z.re ≤ 1 / 2})
    (fun z hz hzI => ⟨hz, hzI.2.trans (by linarith)⟩) hst
    (fun z hz => by simpa [or_comm, or_left_comm] using hz) (d := true) (fun j e hj => ?_)
    (IsRun.of_isStar_out hst (i := 2) rfl (by rw [he]; rfl)) (a := opposite a) h₂ hrun
    (L := [⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, false)⟩, ⟨⟨0, 3 / 4⟩, opposite a⟩,
      ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, (r, true)⟩]) (fun x => by simp [or_comm, or_left_comm])
    (.cons (List.pairwise_pair.2 (.inr (.inl ⟨?_, ?_⟩))) (.cons (List.pairwise_singleton _ _)
      (List.triplewise_singleton _ _))) ?_ he (s := [false, !a.2, true]) rfl ?_
  · have h := congrArg (·[j]?) he
    simp only [GraphData.ends, List.getElem?_map, hj, Option.map_some] at h
    match j with
    | 0 => simp at h
    | 1 => exact ⟨_, rfl, .inr rfl⟩
    | 2 => exact ⟨_, rfl, .inl rfl⟩
    | j + 3 => simp at h
  · simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith
  · simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, Complex.mk.injEq, not_and]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun h => by linarith, id, List.nodup_nil⟩
  · cases a.2 <;> decide

end BordismPresentation.StringNets
