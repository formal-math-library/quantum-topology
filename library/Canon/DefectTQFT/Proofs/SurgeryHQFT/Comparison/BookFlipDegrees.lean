/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookFlips

/-!
# The degrees of the labels at a flip of an open book

With labels on the binding of their degrees, every label allowed at a side of a stage has the
degree of that side, run backwards.  So at a flip the labels at every edge of the tetrahedron
have the degree of that edge, run backwards.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sideDegree`: the degree of the labels at a side.

## Main results

* `Presentation.sideDegree_one`: the degrees multiply round a triangle.
* `Presentation.mem_col_of_mem_sideColours`: the labels of a side.
* `Presentation.diagColours_eq_flipDegree`, `Presentation.mem_col_edge`: the labels at the edges of
  the tetrahedron of a flip.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open Model (Vertex)

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)
  (ρ : PathDegree M G) {I I₀ : Type*} (col : G → Finset I) (st : I → I → I → Finset I₀)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)

/-- The degree of the labels at the side opposite the corner `m` of a triangle of a stage: that
of the side, run backwards. -/
def sideDegree (k : ℕ) (i : Fin (4 * (n + 1))) (m : Fin 3) : G :=
  P.bookDegree hh ρ k i (m.succAbove 1) (m.succAbove 0)

/-- **The degrees of the labels multiply round a triangle.** -/
theorem sideDegree_one {k : ℕ} (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1))) :
    P.sideDegree hh ρ k i 1 = P.sideDegree hh ρ k i 0 * P.sideDegree hh ρ k i 2 :=
  ((bookLayering w).withHeights hh).stageDegree_trans P.isBookMap_bookMap ρ hk i 2 1 0

include hB in
theorem colourDeg_sideMiddle_eq {k : ℕ} (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1)))
    (m : Fin 3) :
    colourDeg ρ (((bookLayering w).withHeights hh).system P.isBookMap_bookMap)
        (((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap k i m) =
      P.sideDegree hh ρ k i m :=
  Layering.colourDeg_sideMiddle _ P.isBookMap_bookMap ρ
    (fun y y' e => P.isGlued_system hh hB y y' e) hk i m

variable (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹)

include hB hβ in
/-- **A label allowed at a side has the degree of that side.** -/
theorem mem_col_of_mem_sideColours {k : ℕ} (hk : k ≤ (bookFlips w).length)
    {i : Fin (4 * (n + 1))} {m : Fin 3} {a : I} (ha : a ∈ P.sideColours hh ρ col β k i m) :
    a ∈ col (P.sideDegree hh ρ k i m) := by
  set L := (bookLayering w).withHeights hh
  rw [← P.colourDeg_sideMiddle_eq hh hB ρ hk i m]
  rw [sideColours] at ha
  by_cases hz : ∃ z, (P.bindingCentre ∘ classEdge w) z =
      L.sideMiddle P.isBookMap_bookMap k i m
  · obtain ⟨z, hz⟩ := hz
    rw [← hz, fixColours_apply P.injective_bindingCentre_classEdge, Finset.mem_singleton] at ha
    obtain ⟨s, p, q, hpq, e, hd⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
    suffices he : colourDeg ρ (L.system P.isBookMap_bookMap)
        (L.sideMiddle P.isBookMap_bookMap k i m) = (P.bindingDegree ρ (classEdge w z))⁻¹ by
      rw [ha, he]
      exact hβ z
    rw [← hz, comp_apply, ← e, ← hd]
    exact congrArg (·⁻¹) (ρ.centreValue_eq id (fun y y' e => P.isGlued_system hh hB y y' e) hpq)
  · rwa [fixColours_of_notMem _ _ fun z e => hz ⟨z, e⟩] at ha

include hB in
/-- The labels of a new diagonal are those of its degree in either new triangle. -/
theorem diagColours_eq (k : Fin (bookFlips w).length) {b : Bool} {m : Fin 3}
    (hm : s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    P.diagColours hh ρ col k =
      col (P.sideDegree hh ρ (k + 1) ((bookFlips w)[k.val].pair b) m) := by
  have e : ((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap (k + 1)
      ((bookFlips w)[k.val].pair b) m =
      ((bookLayering w).withHeights hh).diagCentre P.isBookMap_bookMap k :=
    ((bookLayering w).withHeights hh).sideMiddle_upperDiag P.isBookMap_bookMap k hm
  rw [diagColours, ← e, P.colourDeg_sideMiddle_eq hh hB ρ (Nat.succ_le_of_lt k.isLt)]

include hB in
/-- The labels of a new diagonal are those of the degree of that edge of the tetrahedron of the
flip, run backwards. -/
theorem diagColours_eq_flipDegree (k : Fin (bookFlips w).length) {a b : Fin 4} (hab : a < b)
    (hd : s(a, b) = s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    P.diagColours hh ρ col k = col (P.flipDegree hh ρ k b a) := by
  obtain ⟨m, hm⟩ := (bookFlips w)[k.val].exists_upper_diag false
  have hlt := Fin.strictMono_succAbove (upperFace (bookFlips w)[k.val].order false)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  rw [P.diagColours_eq hh hB ρ col k hm, sideDegree,
    (P.isFlipDegree_bookDegree hh ρ k).upper]
  rcases Sym2.eq_iff.1 (hd.trans hm.symm) with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · exact absurd (h₁ ▸ h₀ ▸ hab) hlt.not_gt

include hB hβ in
/-- An old edge of the tetrahedron of a flip has a label of its degree, run backwards. -/
theorem mem_col_edge (k : Fin (bookFlips w).length)
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ P.bookColourings hh ρ col st β k)
    (e : Fin 4 → Fin 4 → I) (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    {a b : Fin 4} (hab : a < b)
    (hd : s(a, b) ≠ s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    e a b ∈ col (P.flipDegree hh ρ k b a) := by
  obtain ⟨c, m, h₀, h₁⟩ := (bookFlips w)[k.val].exists_lower_side hab hd
  have h := P.mem_col_of_mem_sideColours hh hB ρ col β hβ k.isLt.le
    (((P.mem_stageColours hh ρ col st β).1 (((P.mem_bookColourings hh ρ col st β).1 hσ).1
      ((bookFlips w)[k.val].pair c))).1 m)
  rw [hlow, faceSides, sideDegree, (P.isFlipDegree_bookDegree hh ρ k).lower, h₀, h₁] at h
  exact h

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
