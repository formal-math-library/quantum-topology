/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedTrace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.AllowedRuns

/-!
# The middle stages of a cut book as free colourings

In a book between flips of its first stage the stages in the middle follow the flips of the book,
with the degrees of their sides in the cut book.  The colours allowed there fix the labels of the
classes of edges that are no upper diagonals, so they go by the edges of the flips and leave the
new diagonals free.  From a colouring with one label at every common side their runs are those of
free colourings.

## Main definitions

* `FieldTheoryResults.CutBook.middleDegree`, `FieldTheoryResults.CutBook.middleEdge`: the degrees in the middle.
* `FieldTheoryResults.CutBook.middleSides`: the labels allowed at the sides in the middle.

## Main results

* `FieldTheoryResults.CutBook.isFlipDegrees_middle`: the degrees follow the flips.
* `FieldTheoryResults.CutBook.sum_stepSum_cutColours`: the runs in the middle.
-/

open Function Set

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem
open StateSum (TetWeights stepSum)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ} (F : (bookLayering w).FirstFlips m)
  (cover : ∀ p, ∃ i q, (bookLayering w).tri 0 i q = p) (e : page n ≃ₜ page n)
  (he : ∀ p, pageMonodromy w ((bookSchedule w).isotopy (1, p)) = e p)
  (hU : ∀ p, e p ∈ innerPage n ↔ p ∈ innerPage n) {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N] [T2Space M] [T2Space N]
  {S : Set (Fin (F.layering cover e he hU).size)} {f : C(page n × Icc (0 : ℝ) 1, M)}
  {g : C(page n × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap (innerPage n) (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) f)
  (hg : (F.layering cover e he hU).IsCutMap S f g) {G : Type w'} [Group G] (ρ : PathDegree N G)

/-- The degrees of the sides of a stage in the middle. -/
def middleDegree (q : ℕ) (i : Fin (4 * (n + 1))) (a b : Fin 3) : G :=
  hg.stageDegree hf ρ (m + q) i a b

/-- The degree of an edge of the tetrahedron of a flip in the middle. -/
def middleEdge (k : Fin (bookFlips w).length) (a b : Fin 4) : G :=
  ρ.deg ((Layering.cutSystem hf hg).edge (midFlip F cover e he hU k) a b)

omit [T2Space M] [T2Space N] in
/-- A triangle that a flip of the book keeps is kept in the middle. -/
theorem keeps_midFlip (k : Fin (bookFlips w).length) {i : Fin (4 * (n + 1))}
    (hi : ∀ b, (bookFlips w)[k.val].pair b ≠ i) :
    (F.layering cover e he hU).Keeps (midFlip F cover e he hU k) i := fun b h =>
  hi b ((pair_midFlip F cover e he hU k b).symm.trans h)

/-- **The degrees in the middle follow the flips of the book.** -/
theorem isFlipDegrees_middle :
    BookStages.IsFlipDegrees w (middleDegree F cover e he hU hf hg ρ)
      (middleEdge F cover e he hU hf hg ρ) := fun k => by
  have hp := pair_midFlip F cover e he hU k
  have ho : (F.layering cover e he hU).order (midFlip F cover e he hU k) =
      (bookFlips w)[k.val].order := order_midFlip F cover e he hU k
  refine ⟨fun b p l => ?_, fun b p l => ?_, fun i hi => funext₂ fun p l => ?_,
    fun _ _ _ => ρ.deg_edge_trans _ _ _ _ _⟩
  · have h := hg.stageDegree_lowerFace hf ρ (midFlip F cover e he hU k) b p l
    rw [hp, ho] at h
    exact h
  · have h := hg.stageDegree_upperFace hf ρ (midFlip F cover e he hU k) b p l
    rw [hp, ho] at h
    exact h
  · exact hg.stageDegree_succ hf ρ _ (keeps_midFlip F cover e he hU k hi) p l

/-- **The degrees of the first middle stage multiply.** -/
theorem middleDegree_trans (i : Fin (4 * (n + 1))) (a b c : Fin 3) :
    middleDegree F cover e he hU hf hg ρ 0 i a c =
      middleDegree F cover e he hU hf hg ρ 0 i a b *
        middleDegree F cover e he hU hf hg ρ 0 i b c :=
  hg.stageDegree_trans hf ρ (show m + 0 ≤ m + ((bookLayering w).flips + m) by omega) i a b c

variable {I I₀ : Type*} (col : G → Finset I) (st : I → I → I → Finset I₀) {ζ : Type*}
  (ez : ζ → N) (β : ζ → I)

/-- The labels allowed at a side in the middle. -/
def middleSides (q : ℕ) (i : Fin (4 * (n + 1))) (l : Fin 3) : Finset I :=
  fixColours ez (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p)) β
    (cutSide hf hg (m + q) i l)

/-- The allowed colours in the middle are those of the cut book. -/
theorem allowedColours_middle (q : ℕ) (i : Fin (4 * (n + 1))) :
    BookStages.allowedColours (middleSides F cover e he hU hf hg ρ col ez β) st q i =
      cutColours hf hg ρ col st ez β (m + q) i := by
  ext x
  exact BookStages.mem_allowedColours.trans mem_faceColours.symm

variable (hgl : ((F.layering cover e he hU).system hf).IsGlued)
  (hρ : ∀ ⦃a b : Fin (F.layering cover e he hU).flips × Fin 4⦄ ⦃l l' : Fin 3⦄,
    (F.layering cover e he hU).IsCut S a → (F.layering cover e he hU).IsCut S b →
    (Layering.cutSystem hf hg).sideCentre a l = (Layering.cutSystem hf hg).sideCentre b l' →
      hg.stageDegree hf ρ ((F.layering cover e he hU).stageOf a).1
          ((F.layering cover e he hU).stageOf a).2 (l.succAbove 0) (l.succAbove 1) =
        hg.stageDegree hf ρ ((F.layering cover e he hU).stageOf b).1
          ((F.layering cover e he hU).stageOf b).2 (l'.succAbove 0) (l'.succAbove 1))
  (hdiag : ∀ k z, ez z ≠ (Layering.cutSystem hf hg).edgeCentre k
    ((F.layering cover e he hU).order k 0) ((F.layering cover e he hU).order k 2))
  (hβ : ∀ z, β z ∈ col (colourDeg ρ (Layering.cutSystem hf hg) (ez z)))

include hgl hρ hdiag hβ

/-- **The labels allowed in the middle follow the flips.** -/
theorem isAllowed_middle :
    BookStages.IsAllowed w (middleDegree F cover e he hU hf hg ρ)
      (middleEdge F cover e he hU hf hg ρ) col (middleSides F cover e he hU hf hg ρ col ez β) := by
  classical
  set T := Layering.cutSystem hf hg
  have hat : ∀ (k : Fin (bookFlips w).length) (b : Bool),
      AtSide (F.layering cover e he hU) S (m + k.val) ((bookFlips w)[k.val].pair b)
        (midFlip F cover e he hU k, lowerFace (bookFlips w)[k.val].order b) ∧
      AtSide (F.layering cover e he hU) S (m + (k.val + 1)) ((bookFlips w)[k.val].pair b)
        (midFlip F cover e he hU k, upperFace (bookFlips w)[k.val].order b) := fun k b => by
    have hp := pair_midFlip F cover e he hU k b
    have ho : (F.layering cover e he hU).order (midFlip F cover e he hU k) =
        (bookFlips w)[k.val].order :=
      order_midFlip F cover e he hU k
    constructor
    · have h := atSide_stageOf (F.layering cover e he hU) S
        (midFlip F cover e he hU k,
            lowerFace ((F.layering cover e he hU).order (midFlip F cover e he hU k)) b)
      rw [(F.layering cover e he hU).stageOf_lowerFace, hp, ho] at h
      exact h
    · have h := atSide_stageOf (F.layering cover e he hU) S
        (midFlip F cover e he hU k,
            upperFace ((F.layering cover e he hU).order (midFlip F cover e he hU k)) b)
      rw [(F.layering cover e he hU).stageOf_upperFace, hp, ho] at h
      exact h
  refine ⟨fun q hq i l => ?_, fun k i hi => funext fun l => ?_, fun k => ?_⟩
  · have hq' : m + q ≤ (F.layering cover e he hU).flips := by
      show m + q ≤ m + ((bookLayering w).flips + m)
      change q ≤ (bookLayering w).flips at hq
      omega
    have hd : colourDeg ρ T (cutSide hf hg (m + q) i l) =
        middleDegree F cover e he hU hf hg ρ q i (l.succAbove 1) (l.succAbove 0) :=
      hg.colourDeg_atSide hf ρ hgl hρ hq'
          (Or.inl (atStage_sideFace (F.layering cover e he hU) (m + q) i)) l
    unfold middleSides
    by_cases h : ∃ z, ez z = cutSide hf hg (m + q) i l
    · rw [fixColours, dif_pos h, Finset.singleton_subset_iff, ← hd]
      have := hβ h.choose
      exact (congrArg (fun p => β h.choose ∈ col (colourDeg ρ T p)) h.choose_spec).mp this
    · rw [fixColours, dif_neg h, hd]
  · have hle : (midFlip F cover e he hU k : ℕ) + 1 ≤ (F.layering cover e he hU).flips :=
      (midFlip F cover e he hU k).isLt
    have h := sideCentre_atSide hf hg hle (AtSide.succ (S := S) (k := midFlip F cover e he hU k)
      (Or.inl (atStage_sideFace (F.layering cover e he hU) (m + k.val) i))
          (keeps_midFlip F cover e he hU k hi))
    exact congrArg (fun c => fixColours ez (fun p => col (colourDeg ρ T p)) β (c l)) h.symm
  · set j := midFlip F cover e he hU k
    refine ⟨fun a b => fixColours ez (fun p => col (colourDeg ρ T p)) β (T.edgeCentre j a b),
      fun b l => ?_, fun b l => ?_, ?_⟩
    · exact congrArg (fun c => fixColours ez (fun p => col (colourDeg ρ T p)) β (c l))
        (sideCentre_atSide hf hg (show m + k.val ≤ (F.layering cover e he hU).flips from j.isLt.le)
            (hat k b).1).symm
    · exact congrArg (fun c => fixColours ez (fun p => col (colourDeg ρ T p)) β (c l))
        (sideCentre_atSide hf hg
            (show m + (k.val + 1) ≤ (F.layering cover e he hU).flips from j.isLt) (hat k b).2).symm
    · obtain ⟨l, hl⟩ := (bookFlips w)[k.val].exists_upper_diag false
      have hd := hg.colourDeg_atSide hf ρ hgl hρ
          (show m + (k.val + 1) ≤ (F.layering cover e he hU).flips from j.isLt)
        (hat k false).2 l
      replace hd := hd.trans
        (BookStages.degree_upperDiag (isFlipDegrees_middle F cover e he hU hf hg ρ) k hl)
      have ho : (F.layering cover e he hU).order j = (bookFlips w)[k.val].order :=
          order_midFlip F cover e he hU k
      have hlt := Fin.strictMono_succAbove (upperFace (bookFlips w)[k.val].order false)
        (Fin.strictMono_succAbove l Fin.zero_lt_one)
      have hnot : ∀ z, ez z ≠ T.edgeCentre j
          (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
          (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)) := fun z hz => by
        refine hdiag j z (hz.trans ?_)
        rcases le_total ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2) with h | h
        · rw [min_eq_left h, max_eq_right h, ho]
        · rw [min_eq_right h, max_eq_left h, ho]
          exact congrArg (T.cell j) (edgeMiddle_comm _ _)
      refine (fixColours_of_notMem _ β hnot).trans ?_
      rw [← hd]
      refine congrArg (fun p => col (colourDeg ρ T p)) ?_
      show _ = T.edgeCentre j _ _
      rcases Sym2.eq_iff.1 hl with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]

/-- **The runs in the middle are those of free colourings.** -/
theorem sum_stepSum_cutColours {K : Type*} [Field K] (gp gn : TetWeights K I I₀) (dim : I → K)
    {lab : Fin 6 ⊕ (Fin n × Bool) → I} {x : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hx : x ∈ BookStages.freeColourings w (middleDegree F cover e he hU hf hg ρ) col st lab 0)
    (hx' : ∀ i, x i ∈ cutColours hf hg ρ col st ez β m i)
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) :
    ∑ y ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (m + (bookLayering w).flips)),
        stepSum (fun q => Fintype.piFinset (cutColours hf hg ρ col st ez β (m + q)))
          ((bookLayering w).stepAt ((bookLayering w).flipWeight gp gn dim)) 0
          (bookLayering w).flips x y * Φ y =
      ∑ y ∈ BookStages.freeColourings w (middleDegree F cover e he hU hf hg ρ) col st lab
          (bookFlips w).length,
        stepSum (BookStages.freeColourings w (middleDegree F cover e he hU hf hg ρ) col st lab)
          (BookStages.freeStep w gp gn dim) 0 (bookFlips w).length x y * Φ y := by
  have hA : ∀ q, (fun i => cutColours hf hg ρ col st ez β (m + q) i) =
      BookStages.allowedColours (middleSides F cover e he hU hf hg ρ col ez β) st q := fun q =>
    funext fun i => (allowedColours_middle F cover e he hU hf hg ρ col st ez β q i).symm
  have h := BookStages.sum_stepSum_allowed (gp := gp) (gn := gn) (dim := dim)
    (isAllowed_middle F cover e he hU hf hg ρ col ez β hgl hρ hdiag hβ)
    (isFlipDegrees_middle F cover e he hU hf hg ρ) hx
    (fun i => (congrFun (hA 0) i).symm ▸ hx' i) Φ
  simp only [smul_eq_mul, ← hA] at h
  exact h

end FieldTheoryResults.CutBook

end
