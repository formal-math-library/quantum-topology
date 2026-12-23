/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowKernels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.FlipStep

/-!
# The step of a flip of an open book on colourings of the stages

The new diagonal of a flip of an open book is no side of a triangle before the flip, and the other
sides keep their middles.  So from a colouring of a stage the colourings of the next stage with a
nonzero step are those with a label of the degree of the new diagonal there and states of that
label at the two new triangles.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.diagColours`: the labels of a new diagonal.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.sidePair_ne_upperDiag`: the new diagonal is fresh.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_bookStep_smul`: the step of a flip.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open StateSum (TetWeights)
open Model (Vertex)

namespace Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

theorem sideMiddle_lowerFace (k : Fin L.flips) (b : Bool) (m : Fin 3) :
    L.sideMiddle hf k (L.pair k b) m = L.cellMap hf k (edgeMiddle
      ((lowerFace (L.order k) b).succAbove (m.succAbove 0))
      ((lowerFace (L.order k) b).succAbove (m.succAbove 1))) := by
  rw [← map_edgeMiddle, L.cellMap_lowerFace hf]
  rfl

theorem sideMiddle_upperFace (k : Fin L.flips) (b : Bool) (m : Fin 3) :
    L.sideMiddle hf (k + 1) (L.pair k b) m = L.cellMap hf k (edgeMiddle
      ((upperFace (L.order k) b).succAbove (m.succAbove 0))
      ((upperFace (L.order k) b).succAbove (m.succAbove 1))) := by
  rw [← map_edgeMiddle, L.cellMap_upperFace hf]
  rfl

/-- The new diagonal has its middle in both triangles after the flip. -/
theorem sideMiddle_upperDiag (k : Fin L.flips) {b : Bool} {m : Fin 3}
    (h : s((upperFace (L.order k) b).succAbove (m.succAbove 0),
        (upperFace (L.order k) b).succAbove (m.succAbove 1)) = s(L.order k 0, L.order k 2)) :
    L.sideMiddle hf (k + 1) (L.pair k b) m = L.diagCentre hf k := by
  rw [L.sideMiddle_upperFace hf, diagCentre]
  rcases Sym2.eq_iff.1 h with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · rw [e₀, e₁]
  · rw [e₀, e₁, edgeMiddle_comm]

theorem sideMiddle_keeps [T2Space M] (k : Fin L.flips) {i : Fin L.size} (hi : L.Keeps k i) :
    L.sideMiddle hf (k + 1) i = L.sideMiddle hf k i :=
  funext fun _ => (DFunLike.congr_fun (L.stageMap_eq_of_keeps hf (Nat.le_succ k) k.isLt
    fun l h h' => by rwa [Fin.ext (a := l) (b := k) (by omega)]) _).symm

end Layering

namespace Stages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

theorem bookTable_succ (k : Fin (bookFlips w).length) :
    bookTable w (k + 1) = ((bookFlips w)[k.val]).apply (bookTable w k) :=
  Schedule.after_take_succ k.isLt

theorem sidePair_renameTri {V W : Type*} (g : V → W) (t : Ordered V) (m : Fin 3) :
    sidePair (renameTri g t) m = (sidePair t m).map g := by
  simp [sidePair, renameTri]

/-- **The new diagonal is fresh**: no triangle before the flip has its ends, unless it is a
slit. -/
theorem sidePair_ne_upperDiag (k : Fin (bookFlips w).length) (i : Fin (4 * (n + 1))) (m : Fin 3)
    (hslit : ∀ l, sidePair (bookTable w k i) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    sidePair (bookTable w k i) m ≠
      s((bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 0),
        (bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 2)) := by
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  intro e
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    rw [hv.eq_lower] at e
    refine f.lower_side_ne b m (Sym2.map.injective hv.injective ?_)
    rw [Sym2.map_mk, Sym2.map_mk]
    exact e
  rw [not_exists] at hi
  have hkeep : (bookLayering w).tri (k + 1) i = (bookLayering w).tri k i :=
    ((bookLayering w).tri_succ k i hi).1
  obtain ⟨m₀, hm₀⟩ := f.exists_upper_diag false
  have htab : bookTable w (k + 1) i = bookTable w k i := by
    rw [bookTable_succ, Flip.apply_of_ne _ _ hi]
  have hp : sidePair (bookTable w (k + 1) i) m =
      sidePair (bookTable w (k + 1) (f.pair false)) m₀ := by
    rw [htab, e, bookTable_succ, Flip.apply_pair hv.pair_ne]
    exact (congrArg (Sym2.map f.vertex) hm₀).symm
  have hmid := tri_middle_congr w (Nat.succ_le_of_lt k.isLt) i m hp (by rwa [htab])
  have hdiag : (bookSchedule w).tri (k + 1) (f.pair false)
        (edgeMiddle (m₀.succAbove 0) (m₀.succAbove 1)) =
      (bookLayering w).quad k (proj ((bookLayering w).order k) ((bookLayering w).ratios k)
        (edgeMiddle ((bookLayering w).order k 0) ((bookLayering w).order k 2))) := by
    refine ((bookLayering w).tri_upper k false _).trans ?_
    rw [map_edgeMiddle]
    rcases Sym2.eq_iff.1 hm₀ with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact congrArg₂ (fun a b => (bookLayering w).quad k (proj _ _ (edgeMiddle a b))) e₀ e₁
    · exact (congrArg₂ (fun a b => (bookLayering w).quad k (proj _ _ (edgeMiddle a b))) e₀ e₁).trans
        (congrArg (fun y => (bookLayering w).quad k (proj _ _ y)) (edgeMiddle_comm _ _))
  rw [show (bookSchedule w).tri (k + 1) i = (bookSchedule w).tri k i from hkeep, hdiag] at hmid
  obtain ⟨hy, hlow, -⟩ := exists_proj_eq ((bookLayering w).order k) ((bookLayering w).ratios k)
    (proj ((bookLayering w).order k) ((bookLayering w).ratios k)
      (edgeMiddle ((bookLayering w).order k 0) ((bookLayering w).order k 2))) 0
  obtain ⟨b, q, hq⟩ := exists_lowerFace ((bookLayering w).order k) ((bookLayering w).ratios k) _
    (by simpa using hlow)
  rw [← hy, ← hq] at hmid
  replace hmid := hmid.trans ((bookLayering w).tri_lower k b q).symm
  have hst := congrArg (fun p => (bookSchedule w).motion k (1, p)) hmid
  rw [(bookSchedule w).motion_tri k.isLt.le,
    show (bookLayering w).tri k ((bookLayering w).pair k b) q =
      (bookSchedule w).tri k (f.pair b) q from rfl,
    (bookSchedule w).motion_tri k.isLt.le, Model.stage_eq_iff, map_edgeMiddle] at hst
  set u := f.vertex (lowerFace f.order b)
  have hwt : Model.weight (fun l => anticlockwise (bookTable w k l)) i
      (edgeMiddle (turnover (bookTable w k i).2 (m.succAbove 0))
        (turnover (bookTable w k i).2 (m.succAbove 1))) u =
      Model.weight (fun l => anticlockwise (bookTable w k l)) (f.pair b)
        (stdSimplex.map (turnover (bookTable w k (f.pair b)).2) q) u := congrFun hst.1 u
  have hT := ((bookSchedule w).isStage_start k.isLt.le).tri_injective
  have hl : turnover (bookTable w k i).2 (m.succAbove 0) ≠
      turnover (bookTable w k i).2 (m.succAbove 1) :=
    (turnover _).injective.ne (Fin.succAbove_right_injective.ne (by decide))
  rw [weight_sideMiddle (tri := fun l => anticlockwise (bookTable w k l)) (hT i) hl, if_pos,
    Model.weight, Finset.sum_eq_zero] at hwt
  · norm_num at hwt
  · intro l _
    rw [if_neg]
    show anticlockwise (bookTable w k (f.pair b)) l ≠ u
    rw [hv.eq_lower]
    exact fun h => Fin.succAbove_ne _ _ (hv.injective h)
  · rw [anticlockwise_turnover, anticlockwise_turnover, ← Sym2.mem_iff]
    show u ∈ sidePair (bookTable w k i) m
    rw [e, Sym2.mem_iff]
    cases b
    exacts [Or.inl rfl, Or.inr rfl]

end Stages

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
  (ρ : PathDegree M G) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)

/-- The labels allowed at the new diagonal of a flip: those of its degree, run backwards. -/
def diagColours (k : Fin (bookFlips w).length) : Finset I :=
  col (colourDeg ρ (((bookLayering w).withHeights hh).system P.isBookMap_bookMap)
    (((bookLayering w).withHeights hh).diagCentre P.isBookMap_bookMap k))

/-- The labels allowed at the new diagonal in the triangles after the flip. -/
theorem sideColours_upperDiag (k : Fin (bookFlips w).length) {b : Bool} {m : Fin 3}
    (hm : s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    P.sideColours hh ρ col β (k + 1) ((bookFlips w)[k.val].pair b) m =
      P.diagColours hh ρ col k := by
  set L := (bookLayering w).withHeights hh
  have e : L.sideMiddle P.isBookMap_bookMap (k + 1) ((bookFlips w)[k.val].pair b) m =
      L.diagCentre P.isBookMap_bookMap k := L.sideMiddle_upperDiag P.isBookMap_bookMap k hm
  rw [sideColours, e]
  exact fixColours_of_notMem _ _ fun z hz =>
    L.diagCentre_notMem P.isBookMap_bookMap k ⟨(boundMiddle w (classEdge w z), 0),
      ⟨boundMiddle_notMem w _, mem_univ _⟩, (P.bookMap_zero _).trans hz⟩

/-- **A side after a flip** is the new diagonal or has the ends and the labels of a side before
the flip. -/
theorem exists_side_before (k : Fin (bookFlips w).length) (i : Fin (4 * (n + 1))) (m : Fin 3) :
    (∃ b, (bookFlips w)[k.val].pair b = i ∧
      s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) ∨
    ∃ i' m', sidePair (bookTable w k i') m' = sidePair (bookTable w (k + 1) i) m ∧
      P.sideColours hh ρ col β (k + 1) i m = P.sideColours hh ρ col β k i' m' ∧
      ∀ (σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) (e : Fin 4 → Fin 4 → I) (j : I) (z z' : I₀),
        (∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
          faceSides e (lowerFace (bookFlips w)[k.val].order b)) →
        (update (update σ ((bookFlips w)[k.val].pair false)
            (faceSides ((bookFlips w)[k.val].newLabels e j)
              (upperFace (bookFlips w)[k.val].order false), z))
          ((bookFlips w)[k.val].pair true)
            (faceSides ((bookFlips w)[k.val].newLabels e j)
              (upperFace (bookFlips w)[k.val].order true), z') i).1 m = (σ i').1 m' := by
  set f := (bookFlips w)[k.val] with hf
  set L := (bookLayering w).withHeights hh
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    set a₀ := (upperFace f.order b).succAbove (m.succAbove 0)
    set a₁ := (upperFace f.order b).succAbove (m.succAbove 1)
    by_cases hd : s(a₀, a₁) = s(f.order 0, f.order 2)
    · exact .inl ⟨b, rfl, hd⟩
    obtain ⟨c, m', h₀, h₁⟩ := f.exists_lower_side (Fin.strictMono_succAbove _
      (Fin.strictMono_succAbove m Fin.zero_lt_one)) hd
    refine .inr ⟨f.pair c, m', ?_, ?_, fun σ e j z z' hlow => ?_⟩
    · rw [bookTable_succ, Flip.apply_pair hv.pair_ne, hv.eq_lower]
      exact congrArg₂ (fun p q => s(f.vertex p, f.vertex q)) h₀ h₁
    · have e : L.sideMiddle P.isBookMap_bookMap (k + 1) (f.pair b) m =
          L.sideMiddle P.isBookMap_bookMap k (f.pair c) m' :=
        (L.sideMiddle_upperFace P.isBookMap_bookMap k b m).trans
          (Eq.trans (congrArg₂ (fun p q => L.cellMap P.isBookMap_bookMap k (edgeMiddle p q))
            h₀.symm h₁.symm) (L.sideMiddle_lowerFace P.isBookMap_bookMap k c m').symm)
      rw [sideColours, sideColours, e]
    · rw [hlow c]
      show _ = e _ _
      rw [h₀, h₁]
      cases b <;> simp only [ne_eq, hv.pair_ne, not_false_eq_true, update_of_ne, update_self] <;>
        exact if_neg hd
  · rw [not_exists] at hi
    refine .inr ⟨i, m, ?_, ?_, fun σ e j z z' _ => ?_⟩
    · rw [bookTable_succ, Flip.apply_of_ne _ _ hi]
    · have e : L.sideMiddle P.isBookMap_bookMap (k + 1) i m =
          L.sideMiddle P.isBookMap_bookMap k i m :=
        congrFun (L.sideMiddle_keeps P.isBookMap_bookMap k hi) m
      rw [sideColours, sideColours, e]
    · rw [update_of_ne (Ne.symm (hi true)), update_of_ne (Ne.symm (hi false))]

/-- **New colours at a flip of a colouring of a stage are a colouring of the next stage.** -/
theorem update_mem_bookColourings (k : Fin (bookFlips w).length)
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ P.bookColourings hh ρ col st β k)
    (e : Fin 4 → Fin 4 → I) (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    {j : I} (hj : j ∈ P.diagColours hh ρ col k) {i l : I₀}
    (hi : i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order false)))
    (hl : l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order true))) :
    update (update σ ((bookFlips w)[k.val].pair false)
        (faceSides ((bookFlips w)[k.val].newLabels e j)
          (upperFace (bookFlips w)[k.val].order false), i))
      ((bookFlips w)[k.val].pair true)
        (faceSides ((bookFlips w)[k.val].newLabels e j)
          (upperFace (bookFlips w)[k.val].order true), l) ∈
      P.bookColourings hh ρ col st β (k + 1) := by
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨hσ₁, hσ₂⟩ := (P.mem_bookColourings hh ρ col st β).1 hσ
  simp only [P.mem_stageColours hh ρ col st β] at hσ₁
  set σ' := update (update σ (f.pair false) (faceSides (f.newLabels e j)
    (upperFace f.order false), i)) (f.pair true) (faceSides (f.newLabels e j)
    (upperFace f.order true), l) with hσ'
  have hp : ∀ b, σ' (f.pair b) =
      (faceSides (f.newLabels e j) (upperFace f.order b), bif b then l else i) := by
    intro b
    cases b <;> simp [hσ', hv.pair_ne]
  have hdiag : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
      (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) →
      (σ' (f.pair b)).1 m = j := fun h => by rw [hp]; exact if_pos h
  refine (P.mem_bookColourings hh ρ col st β).2
    ⟨fun c => (P.mem_stageColours hh ρ col st β).2 ⟨fun m => ?_, ?_⟩, fun c c' m m' he hne => ?_⟩
  · rcases P.exists_side_before (I₀ := I₀) hh ρ col β k c m with ⟨b, rfl, hd⟩ | ⟨c', m', -, hc, hv'⟩
    · rw [P.sideColours_upperDiag hh ρ col β k hd, hdiag hd]
      exact hj
    · rw [hc, hv' σ e j i l hlow]
      exact (hσ₁ c').1 m'
  · by_cases hc : ∃ b, f.pair b = c
    · obtain ⟨b, rfl⟩ := hc
      rw [hp]
      cases b
      exacts [hi, hl]
    · rw [not_exists] at hc
      rw [hσ', update_of_ne (Ne.symm (hc true)), update_of_ne (Ne.symm (hc false))]
      exact (hσ₁ c).2
  · have hend : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
        (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) →
        sidePair (bookTable w (k + 1) (f.pair b)) m =
          s(f.vertex (f.order 0), f.vertex (f.order 2)) := fun h => by
      rw [bookTable_succ, Flip.apply_pair hv.pair_ne]
      exact congrArg (Sym2.map f.vertex) h
    rcases P.exists_side_before (I₀ := I₀) hh ρ col β k c m with
      ⟨b, rfl, hd⟩ | ⟨d, r, hdr, -, hv₁⟩ <;>
      rcases P.exists_side_before (I₀ := I₀) hh ρ col β k c' m' with
        ⟨b', rfl, hd'⟩ | ⟨d', r', hdr', -, hv₂⟩
    · rw [hdiag hd, hdiag hd']
    · exact absurd (hdr'.trans (he.symm.trans (hend hd)))
        (sidePair_ne_upperDiag w k d' r' fun x hx => hne x (he.trans (hdr'.symm.trans hx)))
    · exact absurd (hdr.trans (he.trans (hend hd')))
        (sidePair_ne_upperDiag w k d r fun x hx => hne x (hdr.symm.trans hx))
    · rw [hv₁ σ e j i l hlow, hv₂ σ e j i l hlow]
      exact hσ₂ d d' r r' (hdr.trans (he.trans hdr'.symm)) fun x hx => hne x (hdr.symm.trans hx)

/-- **The step of a flip of the book**: from a colouring of the stage before it, the sum over a
label of its new diagonal and the states of its two new triangles. -/
theorem sum_bookStep_smul {Q : Type*} [AddCommMonoid Q] [Module K Q]
    (k : Fin (bookFlips w).length) {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hσ : σ ∈ P.bookColourings hh ρ col st β k) (e : Fin 4 → Fin 4 → I)
    (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q) :
    ∑ σ' ∈ P.bookColourings hh ρ col st β (k + 1), bookStep hh gp gn dim k σ σ' • Φ σ' =
      ∑ j ∈ P.diagColours hh ρ col k, dim j •
        ∑ i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order false)),
        ∑ l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order true)),
          let σ' := update (update σ ((bookFlips w)[k.val].pair false)
              (faceSides ((bookFlips w)[k.val].newLabels e j)
                (upperFace (bookFlips w)[k.val].order false), i))
            ((bookFlips w)[k.val].pair true)
              (faceSides ((bookFlips w)[k.val].newLabels e j)
                (upperFace (bookFlips w)[k.val].order true), l)
          (bookFlips w)[k.val].edgeWeight gp gn ((bookFlips w)[k.val].newLabels e j)
            ((bookFlips w)[k.val].colours (Prod.snd ∘ σ) (Prod.snd ∘ σ')) • Φ σ' := by
  classical
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  have hstep : ∀ σ', bookStep hh gp gn dim k σ σ' = f.step gp gn dim σ σ' := fun σ' =>
    (dif_pos k.isLt).trans
      (f.transfer_eq_step gp gn dim ((bookLayering w).withHeights hh) k rfl rfl rfl σ σ')
  simp only [hstep]
  refine f.sum_step_smul gp gn dim hv.pair_ne (P.diagColours hh ρ col k)
    (fun z => st (z 0) (z 1) (z 2)) e hlow
    (fun j hj i hi l hl => P.update_mem_bookColourings hh ρ col st β k hσ e hlow hj hi hl)
    (fun σ' hσ' j hside => ?_) Φ
  have h := fun c => (P.mem_stageColours hh ρ col st β).1
    (((P.mem_bookColourings hh ρ col st β).1 hσ').1 c)
  obtain ⟨m, hm⟩ := f.exists_upper_diag false
  refine ⟨?_, fun b => (h _).2⟩
  rw [← P.sideColours_upperDiag hh ρ col β k hm,
    show j = (σ' (f.pair false)).1 m by rw [hside]; exact (if_pos hm).symm]
  exact (h _).1 m

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
