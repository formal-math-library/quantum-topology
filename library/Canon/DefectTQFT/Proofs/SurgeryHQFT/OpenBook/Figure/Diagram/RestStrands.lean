/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestTetra
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageWords

/-!
# The objects of the strands of the excursions at rest of an open book

In a labelled open book the strands at the stages of the excursions at rest have the objects of
the pictures of the excursions over the first row.  Away from the ways out they are the objects of
the row; a flip has the faces and the coupon of the tetrahedron of its kind; behind a corner its
two new triangles are the further objects of the excursions through this corner.

## Main definitions

* `DefectTQFT.BookPage.pictureStrands`: the strands of a page in the order of the picture.
* `DefectTQFT.BookPage.oneSlotStrand`: the strands of the objects of the pictures with one slot.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.restFactor`: colour and direction of a strand at
  a stage of the excursions at rest.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.blockList_pageLabels`: the row in the order of the picture.
* `Presentation.signedObj_restFactor_row`: the objects at the stages of the row.
* `Presentation.restFactor_pair`, `restFactor_keep`: the strands at a flip.
* `Presentation.signedObj_restFactor_left`, `signedObj_restFactor_right`: behind a corner.
* `Presentation.coupon_static`: the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Stages (Flip staticFlips staticWalks runs_staticWalks runs_staticFlips after rowTable)

variable {n : ℕ}

/-- The way out of a kind is a walk at rest. -/
theorem mem_staticWalks (s : RestKind n) : s.prep ++ [s.flip] ∈ staticWalks n := by
  cases s
  case cornerLeft | cornerRight =>
    match n with
    | 0 | 1 | _ + 2 => simp [staticWalks, RestKind.prep, RestKind.flip]
  all_goals simp [staticWalks, RestKind.prep, RestKind.flip]

/-- A flip at rest may be made after its preparation. -/
theorem valid_restKind (s : RestKind n) : s.flip.Valid (after (rowTable n) s.prep) := by
  obtain ⟨-, -, -, -, -, hv⟩ := (runs_staticWalks n _ (mem_staticWalks s)).exists_depth
  simpa using hv s.prep.length (by simp)

/-- **The tables at a flip at rest**: before it on its way out the preparation is made, after it
also the flip. -/
theorem after_take_restFlip {m : ℕ} {s : RestKind n} {back : Bool}
    (hm : (staticFlips n)[m]? = some (restFlip s back)) :
    after (rowTable n) ((staticFlips n).take (m + back.toNat)) = after (rowTable n) s.prep ∧
      after (rowTable n) ((staticFlips n).take (m + (!back).toNat)) =
        s.flip.apply (after (rowTable n) s.prep) := by
  obtain ⟨hj, hf⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨s', back', hf', hoff⟩ := exists_restStage hj
  obtain ⟨rfl, rfl⟩ := DefectTQFT.BookPage.restFlip_injective (hf.symm.trans hf')
  obtain ⟨-, -, -, -, -, hv⟩ := (runs_staticFlips n).1.exists_depth
  have hV := hv m hj
  rw [hf] at hV
  have hs := valid_restKind s
  have h₁ := Stages.Schedule.after_take_succ (T := rowTable n) hj
  rw [hf] at h₁
  cases back
  · have h₀ : after (rowTable n) ((staticFlips n).take m) = after (rowTable n) s.prep := by
      funext i
      by_cases hi : ∃ b, s.flip.pair b = i
      · obtain ⟨b, rfl⟩ := hi
        exact (hV.eq_lower b).trans (hs.eq_lower b).symm
      · rw [not_exists] at hi
        obtain ⟨x, rfl⟩ := (Stages.number n).surjective i
        exact hoff x hi
    exact ⟨h₀, h₁.trans (congrArg _ h₀)⟩
  · have h₀ : after (rowTable n) ((staticFlips n).take m) =
        s.flip.apply (after (rowTable n) s.prep) := by
      funext i
      by_cases hi : ∃ b, s.flip.pair b = i
      · obtain ⟨b, rfl⟩ := hi
        rw [Flip.apply_pair hs.pair_ne]
        exact (hV.eq_lower b).trans (Flip.lower_back s.flip b)
      · rw [not_exists] at hi
        obtain ⟨x, rfl⟩ := (Stages.number n).surjective i
        rw [Flip.apply_of_ne _ _ hi]
        exact hoff x hi
    refine ⟨h₁.trans ?_, h₀⟩
    rw [h₀]
    exact Flip.back_apply hs

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

namespace DefectTQFT.BookPage

open SurgeryHQFT (faceColour triangleColour triangleColour_congr)
open SurgeryHQFT.OpenBook.Stages (Index number rowClockwise fanList PageStrand isUpperIndex)
open SurgeryHQFT.OpenBook.Cell (RestKind)

/-- A list of a value at each place with one of each step between two behind it. -/
theorem flatMap_step {α : Type*} : ∀ {n : ℕ} (a : Fin (n + 1) → α) (b : Fin n → α),
    ((List.finRange (n + 1)).flatMap fun g =>
        a g :: if h : g.val < n then [b ⟨g, h⟩] else []) =
      a 0 :: (List.finRange n).flatMap fun k => [b k, a k.succ]
  | 0, _, _ => rfl
  | n + 1, a, b => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    conv_rhs => rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have := flatMap_step (a ∘ Fin.succ) (b ∘ Fin.succ)
    simp only [Function.comp_def] at this
    simpa [Nat.succ_lt_succ_iff, Fin.succ] using this

/-- The strands of a page at rest in the order of the picture: the bottom, the slots, the top. -/
def pictureStrands (n : ℕ) : List (PageStrand n) :=
  ((.inr (.inr false) : Index n) :: fanList n false).map (Sum.inl ∘ number n) ++
    ((List.finRange n).map Sum.inr ++
      (fanList n true ++ [(.inr (.inr true) : Index n)]).map (Sum.inl ∘ number n))

/-- The strands of the nine objects of a page with one slot and, at `9` and `10`, of the two
outputs of the left or, for `true`, the right corner. -/
def oneSlotStrand (right : Bool) : Fin 11 → PageStrand 1 :=
  ![.inl (number 1 (.inr (.inr false))), .inl (number 1 (.inr (.inl (0, false)))),
    .inl (number 1 (.inr (.inl (0, true)))), .inl (number 1 (.inl (0, true))), .inr 0,
    .inl (number 1 (.inl (0, false))), .inl (number 1 (.inr (.inl (1, false)))),
    .inl (number 1 (.inr (.inl (1, true)))), .inl (number 1 (.inr (.inr true))),
    .inl ((bif right then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip.pair false),
    .inl ((bif right then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip.pair true)]

/-- The two triangles at a corner are no other objects of a page with one slot. -/
theorem oneSlotStrand_ne (right : Bool) {i : Fin 11} (hi : i.val < 9)
    (h₀ : i ≠ bif right then 7 else 0) (h₁ : i ≠ bif right then 8 else 1) (b : Bool) :
    oneSlotStrand right i ≠
      .inl ((bif right then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip.pair b) := by
  fin_cases i <;> cases right <;> cases b <;>
    simp_all [oneSlotStrand, RestKind.flip, SurgeryHQFT.OpenBook.Stages.cornerLeft,
      SurgeryHQFT.OpenBook.Stages.cornerRight, SurgeryHQFT.OpenBook.Stages.quadFlip]

theorem map_oneSlotStrand (right : Bool) :
    BookRest.restPicture.map (oneSlotStrand right) = pictureStrands 1 := by
  cases right <;> rfl

variable {k : Type w''} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {c : ∀ g, (S.grading.component g).FullSubcategory}
  {d : ι → G} {n : ℕ} {lab : Fin n → ι} {D : Index n → Fin 3 → Fin 3 → G}

omit [PivotalCategoryB C] in
/-- A triangle with the degrees of a face has its colour. -/
theorem triangleLetter_face {g : Fin 4 → Fin 4 → G}
    (hg : ∀ a b e, a < b → b < e → g a e = g a b * g b e) {T : Tetra G}
    (hT : Tetra.ofDeg g = T)
    (f : T.g02 = T.g01 * T.g12) (f' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23)
    {E : Fin 3 → Fin 3 → G} (i : Fin 4)
    (hE : ∀ p l, E p l = g (i.succAbove p) (i.succAbove l))
    (ht : E 0 2 = E 0 1 * E 1 2) (cw : Bool) :
    triangleLetter S c E ht cw =
      (![face₀ S c T f', face₁ S c T f', face₂ S c T f f', face₃ S c T f] i, !cw) := by
  subst hT
  refine Prod.ext ((triangleColour_congr c (hE 0 1) (hE 1 2) (hE 0 2) ht
    (hg _ _ _ (Fin.strictMono_succAbove i (by decide))
      (Fin.strictMono_succAbove i (by decide)))).trans ?_) rfl
  fin_cases i <;> rfl

/-- **The tetrahedra of the flips at rest** have product degrees. -/
theorem IsEdgeDegree.restTetra_faces (h : IsEdgeDegree d lab D) (s : RestKind n) :
    let T := restTetra d lab D s
    T.g02 = T.g01 * T.g12 ∧ T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23 := by
  have hr := isRow_rowOf h
  cases s with
  | cornerLeft =>
    refine ⟨(mul_inv_cancel_left _ _).symm, hr.2.gap_eq, ?_⟩
    simp only [restTetra, leftTetra]
    rw [mul_assoc, ← hr.2.gap_eq, hr.1, inv_mul_cancel_left]
  | cornerRight =>
    obtain ⟨e₁, e₂⟩ := hr.2.last_eq
    refine ⟨(mul_inv_cancel_left _ _).symm, e₂, ?_⟩
    simp only [restTetra, rightTetra]
    rw [mul_assoc, ← e₂, e₁, inv_mul_cancel_left]
  | middle =>
    obtain ⟨-, e₁, e₂, -⟩ :
        IsRow d (rimOf D) (⟨[], (rowOf lab D).last⟩ : Row G ι) := hr
    refine ⟨e₁, ?_, e₂⟩
    simp only [restTetra, middleTetra]
    rw [e₁, e₂, mul_assoc]
  | lowRight | highLeft | sideLeft | lowLeft | sideRight | highRight =>
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ :
        IsRow d (rimOf D) ⟨[blockOf lab D 0], (rowOf lab D).last⟩ := hr
    have hb : (blockOf lab D 0).behindTop =
        (rowOf lab D).last⁻¹ * (rimOf D).gf * (rimOf D).ft := by
      rw [mul_assoc, ← e₆, e₅, inv_mul_cancel_left]
    all_goals refine ⟨?_, ?_, ?_⟩ <;>
      simp only [restTetra, lowRightTetra, highLeftTetra, sideLeftTetra, lowLeftTetra,
        sideRightTetra, highRightTetra, mul_one, mul_inv_cancel_left] <;>
      first
      | assumption
      | (rw [mul_assoc, ← e₁, e₀, inv_mul_cancel_left])
      | (rw [mul_assoc, ← e₂, e₃, inv_mul_cancel_left])
      | (rw [e₄]; group)
      | (rw [e₃, hb]; group)

variable {obj : ι → C} {hobj : ∀ a, S.grading.component 1 (obj a)}

/-- **The row in the order of the picture.** -/
theorem IsEdgeDegree.blockList_pageLabels (h : IsEdgeDegree d lab D)
    (hr : IsRow d (rimOf D) (rowOf lab D)) :
    blockList S (pageLabels S c d obj hobj (rimOf D) (rowOf lab D) hr) =
      (pictureStrands n).map (rowLabel S c hobj h) := by
  have hfan : ∀ b, fanList n b = (.inr (.inl (0, b)) : Index n) ::
      (List.finRange n).flatMap fun i => [.inl (i, b), .inr (.inl (i.succ, b))] := fun b =>
    flatMap_step (fun g => (.inr (.inl (g, b)) : Index n)) (fun i => .inl (i, b))
  rw [h.blockList_pageLabels_rowOf rfl rfl hr, pictureStrands, hfan false, hfan true]

/-- The first two objects of the row in the order of the picture. -/
theorem IsEdgeDegree.blockList_pageLabels_left (h : IsEdgeDegree d lab D)
    (hr : IsRow d (rimOf D) (rowOf lab D)) :
    blockList S (pageLabels S c d obj hobj (rimOf D) (rowOf lab D) hr) =
      (0, riseColour S c hr.1) :: (0, fallColour S c hr.2.gap_eq) ::
        ((pictureStrands n).drop 2).map (rowLabel S c hobj h) := by
  have e := h.blockList_pageLabels (S := S) (c := c) (hobj := hobj) hr
  rw [e, List.map_drop]
  rw [← e]
  rfl

/-- The last two objects of the row in the order of the picture. -/
theorem IsEdgeDegree.blockList_pageLabels_right (h : IsEdgeDegree d lab D)
    (hr : IsRow d (rimOf D) (rowOf lab D)) :
    blockList S (pageLabels S c d obj hobj (rimOf D) (rowOf lab D) hr) =
      ((pictureStrands n).dropLast.dropLast).map (rowLabel S c hobj h) ++
        [(2, riseColour S c hr.2.last_eq.1), (2, fallColour S c hr.2.last_eq.2)] := by
  rw [h.blockList_pageLabels hr]
  obtain ⟨Pre, hp⟩ : ∃ Pre, pictureStrands n = Pre ++
      [.inl (number n (.inr (.inl (Fin.last n, true)))), .inl (number n (.inr (.inr true)))] := by
    refine ⟨((.inr (.inr false) : Index n) :: fanList n false).map (Sum.inl ∘ number n) ++
      ((List.finRange n).map Sum.inr ++ ((List.finRange n).flatMap fun i =>
        [(.inr (.inl (i.castSucc, true)) : Index n), .inl (i, true)]).map
          (Sum.inl ∘ number n)), ?_⟩
    simp [pictureStrands, fanList, List.finRange_succ_last, List.flatMap_map]
  have hdrop : (pictureStrands n).dropLast.dropLast = Pre := by
    rw [hp]
    simp [List.dropLast_append_of_ne_nil]
  rw [hdrop, hp]
  simp only [List.map_append, List.map_cons, List.map_nil, rowLabel, pageBlock, rowObject,
    Equiv.symm_apply_apply, isUpperIndex, cond_true]
  rw [riseColour_eq_signedObj hr.2.last_eq.1 (h.trans (.inr (.inl (Fin.last n, true))))
      (b := rowClockwise (.inr (.inl (Fin.last n, true)) : Index n)) rfl (h.gap_mid _).symm
      h.getLastD_behindTop h.gap_last.symm,
    fallColour_eq_signedObj hr.2.last_eq.2 (h.trans (.inr (.inr true)))
      (b := rowClockwise (.inr (.inr true) : Index n)) rfl rfl rfl rfl]

/-- The nine objects of a page with one slot. -/
theorem IsEdgeDegree.rowObject_oneSlot {lab : Fin 1 → ι} {D : Index 1 → Fin 3 → Fin 3 → G}
    (h : IsEdgeDegree d lab D) (hr : IsRow d (rimOf D) ⟨[blockOf lab D 0], (rowOf lab D).last⟩)
    (right : Bool) (p q : (S.grading.component 1).FullSubcategory) {i : Fin 11} (hi : i.val < 9) :
    rowObject S c hobj h (oneSlotStrand right i) = restColour S c obj hobj hr p q i := by
  have e := h.pageLabels_rowOf (S := S) (c := c) (hobj := hobj) rfl rfl hr
  have e' := congrArg (fun l => l[i.val]?) e
  fin_cases i
  all_goals first
    | exact (congrArg Prod.snd (Option.some.inj e')).symm
    | simp at hi

end DefectTQFT.BookPage

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)
open Cell (RestKind restFlip)

attribute [local instance] TensorCat.Grading.componentRigid

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {o : Manifold.Orientation J M} {g : C(M, X)}
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

section Book

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  (P : Presentation φ w t d o g) {Cs : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (sl : Fin n → (S.grading.component 1).FullSubcategory × Bool)

variable (ρ) in
/-- **The colour and direction of a strand after `m` flips at rest**, the slits with the factors
`sl`. -/
def restFactor (m : ℕ) : PageStrand n → (S.grading.component 1).FullSubcategory × Bool
  | .inl x => (((bookLayering w).withHeights hh).colour
      ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
        fun h => h).obj m x,
      !(after (rowTable n) ((staticFlips n).take m) x).2)
  | .inr i => sl i

variable (ρ) in
/-- The tetrahedron of a kind of flip at rest over the first row. -/
abbrev restTetraRow (s : RestKind n) : Tetra G :=
  restTetra d (Component.mk w) (P.rowEdge hh ρ) s

omit [TopologicalSpace X] in
theorem staticFlip_lt {m : ℕ} {f : Flip (Model.Vertex n) (4 * (n + 1))}
    (hm : (staticFlips n)[m]? = some f) : m < (bookFlips w).length :=
  (List.getElem?_eq_some_iff.1 hm).1.trans_le length_staticFlips_le

theorem getElem_staticFlip {m : ℕ} {f : Flip (Model.Vertex n) (4 * (n + 1))}
    (hm : (staticFlips n)[m]? = some f) : (bookFlips w)[m]'(staticFlip_lt hm) = f := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  exact List.getElem_append_left hj

/-- The table of the book after flips at rest. -/
theorem after_take_static {i : ℕ} (hi : i ≤ (staticFlips n).length) :
    after (rowTable n) ((bookFlips w).take i) = after (rowTable n) ((staticFlips n).take i) := by
  rw [bookFlips, List.take_append_of_le_length hi]

variable {s : RestKind n} {back : Bool} {m : ℕ}
  (hm : (staticFlips n)[m]? = some (restFlip s back))

include hm

theorem add_toNat_le (b : Bool) : m + b.toNat ≤ (bookFlips w).length := by
  have := staticFlip_lt (w := w) hm
  have := b.toNat_le
  omega

/-- **The degrees at a flip at rest.** -/
theorem exists_stage_restFlip :
    ∃ D' D'', Follows s.prep (P.bookDegree hh ρ 0) D' ∧
      IsFlipDegree s.flip D' D'' (P.flipDegree hh ρ ⟨m, staticFlip_lt hm⟩) ∧
      P.bookDegree hh ρ (m + back.toNat) = D' ∧
      P.bookDegree hh ρ (m + (!back).toNat) = D'' := by
  let T : ℕ → Fin 4 → Fin 4 → G := fun i =>
    if hi : i < (bookFlips w).length then P.flipDegree hh ρ ⟨i, hi⟩ else fun _ _ => 1
  obtain ⟨D', D'', hF, hf, h₀, h₁⟩ := exists_follows_staticFlips
    (D := fun i => P.bookDegree hh ρ i) (T := T) (fun i f hi => by
      simp only [T, dif_pos (staticFlip_lt (w := w) hi)]
      have := P.isFlipDegree_bookDegree hh ρ ⟨i, staticFlip_lt hi⟩
      rwa [getElem_staticFlip hi] at this) hm
  simp only [T, dif_pos (staticFlip_lt (w := w) hm)] at hf
  refine ⟨D', D'', hF, hf, ?_⟩
  cases back
  exacts [⟨h₀, h₁⟩, ⟨h₁, h₀⟩]

omit hm

variable (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
  e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
    ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)

include hfix

/-- The factor of a triangle is the letter of the triangle of its degrees. -/
theorem restFactor_inl {i : ℕ} (hi : i ≤ (bookFlips w).length) (x : Fin (4 * (n + 1))) :
    P.restFactor hh ρ hB he S c sl i (.inl x) =
      triangleLetter S c (P.bookDegree hh ρ i x)
        (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
          hi x 0 1 2)
        (after (rowTable n) ((staticFlips n).take i) x).2 :=
  Prod.ext (P.colour_labelling hh ρ hB c (NeutralBraiding.ofCrossed S) (fun h => h) e he hfix
    hi x) rfl

include hm in
/-- **Off its pair a flip keeps the factors.** -/
theorem restFactor_keep {y : PageStrand n} (hy : ∀ b, y ≠ .inl (s.flip.pair b)) :
    P.restFactor hh ρ hB he S c sl (m + 1) y = P.restFactor hh ρ hB he S c sl m y := by
  rcases y with i | i
  swap
  · rfl
  have hi : ∀ b, s.flip.pair b ≠ i := fun b h => hy b (h ▸ rfl)
  have hp : ∀ b, (restFlip s back).pair b ≠ i := by cases back <;> exact hi
  have hlt := staticFlip_lt (w := w) hm
  rw [P.restFactor_inl hh hB he S c sl hfix hlt, P.restFactor_inl hh hB he S c sl hfix hlt.le]
  refine triangleLetter_congr (fun p l _ => ?_) _ _ ?_
  · rw [(P.isFlipDegree_bookDegree hh ρ ⟨m, hlt⟩).keep i
      (by rw [getElem_staticFlip hm]; exact hp)]
  · obtain ⟨hj, hf⟩ := List.getElem?_eq_some_iff.1 hm
    rw [Schedule.after_take_succ hj, hf, Flip.apply_of_ne _ _ hp]

omit hfix in
/-- **The excursions at rest join the first letter** with equal factors. -/
theorem strandFactor_zero (hj : 0 < (bookWord w).length) (y : PageStrand n) :
    P.strandFactor hh ρ hB he S c hj sl 0 y =
      P.restFactor hh ρ hB he S c sl (staticFlips n).length y := by
  rcases y with z | z
  · simp [strandFactor, restFactor, letterStart, wordIndex, (runs_staticFlips n).2]
    rfl
  · rfl

variable (hρ : P.IsRowLabelled ρ t d)

include hρ

omit hfix in
/-- The degrees of the first stage are those of the first row. -/
theorem isEdgeDegree_rowEdge : IsEdgeDegree d (Component.mk w) (P.rowEdge hh ρ) := by
  simpa [P.stageEdge_zero hh ρ, (stageLab_ends w).1] using
    P.isEdgeDegree_stageEdge hh hρ (Nat.zero_le (bookWord w).length)

include hm in
/-- **A flip at rest takes the lower faces of its tetrahedron to the upper ones.** -/
theorem restFactor_pair {T : Tetra G} (hT₀ : P.restTetraRow hh ρ s = T)
    (f : T.g02 = T.g01 * T.g12) (f' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) (b : Bool) :
    let F := ![face₀ S c T f', face₁ S c T f', face₂ S c T f f', face₃ S c T f]
    P.restFactor hh ρ hB he S c sl (m + back.toNat) (.inl (s.flip.pair b)) =
        (F (lowerFace s.flip.order b), !(s.flip.lower b).2) ∧
      P.restFactor hh ρ hB he S c sl (m + (!back).toNat) (.inl (s.flip.pair b)) =
        (F (upperFace s.flip.order b), !(s.flip.upper b).2) := by
  obtain ⟨D', D'', hF, hf, h₀, h₁⟩ := P.exists_stage_restFlip hh hm (ρ := ρ)
  obtain ⟨t₀, t₁⟩ := Cell.after_take_restFlip hm
  have hT := (ofDeg_restTetra (P.isEdgeDegree_rowEdge hh hρ) s hF hf).trans hT₀
  have hs := Cell.valid_restKind s
  refine ⟨?_, ?_⟩
  · rw [P.restFactor_inl hh hB he S c sl hfix (add_toNat_le hm back), t₀, hs.eq_lower b]
    exact triangleLetter_face (fun a b e _ _ => hf.trans a b e) hT f f' _
      (fun p l => by rw [h₀]; exact hf.lower b p l) _ _
  · rw [P.restFactor_inl hh hB he S c sl hfix (add_toNat_le hm (!back)), t₁,
      Flip.apply_pair hs.pair_ne]
    exact triangleLetter_face (fun a b e _ _ => hf.trans a b e) hT f f' _
      (fun p l => by rw [h₁]; exact hf.upper b p l) _ _

/-- **Behind a prepared corner its pair has the upper faces of its tetrahedron.** -/
theorem restFactor_prep (hm : (staticFlips n)[m]? = some (restFlip s back)) {s₀ : RestKind n}
    (hp : s.prep = [s₀.flip]) (hp₀ : s₀.prep = []) {T : Tetra G}
    (hT₀ : P.restTetraRow hh ρ s₀ = T) (f : T.g02 = T.g01 * T.g12)
    (f' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) (b : Bool) :
    P.restFactor hh ρ hB he S c sl (m + back.toNat) (.inl (s₀.flip.pair b)) =
      (![face₀ S c T f', face₁ S c T f', face₂ S c T f f', face₃ S c T f]
        (upperFace s₀.flip.order b), !(s₀.flip.upper b).2) := by
  obtain ⟨D', D'', hF, hf, h₀, -⟩ := P.exists_stage_restFlip hh hm (ρ := ρ)
  rw [hp] at hF
  obtain ⟨D₁, T₁, hg, hD⟩ := hF
  subst hD
  have hT :=
    (ofDeg_restTetra (P.isEdgeDegree_rowEdge hh hρ) s₀ (by rw [hp₀]; rfl) hg).trans hT₀
  rw [P.restFactor_inl hh hB he S c sl hfix (add_toNat_le hm back),
    (Cell.after_take_restFlip hm).1, hp, after_cons, after_nil,
    Flip.apply_pair (Cell.valid_restKind s₀).pair_ne]
  exact triangleLetter_face (fun a b e _ _ => hg.trans a b e) hT f f' _
    (fun p l => by rw [h₀]; exact hg.upper b p l) _ _

variable {obj : Component w → C} {hobj : ∀ a, S.grading.component 1 (obj a)}
  (hsl : ∀ i, signedObj (sl i) = ⟨obj (Component.mk w i), hobj _⟩)

include hsl

/-- Where a triangle has the degrees and the direction of the row it has its object. -/
theorem signedObj_restFactor {i : ℕ} (hi : i ≤ (bookFlips w).length) (y : PageStrand n)
    (hD : ∀ z, y = .inl z → P.bookDegree hh ρ i z = P.bookDegree hh ρ 0 z)
    (htab : ∀ z, y = .inl z →
      after (rowTable n) ((staticFlips n).take i) z = rowTable n z) :
    signedObj (P.restFactor hh ρ hB he S c sl i y) =
      rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y := by
  rcases y with z | z
  · rw [P.restFactor_inl hh hB he S c sl hfix hi, rowObject]
    refine congrArg signedObj (triangleLetter_congr (fun p l _ => ?_) _ _ ?_)
    · rw [hD z rfl, rowEdge, Equiv.apply_symm_apply]
    · rw [htab z rfl]
      rfl
  · exact hsl z

/-- **The ends of the excursions at rest** have the objects of the row. -/
theorem signedObj_restFactor_ends (y : PageStrand n) :
    signedObj (P.restFactor hh ρ hB he S c sl 0 y) =
        rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y ∧
      signedObj (P.restFactor hh ρ hB he S c sl (staticFlips n).length y) =
        rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y :=
  ⟨P.signedObj_restFactor hh hB he S c sl hfix hρ hsl (Nat.zero_le _) y (fun _ _ => rfl)
      fun _ _ => rfl,
    P.signedObj_restFactor hh hB he S c sl hfix hρ hsl length_staticFlips_le y
      (fun z _ => by rw [P.bookDegree_staticFlips hh ρ])
      fun z _ => by rw [List.take_length, (runs_staticFlips n).2]⟩

/-- **Before a flip that needs no preparation** the strands have the objects of the row. -/
theorem signedObj_restFactor_row (hm : (staticFlips n)[m]? = some (restFlip s back))
    (hp : s.prep = []) (y : PageStrand n) :
    signedObj (P.restFactor hh ρ hB he S c sl (m + back.toNat) y) =
      rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y := by
  obtain ⟨D', D'', hF, -, h₀, -⟩ := P.exists_stage_restFlip hh hm (ρ := ρ)
  rw [hp] at hF
  refine P.signedObj_restFactor hh hB he S c sl hfix hρ hsl (add_toNat_le hm back) y
    (fun z _ => ?_) fun z _ => ?_
  · rw [h₀, show D' = _ from hF]
  · rw [(Cell.after_take_restFlip hm).1, hp, after_nil]

omit hfix hsl in
/-- **The rows of the excursions at rest**: where all strands have the objects of the row their
factors in the order of the picture are those of its labels. -/
theorem map_restFactor_row {i : ℕ}
    (hi : ∀ y, signedObj (P.restFactor hh ρ hB he S c sl i y) =
      rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y) :
    ((pictureStrands n).map (P.restFactor hh ρ hB he S c sl i)).map signedObj =
      (blockList S (pageLabels S c d obj hobj (rimOf (P.rowEdge hh ρ))
        (rowOf (Component.mk w) (P.rowEdge hh ρ))
        (isRow_rowOf (P.isEdgeDegree_rowEdge hh hρ)))).map (BookPage.labelObj S) := by
  rw [(P.isEdgeDegree_rowEdge hh hρ).blockList_pageLabels]
  simp only [List.map_map]
  exact List.map_congr_left fun y _ => hi y

/-- **Behind a prepared corner** the other strands have the objects of the row. -/
theorem signedObj_restFactor_prep (hm : (staticFlips n)[m]? = some (restFlip s back))
    {s₀ : RestKind n} (hp : s.prep = [s₀.flip]) {y : PageStrand n}
    (hy : ∀ b, y ≠ .inl (s₀.flip.pair b)) :
    signedObj (P.restFactor hh ρ hB he S c sl (m + back.toNat) y) =
      rowObject S c hobj (P.isEdgeDegree_rowEdge hh hρ) y := by
  obtain ⟨D', D'', hF, -, h₀, -⟩ := P.exists_stage_restFlip hh hm (ρ := ρ)
  rw [hp] at hF
  obtain ⟨D₁, T₁, hg, hD⟩ := hF
  subst hD
  refine P.signedObj_restFactor hh hB he S c sl hfix hρ hsl (add_toNat_le hm back) y
    (fun z hz => ?_) fun z hz => ?_
  · rw [h₀, hg.keep z fun b h => hy b (by rw [hz, h])]
  · rw [(Cell.after_take_restFlip hm).1, hp, after_cons, after_nil,
      Flip.apply_of_ne _ _ fun b h => hy b (by rw [hz, h])]

omit hsl

/-! ### The coupons -/

include hm in
/-- **The flips at rest** have the faces and the coupons of the tetrahedra of their kinds. -/
theorem coupon_static {T : Tetra G} (hT₀ : P.restTetraRow hh ρ s = T)
    (f : T.g02 = T.g01 * T.g12) (f' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) :
    let D := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨m, staticFlip_lt hm⟩
    (∀ i, D.obj (flip, i) =
        ![face₀ S c T f', face₁ S c T f', face₂ S c T f f', face₃ S c T f] i) ∧
      ((restFlip s back).positive = true → Arrow.mk (D.coupon flip) =
        Arrow.mk (positiveHom S c T f f')) ∧
      ((restFlip s back).positive = false → Arrow.mk (D.coupon flip) =
        Arrow.mk (negativeHom S c T f f')) := by
  intro D flip
  obtain ⟨D', D'', hF, hfl, -, -⟩ := P.exists_stage_restFlip hh hm (ρ := ρ)
  have hT : Tetra.ofDeg ((ρ.labelling ((P.system hh hB).map e he)).deg flip) = T :=
    (congrArg Tetra.ofDeg (P.labelling_deg hh hB he hfix flip)).trans
      ((ofDeg_restTetra (P.isEdgeDegree_rowEdge hh hρ) s hF hfl).trans hT₀)
  obtain ⟨hf, hp, hn⟩ := faceColour_tetra (S := S) (c := c) _
    ((ρ.labelling ((P.system hh hB).map e he)).trans flip) hT f f'
  have hpos : ((P.system hh hB).map e he).positive flip = (restFlip s back).positive :=
    congrArg Flip.positive (getElem_staticFlip hm)
  refine ⟨hf, fun h₁ => ?_, fun h₁ => ?_⟩
  · exact (congrArg (fun b => Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b)) (hpos.trans h₁)).trans hp
  · exact (congrArg (fun b => Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b)) (hpos.trans h₁)).trans hn

end Book

section OneSlot

variable {w : List (Fin (1 - 1) × Bool)} {t : Fin 1 → G} {d : Component w → G}
  (P : Presentation φ w t d o g) {Cs : Fin (bookLayering w).flips → Set (page 1)}
  {h : ℕ → page 1 → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (sl : Fin 1 → (S.grading.component 1).FullSubcategory × Bool)
  (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
    e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
      ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
  (hρ : P.IsRowLabelled ρ t d) {obj : Component w → C}
  {hobj : ∀ a, S.grading.component 1 (obj a)}
  (hsl : ∀ i, signedObj (sl i) = ⟨obj (Component.mk w i), hobj _⟩)
  {s : RestKind 1} {back : Bool} {m : ℕ}
  (hm : (staticFlips 1)[m]? = some (restFlip s back))
  (hr : IsRow d (rimOf (P.rowEdge hh ρ))
    ⟨[blockOf (Component.mk w) (P.rowEdge hh ρ) 0],
      (rowOf (Component.mk w) (P.rowEdge hh ρ)).last⟩)

include hfix hρ hsl hm

/-- **Behind the left corner** the strands have the objects of the excursions through it. -/
theorem signedObj_restFactor_left (hp : s.prep = [(RestKind.cornerLeft 1).flip]) {i : Fin 11}
    (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    signedObj (P.restFactor hh ρ hB he S c sl (m + back.toNat) (oneSlotStrand false i)) =
      leftColour S c obj hobj hr i := by
  have hd := P.isEdgeDegree_rowEdge hh hρ
  obtain ⟨f, f'⟩ := hd.restTetra_faces (.cornerLeft 1)
  by_cases hi : i.val < 9
  · rw [P.signedObj_restFactor_prep hh hB he S c sl hfix hρ hsl hm hp
      (oneSlotStrand_ne false hi h₀ h₁)]
    exact hd.rowObject_oneSlot hr false _ _ hi
  obtain ⟨b, rfl⟩ : ∃ b : Bool, i = bif b then 10 else 9 := by
    revert hi; revert i; decide +kernel
  cases b <;>
  exact (congrArg signedObj
    (P.restFactor_prep hh hB he S c sl hfix hρ hm hp rfl rfl f f' _)).trans rfl

/-- **Behind the right corner** the strands have the objects of the excursions through it. -/
theorem signedObj_restFactor_right (hp : s.prep = [(RestKind.cornerRight 1).flip]) {i : Fin 11}
    (h₇ : i ≠ 7) (h₈ : i ≠ 8) :
    signedObj (P.restFactor hh ρ hB he S c sl (m + back.toNat) (oneSlotStrand true i)) =
      rightColour S c obj hobj hr i := by
  have hd := P.isEdgeDegree_rowEdge hh hρ
  obtain ⟨f, f'⟩ := hd.restTetra_faces (.cornerRight 1)
  by_cases hi : i.val < 9
  · rw [P.signedObj_restFactor_prep hh hB he S c sl hfix hρ hsl hm hp
      (oneSlotStrand_ne true hi h₇ h₈)]
    exact hd.rowObject_oneSlot hr true _ _ hi
  obtain ⟨b, rfl⟩ : ∃ b : Bool, i = bif b then 10 else 9 := by
    revert hi; revert i; decide +kernel
  cases b <;>
  exact (congrArg signedObj
    (P.restFactor_prep hh hB he S c sl hfix hρ hm hp rfl rfl f f' _)).trans rfl

end OneSlot

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
