/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterSlab
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBook

/-!
# The germs of the flips at rest on the screen of a book

The lowest row of the germ of a flip at rest is the row near the mean of the band below it.  In it
the two legs are neighbours between the strands of the stage on their left and on their right, so
these strands give the words of the germ.  Over the first row the coupon of the flip and the
labels of the stage are those of the excursions at rest.

## Main results

* `Cell.BookScene.rest_flip_words`: the words beside the germ of a flip at rest.
* `Presentation.isTetraCoupon_static`: its coupon.
* `Presentation.stageLabel_restFactor`: the labels of the stages at rest.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

namespace Cell

open _root_.DefectTQFT.SurgeryHQFT.BendTransfer (BendBlock blockPoints bendList)
open Stages (bookFlips staticFlips number PageStrand bookSchedule after rowTable)
open Coordinates (screenTime)

/-- The runs on the left or, for `right`, on the right of two legs in one band. -/
def besideBlocks (h : Fin 3) (right : Bool) : List BendBlock :=
  (List.finRange 3).flatMap fun k =>
    if k = h then [.run k right]
    else if xor right (decide (k < h)) then [.run k false, .run k true] else []

/-- Two legs in one band are neighbours between the runs beside them. -/
theorem bendList_const : ∀ (h : Fin 3) (first : Bool),
    let V := bendList (fun _ => h) first
    V[2 * h.val + 1]? = some (.leg first) ∧ V[2 * h.val + 1 + 1]? = some (.leg (!first)) ∧
      V.take (2 * h.val + 1) = besideBlocks h false ∧
      V.drop (2 * h.val + 1 + 2) = besideBlocks h true := by
  decide +kernel

/-- **The strands beside the legs** are those of the runs beside them. -/
theorem sideStrands_eq {n : ℕ} (s : RestKind n) (right : Bool) :
    sideStrands s right = ((besideBlocks (levelBand s.home) right).flatMap fun y =>
      match y with
      | .run k r => restRun s k r
      | .leg _ => []).map (Sum.map (number n) id) := by
  rw [sideStrands, besideBlocks, List.flatMap_assoc]
  congr 1
  refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
  split_ifs <;> simp

/-- The leg of the first branch of the lowest row of the germ of a flip at rest. -/
theorem rest_bottom_leg {n : ℕ} (s : RestKind n) : ∀ back, ∃ p p' : Fin 4 × Fin 3,
    (restPlan s back).rowAt false 0 = [p, p'] ∧
      flipFace (restFlip s back).order (true, s.first (xor back true)) = p.1 := by
  cases s
  case cornerLeft =>
    intro back
    cases back
    · exact (by decide +kernel : ∃ p p' : Fin 4 × Fin 3,
        (restPlan (RestKind.cornerLeft 0) false).rowAt false 0 = [p, p'] ∧
          flipFace (restFlip (RestKind.cornerLeft 0) false).order
            (true, (RestKind.cornerLeft 0).first (xor false true)) = p.1)
    · exact (by decide +kernel : ∃ p p' : Fin 4 × Fin 3,
        (restPlan (RestKind.cornerLeft 0) true).rowAt false 0 = [p, p'] ∧
          flipFace (restFlip (RestKind.cornerLeft 0) true).order
            (true, (RestKind.cornerLeft 0).first (xor true true)) = p.1)
  case cornerRight =>
    intro back
    cases back
    · exact (by decide +kernel : ∃ p p' : Fin 4 × Fin 3,
        (restPlan (RestKind.cornerRight 0) false).rowAt false 0 = [p, p'] ∧
          flipFace (restFlip (RestKind.cornerRight 0) false).order
            (true, (RestKind.cornerRight 0).first (xor false true)) = p.1)
    · exact (by decide +kernel : ∃ p p' : Fin 4 × Fin 3,
        (restPlan (RestKind.cornerRight 0) true).rowAt false 0 = [p, p'] ∧
          flipFace (restFlip (RestKind.cornerRight 0) true).order
            (true, (RestKind.cornerRight 0).first (xor true true)) = p.1)
  all_goals decide +kernel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {bs : BookShears w} {slack : ℝ} {M : BookChoices bs slack}

/-- **The words beside the germ of a flip at rest on the screen** from the branches of the row
near the mean below it: they have the objects of the strands of the stage beside the legs. -/
theorem BookScene.rest_flip_words (E : BookScene M) {A B : Boundary C} {D : Diagram A B}
    (Q : D.ShowsPieces E.curve) (col : ℕ → Fin (4 * (n + 1)) → C)
    (obj : Fin (bookFlips w).length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (slotCol : Fin n → C) (up : Fin n → Bool)
    (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
        (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
      D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)
    {k : Fin (bookFlips w).length} {s : RestKind n} {back : Bool}
    (hm : (staticFlips n)[k.1]? = some (restFlip s back)) {G : StagedGerm D}
    (hG : IsPlanned G (restPlan s back)) (hrib : ∀ m, (G.leg m).ribbon = Q.ribbon (.inl (k, m)))
    (htime : ∀ m t, t ∈ Icc (G.core m).start (G.core m).stop ∨
      t ∈ (G.leg m).time '' Icc G.start (G.stop m) →
        ∃ r ∈ Icc (0 : ℝ) 1, Q.time (.inl (k, m)) r = t)
    {β : Bool ⊕ RestSpectator s → D.Branch}
    (hleg : ∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (true, c))
      (β (.inl c)).ribbon = Q.ribbon p ∧
        ∀ r ∈ Icc (0 : ℝ) 1, (E.curve p r).2.2 = G.rowHeight false 0 →
          Q.time p r ∈ Icc (β (.inl c)).start (β (.inl c)).stop)
    (hside : ∀ x : RestSpectator s, ∃ lo hi, (β (.inr x)).Follows (stagePath (bookSchedule w)
      E.margin (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1
        (Sum.map (number n) id x.1)) lo hi)
    (h01 : G.rowHeight false 0 ∈ Icc (0 : ℝ) 1)
    (hwin : |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint (G.rowHeight false 0)) -
      (k.1 + 1 / 2)| ≤ 1 / 10)
    (hQ : D.IsRowOf (G.rowHeight false 0) (β ∘ (flatMap' (blockPoints (spectatorRun s))
      (bendList (fun _ => levelBand s.home) (s.first (xor back true)))).get)) :
    let Φ := fun y => signedObj (stageLabel w col slotCol up (k.1 + back.toNat) y)
    G.toGerm.leftWord.map signedObj = (sideStrands s false).map Φ ∧
      G.toGerm.rightWord.map signedObj = (sideStrands s true).map Φ := by
  intro Φ
  obtain ⟨p, p', hrow, hface⟩ := rest_bottom_leg s back
  obtain ⟨hx, hy, htake, hdrop⟩ := bendList_const (levelBand s.home) (s.first (xor back true))
  have hflip : (bookFlips w)[k.1] = restFlip s back := Presentation.getElem_staticFlip hm
  set c := s.first (xor back true)
  have hface' : flipFace (bookFlips w)[k.1].order (true, c) = p.1 := by rw [hflip]; exact hface
  obtain ⟨hl, hr⟩ := germ_words hG (hasRows_restPlan s back) hrow hx hy rfl rfl hQ
    (i := .inl c) (i' := .inl (!c)) (by rw [(hleg c).1, hface', hrib]) fun t ht hz => by
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Q.time (.inl (k, p.1)) u = t := by
        refine htime p.1 t ?_
        rcases G.mem_segBranch ht with ⟨-, h⟩ | ⟨r, hr, rfl⟩
        exacts [Or.inl h, Or.inr ⟨r, G.segment_subset p hr, rfl⟩]
      have h := (hleg c).2 u hu
      rw [hface'] at h
      rw [hrib, Q.strand_time _ hu] at hz
      exact h hz
  -- the label of a strand beside the legs
  have hlab : ∀ x : RestSpectator s,
      (D.colouring.ribbon (β (.inr x)).ribbon, (β (.inr x)).sign) =
        stageLabel w col slotCol up (k.1 + back.toNat) (Sum.map (number n) id x.1) := by
    intro x
    obtain ⟨lo, hi, hβ⟩ := hside x
    obtain ⟨i, hi'⟩ := List.mem_iff_get.1
      ((isRuns_rest s back).mem_points (fun _ => levelBand s.home) c (.inr x))
    obtain ⟨t, ht, e⟩ := (hQ.crosses i).1
    simp only [Function.comp_apply, hi'] at ht e
    have hz := (β (.inr x)).height_mem ht
    rw [e, hβ.bottom_eq, hβ.top_eq] at hz
    rw [E.bystander_label Q col obj hloCol hhiCol slotCol up hlabel k (fun b h => ?_) hβ hz h01
      hwin back]
    · cases back <;> rfl
    · rw [hflip, show (restFlip s back).pair b = s.flip.pair b by cases back <;> rfl] at h
      rcases hc : x.1 with z | z <;> rw [hc] at h <;> simp only [Sum.map_inl, Sum.map_inr] at h
      · exact x.2 b z hc (Sum.inl.inj h).symm
      · cases h
  -- the words of the runs
  have hruns : ∀ V : List BendBlock, (∀ j, BendBlock.leg j ∉ V) →
      (flatMap' (branchFactors β (blockPoints (spectatorRun s))) V).map signedObj =
        ((V.flatMap fun y => match y with
          | .run k r => restRun s k r
          | .leg _ => []).map (Sum.map (number n) id)).map Φ := fun V hV => by
    simp only [flatMap', List.map_flatMap, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun y hy => ?_)
    rcases y with ⟨q, r⟩ | j
    · simp only [blockPoints, List.map_map, ← map_val_spectatorRun]
      exact List.map_congr_left fun x _ => congrArg signedObj (hlab x)
    · exact absurd hy (hV j)
  have hne : ∀ h right j, BendBlock.leg j ∉ besideBlocks h right := by decide +kernel
  exact ⟨by rw [hl, htake, hruns _ (hne _ _), sideStrands_eq],
    by rw [hr, hdrop, hruns _ (hne _ _), sideStrands_eq]⟩

end Cell

namespace Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)
open Cell (RestKind restFlip)

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

variable {s : RestKind n} {back : Bool} {m : ℕ}
  (hm : (staticFlips n)[m]? = some (restFlip s back))

include hm

/-- **The coupon of a flip at rest on the screen** is that of the tetrahedron of its kind. -/
theorem isTetraCoupon_static
    (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
      e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
        ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
    (hρ : P.IsRowLabelled ρ t d) {A A' : Boundary (S.grading.component 1).FullSubcategory}
    {D : Diagram A A'} {G₀ : StagedGerm D} {c₀ : Fin D.graph.coupons} :
    let Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨m, staticFlip_lt hm⟩
    (if (bookFlips w)[flip.val].positive then
      Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 2 0 1 3
    else Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 1 3 2 0) →
    Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (Dd.coupon flip) →
    ∀ (f : (P.restTetraRow hh ρ s).g02 =
        (P.restTetraRow hh ρ s).g01 * (P.restTetraRow hh ρ s).g12)
      (f' : (P.restTetraRow hh ρ s).g03 =
          (P.restTetraRow hh ρ s).g02 * (P.restTetraRow hh ρ s).g23 ∧
        (P.restTetraRow hh ρ s).g13 =
          (P.restTetraRow hh ρ s).g12 * (P.restTetraRow hh ρ s).g23),
      IsTetraCoupon c (P.restTetraRow hh ρ s) f f' (restFlip s back).positive G₀ := by
  intro Dd flip hK harrow f f'
  obtain ⟨hf, hpos, hneg⟩ := P.coupon_static hh hB he S c hm hfix hρ rfl f f'
  rw [getElem_staticFlip hm, show (fun i => Dd.obj (flip, i)) = _ from funext hf] at hK
  refine ⟨c₀, ?_⟩
  cases hp : (restFlip s back).positive <;> simp only [hp, Bool.false_eq_true, if_false,
    if_true] at hK hpos hneg ⊢
  exacts [⟨hK, harrow.trans (hneg trivial)⟩, ⟨hK, harrow.trans (hpos trivial)⟩]

/-- **The labels of a stage at rest on the screen** are the factors of its strands. -/
theorem stageLabel_restFactor (Y : Component w → (S.grading.component 1).FullSubcategory) :
    Cell.stageLabel w
        (fun q i => ((bookLayering w).withHeights hh).colour
          ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
            fun h => h).obj q i)
        (fun i => Y (Component.mk w i)) (fun _ => false) (m + back.toNat) =
      P.restFactor hh ρ hB he S c (fun i => (Y (Component.mk w i), false)) (m + back.toNat) := by
  have hle : m + back.toNat ≤ (staticFlips n).length := by
    have := (List.getElem?_eq_some_iff.1 hm).1
    have := back.toNat_le
    omega
  funext y
  rcases y with i | i
  · exact Prod.ext rfl (by simp [restFactor, Cell.stageLabel, after_take_static hle])
  · rfl

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
