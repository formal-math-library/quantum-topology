/-
Surfaces that are cylinders on the labelled circles.
-/
import Canon.Bridge.Proofs.BarNatan.Twist
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Cylinders on the labelled circles commute with the twists

Two codes whose labelled pieces correspond, crossing by crossing and circle by circle, have the
same labelled circles in states that agree at the labelled crossings.  A surface of linked points
that is a cylinder on each of these circles, and has its handles on others, commutes with the
twists up to a sign that depends only on the codes and the labellings.

## Main definitions

* `Canon.LinkHomology.LabelledMatch`, `Canon.LinkHomology.StatesMatch`: the correspondence;
* `Canon.LinkHomology.matchSign`: the sign.

## Main results

* `Canon.LinkHomology.LabelledMatch.markedCircle_eq_iff`;
* `Canon.LinkHomology.LabelledMatch.commutesWithTwist_pointSurface`,
  `Canon.LinkHomology.LabelledMatch.commutesWithTwist_pointSurface_rev`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram
open _root_.BarNatan (colouredPieces)

variable {D D' : LinkDiagram} {δ : MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- The labelled pieces of two codes correspond by `e` on crossings, each slot keeping its number,
and by `f` on free circles. -/
structure LabelledMatch (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (δ' : MarkedPoint D'.toUnorientedDiagram → Bool)
    (e : Fin D.numCrossings → Fin D'.numCrossings)
    (f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram) : Prop where
  /-- Labelled points go to labelled points. -/
  label : ∀ p, δ p = true → δ' (mapPoint e f p) = true
  /-- All labelled points are met. -/
  cover : ∀ q, δ' q = true → ∃ p, δ p = true ∧ mapPoint e f p = q
  /-- Labelled crossings stay different. -/
  injective : ∀ c c', δ (.inl (c, 0)) = true → δ (.inl (c', 0)) = true → e c = e c' → c = c'
  /-- Labelled edges go to edges. -/
  edge : ∀ x : Fin D.numCrossings × Fin 4, δ (.inl x) = true →
    D'.edge (e x.1, x.2) = (e (D.edge x).1, (D.edge x).2)
  /-- Labelled free circles stay free. -/
  circle : ∀ k, δ (.inr k) = true → ∃ j, f k = .inr j
  /-- Labelled free circles stay different. -/
  circle_injective : ∀ k k', δ (.inr k) = true → δ (.inr k') = true → f k = f k' → k = k'

/-- Two states agree at the labelled crossings. -/
def StatesMatch (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (e : Fin D.numCrossings → Fin D'.numCrossings) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) : Prop :=
  ∀ c, δ (.inl (c, 0)) = true → (c ∈ B ↔ e c ∈ B')

/-- The labelled pieces of a code correspond to themselves. -/
theorem LabelledMatch.refl (δ : MarkedPoint D.toUnorientedDiagram → Bool) :
    LabelledMatch δ δ id Sum.inr where
  label p h := by rcases p with ⟨c, i⟩ | k <;> exact h
  cover q h := ⟨q, h, by rcases q with ⟨c, i⟩ | k <;> rfl⟩
  injective _ _ _ _ h := h
  edge _ _ := rfl
  circle k _ := ⟨k, rfl⟩
  circle_injective _ _ _ _ h := Sum.inr_injective h

/-- The smoothings at a labelled crossing agree in matching states. -/
theorem StatesMatch.smoothPartner_eq {e : Fin D.numCrossings → Fin D'.numCrossings}
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : StatesMatch δ e B B') (hδ : D.IsPieceLabelling δ) {x : Fin D.numCrossings × Fin 4}
    (hx : δ (.inl x) = true) :
    D'.smoothPartner B' (e x.1, x.2) =
      (e (D.smoothPartner B x).1, (D.smoothPartner B x).2) := by
  have hc := hB x.1 ((label_slot hδ x.1 x.2).symm.trans hx)
  simp only [UnorientedDiagram.smoothPartner]
  by_cases h : x.1 ∈ B
  · rw [if_pos h, if_pos (hc.1 h)]
  · rw [if_neg h, if_neg (mt hc.2 h)]

namespace LabelledMatch

variable {e : Fin D.numCrossings → Fin D'.numCrossings}
  {f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram}
  (M : LabelledMatch δ δ' e f) (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')

include M

/-- A labelled slot comes from a labelled slot. -/
theorem exists_slot (y : Fin D'.numCrossings × Fin 4) (h : δ' (.inl y) = true) :
    ∃ x : Fin D.numCrossings × Fin 4, δ (.inl x) = true ∧ (e x.1, x.2) = y := by
  obtain ⟨p, hp, hq⟩ := M.cover _ h
  rcases p with x | k
  · exact ⟨x, hp, Sum.inl_injective hq⟩
  · obtain ⟨j, hj⟩ := M.circle k hp
    exact nomatch hj.symm.trans hq

include hδ

/-- Different labelled slots go to different slots. -/
theorem slot_injective {x y : Fin D.numCrossings × Fin 4} (hx : δ (.inl x) = true)
    (hy : δ (.inl y) = true) (h : (e x.1, x.2) = (e y.1, y.2)) : x = y :=
  Prod.ext (M.injective _ _ ((label_slot hδ x.1 x.2).symm.trans hx)
    ((label_slot hδ y.1 y.2).symm.trans hy) (congrArg Prod.fst h))
    (congrArg Prod.snd h :)

/-- The slots of one labelled circle go to one circle. -/
theorem stateSetoid_map {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : StatesMatch δ e B B') {x y : Fin D.numCrossings × Fin 4}
    (h : D.toUnorientedDiagram.stateSetoid B x y) :
    δ (.inl x) = δ (.inl y) ∧ (δ (.inl x) = true →
      D'.toUnorientedDiagram.stateSetoid B' (e x.1, x.2) (e y.1, y.2)) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨(hδ.edge x).symm, fun hx => .rel _ _ (.inl (M.edge x hx))⟩
    · exact ⟨(label_slot hδ x.1 x.2).trans (label_slot hδ x.1 _).symm,
        fun hx => .rel _ _ (.inr (hB.smoothPartner_eq hδ hx))⟩
  | refl x => exact ⟨rfl, fun _ => .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => .symm _ _ (ih.2 (ih.1.trans hy))⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx => .trans _ _ _ (ih.2 hx) (ih'.2 (ih.1.symm.trans hx))⟩

include hδ'

/-- The slots of one labelled circle come from one circle. -/
theorem stateSetoid_comap {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : StatesMatch δ e B B') {x' y' : Fin D'.numCrossings × Fin 4}
    (h : D'.toUnorientedDiagram.stateSetoid B' x' y') :
    δ' (.inl x') = δ' (.inl y') ∧ ∀ x y, δ (.inl x) = true → δ (.inl y) = true →
      (e x.1, x.2) = x' → (e y.1, y.2) = y' → D.toUnorientedDiagram.stateSetoid B x y := by
  induction h with
  | rel x' y' h =>
    rcases h with rfl | rfl
    · refine ⟨(hδ'.edge x').symm, fun x y hx hy ex ey => ?_⟩
      have he : δ (.inl (D.edge x)) = true := (hδ.edge x).trans hx
      rw [← ex, M.edge x hx] at ey
      exact .rel _ _ (.inl (M.slot_injective hδ he hy ey.symm))
    · refine ⟨(label_slot hδ' x'.1 x'.2).trans (label_slot hδ' x'.1 _).symm,
        fun x y hx hy ex ey => ?_⟩
      have he : δ (.inl (D.smoothPartner B x)) = true :=
        ((label_slot hδ x.1 _).trans (label_slot hδ x.1 x.2).symm).trans hx
      rw [← ex] at ey
      exact .rel _ _ (.inr (M.slot_injective hδ he hy (ey.trans (hB.smoothPartner_eq hδ hx)).symm))
  | refl x' =>
    exact ⟨rfl, fun x y hx hy ex ey => M.slot_injective hδ hx hy (ex.trans ey.symm) ▸ .refl _⟩
  | symm x' y' _ ih =>
    exact ⟨ih.1.symm, fun x y hx hy ex ey => .symm _ _ (ih.2 y x hy hx ey ex)⟩
  | trans x' y' z' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun x z hx hz ex ez => ?_⟩
    have hy' : δ' (.inl y') = true :=
      ih.1.symm.trans (ex ▸ M.label (.inl x) hx)
    obtain ⟨y, hy, ey⟩ := M.exists_slot y' hy'
    exact .trans _ _ _ (ih.2 x y hx hy ex ey) (ih'.2 y z hy hz ey ez)

/-- **Labelled circles correspond** in states that agree at the labelled crossings. -/
theorem markedCircle_eq_iff {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (hB : StatesMatch δ e B B')
    {p q : MarkedPoint D.toUnorientedDiagram} (hp : δ p = true) (hq : δ q = true) :
    markedCircle (mapPoint e f p) B' = markedCircle (mapPoint e f q) B' ↔
      markedCircle p B = markedCircle q B := by
  rcases p with x | k <;> rcases q with y | l
  · refine (D'.toUnorientedDiagram.circleThrough_eq_iff B').trans
      (Iff.trans ?_ (D.toUnorientedDiagram.circleThrough_eq_iff B).symm)
    exact ⟨fun h => (M.stateSetoid_comap hδ hδ' hB h).2 x y hp hq rfl rfl,
      fun h => (M.stateSetoid_map hδ hB h).2 hp⟩
  · obtain ⟨j, hj⟩ := M.circle l hq
    exact iff_of_false (fun h => by simp [mapPoint, markedCircle, hj,
      UnorientedDiagram.circleThrough] at h) (fun h => nomatch h)
  · obtain ⟨j, hj⟩ := M.circle k hp
    exact iff_of_false (fun h => by simp [mapPoint, markedCircle, hj,
      UnorientedDiagram.circleThrough] at h) (fun h => nomatch h)
  · obtain ⟨j, hj⟩ := M.circle k hp
    obtain ⟨i, hi⟩ := M.circle l hq
    refine ⟨fun h => congrArg Sum.inr (M.circle_injective k l hp hq ?_), fun h => ?_⟩
    · simp only [mapPoint, markedCircle, Sum.elim_inr, hj, hi] at h
      rw [hj, hi, Sum.inr_injective h]
    · rw [Sum.inr_injective h]

omit hδ' in
/-- Matching states have the same number of labelled crossings. -/
theorem card_filter_eq {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : StatesMatch δ e B B') :
    (B'.filter fun c => δ' (.inl (c, 0)) = true).card =
      (B.filter fun c => δ (.inl (c, 0)) = true).card := by
  refine (Finset.card_bij (fun c _ => e c) ?_ ?_ ?_).symm
  · intro c hc
    obtain ⟨h, hl⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨(hB c hl).1 h, M.label (.inl (c, 0)) hl⟩
  · exact fun c hc d hd h =>
      M.injective c d (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hd).2 h
  · intro c' hc'
    obtain ⟨h, hl⟩ := Finset.mem_filter.1 hc'
    obtain ⟨⟨c, i⟩, hx, hy⟩ := M.exists_slot (c', 0) hl
    have hc : δ (.inl (c, 0)) = true := (label_slot hδ c i).symm.trans hx
    have e' : e c = c' := congrArg Prod.fst hy
    exact ⟨c, Finset.mem_filter.2 ⟨(hB c hc).2 (e' ▸ h), hc⟩, e'⟩

end LabelledMatch

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- The sign by which cylinders on the labelled circles commute with the twists. -/
def matchSign (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (δ' : MarkedPoint D'.toUnorientedDiagram → Bool) : ℤ :=
  (((excess hD δ ∅ - excess hD' δ' ∅) / 2).negOnePow : ℤ)

/-- A surface of linked points commutes with the twists when it is a cylinder on each labelled
circle and the labelled crossings are equally many. -/
theorem commutesWithTwist_pointSurface_of_cylinders (hδ : D.IsPieceLabelling δ)
    (hδ' : D'.IsPieceLabelling δ') {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram))
    (hR : ∀ p q, R p q → δ p = δ' q)
    (huniq : ∀ p p' q q', δ p = true → δ p' = true → R p q → R p' q' →
      (markedCircle p B = markedCircle p' B ↔ markedCircle q B' = markedCircle q' B'))
    (hsrc : ∀ p, δ p = true → ∃ p' q, markedCircle p' B = markedCircle p B ∧ R p' q)
    (htgt : ∀ q, δ' q = true → ∃ p q', markedCircle q' B' = markedCircle q B' ∧ R p q')
    (hH : ∀ q ∈ H, δ' q = false)
    (hcard : (B'.filter fun c => δ' (.inl (c, 0)) = true).card =
      (B.filter fun c => δ (.inl (c, 0)) = true).card) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ'
      (pointSurface ℤ hD hD' B B' R H) := by
  classical
  let L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop :=
    fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
  let handles : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → ℕ :=
    Sum.elim (fun _ => 0)
      (Sum.elim (fun C' => (H.filter fun q => closedCircleOf hD' B' q = C').card) fun _ => 0)
  let col := twistColour hD hD' δ δ' B B'
  have hcolS : ∀ p, col (.inl (closedCircleOf hD B p)) = δ p := fun p =>
    Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (mem_twistCircles hD hδ p))
  have hcolT : ∀ q, col (.inr (.inl (closedCircleOf hD' B' q))) = δ' q := fun q =>
    Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (mem_twistCircles hD' hδ' q))
  have hlink : ∀ C C', L C C' → col (.inl C) = col (.inr (.inl C')) := by
    rintro _ _ ⟨p, q, h, rfl, rfl⟩
    rw [hcolS, hcolT, hR p q h]
  have hconst : ∀ K ∈ (Cobordism.spanned L handles).components, ∀ a ∈ K.boundary,
      ∀ b ∈ K.boundary, col a = col b := by
    intro K hK a ha b hb
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hK
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
    exact (Cobordism.label_eq_of_mem_linkClass L hlink ha).symm.trans
      (Cobordism.label_eq_of_mem_linkClass L hlink hb)
  have h := commutesWithTwist_ofCobordism hD hD' hδ hδ' (Cobordism.spanned L handles)
    (Cobordism.isUndotted_spanned _ _) hconst 0 ?_
  · rw [zero_add] at h
    exact h
  have hzero : ∀ K ∈ colouredPieces (Cobordism.spanned L handles).components col,
      K.degree = 0 := by
    intro K hK
    obtain ⟨hK, a, ha, hca⟩ := Multiset.mem_filter.1 hK
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hK
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
    have hz : Cobordism.linkClass L z = Cobordism.linkClass L a :=
      (Cobordism.linkClass_eq_iff L).2 ha
    obtain ⟨p, q, hpq, hp, hmem⟩ : ∃ p q, R p q ∧ δ p = true ∧
        (a = .inl (closedCircleOf hD B p) ∨ a = .inr (.inl (closedCircleOf hD' B' q))) := by
      rcases a with C | C | i
      · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
        rw [hcolS] at hca
        obtain ⟨p', q, e, h⟩ := hsrc p hca
        have e' := (closedCircleOf_eq_iff_markedCircle hD p' p).2 e
        exact ⟨p', q, h, (label_eq_of_circle hD hδ e').trans hca,
          Or.inl (congrArg Sum.inl e'.symm)⟩
      · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD' C
        rw [hcolT] at hca
        obtain ⟨p, q', e, h⟩ := htgt q hca
        have e' := (closedCircleOf_eq_iff_markedCircle hD' q' q).2 e
        exact ⟨p, q', h, (hR p q' h).trans ((label_eq_of_circle hD' hδ' e').trans hca),
          Or.inr (congrArg (fun x => Sum.inr (Sum.inl x)) e'.symm)⟩
      · exact i.elim0
    let P : Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' B')) :=
      {.inl (closedCircleOf hD B p), .inr (.inl (closedCircleOf hD' B' q))}
    have hclass : Cobordism.linkClass L a = P := by
      have hp' : Cobordism.linkClass L (.inl (closedCircleOf hD B p)) =
          Cobordism.linkClass L (.inr (.inl (closedCircleOf hD' B' q))) :=
        Cobordism.linkClass_eq_of_link L ⟨p, q, hpq, rfl, rfl⟩
      have hin : ∀ C C', L C C' → (((Sum.inl C) ∈ P) = ((Sum.inr (Sum.inl C')) ∈ P)) := by
        rintro _ _ ⟨p₁, q₁, h₁, rfl, rfl⟩
        refine propext ?_
        simp only [P, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or, closedCircleOf_eq_iff_markedCircle]
        constructor
        · intro e
          have hp₁ : δ p₁ = true :=
            (label_eq_of_circle hD hδ ((closedCircleOf_eq_iff_markedCircle hD _ _).2 e)).trans hp
          exact (huniq p₁ p q₁ q hp₁ hp h₁ hpq).1 e
        · intro e
          have hp₁ : δ p₁ = true := (hR p₁ q₁ h₁).trans
            ((label_eq_of_circle hD' hδ' ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 e)).trans
              ((hR p q hpq).symm.trans hp))
          exact (huniq p₁ p q₁ q hp₁ hp h₁ hpq).2 e
      have haP : a ∈ P := by rcases hmem with rfl | rfl <;> simp [P]
      refine Finset.Subset.antisymm (fun b hb => ?_) fun b hb => ?_
      · exact (Cobordism.label_eq_of_mem_linkClass L (G := fun x => x ∈ P) hin hb).mp haP
      · refine (Cobordism.linkClass_eq_iff L).1 ?_
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hmem with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [rfl, hp', hp'.symm, rfl]
    have hh : handles (.inr (.inl (closedCircleOf hD' B' q))) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw e => ?_)
      have := (label_eq_of_circle hD' hδ' e).trans ((hR p q hpq).symm.trans hp)
      exact Bool.false_ne_true ((hH w hw).symm.trans this)
    change 2 - 2 * ((∑ b ∈ Cobordism.linkClass L z, handles b : ℕ) : ℤ) -
      (Cobordism.linkClass L z).card = 0
    rw [hz, hclass, Finset.sum_pair (by simp), Finset.card_pair (by simp), hh]
    simp [handles]
  change ((colouredPieces (Cobordism.spanned L handles).components col).map
    ComponentData.degree).sum + _ - _ = 0
  rw [Multiset.sum_eq_zero fun d hd => by
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hd
    exact hzero K hK, hcard]
  simp

namespace LabelledMatch

variable {e : Fin D.numCrossings → Fin D'.numCrossings}
  {f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram}
  (M : LabelledMatch δ δ' e f) (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  (hB : StatesMatch δ e B B')

include M hδ hδ' hB

/-- **Cylinders along the correspondence commute with the twists.** -/
theorem commutesWithTwist_pointSurface
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram))
    (hR : ∀ p q, R p q → δ p = δ' q)
    (hlab : ∀ p q, δ p = true → R p q → markedCircle q B' = markedCircle (mapPoint e f p) B')
    (hex : ∀ p, δ p = true → R p (mapPoint e f p))
    (hH : ∀ q ∈ H, δ' q = false) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ'
      (pointSurface ℤ hD hD' B B' R H) := by
  refine commutesWithTwist_pointSurface_of_cylinders hD hD' hδ hδ' R H hR
    (fun p p' q q' hp hp' h h' => ?_) (fun p hp => ⟨p, _, rfl, hex p hp⟩) (fun q hq => ?_) hH
    (M.card_filter_eq hδ hB)
  · rw [hlab p q hp h, hlab p' q' hp' h']
    exact (M.markedCircle_eq_iff hδ hδ' hB hp hp').symm
  · obtain ⟨p, hp, rfl⟩ := M.cover q hq
    exact ⟨p, _, rfl, hex p hp⟩

/-- Cylinders against the correspondence commute with the twists. -/
theorem commutesWithTwist_pointSurface_rev
    (R : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D.toUnorientedDiagram))
    (hR : ∀ q p, R q p → δ' q = δ p)
    (hlab : ∀ q p, δ p = true → R q p → markedCircle q B' = markedCircle (mapPoint e f p) B')
    (hex : ∀ p, δ p = true → R (mapPoint e f p) p)
    (hH : ∀ p ∈ H, δ p = false) :
    CommutesWithTwist hD' hD (matchSign hD' hD δ' δ) δ' δ
      (pointSurface ℤ hD' hD B' B R H) := by
  refine commutesWithTwist_pointSurface_of_cylinders hD' hD hδ' hδ R H hR
    (fun q q' p p' hq hq' h h' => ?_) (fun q hq => ?_) (fun p hp => ⟨_, p, rfl, hex p hp⟩) hH
    (M.card_filter_eq hδ hB).symm
  · have hp := (hR q p h).symm.trans hq
    have hp' := (hR q' p' h').symm.trans hq'
    rw [hlab q p hp h, hlab q' p' hp' h']
    exact M.markedCircle_eq_iff hδ hδ' hB hp hp'
  · obtain ⟨p, hp, rfl⟩ := M.cover q hq
    exact ⟨_, p, rfl, hex p hp⟩

end LabelledMatch

end Canon.LinkHomology

end
