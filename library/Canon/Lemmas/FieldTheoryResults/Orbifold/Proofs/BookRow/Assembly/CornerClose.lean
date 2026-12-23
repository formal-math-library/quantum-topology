/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowOpen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.CornerTurns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedSlabs

/-!
# The corners of a row closed

In the order of the sweep each corner of a row at rest is two neighbours, so the excursions there
are contractions of neighbours.  The closed row carries them to the two lines at either end: to
the second sheet of the inner dual line and to the first sheet of the inner line.

## Main definitions

* `FieldTheoryResults.Orbifold.gapsRight`: the contraction at the right corner in the order of the sweep.
* `FieldTheoryResults.Orbifold.outerRight`, `outerLeft`: the contractions of the outer lines.

## Main results

* `FieldTheoryResults.Orbifold.rightCornerOp_rowClose`, `leftCornerOp_rowClose`: the corners closed.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open MonObj ComonObj
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl)
open DefectTQFT.BookCells (couponFront)
open DefectTQFT.BookPicture (signedIso)
open DefectTQFT.BookPage (pictureStrands)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two neighbours in front of a word, in a row of factors. -/
theorem couponFront_cast_signedIso {M : Type*} {o : M → C} {q₀ q₁ : C × Bool}
    {v u : List (C × Bool)} {x y : M} {post l : List M} (hu : u = q₀ :: q₁ :: v)
    (hl : l = x :: y :: post) (e₀ : signedObj q₀ = o x) (e₁ : signedObj q₁ = o y)
    {g : o x ⊗ o y ⟶ o x ⊗ o y} {g' : signedObj q₀ ⊗ signedObj q₁ ⟶ signedObj q₀ ⊗ signedObj q₁}
    (hg : (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀ ⊗ₘ eqToHom e₁))
    (h : u.map signedObj = l.map o) :
    ((castIso signedObj hu).hom ≫ couponFront g' (listObj signedObj v) ≫
        (castIso signedObj hu).inv) ≫ (signedIso o h).hom =
      (signedIso o h).hom ≫
        (castIso o hl).hom ≫ couponFront g (listObj o post) ≫ (castIso o hl).inv := by
  subst hu hl
  have e := BookPicture.coupon_signedIso e₀ e₁ e₀ e₁ hg (List.cons.inj (List.cons.inj h).2).2 h h
  simpa [couponFront] using e

/-- Two neighbours at the end of a word, in a row of factors. -/
theorem couponBack_cast_signedIso {M : Type*} {o : M → C} {q₀ q₁ : C × Bool}
    {v u : List (C × Bool)} {x y : M} {pre l : List M} (hu : u = v ++ [q₀, q₁])
    (hl : l = pre ++ [x, y]) (e₀ : signedObj q₀ = o x) (e₁ : signedObj q₁ = o y)
    {g : o x ⊗ o y ⟶ o x ⊗ o y} {g' : signedObj q₀ ⊗ signedObj q₁ ⟶ signedObj q₀ ⊗ signedObj q₁}
    (hg : (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀ ⊗ₘ eqToHom e₁))
    (h : u.map signedObj = l.map o) :
    ((castIso signedObj hu).hom ≫
        listWhiskerLeft signedObj v (a := [q₀, q₁]) (b := [q₀, q₁]) (couponFront g' (𝟙_ C)) ≫
        (castIso signedObj hu).inv) ≫ (signedIso o h).hom =
      (signedIso o h).hom ≫ (castIso o hl).hom ≫
        listWhiskerLeft o pre (a := [x, y]) (b := [x, y]) (couponFront g (𝟙_ C)) ≫
        (castIso o hl).inv := by
  subst hu hl
  have hlen : v.length = pre.length := by simpa using congrArg List.length h
  have h₂ : [q₀, q₁].map signedObj = [x, y].map o := by simp [e₀, e₁]
  have hv : v.map signedObj = pre.map o :=
    (List.append_inj (by simpa using h) (by simpa using hlen)).1
  have e := BookPicture.coupon_signedIso e₀ e₁ e₀ e₁ hg (v := []) (post := []) rfl h₂ h₂
  have e' := BookPicture.listWhiskerLeft_signedIso h₂ h₂
    (F := couponFront g' (𝟙_ C)) (f := couponFront g (𝟙_ C)) e hv h h
  simpa using e'

omit [RightRigidCategory C] in
/-- Transports round a transported map join. -/
theorem cast_sandwich {M : Type*} (o : M → C) {u w x : List M} (a : u = w) (h : w = x)
    (hv : u = x) (F : listObj o x ⟶ listObj o x) :
    (castIso o a).hom ≫ ((castIso o h).hom ≫ F ≫ (castIso o h.symm).hom) ≫ (castIso o a).inv =
      (castIso o hv).hom ≫ F ≫ (castIso o hv).inv := by
  subst a h
  simp

omit [RightRigidCategory C] in
/-- A transported map with one more factor in front. -/
theorem cast_cons_sandwich {M : Type*} (o : M → C) (z : M) {u w : List M} (h : u = w)
    (H : z :: u = z :: w) (F : listObj o w ⟶ listObj o w) :
    (castIso o H).hom ≫ o z ◁ F ≫ (castIso o H).inv =
      o z ◁ ((castIso o h).hom ≫ F ≫ (castIso o h).inv) := by
  subst h
  simp

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- A layered reordering that leaves the first two factors in place passes their maps. -/
theorem couponFront_layerMap {L : Type*} (o : L → C) {d : L → ℕ} {x y : L} {l m u : List L}
    (hu : u = x :: y :: l) (g : o x ⊗ o y ⟶ o x ⊗ o y) (h : LayerPath d l m)
    (p : LayerPath d u (x :: y :: m)) :
    ((castIso o hu).hom ≫ couponFront g (listObj o l) ≫ (castIso o hu).inv) ≫ layerMap o p =
      layerMap o p ≫ couponFront g (listObj o m) := by
  subst hu
  rw [layerMap_cons o x (h.cons y) p, layerMap_cons o y h (h.cons y)]
  have e : ∀ {R R' : C} (f : R ⟶ R'), couponFront g R ≫ o x ◁ o y ◁ f =
      o x ◁ o y ◁ f ≫ couponFront g R' := fun f => by
    simp only [couponFront]
    calc
      _ = 𝟙 _ ⊗≫ (g ▷ _ ≫ (o x ⊗ o y) ◁ f) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  simpa using e _

omit [RightRigidCategory C] in
/-- A layered reordering that leaves the last factors in place passes their maps. -/
theorem whiskerBack_layerMap {L : Type*} (o : L → C) {d : L → ℕ} {l m r u : List L}
    (hu : u = l ++ r) (g : listObj o r ⟶ listObj o r) (h : LayerPath d l m)
    (p : LayerPath d u (m ++ r)) :
    ((castIso o hu).hom ≫ listWhiskerLeft o l g ≫ (castIso o hu).inv) ≫ layerMap o p =
      layerMap o p ≫ listWhiskerLeft o m g := by
  subst hu
  rw [layerMap_append_right o r h p]
  simp only [listWhiskerLeft_eq, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]

end Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The contraction at the right corner**, in the order of the sweep. -/
def gapsRight : ∀ {n : ℕ} (sl : Fin n → C),
    listObj sweepObj (gapsWord D.T sl) ⟶ listObj sweepObj (gapsWord D.T sl)
  | 0, _ => D.T ◁ couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _
  | _ + 1, sl => D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
      gapsRight fun s => sl s.succ

/-- It is the contraction of the last two letters of the sweep. -/
theorem exists_gapsRight : ∀ {n : ℕ} (sl : Fin n → C),
    ∃ (l : List (SweepLetter C))
      (h : gapsWord D.T sl = l ++ [(2, (D.T, false)), (2, (D.T, true))]),
      gapsRight D sl = (castIso sweepObj h).hom ≫ listWhiskerLeft sweepObj l
        (a := [(2, (D.T, false)), (2, (D.T, true))]) (b := [(2, (D.T, false)), (2, (D.T, true))])
        (couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _) ≫
        (castIso sweepObj h).inv
  | 0, _ => ⟨[(0, (D.T, true))], rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | n + 1, sl => by
    obtain ⟨l, h, e⟩ := exists_gapsRight fun s => sl s.succ
    refine ⟨[(0, (D.T, true)), (2, (D.T, false)), (2, (D.T, true)), (1, (sl 0, false)),
      (0, (D.T, false))] ++ l, ?_, ?_⟩
    · simp only [gapsWord, gapsTail, List.append_assoc] at h ⊢
      rw [h]
      simp
    · have key : ∀ {l' : List (SweepLetter C)} (F : listObj sweepObj (gapsWord D.T fun s =>
          sl s.succ) ⟶ listObj sweepObj (gapsWord D.T fun s => sl s.succ))
          (h' : gapsWord D.T (fun s => sl s.succ) = l')
          (G : listObj sweepObj l' ⟶ listObj sweepObj l'),
          F = (castIso sweepObj h').hom ≫ G ≫ (castIso sweepObj h').inv →
          ∀ (pre : List (SweepLetter C))
            (H : pre ++ gapsWord D.T (fun s => sl s.succ) = pre ++ l'),
          listWhiskerLeft sweepObj pre F = (castIso sweepObj H).hom ≫
            listWhiskerLeft sweepObj pre G ≫ (castIso sweepObj H).inv := by
        rintro l' F rfl G rfl pre H
        simp
      exact key _ h _ e [(0, (D.T, true)), (2, (D.T, false)), (2, (D.T, true)),
        (1, (sl 0, false)), (0, (D.T, false))] (congrArg _ h)

/-- **The contraction of the outer lines at the right end**, on the first sheet of the inner. -/
def outerRight (P : D.CrossingObject) :
    P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ⟶ P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) :=
  P.X ◁ contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (𝟙_ C))

/-- **The contraction of the outer lines at the left end**, on the second sheet of the inner. -/
def outerLeft (P : D.CrossingObject) :
    (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) ⟶
      (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) :=
  contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft (dualActRight θ (D.actAt 1)) _)

variable [IsIdempotentComplete C]

/-- **The gaps closed carry the right corner to the end.** -/
theorem gapsRight_close : ∀ {n : ℕ} (sl : Fin n → C),
    gapsRight D sl ≫ gapsClose D sl = gapsClose D sl ≫ (D.Tᘁ : C) ◁ outerRight D _
  | 0, _ => by
    let E := contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (𝟙_ C))
    let t : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T := leftTurn θ D.T (sideVertex D)
    have hr : t ▷ D.A ≫ actSecondRight (D.actAt 0) (D.Tᘁ : C) =
        actSecondRight (dualActLeft D.bimodule.actLeft) D.T ≫ t :=
      (isCrossingBar_gapFlip D).right.symm
    have ht := contraction_natural (g := 𝟙 (D.T ⊗ 𝟙_ C))
      (l := actFirstLeft D.bimodule.actLeft (𝟙_ C)) (l' := actFirstLeft D.bimodule.actLeft (𝟙_ C))
      hr (by simp)
    simp only [tensorHom_id] at ht
    have e₁ : (D.T ◁ couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
        (𝟙_ C)) ≫ couponFront t _ = couponFront t _ ≫ (D.Tᘁ : C) ◁ E := by
      rw [couponFront_contraction]
      rw [contraction_actSecondRight, contraction_actSecondRight] at ht
      simp only [DefectTQFT.BookCells.couponFront, E] at ht ⊢
      rw [← cancel_epi (α_ D.T (D.Tᘁ : C) (D.T ⊗ 𝟙_ C)).hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at ht ⊢
      rw [← cancel_mono (α_ (D.Tᘁ : C) D.T (D.T ⊗ 𝟙_ C)).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact ht.symm
    have e₂ : E ≫ coLeft (A := D.A) (actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)) =
        coLeft (A := D.A) (actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)) ≫ D.A ◁ E :=
      coLeft_natural (contraction_actFirstLeft_comm (D.sheetBimodule 0)
        (passBimodule true (D.sheetBimodule 1) (𝟙_ C)))
    change (D.T ◁ couponFront _ (𝟙_ C)) ≫ couponFront t _ ≫ (D.Tᘁ : C) ◁ coLeft (A := D.A) _ =
      (couponFront t _ ≫ (D.Tᘁ : C) ◁ coLeft (A := D.A) _) ≫ (D.Tᘁ : C) ◁ (D.A ◁ E)
    rw [reassoc_of% e₁, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, e₂]
  | n + 1, sl => by
    let S : C := (sl 0)ᘁ
    let P := slotsObj fun s : Fin n => pipeObject D ((sl s.succ)ᘁ : C)
    let R : C := D.T ⊗ (D.T ⊗ 𝟙_ C)
    let F := gapsRight D fun s => sl s.succ
    let G := contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (𝟙_ C))
    let t : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T := leftTurn θ D.T (sideVertex D)
    let X := listObj sweepObj (gapsTail D.T fun s => sl s.succ)
    have hq : ∀ (q : D.T ⊗ X ⟶ P.X ⊗ R) (h : R ⟶ R),
        glueStrands D (segmentMap D S) (q ≫ P.X ◁ h) =
          glueStrands D (segmentMap D S) q ≫
            (CrossingObject.pairObject (pipeObject D S) P).X ◁ h := by
      intro q h
      simp only [glueStrands, Category.assoc, ← tensorHom_comp_whiskerLeft]
      refine congrArg (fun z => _ ≫ _ ≫ z) ?_
      rw [← whisker_exchange]
      simp
    have hs : segmentsClose D sl = D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront t X ≫
        glueStrands D (segmentMap D S) (segmentsClose D fun s => sl s.succ) := rfl
    have ih : F ≫ couponFront t X ≫ (D.Tᘁ : C) ◁ segmentsClose D (fun s => sl s.succ) =
        couponFront t X ≫ (D.Tᘁ : C) ◁ (segmentsClose D (fun s => sl s.succ) ≫ P.X ◁ G) := by
      exact ((gapsRight_close fun s => sl s.succ).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
    have step : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ F ≫ segmentsClose D sl =
        segmentsClose D sl ≫ (CrossingObject.pairObject (pipeObject D S) P).X ◁ G := by
      have eg : ∀ (q : D.T ⊗ X ⟶ P.X ⊗ R), glueStrands D (segmentMap D S) q =
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ q ≫
            glueStrands D (segmentMap D S) (𝟙 (P.X ⊗ R)) := fun q => by
        rw [whisker_glueStrands, Category.comp_id]
      have gen : ∀ {U : C} (f : U ⟶ U) (c : U ⟶ (D.Tᘁ : C) ⊗ (D.T ⊗ X))
          (q : D.T ⊗ X ⟶ P.X ⊗ R),
          f ≫ c ≫ (D.Tᘁ : C) ◁ q = c ≫ (D.Tᘁ : C) ◁ (q ≫ P.X ◁ G) →
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
              D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ c ≫ glueStrands D (segmentMap D S) q =
            (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ c ≫ glueStrands D (segmentMap D S) q) ≫
              (CrossingObject.pairObject (pipeObject D S) P).X ◁ G := by
        intro U f c q h
        rw [Category.assoc, ← hq, eg, eg (q ≫ P.X ◁ G)]
        simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
          h]
      exact (congrArg (_ ≫ ·) hs).trans ((gen F (couponFront t X) _ ih).trans
        (congrArg (· ≫ _) hs.symm))
    have pass : ∀ {A B A' B' R₁ R₂ : C} (g : A ⊗ B ⟶ A' ⊗ B') (h : R₁ ⟶ R₂),
        A ◁ B ◁ h ≫ couponFront g R₂ = couponFront g R₁ ≫ A' ◁ B' ◁ h := fun g h => by
      simp only [couponFront]
      calc
        _ = 𝟙 _ ⊗≫ (_ ◁ h ≫ g ▷ _) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    change (D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ F) ≫
        couponFront t _ ≫ (D.Tᘁ : C) ◁ segmentsClose D sl =
      (couponFront t _ ≫ (D.Tᘁ : C) ◁ segmentsClose D sl) ≫
        (D.Tᘁ : C) ◁ ((CrossingObject.pairObject (pipeObject D S) P).X ◁ G)
    rw [reassoc_of% pass, Category.assoc]
    exact congrArg (_ ≫ ·) ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg ((D.Tᘁ : C) ◁ ·) step).trans (MonoidalCategory.whiskerLeft_comp _ _ _)))

variable {n : ℕ} (sl : Fin n → C)

omit [IsIdempotentComplete C] in
/-- The excursion at the right corner, in the order of the sweep. -/
theorem rightCornerOp_sweepMap :
    rightCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) ≫ sweepMap D.T sl =
      sweepMap D.T sl ≫ (D.Tᘁ : C) ◁ gapsRight D sl := by
  let k := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
  let x : SweepLetter C := (2, (D.T, false))
  let y : SweepLetter C := (2, (D.T, true))
  obtain ⟨l, hl, eR⟩ := exists_gapsRight D sl
  have hL : sweepWord D.T sl = ((0, (D.T, false)) :: l) ++ [x, y] := congrArg (_ :: ·) hl
  have hB : sweepBlocks (sweepWord D.T sl) = sweepBlocks ((0, (D.T, false)) :: l) ++ [x, y] := by
    simp [hL, sweepBlocks, x, y, sweepDepth]
  let v := (pictureStrands n).dropLast.dropLast.map (pageFactor D.T sl)
  have hv : rowWord D.T sl = v ++ [(D.T, false), (D.T, true)] := rowWord_right sl
  have op : rightCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) =
      (castIso signedObj hv).hom ≫ listWhiskerLeft signedObj v
        (a := [(D.T, false), (D.T, true)]) (b := [(D.T, false), (D.T, true)])
        (couponFront k (𝟙_ C)) ≫ (castIso signedObj hv).inv := by
    rw [rightCornerOp, cornerTurns_side]
    have hp := flatMap'_pairE ((D.T, false) : C × Bool) (D.T, true) v []
    exact (congrArg (fun z => _ ≫ z ≫ _) (pairAct_map signedObj k v [] hp hp.symm)).trans
      (cast_sandwich signedObj _ hp hv _)
  have idk : (eqToHom (rfl : (D.Tᘁ : C) = _) ⊗ₘ eqToHom (rfl : D.T = _)) ≫ k =
      k ≫ (eqToHom (rfl : (D.Tᘁ : C) = _) ⊗ₘ eqToHom (rfl : D.T = _)) := by simp
  have front := couponBack_cast_signedIso (o := sweepObj) hv hB rfl rfl (g := k) (g' := k)
    idk (signedObj_rowWord D.T sl)
  have back := whiskerBack_layerMap sweepObj hB (couponFront k (𝟙_ C) :
      listObj sweepObj [x, y] ⟶ listObj sweepObj [x, y]) (layerPath_sweepBlocks _)
    ((layerPath_sweepBlocks _).trans (LayerPath.of_eq hL))
  have key : ∀ {W : List (SweepLetter C)} (e : sweepWord D.T sl = W)
      (p : LayerPath sweepDepth (sweepBlocks (sweepWord D.T sl)) W)
      (Fb : listObj sweepObj (sweepBlocks (sweepWord D.T sl)) ⟶ _) (Fw : listObj sweepObj W ⟶ _),
      Fb ≫ layerMap sweepObj p = layerMap sweepObj p ≫ Fw →
      Fb ≫ layerMap sweepObj (layerPath_sweepBlocks (sweepWord D.T sl)) =
        layerMap sweepObj (layerPath_sweepBlocks (sweepWord D.T sl)) ≫
          (castIso sweepObj e).hom ≫ Fw ≫ (castIso sweepObj e).inv := by
    rintro W rfl p Fb Fw hF
    simpa using hF
  rw [op, sweepMap]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) front)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (key hL _ _ _ back)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (_ ≫ ·) ?_
  rw [eR]
  exact cast_cons_sandwich sweepObj _ hl hL _

/-- **The excursion at the right corner closed.** -/
theorem rightCornerOp_rowClose :
    rightCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) ≫ rowClose D sl =
      rowClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D _ := by
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (rightCornerOp_sweepMap D sl))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg ((D.Tᘁ : C) ◁ ·) (gapsRight_close D sl)).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _)))).trans (Category.assoc _ _ _).symm))

omit [IsIdempotentComplete C] in
/-- The excursion at the left corner, in the order of the sweep. -/
theorem leftCornerOp_sweepMap :
    leftCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) ≫ sweepMap D.T sl =
      sweepMap D.T sl ≫ couponFront
        (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
        (listObj sweepObj ((2, (D.T, false)) :: gapsTail D.T sl)) := by
  let k := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
  let x : SweepLetter C := (0, (D.T, false))
  let y : SweepLetter C := (0, (D.T, true))
  let l : List (SweepLetter C) := (2, (D.T, false)) :: gapsTail D.T sl
  have hB : sweepBlocks (sweepWord D.T sl) = x :: y :: sweepBlocks l := by
    simp [sweepBlocks, sweepWord, gapsWord, l, x, y, sweepDepth]
  let v := ((pictureStrands n).drop 2).map (pageFactor D.T sl)
  have hv : rowWord D.T sl = (D.T, false) :: (D.T, true) :: v := rowWord_left sl
  have op : leftCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) =
      (castIso signedObj hv).hom ≫ couponFront k (listObj signedObj v) ≫
        (castIso signedObj hv).inv := by
    rw [leftCornerOp, cornerTurns_side]
    have hp := flatMap'_pairE ((D.T, false) : C × Bool) (D.T, true) [] v
    exact (congrArg (fun z => _ ≫ z ≫ _) (pairAct_map signedObj k [] v hp hp.symm)).trans
      (cast_sandwich signedObj _ hp hv _)
  have idk : (eqToHom (rfl : (D.Tᘁ : C) = _) ⊗ₘ eqToHom (rfl : D.T = _)) ≫ k =
      k ≫ (eqToHom (rfl : (D.Tᘁ : C) = _) ⊗ₘ eqToHom (rfl : D.T = _)) := by simp
  have front := couponFront_cast_signedIso (o := sweepObj) hv hB rfl rfl (g := k) (g' := k)
    idk (signedObj_rowWord D.T sl)
  have back := couponFront_layerMap sweepObj hB k (layerPath_sweepBlocks l)
    (layerPath_sweepBlocks (sweepWord D.T sl))
  rw [op, sweepMap]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) front)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) back).trans (Category.assoc _ _ _).symm))

/-- **The excursion at the left corner closed.** -/
theorem leftCornerOp_rowClose :
    leftCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) ≫ rowClose D sl =
      rowClose D sl ≫ outerLeft D _ := by
  let k := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
  let l : List (SweepLetter C) := (2, (D.T, false)) :: gapsTail D.T sl
  have sw : leftCornerOp D.T θ sl (sideVertexBar D) (sideVertex D) ≫ sweepMap D.T sl =
      sweepMap D.T sl ≫ couponFront k (listObj sweepObj l) := leftCornerOp_sweepMap D sl
  have hq₁ := couponFront_contraction_natural (dualActLeft D.bimodule.actLeft)
    (l := D.bimodule.actLeft) (lZ := dualActRight θ (D.actAt 1))
    (q := couponFront (leftTurn θ D.T (sideVertex D)) (listObj sweepObj (gapsTail D.T sl)))
    (R := (D.Tᘁ : C) ⊗ listObj sweepObj (gapsTail D.T sl))
    (W := D.T ⊗ listObj sweepObj (gapsTail D.T sl)) (by
      have h : D.A ◁ leftTurn θ D.T (sideVertex D) ≫
          actFirstLeft (dualActRight θ (D.actAt 1)) D.T =
          actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ leftTurn θ D.T (sideVertex D) :=
        (isCrossingBar_gapFlip D).left.symm
      have h' := actFirstLeft_natural_fst h (listObj sweepObj (gapsTail D.T sl))
      have a₁ : ∀ {X Y Z : C} (a : D.A ⊗ X ⟶ X), D.A ◁ (α_ X Y Z).hom ≫ actFirstLeft a (Y ⊗ Z) =
          actFirstLeft (actFirstLeft a Y) Z ≫ (α_ X Y Z).hom := fun a => by
        simp only [actFirstLeft]; monoidal
      have a₂ : ∀ {X Y Z : C} (a : D.A ⊗ X ⟶ X), D.A ◁ (α_ X Y Z).inv ≫
          actFirstLeft (actFirstLeft a Y) Z = actFirstLeft a (Y ⊗ Z) ≫ (α_ X Y Z).inv :=
        fun a => by simp only [actFirstLeft]; monoidal
      have gen : ∀ {X Y X' Y' Z : C} (f : X ⊗ Y ⟶ X' ⊗ Y') (a : D.A ⊗ X ⟶ X)
          (a' : D.A ⊗ X' ⟶ X'),
          D.A ◁ f ▷ Z ≫ actFirstLeft (actFirstLeft a' Y') Z =
            actFirstLeft (actFirstLeft a Y) Z ≫ f ▷ Z →
          D.A ◁ couponFront f Z ≫ actFirstLeft a' (Y' ⊗ Z) =
            actFirstLeft a (Y ⊗ Z) ≫ couponFront f Z := fun f a a' hf => by
        simp only [DefectTQFT.BookCells.couponFront, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        rw [a₁, reassoc_of% hf, reassoc_of% a₂]
      exact gen _ _ _ h')
  have hq₂ : couponFront (contraction (dualActLeft D.bimodule.actLeft)
      (dualActRight θ (D.actAt 1))) _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ segmentsClose D sl =
      (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ segmentsClose D sl ≫ outerLeft D _ := by
    rw [couponFront_contraction_natural (dualActLeft D.bimodule.actLeft)
      (actFirstLeft_natural_snd (dualActRight θ (D.actAt 1)) (segmentsClose D sl)),
      couponFront_contraction]
    rfl
  have tail : couponFront k (listObj sweepObj l) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ outerLeft D _ :=
    ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hq₁)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq₂).trans
          (Category.assoc _ _ _).symm)))).trans
      (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) sw)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) tail).trans (Category.assoc _ _ _).symm))

end FieldTheoryResults.Orbifold

end
