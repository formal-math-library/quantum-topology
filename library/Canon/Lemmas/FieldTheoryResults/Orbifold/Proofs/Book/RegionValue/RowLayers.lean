/-
Layered lanes between two orders of one list of labels.
-/
import Canon.Lemmas.Autonomous.LayeredLists
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedRows
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects

/-!
# Lanes between two orders of a list

Lanes between two orders of one list of labels, which cross only at different depths and then
with the smaller depth in front, have the layered reordering of the list as value.

## Main definitions

* `FieldTheoryResults.Orbifold.labelList`: a list of labels as a row.

## Main results

* `FieldTheoryResults.Orbifold.isLaneValue_layerMap`: the reordering is a value of layered lanes.
* `FieldTheoryResults.Orbifold.presentedVal_layerMap`: it is the value of every diagram of such lanes.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Lanes Autonomous
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {ι : Type w}

/-- A list of labels as a row bracketed from the right. -/
def labelList : List ι → FreeMonoidalCategory ι
  | [] => .unit
  | a :: l => (FreeMonoidalCategory.of a).tensor (labelList l)

/-- The labels of the row are the list. -/
theorem labels_labelList : ∀ l : List ι, labels (labelList l) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (labels_labelList l)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (pt : ι → C × Bool)

/-- The object of a label. -/
abbrev labelLetter (a : ι) : C :=
  signedObj (pt a)

/-- The two objects of a colour with a direction are one. -/
theorem signedObj_eq (q : C × Bool) : RibbonDiagramB.signedObj q = signedObj q := by
  obtain ⟨X, _ | _⟩ := q <;> rfl

/-- The object of the row is the product of the list. -/
theorem labelObj_labelList : ∀ l : List ι,
    labelObj pt (labelList l) = listObj (labelLetter pt) l
  | [] => rfl
  | a :: l => congrArg₂ (· ⊗ ·) (signedObj_eq (pt a)) (labelObj_labelList l)

/-- The entries of the row. -/
theorem endObjs_labelList (l : List ι) :
    RibbonDiagramB.endObjs (labelRow pt (labelList l)) = l.map (labelLetter pt) := by
  rw [endObjs_labelRow, labels_labelList]
  exact List.map_congr_left fun a _ => signedObj_eq (pt a)

/-- The rebracketing of the row is that of the list. -/
theorem rowIso_labelList : ∀ l : List ι,
    (RibbonDiagramB.rowIso (labelRow pt (labelList l))).hom ≫
        eqToHom (labelObj_labelList pt l) =
      eqToHom (congrArg tensorList (endObjs_labelList pt l)) ≫
        (tensorListIso (labelLetter pt) l).hom
  | [] => rfl
  | a :: l => by
    have key : ∀ {x y : C} {L M : List C} (hx : x = y) (e : L = M) (e' : x :: L = y :: M)
        {Y Z : C} (r : tensorList L ⟶ Y) (q : Y = Z) (s : tensorList M ⟶ Z),
        r ≫ eqToHom q = eqToHom (congrArg tensorList e) ≫ s →
        ((RibbonDiagramB.tensorListAppend [x] L).hom ≫ (𝟙 x ⊗ₘ r)) ≫
            eqToHom (congrArg₂ (· ⊗ ·) hx q) =
          eqToHom (congrArg tensorList e') ≫ (tensorListCons y M).hom ≫ y ◁ s := by
      intro x y L M hx e e' Y Z r q s h
      subst hx e q
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      subst h
      cases L <;> simp [RibbonDiagramB.tensorListAppend, tensorListCons] <;>
        exact congrArg _ (id_tensorHom x r)
    exact key (signedObj_eq (pt a)) (endObjs_labelList pt l) (endObjs_labelList pt (a :: l)) _ _ _
      (rowIso_labelList l)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (rank : ι → ℝ)

/-- The reordering between the objects of the rows of two lists. -/
def rowReorder {l m : List ι} (f : listObj (labelLetter pt) l ⟶ listObj (labelLetter pt) m) :
    labelObj pt (labelList l) ⟶ labelObj pt (labelList m) :=
  eqToHom (labelObj_labelList pt l) ≫ f ≫ eqToHom (labelObj_labelList pt m).symm

variable {pt rank}

/-- One crossing is a value of layered lanes. -/
theorem isLaneValue_crossAt : ∀ (p : Bool) (i : ℕ) (l : List ι), i + 1 < l.length →
    (∀ a b r, l.drop i = a :: b :: r → if p then rank b < rank a else rank a < rank b) →
    IsLaneValue pt hθ rank (labelList l) (labelList (swapAt i l))
      (rowReorder pt (crossAt (labelLetter pt) p i l))
  | _, 0, [], h, _ => absurd h (by simp)
  | _, 0, [_], h, _ => absurd h (by simp)
  | p, 0, a :: b :: r, _, hr => by
    have hab := hr a b r rfl
    have hc : IsLaneValue pt hθ rank ((FreeMonoidalCategory.of a).tensor (.of b))
        ((FreeMonoidalCategory.of b).tensor (.of a))
        (crossMap p (labelObj pt (.of a)) (labelObj pt (.of b))) := by
      cases p
      · exact isLaneValue_braidingInv_of hθ hab
      · exact isLaneValue_braiding_of hθ hab
    have h := (isLaneValue_associatorInv hθ (.of a) (.of b) (labelList r)).comp
      ((hc.whiskerRight (labelList r)).comp
        (isLaneValue_associator hθ (.of b) (.of a) (labelList r)))
    have key : ∀ {A A' B B' R R' : C} (eA : A = A') (eB : B = B') (e : R = R'),
        eqToHom (congrArg₂ (· ⊗ ·) eA (congrArg₂ (· ⊗ ·) eB e)) ≫
          ((α_ A' B' R').inv ≫ crossMap p A' B' ▷ R' ≫ (α_ B' A' R').hom) ≫
            eqToHom (congrArg₂ (· ⊗ ·) eB (congrArg₂ (· ⊗ ·) eA e)).symm =
        (α_ A B R).inv ≫ crossMap p A B ▷ R ≫ (α_ B A R).hom := by
      intro A A' B B' R R' eA eB e
      subst eA eB e
      simp
    exact (congrArg (IsLaneValue pt hθ rank _ _)
      (key (signedObj_eq (pt a)) (signedObj_eq (pt b)) (labelObj_labelList pt r))).mpr h
  | p, i + 1, [], h, _ => absurd h (by simp)
  | p, i + 1, a :: l, h, hr => by
    have h' := (isLaneValue_crossAt p i l (Nat.lt_of_succ_lt_succ h) hr).whiskerLeft (.of a)
    have key : ∀ {A A' X X' Y Y' : C} (eA : A = A') (e : X = X') (e' : Y = Y') (f : X' ⟶ Y'),
        eqToHom (congrArg₂ (· ⊗ ·) eA e) ≫ A' ◁ f ≫ eqToHom (congrArg₂ (· ⊗ ·) eA e').symm =
          A ◁ (eqToHom e ≫ f ≫ eqToHom e'.symm) := by
      intro A A' X X' Y Y' eA e e' f
      subst eA e e'
      simp
    exact (congrArg (IsLaneValue pt hθ rank _ _) (key (signedObj_eq (pt a))
      (labelObj_labelList pt l) (labelObj_labelList pt (swapAt i l)) _)).mpr h'

variable {d : ι → ℕ}

/-- A layered word is a value of layered lanes. -/
theorem isLaneValue_braidMap (hd : ∀ a b, d a < d b → rank b < rank a) :
    ∀ (w : List (ℕ × Bool)) (l : List ι), IsLayered d w l = true →
      IsLaneValue pt hθ rank (labelList l) (labelList (braidList w l))
        (rowReorder pt (braidMap (labelLetter pt) w l))
  | [], l, _ => by
    refine (congrArg (IsLaneValue pt hθ rank _ _) ?_).mpr (isLaneValue_id hθ (labelList l))
    show eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = _
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  | s :: w, l, hw => by
    obtain ⟨hlt, hw'⟩ := IsLayered.cons hw
    have h := (isLaneValue_crossAt hθ s.2 s.1 l hlt fun a b r e => ?_).comp
      (isLaneValue_braidMap hd w _ hw')
    · refine (congrArg (IsLaneValue pt hθ rank _ _) ?_).mpr h
      show eqToHom _ ≫ (crossAt _ _ _ _ ≫ braidMap _ _ _) ≫ eqToHom _ = _
      simp [rowReorder]
      rfl
    · simp only [IsLayered, e, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw
      obtain ⟨⟨hne, hs⟩, -⟩ := hw
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
      · simpa [hs, hlt'] using hd _ _ hlt'
      · simpa [hs, hgt.not_gt] using hd _ _ hgt

/-- **The reordering is a value of layered lanes.** -/
theorem isLaneValue_layerMap (hd : ∀ a b, d a < d b → rank b < rank a) {l m : List ι}
    (h : LayerPath d l m) :
    IsLaneValue pt hθ rank (labelList l) (labelList m)
      (rowReorder pt (layerMap (labelLetter pt) h)) := by
  obtain ⟨w, hw, rfl⟩ := id h
  rw [layerMap_eq (labelLetter pt) h hw rfl]
  simpa [braidTo] using isLaneValue_braidMap hθ hd w l hw

/-- A rank that orders different depths backwards and tells apart the labels of a list. -/
theorem exists_rank [DecidableEq ι] (d : ι → ℕ) {l : List ι} (hl : l.Nodup) :
    ∃ rank : ι → ℝ, (∀ a b, d a < d b → rank b < rank a) ∧ (l.map rank).Nodup := by
  refine ⟨fun a => (l.idxOf a : ℝ) / (l.length + 1) - d a, fun a b h => ?_, ?_⟩
  · have h₁ : (d a : ℝ) + 1 ≤ d b := by exact_mod_cast h
    have h₂ : ∀ c, (0 : ℝ) ≤ (l.idxOf c : ℝ) / (l.length + 1) ∧
        (l.idxOf c : ℝ) / (l.length + 1) < 1 := fun c => by
      refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
      have : (l.idxOf c : ℝ) ≤ l.length := by exact_mod_cast List.idxOf_le_length
      linarith
    simp only
    linarith [(h₂ a).1, (h₂ b).2]
  · refine hl.map_on fun a ha b hb e => ?_
    by_contra hne
    rcases Nat.lt_trichotomy (d a) (d b) with h | h | h
    · have h₁ : (d a : ℝ) + 1 ≤ d b := by exact_mod_cast h
      have := (div_lt_one (show (0 : ℝ) < l.length + 1 by positivity)).2
        (show (l.idxOf b : ℝ) < l.length + 1 by
          exact_mod_cast Nat.lt_succ_of_le List.idxOf_le_length)
      have : (0 : ℝ) ≤ (l.idxOf a : ℝ) / (l.length + 1) := by positivity
      linarith
    · rw [h, sub_left_inj, div_left_inj' (by positivity), Nat.cast_inj] at e
      exact hne (List.idxOf_inj ha |>.1 e)
    · have h₁ : (d b : ℝ) + 1 ≤ d a := by exact_mod_cast h
      have := (div_lt_one (show (0 : ℝ) < l.length + 1 by positivity)).2
        (show (l.idxOf a : ℝ) < l.length + 1 by
          exact_mod_cast Nat.lt_succ_of_le List.idxOf_le_length)
      have : (0 : ℝ) ≤ (l.idxOf b : ℝ) / (l.length + 1) := by positivity
      linarith

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The comparison of a boundary with a list of labels is that with its row. -/
theorem evalObjIso_signedIso (X : Boundary C) {l : List ι}
    (e : X.colWord.map signedObj = l.map (labelLetter pt))
    (eX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt (labelList l))) :
    (rowComparison X _ eX).hom ≫ eqToHom (labelObj_labelList pt l) =
      (Boundary.evalObjIso X ≪≫ signedIso (labelLetter pt) e).hom := by
  simp only [rowComparison, Boundary.evalObjIso, signedIso, Iso.trans_hom, eqToIso.hom,
    Category.assoc, rowIso_labelList, eqToHom_trans_assoc]
  have key : ∀ {u : List (C × Bool)} {l : List ι} {L : List C}
      (h₁ : L = u.map signedObj) (h₂ : L = l.map (labelLetter pt))
      (q : listObj signedObj u = listObj (labelLetter pt) l),
      u.map signedObj = l.map (labelLetter pt) →
      eqToHom (congrArg tensorList h₂) ≫ (tensorListIso (labelLetter pt) l).hom =
        eqToHom (congrArg tensorList h₁) ≫
          (tensorListIso signedObj u).hom ≫ eqToHom q := by
    intro u
    induction u with
    | nil =>
      intro l L h₁ h₂ q h
      obtain rfl : l = [] := by simpa using h.symm
      subst h₁
      simp
      rfl
    | cons x u ih =>
      intro l L h₁ h₂ q h
      obtain ⟨a, l, rfl⟩ : ∃ a l', l = a :: l' := by
        cases l with
        | nil => simp at h
        | cons a l => exact ⟨a, l, rfl⟩
      obtain ⟨hx, hu⟩ := List.cons.inj h
      subst h₁
      have q' : listObj signedObj u = listObj (labelLetter pt) l :=
        Autonomous.listObj_eq_of_map_eq hu
      have := ih rfl hu q' hu
      simp only [eqToHom_refl, Category.id_comp] at this ⊢
      have cons : ∀ {x a : C} {M M' : List C} (hx : x = a) (hM : M = M') {Z Z' : C}
          (f : tensorList M ⟶ Z) (f' : tensorList M' ⟶ Z') (q : Z = Z'),
          eqToHom (congrArg tensorList hM) ≫ f' = f ≫ eqToHom q →
          eqToHom (congrArg tensorList (congrArg₂ List.cons hx hM)) ≫
              (tensorListCons a M').hom ≫ a ◁ f' =
            ((tensorListCons x M).hom ≫ x ◁ f) ≫ eqToHom (congrArg₂ (· ⊗ ·) hx q) := by
        intro x a M M' hx hM Z Z' f f' q e
        subst hx hM q
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e ⊢
        rw [e]
      exact cons hx hu _ _ q' this
  exact key X.map_ptObj_pointList (eX.trans (endObjs_labelList pt l)) _ e

variable {k : ℕ}

include hθ in
/-- **Every diagram of layered lanes between two orders has the reordering as value.** -/
theorem presentedVal_layerMap [DecidableEq ι] {L : Lanes k} {lab : Fin k → ι} {l m : List ι}
    (hl : l.Nodup) (h₀ : HasLabels L lab 0 (labelList l))
    (h₁ : HasLabels L lab 1 (labelList m))
    (hlay : ∀ t i j, i ≠ j → (L.pos i t).2 = (L.pos j t).2 →
      d (lab i) ≠ d (lab j) ∧ (d (lab i) < d (lab j) → (L.pos j t).1 < (L.pos i t).1))
    (h : LayerPath d l m) {X Y : Boundary C} (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = ((labelTracks pt L lab).boundary 0).pts)
    (hYp : Y.pts = ((labelTracks pt L lab).boundary 1).pts)
    (eX : X.colWord.map signedObj = l.map (labelLetter pt))
    (eY : Y.colWord.map signedObj = m.map (labelLetter pt))
    {D : Diagram X Y} (hD : D.figure = (labelTracks pt L lab).figure) :
    (Boundary.evalObjIso X ≪≫ signedIso (labelLetter pt) eX).inv ≫ D.presentedVal hθ hX hY ≫
        (Boundary.evalObjIso Y ≪≫ signedIso (labelLetter pt) eY).hom =
      layerMap (labelLetter pt) h := by
  obtain ⟨rank, hd, hnd⟩ := exists_rank d hl
  have hl' : L.Layered (rank ∘ lab) := fun t i j hy hr => by
    obtain ⟨hne, hlt⟩ := hlay t i j (fun e => hr.ne (by rw [e])) hy
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact absurd (hd _ _ h') hr.not_gt
    · exact (hlay t j i (fun e => hr.ne (by rw [e])) hy.symm).2 h'
  have eW : ∀ (Z : Boundary C) (r : List ι),
      Z.colWord.map signedObj = r.map (labelLetter pt) →
      Z.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt (labelList r)) :=
    fun Z r e => Z.map_ptObj_pointList.trans (e.trans (endObjs_labelList pt r).symm)
  rw [(isLaneValue_layerMap hθ hd h).presentedVal_eq (by rwa [labels_labelList]) h₀ h₁ hl' hX hY
    hXp hYp (eW X l eX) (eW Y m eY) hD]
  have key : ∀ {A B A' B' A'' B'' : C} (r : A ≅ A') (r' : B ≅ B') (q : A' = A'') (q' : B' = B'')
      (i : A ≅ A'') (i' : B ≅ B''), r.hom ≫ eqToHom q = i.hom → r'.hom ≫ eqToHom q' = i'.hom →
      ∀ f : A'' ⟶ B'',
        i.inv ≫ (r.hom ≫ (eqToHom q ≫ f ≫ eqToHom q'.symm) ≫ r'.inv) ≫ i'.hom = f := by
    intro A B A' B' A'' B'' r r' q q' i i' e e' f
    subst q q'
    simp only [eqToHom_refl, Category.comp_id] at e e'
    simp [e, ← e']
  exact key _ _ _ _ _ _ (evalObjIso_signedIso X eX (eW X l eX))
    (evalObjIso_signedIso Y eY (eW Y m eY)) _

end FieldTheoryResults.Orbifold

end
