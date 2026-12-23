import Canon.Lemmas.BordismPresentation.StringNet.Normal.BlockLift
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Mate
import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareGlue

/-!
# A window across two blocks of legs

A square split into three columns changes with the middle one: morphisms on the bottom and the top
of the middle square act on the middle blocks of the whole. Three squares one above the other
give the middle one followed by the bent values of the outer two.

## Main results

* `LetterPairing.mate_mate`: the mate of a mate.
* `BordismPresentation.StringNets.value_eq_cup_mate`: a value as parallel strands and a mate.
* `BordismPresentation.StringNets.hGlue_middle`, `vGlue_three`: the two compositions.
* `BordismPresentation.StringNets.LetterPairing.blockLift_pair`: morphisms on two blocks.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w w' v u

section Letter

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable {P : LetterPairing o flip}

/-- Bending does not see equalities of the lists. -/
theorem bend_heq {X X' V V' L L' : List ι} (eX : X = X') (eV : V = V') (eL : L = L')
    (h : L = revFlip flip X ++ V) (h' : L' = revFlip flip X' ++ V')
    {b : listObj o [] ⟶ listObj o L} {b' : listObj o [] ⟶ listObj o L'} (hb : HEq b b') :
    HEq (P.bend X h b) (P.bend X' h' b') := by
  subst eX eV eL
  obtain rfl := eq_of_heq hb
  rfl

/-- Rotation does not see equalities of the lists. -/
theorem turn_heq {U U' V V' L L' M M' : List ι} (eU : U = U') (eV : V = V') (eL : L = L')
    (h : L = U ++ V) (k : M = V ++ U) (h' : L' = U' ++ V') (k' : M' = V' ++ U')
    {b : listObj o [] ⟶ listObj o L} {b' : listObj o [] ⟶ listObj o L'} (hb : HEq b b') :
    HEq (P.turn U V h k b) (P.turn U' V' h' k' b') := by
  subst eU eV eL
  obtain rfl := k.trans k'.symm
  obtain rfl := eq_of_heq hb
  rfl

/-- A morphism inside a word does not see equalities of its lists. -/
theorem inWord_congr_heq {X X' Y Y' L L' : List ι} (U W : List ι) (eX : X = X') (eY : Y = Y')
    {f : listObj o X ⟶ listObj o Y} {f' : listObj o X' ⟶ listObj o Y'} (hf : HEq f f')
    (h : L = U ++ (X ++ W)) (k : L' = U ++ (Y ++ W)) (h' : L = U ++ (X' ++ W))
    (k' : L' = U ++ (Y' ++ W)) : inWord U W h k f = inWord U W h' k' f' := by
  subst eX eY
  obtain rfl := eq_of_heq hf
  rfl

/-- **The mate of a mate is the morphism.** -/
theorem mate_mate (hP : P.IsCyclic) {A B : List ι} (f : listObj o A ⟶ listObj o B) :
    HEq (P.mate (P.mate f)) f := by
  have eA := P.revFlip_revFlip' A
  have eB := P.revFlip_revFlip' B
  conv_lhs => rw [← P.bend_unbend (X := A) (V := B) rfl f]
  rw [mate_bend hP rfl rfl (show B ++ revFlip flip A =
    revFlip flip (revFlip flip B) ++ revFlip flip A by rw [eB]),
    mate_bend hP _ rfl (show revFlip flip A ++ revFlip flip (revFlip flip B) =
      revFlip flip (revFlip flip (revFlip flip A)) ++ revFlip flip (revFlip flip B) by
        rw [P.revFlip_revFlip' (revFlip flip A)])]
  refine HEq.trans ?_ (heq_of_eq (P.bend_unbend (X := A) (V := B) rfl f))
  refine bend_heq eA eB (by rw [eB]) _ _ (HEq.trans ?_ (heq_of_eq
    (hP (revFlip flip A) B rfl rfl (P.unbend f))))
  exact turn_heq eB rfl rfl _ _ _ _ HEq.rfl

/-- Morphisms on two separate blocks among unchanged ones. -/
theorem blockLift_pair {κ : Type w'} {s t : κ → List ι}
    (g : ∀ x, listObj o (s x) ⟶ listObj o (t x)) {l₁ l₂ l₃ : List κ} {d d' : κ}
    (hg : ∀ x ∈ l₁ ++ (l₂ ++ l₃), ∃ h : s x = t x, g x = (castIso o h).hom)
    {L L' L'' : List ι}
    (h₁ : L = l₁.flatMap s ++ (s d ++ (l₂.flatMap s ++ (s d' ++ l₃.flatMap s))))
    (h₂ : L' = l₁.flatMap s ++ (t d ++ (l₂.flatMap s ++ (s d' ++ l₃.flatMap s))))
    (h₃ : L' = (l₁.flatMap s ++ (t d ++ l₂.flatMap s)) ++ (s d' ++ l₃.flatMap s))
    (h₄ : L'' = (l₁.flatMap s ++ (t d ++ l₂.flatMap s)) ++ (t d' ++ l₃.flatMap s)) :
    HEq (blockLift g (l₁ ++ d :: (l₂ ++ d' :: l₃)))
      (inWord (o := o) (l₁.flatMap s) (l₂.flatMap s ++ (s d' ++ l₃.flatMap s)) h₁ h₂ (g d) ≫
        inWord (o := o) (l₁.flatMap s ++ (t d ++ l₂.flatMap s)) (l₃.flatMap s) h₃ h₄ (g d')) := by
  have hs : ∀ l : List κ, (∀ x ∈ l, x ∈ l₁ ++ (l₂ ++ l₃)) → l.flatMap s = l.flatMap t :=
    fun l hl => List.flatMap_congr fun x hx => (hg x (hl x hx)).1
  have e₁ := hs l₁ fun x hx => List.mem_append_left _ hx
  have e₂ := hs l₂ fun x hx => List.mem_append_right _ (List.mem_append_left _ hx)
  have e₃ := hs l₃ fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)
  induction l₁ generalizing L L' L'' with
  | nil =>
    have e := blockLift_single (o := o) g l₂ l₃ d'
      (fun x hx => hg x (List.mem_append_right [] (List.mem_append_left _ hx)))
      (fun x hx => hg x (List.mem_append_right [] (List.mem_append_right _ hx)))
      (by simp) (by simp [e₂, e₃])
    change HEq (inWord (o := o) [] ((l₂ ++ d' :: l₃).flatMap s) rfl rfl (g d) ≫
      inWord (o := o) (t d) [] (by simp) (by simp) (blockLift g (l₂ ++ d' :: l₃))) _
    rw [e, inWord_nest]
    refine inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;>
      simp [h₁, h₂, h₄, e₂, e₃]
  | cons x l ih =>
    obtain ⟨hx, ex⟩ := hg x List.mem_cons_self
    have e := ih (L := l.flatMap s ++ (s d ++ (l₂.flatMap s ++ (s d' ++ l₃.flatMap s))))
      (L' := l.flatMap s ++ (t d ++ (l₂.flatMap s ++ (s d' ++ l₃.flatMap s))))
      (L'' := (l.flatMap s ++ (t d ++ l₂.flatMap s)) ++ (t d' ++ l₃.flatMap s))
      (fun y hy => hg y (List.mem_cons_of_mem x hy)) rfl rfl (by simp) rfl
      (fun l' hl => List.flatMap_congr fun y hy => (hg y (List.mem_cons_of_mem x (hl y hy))).1)
      (List.flatMap_congr fun y hy =>
        (hg y (List.mem_cons_of_mem x (List.mem_append_left _ hy))).1)
    change HEq (inWord (o := o) [] ((l ++ d :: (l₂ ++ d' :: l₃)).flatMap s) rfl rfl (g x) ≫
      inWord (o := o) (t x) [] (by simp) (by simp) (blockLift g (l ++ d :: (l₂ ++ d' :: l₃)))) _
    rw [ex, inWord_castIso, castIso_comp_inWord]
    have el := List.flatMap_congr (f := s) (g := t) (l := l) fun y hy =>
      (hg y (List.mem_cons_of_mem x (List.mem_append_left _ hy))).1
    rw [inWord_congr_heq (t x) [] (by simp) (by simp [el, e₂, e₃]) e _ _ (by simp [hx])
        (by simp [el, e₂, e₃]),
      inWord_of_comp, inWord_nest, inWord_nest]
    refine inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;>
      simp [h₁, h₂, h₄, hx, el, e₂, e₃]

end LetterPairing

end Letter

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {X X' W V : List (C × Bool)}

/-- A value is parallel strands followed by the mate of its bend. -/
theorem value_eq_cup_mate (eX : X' = oppositeLine X) (c : 𝟙_ C ⟶ lineObj (X' ++ W)) :
    HEq c (linePairing.cup W ≫ inWord (o := lineLetter) (L' := oppositeLine X ++ W) [] W rfl rfl
      (linePairing.mate (linePairing.bend X (show X' ++ W = revFlip opposite X ++ W by
        rw [eX]; rfl) c))) := by
  subst eX
  refine heq_of_eq ?_
  have := linePairing.unbend_eq_mate (linePairing.bend X
    (show oppositeLine X ++ W = revFlip opposite X ++ W from rfl) c) rfl rfl
  rw [linePairing.unbend_bend] at this
  exact (Category.comp_id c).symm.trans this

variable {bl br bm bm' tl tr tm tm' rr rm ll X₁ X₁' X₂ X₂' : List (C × Bool)}

/-- **Morphisms on the middle column.** -/
theorem hGlue_middle (e₁ : X₁' = oppositeLine X₁) (e₂ : X₂' = oppositeLine X₂)
    (f : lineObj tm ⟶ lineObj tm') (g : lineObj bm ⟶ lineObj bm')
    (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ ll))))
    (cm : 𝟙_ C ⟶ lineObj (bm ++ (X₂ ++ (tm ++ X₁'))))
    (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X₂')))) :
    hGlue (b₂ := bm' ++ br) (t₂ := tr ++ tm') e₁ cl
        (hGlue (b₁ := bm') (t₁ := tm') e₂ ((cm ≫ inWord (o := lineLetter) (bm ++ X₂) X₁'
            (List.append_assoc bm X₂ _).symm
            (show bm ++ (X₂ ++ (tm' ++ X₁')) = (bm ++ X₂) ++ (tm' ++ X₁') from
              (List.append_assoc bm X₂ _).symm) f) ≫
          inWord (o := lineLetter) (L' := bm' ++ (X₂ ++ (tm' ++ X₁'))) [] (X₂ ++ (tm' ++ X₁'))
            rfl rfl g) cr) =
      (hGlue e₁ cl (hGlue e₂ cm cr) ≫ inWord (o := lineLetter)
          ((bl ++ (bm ++ br)) ++ (rr ++ tr)) (tl ++ ll) (by simp)
          (show (bl ++ (bm ++ br)) ++ (rr ++ (((tr ++ tm') ++ tl) ++ ll)) =
            ((bl ++ (bm ++ br)) ++ (rr ++ tr)) ++ (tm' ++ (tl ++ ll)) by simp) f) ≫
        inWord (o := lineLetter) bl (br ++ (rr ++ (((tr ++ tm') ++ tl) ++ ll))) (by simp)
          (by simp) g := by
  rw [hGlue_left_bottom, hGlue_left_top]
  have a : ∀ {Z : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj ((bm ++ br) ++ (rr ++ ((tr ++ Z) ++ X₁'))))
      (h k), x ≫ inWord (o := lineLetter) (L' := (bm' ++ br) ++ (rr ++ ((tr ++ Z) ++ X₁'))) []
        (br ++ (rr ++ ((tr ++ Z) ++ X₁'))) h k g =
      x ≫ inWord (o := lineLetter) [] (rr ++ ((tr ++ Z) ++ X₁')) rfl rfl
        (inWord (o := lineLetter) [] br rfl rfl g) := fun x h k => by
    rw [inWord_nest]
    exact congrArg (x ≫ ·) (eq_of_heq (inWord_heq _ _ rfl rfl rfl rfl _ _ _ _ _))
  have b : ∀ (x : 𝟙_ C ⟶ lineObj ((bm ++ br) ++ (rr ++ ((tr ++ tm) ++ X₁')))) (h k),
      x ≫ inWord (o := lineLetter) (L' := (bm ++ br) ++ (rr ++ ((tr ++ tm') ++ X₁')))
        ((bm ++ br) ++ (rr ++ tr)) X₁' h k f =
      x ≫ inWord (o := lineLetter) ((bm ++ br) ++ rr) X₁' (List.append_assoc _ rr _).symm
        (List.append_assoc _ rr _).symm (inWord (o := lineLetter) (L := tr ++ tm) (L' := tr ++ tm')
          tr [] (by simp) (by simp) f) := fun x h k => by
    rw [inWord_nest]
    exact congrArg (x ≫ ·) (eq_of_heq (inWord_heq _ _ rfl rfl (by simp) (by simp) _ _ _ _ _))
  rw [b, a, hGlue_right_bottom, hGlue_right_top]
  simp only [inWord_nest, Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

variable {β τ R L R₁ L₁ R₃ L₃ Xb Xb' Xt Xt' : List (C × Bool)}

/-- **Three squares one above the other**, the value read after a half turn and turned back: the
middle square followed by the bent values of the outer two. -/
theorem vGlue_three (eb : Xb' = oppositeLine Xb) (et : Xt' = oppositeLine Xt)
    (cm : 𝟙_ C ⟶ lineObj (Xb ++ (R ++ (Xt ++ L))))
    (ct : 𝟙_ C ⟶ lineObj (Xt' ++ (R₃ ++ (τ ++ L₃))))
    (cb : 𝟙_ C ⟶ lineObj (Xb' ++ (L₁ ++ (β ++ R₁)))) :
    linePairing.turn (τ ++ (L₃ ++ L)) ((L₁ ++ (β ++ R₁)) ++ (R ++ R₃))
      (show τ ++ (((L₃ ++ L) ++ L₁) ++ (β ++ (R₁ ++ (R ++ R₃)))) =
        (τ ++ (L₃ ++ L)) ++ ((L₁ ++ (β ++ R₁)) ++ (R ++ R₃)) by simp) rfl
      (vGlue eb (linePairing.turn (Xb ++ (R ++ R₃)) (τ ++ (L₃ ++ L))
        (show Xb ++ ((R ++ R₃) ++ (τ ++ (L₃ ++ L))) = (Xb ++ (R ++ R₃)) ++ (τ ++ (L₃ ++ L)) by simp)
        (show τ ++ ((L₃ ++ L) ++ (Xb ++ (R ++ R₃))) = (τ ++ (L₃ ++ L)) ++ (Xb ++ (R ++ R₃)) by simp)
        (vGlue et cm ct)) cb) =
      (cm ≫ inWord (o := lineLetter) (Xb ++ R) L (List.append_assoc Xb R _).symm
          (show Xb ++ (R ++ ((R₃ ++ (τ ++ L₃)) ++ L)) = (Xb ++ R) ++ ((R₃ ++ (τ ++ L₃)) ++ L) from
            (List.append_assoc Xb R _).symm)
          (linePairing.bend Xt (show Xt' ++ (R₃ ++ (τ ++ L₃)) =
            revFlip opposite Xt ++ (R₃ ++ (τ ++ L₃)) by rw [et]; rfl) ct)) ≫
        inWord (o := lineLetter) [] (R ++ ((R₃ ++ (τ ++ L₃)) ++ L)) (by simp)
          (show ((L₁ ++ (β ++ R₁)) ++ (R ++ R₃)) ++ (τ ++ (L₃ ++ L)) =
            [] ++ ((L₁ ++ (β ++ R₁)) ++ (R ++ ((R₃ ++ (τ ++ L₃)) ++ L))) by simp)
          (linePairing.bend Xb (show Xb' ++ (L₁ ++ (β ++ R₁)) =
            revFlip opposite Xb ++ (L₁ ++ (β ++ R₁)) by rw [eb]; rfl) cb) := by
  simp only [vGlue]
  rw [linePairing.turn_comp (U := τ ++ (L₃ ++ L)) (V := Xb ++ (R ++ R₃)) (T := []) (W := R ++ R₃)
    (B := (R ++ R₃) ++ (τ ++ (L₃ ++ L))) (by simp)
    (show Xb ++ ((R ++ R₃) ++ (τ ++ (L₃ ++ L))) = (Xb ++ (R ++ R₃)) ++ (τ ++ (L₃ ++ L)) by simp)
    _ rfl _ _ (by simp) (by simp) (by simp) rfl rfl (by simp), linePairing_isCyclic, Category.assoc,
    Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

end BordismPresentation.StringNets
