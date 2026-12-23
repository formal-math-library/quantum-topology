import Canon.Lemmas.Bicategory.Semistrict.Word.Turn

/-!
# The right-over twist as a cell

The right-over twist of a 1-morphism `g` is the cell `mateUnit` of `g` and its chosen adjoint,
whiskered with the left mate, followed by the counit of the left mate.

## Main results

* `Pivotal.twist_eq_mateUnit`: the twist in terms of `mateUnit`.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

open Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X : B}

/-- The bend of the 1-morphism of a word, tensored on the left. -/
theorem eval_bend_tensL (Z : B) (p : M.Word [A] [X]) :
    HEq (((p.tensR [V.dualObj X]).append (V.evWord X)).tensL [Z]).eval
      ((M.tensorLeft Z).obj ((M.tensorRight (V.dualObj X)).obj p.eval) ≫
        (M.tensorLeft Z).obj (V.ev X) ≫ eqToHom (M.tensorObj_unit_right Z)) := by
  rw [← Strict.assoc]
  refine HEq.trans ?_ (hom_comp_eqToHom_heq _ _).symm
  refine (eval_tensL_heq _ _).trans ((M.tensorLeft_obj_congr rfl rfl rfl
    ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl (eval_tensR_heq p _)
      (eval_letter (a := [X, V.dualObj X]) (c := []) (V.ev X))))).trans ?_)
  exact heq_of_eq (M.tensorLeft_comp _ _ _)

/-- The right mate of the 1-morphism of a word, as a word. -/
theorem rightMate_heq {f : A ⟶ X} {p : M.Word [A] [X]} (hp : f = p.eval) :
    HEq (rightMate M V.dualObj V.coev V.ev f) (((V.coevWord A).tensR [V.dualObj X]).append
      (((p.tensR [V.dualObj X]).append (V.evWord X)).tensL [V.dualObj A])).eval := by
  subst hp
  refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_ (heq_of_eq (eval_append _ _).symm))
  exact comp_heq_comp (M.tensorObj_unit_left _) (M.tensorObj_assoc _ _ _) rfl
    ((eval_tensR_heq (V.coevWord A) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj A, A]) (V.coev A)))).symm
    ((eqToHom_comp_hom_heq _ _).trans (V.eval_bend_tensL _ p).symm)

/-- The right mate of a 2-morphism between the 1-morphisms of two words, as a cell. -/
theorem rightMateMap_heq {f f' : A ⟶ X} {p p' : M.Word [A] [X]} {c : Cell p p'} {α : f ⟶ f'}
    (hp : f = p.eval) (hp' : f' = p'.eval) (hc : HEq α c) :
    HEq (rightMateMap M V.dualObj V.coev V.ev α)
      (Cell.pre ((V.coevWord A).tensR [V.dualObj X])
        (Cell.tensL [V.dualObj A] (Cell.post (c.tensR [V.dualObj X]) (V.evWord X)))) := by
  subst hp hp'
  obtain rfl := eq_of_heq hc
  have hev := eval_letter (M := M) (a := [X, V.dualObj X]) (c := []) (V.ev X)
  have hw : ∀ q : M.Word [A] [X], HEq ((q.tensR [V.dualObj X]).append (V.evWord X)).eval
      ((M.tensorRight (V.dualObj X)).obj q.eval ≫ V.ev X) := fun q =>
    (heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl (eval_tensR_heq q _) hev)
  refine (eqToHom_whiskerLeft_heq _ _).trans (HEq.trans ?_ (Cell.pre_heq _ _).symm)
  refine whiskerLeft_cell_heq (M.tensorObj_unit_left _)
    (M.tensorObj_assoc _ _ _) rfl
    ((eval_tensR_heq (V.coevWord A) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj A, A]) (V.coev A)))).symm
    ((eqToHom_comp_hom_heq _ _).trans (V.eval_bend_tensL _ p).symm)
    ((eqToHom_comp_hom_heq _ _).trans (V.eval_bend_tensL _ p').symm) ?_
  refine (eqToHom_whiskerLeft_heq _ _).trans (HEq.trans ?_ (Cell.tensL_heq _ _).symm)
  refine HEq.trans ?_ (M.tensorLeft_map_congr rfl rfl rfl (hw p) (hw p')
    ((Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl (eval_tensR_heq p _)
      (eval_tensR_heq p' _) (Cell.tensR_heq α _) hev))).symm
  refine HEq.trans ?_ (heq_of_eq (M.tensorLeft_whiskerRight _ _ _).symm)
  refine HEq.trans ?_ (eqToHom_conj_cell_heq _ _ _).symm
  exact whiskerRight_cell_heq rfl rfl (M.tensorObj_unit_right _).symm HEq.rfl HEq.rfl HEq.rfl
    (hom_comp_eqToHom_heq _ _)

/-- The first four factors of the right-over twist of `g`. -/
def twistStart (g : A ⟶ X) :
    Cell (Word.nil [V.dualObj X]) (((V.coevWord A).tensR [V.dualObj X]).append
      (((V.rightMateWord (P.dual g)).tensR [A, V.dualObj X]).append
        ((V.bendWord g).tensL [V.dualObj X]))) :=
  (V.cuspDCell X).hom ≫
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) (Cell.tensL [V.dualObj X]
      (Cell.post ((isDual_letter (a := [A]) (c := [X]) g _ rfl).symm.unit.tensR [V.dualObj X])
        (V.evWord X))) ≫
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) (Cell.tensL [V.dualObj X]
      (Cell.post (Cell.tensR (Cell.pre (letter₁ (P.dual g))
          (Cell.post (V.cuspCCell A).inv (letter₁ g))) [V.dualObj X]) (V.evWord X))) ≫
    Cell.post (Cell.tensR (unslide ((V.coevWord X).append
        ((letter₁ (P.dual g)).tensL [V.dualObj X])) (V.coevWord A)) [V.dualObj X])
      (((V.evWord A).tens [V.dualObj X] [A, V.dualObj X]).append
        ((V.bendWord g).tensL [V.dualObj X]))

/-- The six factors of the right-over twist are the 2-morphisms of cells. -/
theorem twist_heq {g : A ⟶ X}
    {θ : leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g ⟶
      rightMate M V.dualObj V.coev V.ev g}
    (hθ : IsRightOverTwist M V.dualObj V.coev V.ev V.dualObj_dualObj P V.cuspC V.cuspD g θ) :
    HEq θ (Cell.post (V.twistStart g) (V.leftMateWord g) ≫
      Cell.pre (((V.coevWord A).tensR [V.dualObj X]).append
          ((V.rightMateWord (P.dual g)).tensR [A, V.dualObj X]))
        (slide (V.leftMateWord g) (V.bendWord g)) ≫
      Cell.pre ((V.coevWord A).tensR [V.dualObj X])
        (Cell.post
          ((V.isDual_rightMateWord (P.dual_dual g)).symm.counit.tensR [A, V.dualObj X])
          ((V.bendWord g).tensL [V.dualObj A]))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := hθ
  let L := V.leftMateWord g
  refine HEq.trans ?_ (heq_of_eq ((congrArg (· ≫ _) ((Cell.post_comp _ _ L).trans
    (congrArg (_ ≫ ·) ((Cell.post_comp _ _ L).trans (congrArg (_ ≫ ·)
      (Cell.post_comp _ _ L)))))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).symm
  let u := (V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])
  have hL : HEq L.eval (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g) :=
    heq_of_eq (V.eval_leftMateWord g)
  have hg := eval_letter (M := M) (a := [A]) (c := [X]) g
  have hk := eval_letter (M := M) (a := [X]) (c := [A]) (P.dual g)
  have hS := V.eval_snakeWord A
  have hk₂ : P.dual g ≫ P.dual (P.dual g) = ((letter₁ (P.dual g)).append (letter₁ g)).eval :=
    eq_of_heq ((comp_heq_comp rfl rfl rfl hk.symm ((heq_of_eq (P.dual_dual g)).trans hg.symm)).trans
      (heq_of_eq (eval_append _ _).symm))
  have hk₃ : P.dual g ≫ 𝟙 A ≫ g = ((letter₁ (P.dual g)).append (letter₁ g)).eval :=
    eq_of_heq ((comp_heq_comp rfl rfl rfl hk.symm ((heq_of_eq (Strict.id_comp g)).trans
      hg.symm)).trans (heq_of_eq (eval_append _ _).symm))
  have hk₄ : P.dual g ≫ snake M V.dualObj V.coev V.ev A ≫ g =
      ((letter₁ (P.dual g)).append ((V.snakeWord A).append (letter₁ g))).eval :=
    eq_of_heq ((comp_heq_comp rfl rfl rfl hk.symm ((comp_heq_comp rfl rfl rfl (heq_of_eq hS.symm)
      hg.symm).trans (heq_of_eq (eval_append _ _).symm))).trans
        (heq_of_eq (eval_append _ _).symm))
  have hm : ∀ {f : V.dualObj X ⟶ V.dualObj X} {w : M.Word [V.dualObj X] [V.dualObj X]},
      HEq f w.eval → HEq (f ≫ leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g)
        (w.append L).eval := fun hw =>
    (comp_heq_comp rfl rfl rfl hw hL.symm).trans (heq_of_eq (eval_append _ _).symm)
  have hR := heq_of_eq (V.eval_rightMateWord g).symm
  have hu : HEq u.eval (V.coev X ≫ (M.tensorLeft (V.dualObj X)).obj (P.dual g)) :=
    (heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj X, X]) (V.coev X))
      ((eval_tensL_heq _ _).trans (M.tensorLeft_obj_congr rfl rfl rfl hk)))
  let iA := V.coevWord A
  let T := V.bendWord g
  let W := ((V.evWord A).tens [V.dualObj X] [A, V.dualObj X]).append (T.tensL [V.dualObj X])
  have hT : HEq T.eval ((M.tensorRight (V.dualObj X)).obj g ≫ V.ev X) :=
    heq_of_eq (V.eval_bendWord g)
  have hi := eval_letter (M := M) (a := []) (c := [V.dualObj A, A]) (V.coev A)
  have hTL : ∀ Z : B, HEq (T.tensL [Z]).eval ((M.tensorLeft Z).obj
      ((M.tensorRight (V.dualObj X)).obj g) ≫ (M.tensorLeft Z).obj (V.ev X) ≫
        eqToHom (M.tensorObj_unit_right Z)) := fun Z =>
    (V.eval_bend_tensL Z (letter₁ g)).trans (comp_heq_comp rfl rfl rfl
      (M.tensorLeft_obj_congr rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl hg)) HEq.rfl)
  have hW : HEq (eqToHom (by simp only [M.tensorObj_assoc] :
        M.tensorObj (M.tensorObj (M.tensorObj (V.dualObj X) A) (M.tensorObj (V.dualObj A) A))
            (V.dualObj X) =
          M.tensorObj (V.dualObj X) (M.tensorObj (M.tensorObj A (V.dualObj A))
            (M.tensorObj A (V.dualObj X)))) ≫
      (M.tensorLeft (V.dualObj X)).obj
        ((M.tensorRight (M.tensorObj A (V.dualObj X))).obj (V.ev A)) ≫
      eqToHom (congrArg (M.tensorObj (V.dualObj X))
        (M.tensorObj_unit_left (M.tensorObj A (V.dualObj X)))) ≫
      (M.tensorLeft (V.dualObj X)).obj ((M.tensorRight (V.dualObj X)).obj g) ≫
      (M.tensorLeft (V.dualObj X)).obj (V.ev X) ≫
      eqToHom (M.tensorObj_unit_right (V.dualObj X)) ≫
      leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g) (W.append L).eval := by
    refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_ (heq_of_eq
      (eval_append ((V.evWord A).tens [V.dualObj X] [A, V.dualObj X])
        ((T.tensL [V.dualObj X]).append L))).symm)
    refine comp_heq_comp (by simp only [M.tensorObj_assoc]; rfl)
      (congrArg _ (M.tensorObj_unit_left _)) rfl ?_ ((eqToHom_comp_hom_heq _ _).trans ?_)
    · exact (M.tensorLeft_obj_congr rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl
        (eval_letter (a := [A, V.dualObj A]) (c := []) (V.ev A)).symm)).trans
          ((M.tensorBetween_obj [V.dualObj X] [A, V.dualObj X] (V.evWord A).eval).symm.trans
            (heq_of_eq (eval_tens _ _ (V.evWord A)).symm))
    · refine HEq.trans ?_ (heq_of_eq (eval_append (T.tensL [V.dualObj X]) L)).symm
      refine HEq.trans ?_ (comp_heq_comp rfl rfl rfl (hTL _).symm hL.symm)
      exact heq_of_eq ((congrArg (_ ≫ ·) (Strict.assoc _ _ _).symm).trans
        (Strict.assoc _ _ _).symm)
  have hp : HEq (eqToHom (M.tensorObj_unit_left (V.dualObj X)).symm ≫
      (M.tensorRight (V.dualObj X)).obj (V.coev A) ≫
      eqToHom (M.tensorObj_assoc (V.dualObj A) A (V.dualObj X)) ≫
      (M.tensorRight (M.tensorObj A (V.dualObj X))).obj
        (rightMate M V.dualObj V.coev V.ev (P.dual g)))
      ((iA.tensR [V.dualObj X]).append
        ((V.rightMateWord (P.dual g)).tensR [A, V.dualObj X])).eval := by
    refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_ (heq_of_eq (eval_append _ _)).symm)
    refine comp_heq_comp (M.tensorObj_unit_left _) (M.tensorObj_assoc _ _ _) rfl ?_ ?_
    · exact ((eval_tensR_heq iA [V.dualObj X]).trans
        (M.tensorRight_obj_congr rfl rfl rfl hi)).symm
    · exact (eqToHom_comp_hom_heq _ _).trans ((eval_tensR_heq _ [A, V.dualObj X]).trans
        (M.tensorRight_obj_congr rfl rfl rfl (heq_of_eq (V.eval_rightMateWord _)))).symm
  have hs₁ : HEq ((M.tensorRight (V.dualObj X)).obj
      ((M.tensorRight M.tensorUnit).obj (V.coev X ≫ (M.tensorLeft (V.dualObj X)).obj (P.dual g)) ≫
        (M.tensorLeft (M.tensorObj (V.dualObj X) A)).obj (V.coev A)))
      ((slideTarget u iA).tensR [V.dualObj X]).eval :=
    ((eval_tensR_heq (slideTarget u iA) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl
      (by simp only [tensorList, List.nil_append, M.tensorObj_unit_left])
      (M.tensorList_append [V.dualObj X, A] [V.dualObj A, A])
      ((eval_slideTarget_heq u iA).trans (comp_heq_comp rfl rfl rfl
        (M.tensorRight_obj_congr rfl rfl rfl hu) (M.tensorLeft_obj_congr rfl rfl rfl hi))))).symm
  have hs₂ : HEq ((M.tensorRight (V.dualObj X)).obj
      ((M.tensorLeft M.tensorUnit).obj (V.coev A) ≫
        (M.tensorRight (M.tensorObj (V.dualObj A) A)).obj
          (V.coev X ≫ (M.tensorLeft (V.dualObj X)).obj (P.dual g))))
      ((slideSource u iA).tensR [V.dualObj X]).eval :=
    ((eval_tensR_heq (slideSource u iA) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl
      (by simp only [tensorList, List.nil_append, M.tensorObj_unit_left])
      (M.tensorList_append [V.dualObj X, A] [V.dualObj A, A])
      ((eval_slideSource_heq u iA).trans (comp_heq_comp rfl rfl rfl
        (M.tensorLeft_obj_congr rfl rfl rfl hi) (M.tensorRight_obj_congr rfl rfl rfl hu))))).symm
  have hd₀ : M.tensorObj (M.tensorObj M.tensorUnit M.tensorUnit) (V.dualObj X) = V.dualObj X := by
    rw [M.tensorObj_unit_left, M.tensorObj_unit_left]
  have hd₁ : M.tensorObj (M.tensorObj (M.tensorObj (V.dualObj X) A)
      (M.tensorObj (V.dualObj A) A)) (V.dualObj X) =
      M.tensorList [V.dualObj X, A, V.dualObj A, A, V.dualObj X] := by
    simp only [tensorList, M.tensorObj_assoc]
  refine conj_cons_cell_heq rfl rfl h₁ ?a₁ ?a₂ ?a₃ ?xa
    (conj_cons_cell_heq rfl rfl h₂ ?b₁ ?b₂ ?b₃ ?xb
      (conj_cons_cell_heq rfl rfl h₃ ?c₁ ?c₂ ?c₃ ?xc
        (conj_cons_cell_heq rfl rfl h₄ ?d₁ ?d₂ ?d₃ ?xd
          (conj_cons_cell_heq rfl rfl h₅ ?e₁ ?e₂ ?e₃ ?xe
            ((eqToHom_conj_cell_heq h₆ h₇ _).trans ?xf)))))
  case a₁ => exact hm HEq.rfl
  case a₂ => exact hm (heq_of_eq (V.eval_dualSnakeWord X).symm)
  case a₃ => exact hR
  case b₃ => exact hR
  case c₃ => exact hR
  case d₃ => exact hR
  case e₃ => exact hR
  case b₁ => exact hm (V.rightMate_heq (p := Word.nil [X]) rfl)
  case b₂ => exact hm (V.rightMate_heq hk₂)
  case c₁ => exact hm (V.rightMate_heq hk₃)
  case c₂ => exact hm (V.rightMate_heq hk₄)
  case xa =>
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    exact whiskerRight_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq (V.eval_dualSnakeWord X).symm)
      (V.cuspDCell_heq X).symm hL.symm
  case xb =>
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq rfl rfl rfl ?_ ?_ ?_ hL.symm
    · exact V.rightMate_heq (p := Word.nil [X]) rfl
    · exact V.rightMate_heq hk₂
    · exact V.rightMateMap_heq (p := Word.nil [X]) rfl hk₂
        ((P.toPlanarPivotal.unit_heq rfl rfl hk.symm).trans
          (IsDual.unit_heq _).symm)
  case xc =>
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq rfl rfl rfl (V.rightMate_heq hk₃) (V.rightMate_heq hk₄) ?_
      hL.symm
    refine V.rightMateMap_heq hk₃ hk₄ (HEq.trans ?_ (Cell.pre_heq _ _).symm)
    exact whiskerLeft_cell_heq rfl rfl rfl hk.symm
      ((comp_heq_comp rfl rfl rfl HEq.rfl hg.symm).trans
        (heq_of_eq (eval_append (Word.nil [A]) (letter₁ g)).symm))
      ((comp_heq_comp rfl rfl rfl (heq_of_eq hS.symm) hg.symm).trans
        (heq_of_eq (eval_append _ _).symm))
      ((whiskerRight_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq hS.symm)
        (V.cuspCCell_inv_heq A).symm hg.symm).trans (Cell.post_heq _ _).symm)
  case d₁ =>
    refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_
      (heq_of_eq (eval_append ((slideTarget u iA).tensR [V.dualObj X]) (W.append L))).symm)
    exact comp_heq_comp hd₀ hd₁ rfl hs₁ hW
  case d₂ =>
    refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_
      (heq_of_eq (eval_append ((slideSource u iA).tensR [V.dualObj X]) (W.append L))).symm)
    exact comp_heq_comp hd₀ hd₁ rfl hs₂ hW
  case xd =>
    refine (eqToHom_whiskerLeft_heq _ _).trans (HEq.trans ?_ (Cell.post_post _ W L).symm)
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq hd₀ hd₁ rfl hs₁ hs₂
      (HEq.trans ?_ (Cell.tensR_heq (unslide u iA) [V.dualObj X]).symm) hW
    refine M.tensorRight_map_congr rfl ?_
      (M.tensorList_append [V.dualObj X, A] [V.dualObj A, A]).symm
      ?_ ?_ (inv_cell_heq ?_ ?_ ?_ ?_ (HEq.trans ?_ (slide_heq u iA).symm))
    all_goals first
      | exact (M.tensorList_append [V.dualObj X, A] [V.dualObj A, A]).symm
      | exact (M.tensorList_append ([] : List B) []).symm
      | exact interchange_heq_congr rfl rfl rfl rfl hu.symm hi.symm
      | exact ((eval_slideSource_heq u iA).trans (comp_heq_comp rfl rfl rfl
          (M.tensorLeft_obj_congr rfl rfl rfl hi) (M.tensorRight_obj_congr rfl rfl rfl hu))).symm
      | exact ((eval_slideTarget_heq u iA).trans (comp_heq_comp rfl rfl rfl
          (M.tensorRight_obj_congr rfl rfl rfl hu) (M.tensorLeft_obj_congr rfl rfl rfl hi))).symm
  case e₁ =>
    refine (comp_heq_comp rfl ?_ rfl hp ((hom_comp_eqToHom_heq _ _).trans (HEq.trans ?_
      (eval_slideSource_heq L T).symm))).trans (heq_of_eq (eval_append _ _).symm)
    · rfl
    · exact comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl hT.symm)
        (M.tensorRight_obj_congr rfl rfl rfl hL.symm)
  case e₂ =>
    refine (comp_heq_comp rfl ?_ rfl hp ((hom_comp_eqToHom_heq _ _).trans (HEq.trans ?_
      (eval_slideTarget_heq L T).symm))).trans (heq_of_eq (eval_append _ _).symm)
    · rfl
    · exact comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl hL.symm)
        (M.tensorLeft_obj_congr rfl rfl rfl hT.symm)
  case xe =>
    refine HEq.trans ?_ (Cell.pre_heq _ _).symm
    refine whiskerLeft_cell_heq rfl rfl rfl hp ?_ ?_ ((whiskerRight_eqToHom_heq _ _).trans
      (HEq.trans ?_ (slide_heq L T).symm))
    · exact (hom_comp_eqToHom_heq _ _).trans ((comp_heq_comp rfl rfl rfl
        (M.tensorLeft_obj_congr rfl rfl rfl hT.symm)
        (M.tensorRight_obj_congr rfl rfl rfl hL.symm)).trans (eval_slideSource_heq L T).symm)
    · exact (hom_comp_eqToHom_heq _ _).trans ((comp_heq_comp rfl rfl rfl
        (M.tensorRight_obj_congr rfl rfl rfl hL.symm)
        (M.tensorLeft_obj_congr rfl rfl rfl hT.symm)).trans (eval_slideTarget_heq L T).symm)
    · exact interchange_heq_congr rfl rfl rfl rfl hL.symm hT.symm
  case xf =>
    let h := V.isDual_rightMateWord (P.dual_dual g)
    have hc₁ : P.dual (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g) ≫
        leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g =
        ((V.rightMateWord (P.dual g)).append L).eval :=
      eq_of_heq ((comp_heq_comp rfl rfl rfl ((P.toPlanarPivotal.dual_heq rfl rfl hL.symm).trans
        (heq_of_eq (IsDual.symm h))) hL.symm).trans (heq_of_eq (eval_append _ _).symm))
    let ε := h.symm.counit
    let R' := V.rightMateWord (P.dual g)
    have hε₁ := (M.tensorRight_obj_congr (A := M.tensorList [A, V.dualObj X]) rfl rfl rfl
      (heq_of_eq hc₁)).trans (eval_tensR_heq (R'.append L) [A, V.dualObj X]).symm
    have hε₂ := (eval_tensR_heq (Word.nil (M := M) [V.dualObj A]) [A, V.dualObj X]).symm
    have hT' := (hTL (V.dualObj A)).symm
    refine HEq.trans ?_ (Cell.pre_heq _ _).symm
    refine whiskerLeft_cell_heq rfl rfl rfl
      ((eqToHom_conj_hom_heq _ _ _).trans ((eval_tensR_heq iA [V.dualObj X]).trans
        (M.tensorRight_obj_congr rfl rfl rfl hi)).symm)
      ((comp_heq_comp rfl rfl rfl hε₁ hT').trans (heq_of_eq
        (eval_append ((R'.append L).tensR [A, V.dualObj X]) (T.tensL [V.dualObj A])).symm))
      ((comp_heq_comp rfl rfl rfl hε₂ hT').trans (heq_of_eq
        (eval_append ((Word.nil [V.dualObj A]).tensR [A, V.dualObj X])
          (T.tensL [V.dualObj A])).symm)) ?_
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq rfl rfl rfl hε₁ hε₂
      (HEq.trans ?_ (Cell.tensR_heq ε [A, V.dualObj X]).symm) hT'
    exact M.tensorRight_map_congr rfl rfl rfl (heq_of_eq hc₁) HEq.rfl
      ((P.toPlanarPivotal.counit_heq rfl rfl hL.symm).trans (IsDual.counit_heq h.symm).symm)

/-- The interchanger of the bend and the right mate of the chosen adjoint, in two steps. -/
theorem unslide_rightMateWord (g : A ⟶ X) :
    unslide (V.rightMateWord (P.dual g)) (V.bendWord g) =
      Cell.pre (((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])).tensR
          [V.dualObj A, A, V.dualObj X])
        (Cell.tensL [V.dualObj X] (unslide (V.evWord A) (V.bendWord g))) ≫
      Cell.post (unslide ((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X]))
          ((V.bendWord g).tensL [V.dualObj A]))
        ((V.evWord A).tensL [V.dualObj X]) := by
  let u := (V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])
  let e := V.evWord A
  let T := V.bendWord g
  have h : slideIso (V.rightMateWord (P.dual g)) T =
      Cell.postIso (slideIso u (T.tensL [V.dualObj A])) (e.tensL [V.dualObj X]) ≪≫
        Cell.preIso (u.tensR [V.dualObj A, A, V.dualObj X])
          (Cell.tensIso [V.dualObj X] [] (slideIso e T)) := by
    refine Iso.ext ((eq_of_heq (slide_append_left (u.tensR [V.dualObj A])
      (e.tensL [V.dualObj X]) T)).trans (congrArg₂ (· ≫ ·) ?_ ?_))
    · exact congrArg (fun c => Cell.post c (e.tensL [V.dualObj X]))
        (eq_of_heq (slide_tensR_tensL [V.dualObj A] u T))
    · exact (eq_of_heq (Cell.cast_heq _ _ _)).trans (congrArg (Cell.pre _)
        (eq_of_heq (slide_tensL [V.dualObj X] e T)))
  exact congrArg Iso.inv h

/-- The interchanger of a right mate and a cofold followed by the chosen adjoint, in two ways. -/
theorem unslide_coev_rightMateWord (g : A ⟶ X) :
    Cell.pre ((V.coevWord X).tensR [V.dualObj X])
        (Cell.tensL [V.dualObj X] (unslide (letter₁ (P.dual g)) (V.rightMateWord g))) ≫
      Cell.post (unslide (V.coevWord X) (V.rightMateWord g))
        ((letter₁ (P.dual g)).tens [V.dualObj X] [V.dualObj A]) =
    Cell.post (Cell.tensR (unslide ((V.coevWord X).append
        ((letter₁ (P.dual g)).tensL [V.dualObj X])) (V.coevWord A)) [V.dualObj X])
      ((V.bendWord g).tensL [V.dualObj X, A, V.dualObj A]) ≫
    Cell.pre ((V.coevWord A).tensR [V.dualObj X])
      (unslide ((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X]))
        ((V.bendWord g).tensL [V.dualObj A])) := by
  let k := letter₁ (M := M) (P.dual g)
  let i := V.coevWord X
  let u := i.append (k.tensL [V.dualObj X])
  let R := V.rightMateWord g
  let T := (V.bendWord g).tensL [V.dualObj A]
  let iA := V.coevWord A
  have h₁ : slideIso u R = Cell.postIso (slideIso i R) (k.tens [V.dualObj X] [V.dualObj A]) ≪≫
      Cell.preIso (i.tensR [V.dualObj X]) (Cell.tensIso [V.dualObj X] [] (slideIso k R)) :=
    Iso.ext ((eq_of_heq (slide_append_left i (k.tensL [V.dualObj X]) R)).trans
      (congrArg (_ ≫ ·) ((eq_of_heq (Cell.cast_heq _ _ _)).trans (congrArg (Cell.pre _)
        (eq_of_heq (slide_tensL [V.dualObj X] k R))))))
  have h₂ : slideIso u R = Cell.preIso (iA.tensR [V.dualObj X]) (slideIso u T) ≪≫
      Cell.postIso (Cell.tensIso [] [V.dualObj X] (slideIso u iA))
        ((V.bendWord g).tensL [V.dualObj X, A, V.dualObj A]) :=
    Iso.ext ((eq_of_heq (slide_append_right u (iA.tensR [V.dualObj X]) T)).trans
      (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.cast_heq _ _ _))
        (congrArg (fun c => Cell.post c _) (eq_of_heq (slide_tensR [V.dualObj X] u iA)))))
  exact congrArg Iso.inv (h₁.symm.trans h₂)

/-- The insertion of the inverse cusp of `A` in the twist, whiskered with the turned letters. -/
theorem twist_cusp_insert (g : A ⟶ X) :
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) (Cell.tensL [V.dualObj X] (Cell.post
      (Cell.tensR (Cell.pre (letter₁ (P.dual g)) (Cell.post (V.cuspCCell A).inv (letter₁ g)))
        [V.dualObj X]) (V.evWord X))) =
      Cell.pre (((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])).tensR
          [V.dualObj X])
        (Cell.tensL [V.dualObj X] (Cell.post (Cell.tensR (V.cuspCCell A).inv [V.dualObj X])
          (V.bendWord g))) := by
  let i := (V.coevWord X).tensR [V.dualObj X]
  let k := letter₁ (M := M) (P.dual g)
  let u := (V.coevWord X).append (k.tensL [V.dualObj X])
  let Ci := (V.cuspCCell A).inv
  let T := V.bendWord g
  let Z := Cell.tensL [V.dualObj X] (Cell.post (Cell.tensR Ci [V.dualObj X]) T)
  have h : Cell.post (Cell.tensR (Cell.pre k (Cell.post Ci (letter₁ g))) [V.dualObj X])
      (V.evWord X) =
      Cell.pre (k.tensR [V.dualObj X]) (Cell.post (Cell.tensR Ci [V.dualObj X]) T) := by
    have h₀ : Cell.tensR (Cell.pre k (Cell.post Ci (letter₁ g))) [V.dualObj X] =
        Cell.pre (k.tensR [V.dualObj X])
          (Cell.post (Cell.tensR Ci [V.dualObj X]) ((letter₁ g).tensR [V.dualObj X])) :=
      (eq_of_heq (Cell.tens_pre [] [V.dualObj X] k (Cell.post Ci (letter₁ g)))).trans
        (congrArg (Cell.pre (k.tensR [V.dualObj X]))
          (eq_of_heq (Cell.tens_post [] [V.dualObj X] Ci (letter₁ g))))
    refine (congrArg (fun c => Cell.post c (V.evWord X)) h₀).trans ?_
    refine (eq_of_heq (Cell.pre_post _ _ _)).trans (congrArg (Cell.pre (k.tensR [V.dualObj X])) ?_)
    exact eq_of_heq (Cell.post_post _ _ _)
  refine (congrArg (fun c => Cell.pre i (Cell.tensL [V.dualObj X] c)) h).trans ?_
  refine (congrArg (Cell.pre i) ?_).trans (eq_of_heq (Cell.pre_pre i
    (k.tens [V.dualObj X] [V.dualObj X]) Z))
  exact eq_of_heq (Cell.tens_pre [V.dualObj X] [] (k.tensR [V.dualObj X]) _)

/-- The inverse unfolding of `g`, whiskered with the turned letters, in two steps. -/
theorem twist_unfold_inv (g : A ⟶ X) :
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) (Cell.tensL [V.dualObj X]
      (Cell.pre ((letter₁ (P.dual g)).tensR [V.dualObj X]) (V.unfoldIso g).inv)) =
      Cell.pre (((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])).tensR
          [V.dualObj X])
        (Cell.tensL [V.dualObj X] (Cell.post (Cell.tensR (V.cuspCCell A).inv [V.dualObj X])
          (V.bendWord g))) ≫
      Cell.pre ((((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X])).tensR
          [V.dualObj X]).append ((V.coevWord A).tens [V.dualObj X, A] [V.dualObj X]))
        (Cell.tensL [V.dualObj X] (unslide (V.evWord A) (V.bendWord g))) := by
  let i := (V.coevWord X).tensR [V.dualObj X]
  let k := letter₁ (M := M) (P.dual g)
  let u := (V.coevWord X).append (k.tensL [V.dualObj X])
  let Y := Cell.tensL [V.dualObj X] (unslide (V.evWord A) (V.bendWord g))
  refine ((congrArg (Cell.pre i) (eq_of_heq (Cell.tens_pre [V.dualObj X] [] _ _))).trans
    (eq_of_heq (Cell.pre_pre _ _ _))).trans ?_
  refine (congrArg (Cell.pre (u.tensR [V.dualObj X]))
    (Cell.tens_comp [V.dualObj X] [] _ _)).trans ((Cell.pre_comp _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) ((congrArg (Cell.pre _) (eq_of_heq (Cell.tens_pre _ _ _ _))).trans
    (eq_of_heq (Cell.pre_pre _ _ Y)))

/-- The last interchanger of `mateUnit` in two steps. -/
theorem twist_unslide (g : A ⟶ X) :
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) (Cell.tensL [V.dualObj X]
      (Cell.post (unslide (letter₁ (P.dual g)) (V.rightMateWord g)) (V.evWord A))) ≫
      Cell.post (unslide (V.coevWord X) (V.rightMateWord g))
        ((V.bendWord (P.dual g)).tensL [V.dualObj X]) =
      Cell.post (Cell.tensR (unslide ((V.coevWord X).append
          ((letter₁ (P.dual g)).tensL [V.dualObj X])) (V.coevWord A)) [V.dualObj X])
        (((V.bendWord g).tensL [V.dualObj X, A, V.dualObj A]).append
          ((V.evWord A).tensL [V.dualObj X])) ≫
        Cell.pre ((V.coevWord A).tensR [V.dualObj X])
          (Cell.post (unslide ((V.coevWord X).append ((letter₁ (P.dual g)).tensL [V.dualObj X]))
            ((V.bendWord g).tensL [V.dualObj A])) ((V.evWord A).tensL [V.dualObj X])) := by
  let i := (V.coevWord X).tensR [V.dualObj X]
  let k := letter₁ (M := M) (P.dual g)
  let e := V.evWord A
  let R := V.rightMateWord g
  let j := V.coevWord X
  let α := unslide k R
  let e' := e.tensL [V.dualObj X]
  let k' := k.tens [V.dualObj X] [V.dualObj A]
  have h₁ : Cell.pre i (Cell.tensL [V.dualObj X] (Cell.post α e)) =
      Cell.post (Cell.pre i (Cell.tensL [V.dualObj X] α)) e' :=
    (congrArg (Cell.pre i) (eq_of_heq (Cell.tens_post [V.dualObj X] [] α e))).trans
      (eq_of_heq (Cell.pre_post i (Cell.tensL [V.dualObj X] α) e')).symm
  have h₂ : Cell.post (unslide j R) ((V.bendWord (P.dual g)).tensL [V.dualObj X]) =
      Cell.post (Cell.post (unslide j R) k') e' :=
    (eq_of_heq (Cell.post_post (unslide j R) k' e')).symm
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  refine ((Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c e')
    (V.unslide_coev_rightMateWord g))).trans ((Cell.post_comp _ _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) (eq_of_heq (Cell.post_post _ _ _)) (eq_of_heq (Cell.pre_post _ _ _))

/-- The first four factors of the twist, moved past the bend, are `mateUnit`. -/
theorem twistStart_unslide (g : A ⟶ X) :
    V.twistStart g ≫ Cell.pre ((V.coevWord A).tensR [V.dualObj X])
        (unslide (V.rightMateWord (P.dual g)) (V.bendWord g)) =
      V.mateUnit (g := g) rfl := by
  let i := (V.coevWord X).tensR [V.dualObj X]
  let k := letter₁ (M := M) (P.dual g)
  let u := (V.coevWord X).append (k.tensL [V.dualObj X])
  let e := V.evWord A
  let R := V.rightMateWord g
  let T := V.bendWord g
  let iA := V.coevWord A
  let Ci := (V.cuspCCell A).inv
  let η : Cell (V.evWord X) ((k.tensR [V.dualObj X]).append T) :=
    Cell.post ((isDual_letter (a := [A]) (c := [X]) g _ rfl).symm.unit.tensR [V.dualObj X])
      (V.evWord X)
  let Y := Cell.tensL [V.dualObj X] (unslide e T)
  let U := Cell.tensR (unslide u iA) [V.dualObj X]
  let Ub := unslide u (T.tensL [V.dualObj A])
  let Z := Cell.tensL [V.dualObj X] (Cell.post (Cell.tensR Ci [V.dualObj X]) T)
  have h₃ : Cell.pre i (Cell.tensL [V.dualObj X] (Cell.post (Cell.tensR (Cell.pre k
      (Cell.post Ci (letter₁ g))) [V.dualObj X]) (V.evWord X))) =
      Cell.pre (u.tensR [V.dualObj X]) Z := V.twist_cusp_insert g
  let W₁ := Cell.tensL [V.dualObj X] (Cell.pre (k.tensR [V.dualObj X]) (V.unfoldIso g).inv)
  let W₂ := Cell.tensL [V.dualObj X] (Cell.post (unslide k R) e)
  have h₄ : Cell.pre i W₁ = Cell.pre (u.tensR [V.dualObj X]) Z ≫
      Cell.pre ((u.tensR [V.dualObj X]).append (iA.tens [V.dualObj X, A] [V.dualObj X])) Y :=
    V.twist_unfold_inv g
  have h₅ : Cell.pre i W₂ ≫ Cell.post (unslide (V.coevWord X) R)
      ((V.bendWord (P.dual g)).tensL [V.dualObj X]) =
      Cell.post U ((T.tensL [V.dualObj X, A, V.dualObj A]).append (e.tensL [V.dualObj X])) ≫
        Cell.pre (iA.tensR [V.dualObj X]) (Cell.post Ub (e.tensL [V.dualObj X])) :=
    V.twist_unslide g
  have h₆ : Cell.pre ((u.tensR [V.dualObj X]).append (iA.tens [V.dualObj X, A] [V.dualObj X])) Y ≫
      Cell.post U ((T.tensL [V.dualObj X, A, V.dualObj A]).append (e.tensL [V.dualObj X])) =
      Cell.post U ((e.tens [V.dualObj X] [A, V.dualObj X]).append (T.tensL [V.dualObj X])) ≫
        Cell.pre (iA.tensR [V.dualObj X]) (Cell.pre (u.tensR [V.dualObj A, A, V.dualObj X]) Y) :=
    (Cell.exchange U Y).symm.trans (congrArg (_ ≫ ·) (eq_of_heq (Cell.pre_pre _ _ Y)).symm)
  have h₇ : Cell.pre i (Cell.tensL [V.dualObj X] (V.turnCell (g := g) rfl)) =
      Cell.pre i (Cell.tensL [V.dualObj X] η) ≫ Cell.pre i W₁ ≫ Cell.pre i W₂ :=
    (congrArg (Cell.pre i) ((Cell.tens_comp _ _ _ _).trans (congrArg (_ ≫ ·)
      (Cell.tens_comp _ _ _ _)))).trans
        ((Cell.pre_comp _ _ _).trans (congrArg (_ ≫ ·) (Cell.pre_comp _ _ _)))
  have h₈ : Cell.pre i W₁ ≫ Cell.pre i W₂ ≫ Cell.post (unslide (V.coevWord X) R)
      ((V.bendWord (P.dual g)).tensL [V.dualObj X]) =
      Cell.pre (u.tensR [V.dualObj X]) Z ≫
        Cell.post U ((e.tens [V.dualObj X] [A, V.dualObj X]).append (T.tensL [V.dualObj X])) ≫
          Cell.pre (iA.tensR [V.dualObj X]) (unslide (V.rightMateWord (P.dual g)) T) := by
    refine (congrArg₂ (· ≫ ·) h₄ h₅).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₆).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    exact (Cell.pre_comp _ _ _).symm.trans
      (congrArg (Cell.pre _) (V.unslide_rightMateWord g).symm)
  refine Eq.trans ?_ (congrArg ((V.cuspDCell X).hom ≫ ·) ((congrArg (· ≫ _) h₇).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans h₈))))).symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (· ≫ _) h₃))))))

/-- The right-over twist is `mateUnit`, whiskered with the left mate, followed by the counit of
the left mate. -/
theorem twist_eq_mateUnit {g : A ⟶ X}
    {θ : leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g ⟶
      rightMate M V.dualObj V.coev V.ev g}
    (hθ : IsRightOverTwist M V.dualObj V.coev V.ev V.dualObj_dualObj P V.cuspC V.cuspD g θ)
    {Θ : Cell (V.leftMateWord g) (V.rightMateWord g)} (hΘ : HEq Θ θ) :
    Θ = Cell.post (V.mateUnit (g := g) rfl) (V.leftMateWord g) ≫
      Cell.pre (V.rightMateWord g) (V.isDual_rightMateWord (P.dual_dual g)).symm.counit := by
  let L := V.leftMateWord g
  let T := V.bendWord g
  let R' := V.rightMateWord (P.dual g)
  let iA := (V.coevWord A).tensR [V.dualObj X]
  let ε := (V.isDual_rightMateWord (P.dual_dual g)).symm.counit
  have hN : Cell.pre (R'.tensR [A, V.dualObj X]) (slide L T) ≫
      Cell.post (ε.tensR [A, V.dualObj X]) (T.tensL [V.dualObj A]) =
      Cell.post (unslide R' T) L ≫ Cell.pre (T.tensL [V.dualObj A]) ε := by
    have hs : slide (R'.append L) T = Cell.post (slide R' T) L ≫
        Cell.pre (R'.tensR [A, V.dualObj X]) (slide L T) :=
      (eq_of_heq (slide_append_left R' L T)).trans
        (congrArg (_ ≫ ·) (eq_of_heq (Cell.cast_heq _ _ _)))
    have hn : Cell.pre (T.tensL [V.dualObj A]) ε = slide (R'.append L) T ≫
        Cell.post (ε.tensR [A, V.dualObj X]) (T.tensL [V.dualObj A]) :=
      ((congrArg (Cell.pre _) (eq_of_heq (Cell.tens_nil ε)).symm).trans
        ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (eq_of_heq (slide_nil_left [V.dualObj A] T)).symm))).trans
        (slide_natural_left ε T)
    refine ((congrArg (Cell.post (unslide R' T) L ≫ ·) (hn.trans ((congrArg (· ≫ _) hs).trans
      (Category.assoc _ _ _)))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ?_).trans (Category.id_comp _)))).symm
    exact (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c L)
      (slideIso R' T).inv_hom_id).trans (Cell.post_id _ _))
  refine (eq_of_heq (hΘ.trans (V.twist_heq hθ))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ Cell.pre (V.rightMateWord g) ε)
    ((congrArg (fun c => Cell.post c L) (V.twistStart_unslide g)).symm.trans
      (Cell.post_comp _ _ _))).symm
  refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  refine ((congrArg (· ≫ _) (eq_of_heq (Cell.pre_pre iA _ (slide L T))).symm).trans
    ((Cell.pre_comp _ _ _).symm.trans (congrArg (Cell.pre iA) hN))).trans
      ((Cell.pre_comp _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_))
  · exact (eq_of_heq (Cell.pre_post _ _ _)).symm
  · exact eq_of_heq (Cell.pre_pre _ _ ε)

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
