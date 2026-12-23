import Canon.Lemmas.Bicategory.Semistrict.Word.Mate

/-!
# The unit of a pair of right mates

For a 1-morphism `g : A ⟶ X` with chosen adjoint `k`, the cusp of `X`, the unit of `k ⊣ g` and
the interchanger make a cell from the identity of `X#` to `g# ≫ k#`.  Unfolded under the fold of
`X` it is the unit of `k ⊣ g` again, by the swallowtail equation.

## Main definitions

* `Pivotal.turnCell`, `Pivotal.mateUnit`: the unfolded cell and the cell.

## Main results

* `Pivotal.mateUnit_unfold`: the unfolding of the cell.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

open Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X : B} {g : A ⟶ X} {k : X ⟶ A} (h : P.dual g = k)

/-- The unit of `k ⊣ g` under the fold of `X`, with `g` turned into its right mate. -/
def turnCell :
    Cell (V.evWord X) (((V.rightMateWord g).tensL [X]).append (V.bendWord k)) :=
  Cell.post ((isDual_letter (a := [A]) (c := [X]) g k h).symm.unit.tensR [V.dualObj X])
      (V.evWord X) ≫
    Cell.pre ((letter₁ k).tensR [V.dualObj X]) (V.unfoldIso g).inv ≫
      Cell.post (unslide (letter₁ k) (V.rightMateWord g)) (V.evWord A)

/-- The cell from the identity of `X#` to `g# ≫ k#`. -/
def mateUnit :
    Cell (Word.nil [V.dualObj X]) ((V.rightMateWord g).append (V.rightMateWord k)) :=
  (V.cuspDCell X).hom ≫
    Cell.pre ((V.coevWord X).tensR [V.dualObj X]) ((V.turnCell h).tensL [V.dualObj X]) ≫
      Cell.post (unslide (V.coevWord X) (V.rightMateWord g))
        ((V.bendWord k).tensL [V.dualObj X])

/-- The first swallowtail equation, as an equation of cells. -/
theorem swallowtail_cell (X : B) :
    Cell.post (Cell.tensL [X] (V.cuspDCell X).hom) (V.evWord X) ≫
        Cell.pre ((V.coevWord X).tens [X] [V.dualObj X]) (slide (V.evWord X) (V.evWord X)) ≫
          Cell.post (Cell.tensR (V.cuspCCell X).hom [V.dualObj X]) (V.evWord X) =
      𝟙 (V.evWord X).eval := by
  obtain ⟨h₁, h₂, h₃, h₄, H⟩ := V.swallowtail_ev X
  have hev := eval_letter (M := M) (a := [X, V.dualObj X]) (c := []) (V.ev X)
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq H).trans (id_cell_heq rfl rfl hev.symm)))
  have hu : HEq (eqToHom (congrArg (M.tensorObj X) (M.tensorObj_unit_left (V.dualObj X)).symm) ≫
      (M.tensorLeft X).obj ((M.tensorRight (V.dualObj X)).obj (V.coev X)) ≫
      eqToHom (by simp only [M.tensorObj_assoc] :
        M.tensorObj X (M.tensorObj (M.tensorObj (V.dualObj X) X) (V.dualObj X)) =
          M.tensorObj (M.tensorObj X (V.dualObj X)) (M.tensorObj X (V.dualObj X))))
      ((V.coevWord X).tens [X] [V.dualObj X]).eval := by
    refine (eqToHom_conj_hom_heq _ _ _).trans ?_
    refine (HEq.trans ?_ (M.tensorBetween_obj [X] [V.dualObj X] _).symm).trans
      (heq_of_eq (eval_tens _ _ _).symm)
    exact M.tensorLeft_obj_congr rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj X, X]) (V.coev X)).symm)
  have hX := (M.tensorList_append [X, V.dualObj X] [X, V.dualObj X]).symm
  have hD₀ := eval_tensL_heq [X] (Word.nil (M := M) [V.dualObj X])
  have hD₁ := (eval_tensL_heq [X] (V.dualSnakeWord X)).trans
    (M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (V.eval_dualSnakeWord X)))
  have hC₀ := (eval_tensR_heq (V.snakeWord X) [V.dualObj X]).trans
    (M.tensorRight_obj_congr rfl rfl rfl (heq_of_eq (V.eval_snakeWord X)))
  have hC₁ := eval_tensR_heq (Word.nil (M := M) [X]) [V.dualObj X]
  refine (conj_cons_cell_heq rfl rfl h₁ ?a₁ ?a₂ ?a₃ ?xa
    (conj_cons_cell_heq rfl rfl h₂ ?b₁ ?b₂ ?b₃ ?xb
      ((eqToHom_conj_cell_heq h₃ h₄ _).trans ?xc))).symm
  case xa =>
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq rfl rfl rfl hD₀.symm hD₁.symm ?_ hev.symm
    exact (M.tensorLeft_map_congr rfl rfl rfl (heq_of_eq rfl)
      (heq_of_eq (V.eval_dualSnakeWord X).symm) (V.cuspDCell_heq X).symm).trans
        (Cell.tensL_heq (q := Word.nil [V.dualObj X]) (q' := V.dualSnakeWord X) [X] _).symm
  case a₁ =>
    exact (comp_heq_comp rfl rfl rfl hD₀.symm hev.symm).trans (heq_of_eq (eval_append _ _).symm)
  case a₂ =>
    exact (comp_heq_comp rfl rfl rfl hD₁.symm hev.symm).trans (heq_of_eq (eval_append _ _).symm)
  case a₃ => exact hev.symm
  case b₁ =>
    refine (comp_heq_comp rfl hX rfl hu ((hom_comp_eqToHom_heq _ _).trans
      (HEq.trans ?_ (eval_slideSource_heq (V.evWord X) (V.evWord X)).symm))).trans
        (heq_of_eq (eval_append _ _).symm)
    exact comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl hev.symm)
      (M.tensorRight_obj_congr rfl rfl rfl hev.symm)
  case b₂ =>
    refine (comp_heq_comp rfl hX rfl hu ((hom_comp_eqToHom_heq _ _).trans
      (HEq.trans ?_ (eval_slideTarget_heq (V.evWord X) (V.evWord X)).symm))).trans
        (heq_of_eq (eval_append _ _).symm)
    exact comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl hev.symm)
      (M.tensorLeft_obj_congr rfl rfl rfl hev.symm)
  case b₃ => exact hev.symm
  case xb =>
    refine HEq.trans ?_ (Cell.pre_heq _ _).symm
    refine whiskerLeft_cell_heq rfl hX rfl hu ?_ ?_ ((whiskerRight_eqToHom_heq _ _).trans
      (HEq.trans ?_ (slide_heq (V.evWord X) (V.evWord X)).symm))
    · refine (hom_comp_eqToHom_heq _ _).trans
        (HEq.trans ?_ (eval_slideSource_heq (V.evWord X) (V.evWord X)).symm)
      exact comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl hev.symm)
        (M.tensorRight_obj_congr rfl rfl rfl hev.symm)
    · refine (hom_comp_eqToHom_heq _ _).trans
        (HEq.trans ?_ (eval_slideTarget_heq (V.evWord X) (V.evWord X)).symm)
      exact comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl hev.symm)
        (M.tensorLeft_obj_congr rfl rfl rfl hev.symm)
    · exact interchange_heq_congr rfl rfl rfl rfl hev.symm hev.symm
  case xc =>
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    refine whiskerRight_cell_heq rfl rfl rfl hC₀.symm hC₁.symm ?_ hev.symm
    exact (M.tensorRight_map_congr rfl rfl rfl (heq_of_eq (V.eval_snakeWord X).symm)
      (heq_of_eq rfl) (V.cuspCCell_heq X).symm).trans
        (Cell.tensR_heq (p := V.snakeWord X) (p' := Word.nil [X]) _ [V.dualObj X]).symm

/-- The cell `mateUnit` under the fold of `X`, in three steps. -/
theorem mateUnit_post :
    Cell.post ((V.mateUnit h).tensL [X]) (V.evWord X) =
      Cell.post (Cell.tensL [X] (V.cuspDCell X).hom) (V.evWord X) ≫
        Cell.pre ((V.coevWord X).tens [X] [V.dualObj X])
          (Cell.post ((V.turnCell h).tensL [X, V.dualObj X]) ((V.evWord X).tensR [])) ≫
        Cell.post (Cell.tensL [X] (unslide (V.coevWord X) (V.rightMateWord g)))
          (((V.bendWord k).tensL [X, V.dualObj X]).append (V.evWord X)) := by
  let e := V.evWord X
  let i := V.coevWord X
  let R := V.rightMateWord g
  let T := V.bendWord k
  let β := V.turnCell h
  let p := i.tens [X] [V.dualObj X]
  let D : Cell (Word.nil [X, V.dualObj X]) ((V.dualSnakeWord X).tensL [X]) :=
    Cell.tensL [X] (V.cuspDCell X).hom
  let U := Cell.tensL [X] (unslide i R)
  have hb : Cell.tensL [X] (Cell.pre (i.tensR [V.dualObj X]) (β.tensL [V.dualObj X])) =
      Cell.pre p (β.tensL [X, V.dualObj X]) :=
    (eq_of_heq (Cell.tens_pre [X] [] _ _)).trans
      (congrArg (Cell.pre p) (eq_of_heq (Cell.tens_tens [X] [] [V.dualObj X] [] β)))
  have hu : Cell.tensL [X] (Cell.post (unslide i R) (T.tensL [V.dualObj X])) =
      Cell.post U (T.tensL [X, V.dualObj X]) :=
    eq_of_heq (Cell.tens_post [X] [] _ _)
  refine (congrArg (fun c => Cell.post c e)
    ((Cell.tens_comp [X] [] (V.cuspDCell X).hom _).trans
      (congrArg (D ≫ ·) ((Cell.tens_comp [X] [] _ _).trans
        (congrArg₂ (· ≫ ·) hb hu))))).trans ?_
  refine (Cell.post_comp _ _ _).trans (congrArg (Cell.post D e ≫ ·)
    ((Cell.post_comp _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)))
  · exact eq_of_heq (Cell.pre_post p _ _)
  · exact eq_of_heq (Cell.post_post U _ _)

omit h in
/-- The inverse interchangers of `g#` with the fold and the cofold of `X` cancel the cusp of
`X`. -/
theorem unslide_cusp (g : A ⟶ X) :
    Cell.pre ((V.coevWord X).tens [X] [V.dualObj X])
        (unslide (V.evWord X) ((V.rightMateWord g).tensL [X])) ≫
      Cell.post (Cell.tensL [X] (unslide (V.coevWord X) (V.rightMateWord g)))
          ((V.evWord X).tensR [X, V.dualObj A]) ≫
        Cell.pre ((V.rightMateWord g).tensL [X])
          (Cell.tensR (V.cuspCCell X).hom [V.dualObj A]) =
      Cell.post (Cell.tensR (V.cuspCCell X).hom [V.dualObj X])
        ((V.rightMateWord g).tensL [X]) := by
  let e := V.evWord X
  let i := V.coevWord X
  let R := V.rightMateWord g
  let p := i.tens [X] [V.dualObj X]
  let C : Cell ((V.snakeWord X).tensR [V.dualObj X]) (Word.nil _) :=
    Cell.tensR (V.cuspCCell X).hom [V.dualObj X]
  let C' : Cell ((V.snakeWord X).tensR [V.dualObj A]) (Word.nil _) :=
    Cell.tensR (V.cuspCCell X).hom [V.dualObj A]
  let U := Cell.tensL [X] (unslide i R)
  let W := unslide e (R.tensL [X])
  let e' := e.tensR [X, V.dualObj A]
  have hs : slide (V.snakeWord X) R = Cell.post (Cell.tensL [X] (slide i R)) e' ≫
      Cell.pre p (slide e (R.tensL [X])) := by
    refine (eq_of_heq (slide_append_left (i.tensL [X]) (e.tensR [X]) R)).trans
      (congrArg₂ (· ≫ ·) (congrArg (fun c => Cell.post c e') (eq_of_heq (slide_tensL [X] i R)))
        ((eq_of_heq (Cell.cast_heq _ _ _)).trans
          (congrArg (Cell.pre p) (eq_of_heq (slide_tensR_tensL [X] e R)))))
  have hn : Cell.pre (R.tensL [X]) C' = slide (V.snakeWord X) R ≫ Cell.post C (R.tensL [X]) :=
    ((Category.comp_id _).symm.trans (congrArg (Cell.pre (R.tensL [X]) C' ≫ ·)
      (eq_of_heq (slide_nil_left [X] R)).symm)).trans
        (slide_natural_left (V.cuspCCell X).hom R)
  have hU : Cell.post U e' ≫ Cell.post (Cell.tensL [X] (slide i R)) e' = 𝟙 _ :=
    (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c e')
      ((Cell.tens_comp [X] [] _ _).symm.trans ((congrArg (Cell.tens [X] [])
        (slideIso i R).inv_hom_id).trans (Cell.tens_id _ _ _)))).trans (Cell.post_id _ _))
  have hW : Cell.pre p W ≫ Cell.pre p (slide e (R.tensL [X])) = 𝟙 _ :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre p)
      (slideIso e (R.tensL [X])).inv_hom_id).trans (Cell.pre_id _ _))
  refine (congrArg (fun c => Cell.pre p W ≫ Cell.post U e' ≫ c)
    (hn.trans (congrArg (· ≫ Cell.post C (R.tensL [X])) hs))).trans ?_
  refine (congrArg (fun c => Cell.pre p W ≫ c) ?_).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Cell.post C (R.tensL [X])) hW)).trans
      (Category.id_comp _))
  exact (congrArg (Cell.post U e' ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hU).trans (Category.id_comp _)))

/-- Unfolded under the fold of `X`, the cell `mateUnit` is the unit of `k ⊣ g`. -/
theorem mateUnit_unfold :
    Cell.post ((V.mateUnit h).tensL [X]) (V.evWord X) ≫
        Cell.pre ((V.rightMateWord g).tensL [X]) (V.unfoldIso k).hom =
      V.turnCell h := by
  let e := V.evWord X
  let i := V.coevWord X
  let R := V.rightMateWord g
  let T := V.bendWord k
  let β := V.turnCell h
  let Q : M.Word [X, V.dualObj X] [] := (R.tensL [X]).append T
  let p := i.tens [X] [V.dualObj X]
  let D : Cell (Word.nil [X, V.dualObj X]) ((V.dualSnakeWord X).tensL [X]) :=
    Cell.tensL [X] (V.cuspDCell X).hom
  let C : Cell ((V.snakeWord X).tensR [V.dualObj X]) (Word.nil _) :=
    Cell.tensR (V.cuspCCell X).hom [V.dualObj X]
  let C' : Cell ((V.snakeWord X).tensR [V.dualObj A]) (Word.nil _) :=
    Cell.tensR (V.cuspCCell X).hom [V.dualObj A]
  let U := Cell.tensL [X] (unslide i R)
  let W := unslide e (R.tensL [X])
  have ha : Cell.post U ((T.tensL [X, V.dualObj X]).append e) ≫
      Cell.pre (R.tensL [X]) (Cell.pre (i.tens [X] [V.dualObj A]) (slide e T)) =
      Cell.pre p (Cell.pre (R.tensL [X, V.dualObj X, X]) (slide e T)) ≫
        Cell.post U (slideTarget (a := [X, V.dualObj X]) (c := []) e T) :=
    ((congrArg (Cell.post U (slideSource (a := [X, V.dualObj X]) (c := []) e T) ≫ ·)
      (eq_of_heq (Cell.pre_pre _ _ (slide e T)))).trans (Cell.exchange U (slide e T))).trans
        (congrArg (· ≫ Cell.post U (slideTarget (a := [X, V.dualObj X]) (c := []) e T))
          (eq_of_heq (Cell.pre_pre _ _ _)).symm)
  have hb : Cell.pre (R.tensL [X, V.dualObj X, X]) (slide e T) =
      slide e Q ≫ Cell.post W T := by
    have hQ : slide e Q = Cell.pre (R.tensL [X, V.dualObj X, X]) (slide e T) ≫
        Cell.post (slide e (R.tensL [X])) T :=
      (eq_of_heq (slide_append_right e (R.tensL [X]) T)).trans
        (congrArg (· ≫ _) (eq_of_heq (Cell.cast_heq _ _ _)))
    rw [hQ]
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))).symm
    exact (Cell.post_comp _ _ _).symm.trans
      ((congrArg (fun c => Cell.post c T) (slideIso e (R.tensL [X])).hom_inv_id).trans
        (Cell.post_id _ _))
  have hc : Cell.post (β.tensL [X, V.dualObj X]) (e.tensR []) ≫ slide e Q =
      slide e e ≫ Cell.pre (e.tensR [X, V.dualObj X]) β :=
    (slide_natural_right e β).trans (congrArg (fun c => slide e e ≫ Cell.pre _ c)
      (eq_of_heq (Cell.tens_nil β)))
  have hd : Cell.pre p (Cell.post W T) ≫
      Cell.post U (slideTarget (a := [X, V.dualObj X]) (c := []) e T) ≫
      Cell.pre (R.tensL [X]) (Cell.post C' T) = Cell.post C Q := by
    let e' := e.tensR [X, V.dualObj A]
    refine (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.pre_post p W T)).symm
      (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.post_post U e' T)).symm
        (eq_of_heq (Cell.pre_post (R.tensL [X]) C' T)).symm)).trans ?_
    refine ((congrArg (Cell.post (Cell.pre p W) T ≫ ·) (Cell.post_comp _ _ _).symm).trans
      (Cell.post_comp _ _ _).symm).trans ?_
    exact (congrArg (fun c => Cell.post c T) (V.unslide_cusp g)).trans
      (eq_of_heq (Cell.post_post C _ T))
  have he : Cell.pre p (Cell.pre (e.tensR [X, V.dualObj X]) β) ≫ Cell.post C Q =
      Cell.post C e ≫ β :=
    ((congrArg (· ≫ Cell.post C Q) (eq_of_heq (Cell.pre_pre _ _ β))).trans
      (Cell.exchange C β).symm).trans (congrArg (Cell.post C e ≫ ·) (eq_of_heq (Cell.pre_nil β)))
  let S := Cell.pre (R.tensL [X, V.dualObj X, X]) (slide e T)
  have k₁ : Cell.pre p (Cell.post (β.tensL [X, V.dualObj X]) (e.tensR [])) ≫ Cell.pre p S =
      Cell.pre p (slide e e) ≫ Cell.pre p (Cell.pre (e.tensR [X, V.dualObj X]) β) ≫
        Cell.pre p (Cell.post W T) :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre p)
      (((congrArg (_ ≫ ·) hb).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ _) hc).trans (Category.assoc _ _ _)))).trans
      ((Cell.pre_comp _ _ _).trans (congrArg (_ ≫ ·) (Cell.pre_comp _ _ _))))
  have k₂ : Cell.pre (R.tensL [X]) (V.unfoldIso k).hom =
      Cell.pre (R.tensL [X]) (Cell.pre (i.tens [X] [V.dualObj A]) (slide e T)) ≫
        Cell.pre (R.tensL [X]) (Cell.post C' T) :=
    Cell.pre_comp _ _ _
  have k₃ : Cell.post D e ≫ Cell.pre p (slide e e) ≫ Cell.post C e = 𝟙 _ :=
    V.swallowtail_cell X
  refine (congrArg₂ (· ≫ ·) (V.mateUnit_post h) k₂).trans ?_
  refine (Eq.trans ?_ ((congrArg (· ≫ β) k₃).trans (Category.id_comp β)))
  refine Eq.trans ?_ ((congrArg (Cell.post D e ≫ ·) ((congrArg (Cell.pre p (slide e e) ≫ ·)
    he).trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun c => Cell.post D e ≫ Cell.pre p (slide e e) ≫
    Cell.pre p (Cell.pre (e.tensR [X, V.dualObj X]) β) ≫ c) hd)
  refine Eq.trans ?_ (congrArg (Cell.post D e ≫ ·) (((congrArg (· ≫ _) k₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))
  refine ((Category.assoc _ _ _).trans (congrArg (Cell.post D e ≫ ·) ?_))
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)).trans (Category.assoc _ _ _)

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
