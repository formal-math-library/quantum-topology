import Canon.Lemmas.Bicategory.Semistrict.Word.Fold
import Canon.Lemmas.Bicategory.Semistrict.Word.Planar

/-!
# Mates and bends as cells

Cells are whiskered and tensored as isomorphisms, the bend and the right mate act on 2-morphisms,
and a right mate under the fold of the source is isomorphic to the bend, naturally in the
1-morphism.  The chosen adjoint of a right mate is the left mate of the chosen adjoint.

## Main definitions

* `Pivotal.bendCell`, `Pivotal.rightMateCell`: the bend and the right mate of a 2-morphism.
* `Pivotal.unfoldIso`: `(A ⊠ f#) ≫ e_A ≅ (f ⊠ X#) ≫ e_X`.
-/

noncomputable section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Inverses of equal isomorphisms of 1-morphisms are equal. -/
theorem inv_cell_heq {a b a' b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') {α : f ≅ g} {α' : f' ≅ g'}
    (h : HEq α.hom α'.hom) : HEq α.inv α'.inv := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := Iso.ext (eq_of_heq h)
  rfl

namespace SemistrictMonoidal

variable [Bicategory.Strict B] {M : SemistrictMonoidal B}

namespace Word

variable {x y z : List B}

/-- An invertible cell whiskered on the left. -/
abbrev Cell.preIso (u : M.Word x y) {p q : M.Word y z} (α : p.eval ≅ q.eval) :
    (u.append p).eval ≅ (u.append q).eval where
  hom := Cell.pre u α.hom
  inv := Cell.pre u α.inv
  hom_inv_id := by rw [← Cell.pre_comp, α.hom_inv_id, Cell.pre_id]
  inv_hom_id := by rw [← Cell.pre_comp, α.inv_hom_id, Cell.pre_id]

/-- An invertible cell whiskered on the right. -/
abbrev Cell.postIso {p q : M.Word x y} (α : p.eval ≅ q.eval) (v : M.Word y z) :
    (p.append v).eval ≅ (q.append v).eval where
  hom := Cell.post α.hom v
  inv := Cell.post α.inv v
  hom_inv_id := by rw [← Cell.post_comp, α.hom_inv_id, Cell.post_id]
  inv_hom_id := by rw [← Cell.post_comp, α.inv_hom_id, Cell.post_id]

/-- An invertible cell tensored with lists. -/
abbrev Cell.tensIso (l r : List B) {p q : M.Word x z} (α : p.eval ≅ q.eval) :
    (p.tens l r).eval ≅ (q.tens l r).eval where
  hom := Cell.tens l r α.hom
  inv := Cell.tens l r α.inv
  hom_inv_id := by rw [← Cell.tens_comp, α.hom_inv_id, Cell.tens_id]
  inv_hom_id := by rw [← Cell.tens_comp, α.inv_hom_id, Cell.tens_id]

end Word

namespace Pivotal

open Word

variable {P : M.PlanarPivotal} (V : Pivotal P)

/-- The chosen adjoint of `i_A` is `e_{A#}`. -/
theorem dual_coev (A : B) : P.dual (V.coev A) = V.evDual A := by
  have h : P.dual (V.coev (V.dualObj (V.dualObj A)) ≫
      eqToHom (congrArg (fun Z => M.tensorObj Z (V.dualObj (V.dualObj A)))
        (V.dualObj_dualObj (V.dualObj A)))) =
      V.ev (V.dualObj A) := by
    rw [← V.dual_ev (V.dualObj A), P.dual_dual]
  refine eq_of_heq ((P.toPlanarPivotal.dual_heq rfl
    (congrArg (M.tensorObj (V.dualObj A)) (V.dualObj_dualObj A).symm) ?_).trans
      ((heq_of_eq h).trans (eqToHom_comp_hom_heq _ _).symm))
  exact (congr_arg_heq V.coev (V.dualObj_dualObj A).symm).trans
    (hom_comp_eqToHom_heq _ _).symm

/-- A letter and the letter of the chosen adjoint are dual. -/
theorem isDual_letter {a c : List B} (f : M.tensorList a ⟶ M.tensorList c)
    (g : M.tensorList c ⟶ M.tensorList a) (h : P.dual f = g) :
    IsDual P (letter f) (letter g) := by
  unfold IsDual
  refine eq_of_heq ((P.toPlanarPivotal.dual_heq (congrArg _ (List.append_nil a))
    (congrArg _ (List.append_nil c)) (eval_letter f)).trans ?_)
  rw [h]
  exact (eval_letter g).symm

/-- The chosen adjoint of a right mate is the left mate of the chosen adjoint. -/
theorem isDual_rightMateWord {A X : B} {f : A ⟶ X} {g : X ⟶ A} (h : P.dual f = g) :
    IsDual P (V.rightMateWord f) (V.leftMateWord g) := by
  have h₁ : IsDual P (V.coevWord A) (V.evDualWord A) :=
    isDual_letter _ _ (V.dual_coev A)
  have h₂ : IsDual P (V.evWord X) (V.coevDualWord X) :=
    isDual_letter _ _ (V.dual_ev X)
  have h₃ : IsDual P (letter₁ (M := M) f) (letter₁ g) := isDual_letter (a := [A]) (c := [X]) f g h
  exact (h₁.tens [] [V.dualObj X]).append
    ((h₃.tens [V.dualObj A] [V.dualObj X]).append (h₂.tens [V.dualObj A] []))

variable {A X : B}

/-- The bend `(α ⊠ X#) ▷ e_X` of a 2-morphism, as a cell. -/
def bendCell {f g : A ⟶ X} (α : f ⟶ g) : Cell (V.bendWord f) (V.bendWord g) :=
  Cell.post (Cell.tensR (letterCell (M := M) (a := [A]) (c := [X]) α) [V.dualObj X])
    (V.evWord X)

/-- The right mate of a 2-morphism, as a cell. -/
def rightMateCell {f g : A ⟶ X} (α : f ⟶ g) :
    Cell (V.rightMateWord f) (V.rightMateWord g) :=
  Cell.pre ((V.coevWord A).tensR [V.dualObj X]) ((V.bendCell α).tensL [V.dualObj A])

/-- The bend cell is the 2-morphism whose right planar trace is the back trace. -/
theorem bendCell_heq {f g : A ⟶ X} (α : f ⟶ g) :
    HEq (V.bendCell α) ((M.tensorRight (V.dualObj X)).map α ▷ V.ev X) := by
  refine (Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl ?_ ?_ ?_ ?_)
  · exact (eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := [A]) (c := [X]) f))
  · exact (eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := [A]) (c := [X]) g))
  · exact (Cell.tensR_heq _ _).trans (M.tensorRight_map_congr rfl rfl rfl
      (eval_letter (a := [A]) (c := [X]) f) (eval_letter (a := [A]) (c := [X]) g)
      (letterCell_heq (M := M) (a := [A]) (c := [X]) α))
  · exact eval_letter (a := [X, V.dualObj X]) (c := []) (V.ev X)

/-- The fold of the source after a right mate is the bend. -/
def unfoldIso (f : A ⟶ X) :
    (((V.rightMateWord f).tensL [A]).append (V.evWord A)).eval ≅ (V.bendWord f).eval :=
  Cell.preIso ((V.coevWord A).tens [A] [V.dualObj X]) (slideIso (V.evWord A) (V.bendWord f)) ≪≫
    Cell.postIso (Cell.tensIso [] [V.dualObj X] (V.cuspCCell A)) (V.bendWord f)

/-- Unfolding is natural in the 1-morphism. -/
theorem unfoldIso_natural {f g : A ⟶ X} (α : f ⟶ g) :
    ((V.rightMateCell α).tensL [A]).post (V.evWord A) ≫ (V.unfoldIso g).hom =
      (V.unfoldIso f).hom ≫ V.bendCell α := by
  let u := (V.coevWord A).tens [A] [V.dualObj X]
  let e := V.evWord A
  let C : Cell ((V.snakeWord A).tensR [V.dualObj X]) (.nil _) :=
    Cell.tens [] [V.dualObj X] (V.cuspCCell A).hom
  let β := V.bendCell α
  have hβ : (V.rightMateCell α).tensL [A] = Cell.pre u (β.tensL [A, V.dualObj A]) :=
    (eq_of_heq (Cell.tens_pre [A] [] _ _)).trans
      (congrArg (Cell.pre u) (eq_of_heq (Cell.tens_tens [A] [] [V.dualObj A] [] β)))
  have h₁ : ((V.rightMateCell α).tensL [A]).post e =
      Cell.pre u (Cell.post (β.tensL [A, V.dualObj A]) (e.tensR [])) :=
    (congrArg (fun c => Cell.post c e) hβ).trans (eq_of_heq (Cell.pre_post u _ _))
  have h₂ : Cell.post (β.tensL [A, V.dualObj A]) (e.tensR []) ≫ slide e (V.bendWord g) =
      slide e (V.bendWord f) ≫ Cell.pre (e.tensR [A, V.dualObj X]) (β.tensL []) :=
    slide_natural_right e β
  have h₃ : Cell.pre u (Cell.pre (e.tensR [A, V.dualObj X]) (β.tensL [])) =
      Cell.pre ((V.snakeWord A).tensR [V.dualObj X]) β :=
    (congrArg (fun c => Cell.pre u (Cell.pre (e.tensR [A, V.dualObj X]) c))
      (eq_of_heq (Cell.tens_nil β))).trans (eq_of_heq (Cell.pre_pre _ _ β))
  have k₁ : Cell.pre u (Cell.post (β.tensL [A, V.dualObj A]) (e.tensR [])) ≫
      Cell.pre u (slide e (V.bendWord g)) = Cell.pre u (slide e (V.bendWord f)) ≫
        Cell.pre ((V.snakeWord A).tensR [V.dualObj X]) β :=
    (Cell.pre_comp u _ _).symm.trans ((congrArg (Cell.pre u) h₂).trans
      ((Cell.pre_comp u _ _).trans (congrArg (Cell.pre u (slide e _) ≫ ·) h₃)))
  have k₂ : C.post (V.bendWord f) ≫ β =
      Cell.pre ((V.snakeWord A).tensR [V.dualObj X]) β ≫ C.post (V.bendWord g) :=
    (congrArg (C.post (V.bendWord f) ≫ ·) (eq_of_heq (Cell.pre_nil β)).symm).trans
      (Cell.exchange C β)
  exact (congrArg (· ≫ (V.unfoldIso g).hom) h₁).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.post (V.bendWord g)) k₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Cell.pre u (slide e _) ≫ ·) k₂.symm).trans
        (Category.assoc _ _ _).symm)))

end Pivotal

end SemistrictMonoidal

end CategoryTheory.Bicategory
