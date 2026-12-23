import Canon.Lemmas.Bicategory.Semistrict.Word.Twist

/-!
# The unit of a pair of right mates and the two twists

The cell `mateUnit` of a 1-morphism `g` with chosen adjoint `k` is the unit of the left mate
followed by the twist of `g`, and, by the last axiom of a pivotal structure, it is also the unit
of the right mate followed by the twist of `k`.

## Main results

* `Pivotal.exists_twists`: a cell of the twist of `k` that gives both forms.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

open Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X : B}

/-- A 2-morphism between the mates, as a cell. -/
def mateCell {g : A ⟶ X} (θ : leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g ⟶
    rightMate M V.dualObj V.coev V.ev g) : Cell (V.leftMateWord g) (V.rightMateWord g) :=
  eqToHom (V.eval_leftMateWord g) ≫ θ ≫ eqToHom (V.eval_rightMateWord g).symm

/-- The 2-morphism of the cell of a 2-morphism between the mates. -/
theorem mateCell_heq {g : A ⟶ X} (θ : leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g ⟶
    rightMate M V.dualObj V.coev V.ev g) : HEq (V.mateCell θ) θ :=
  eqToHom_conj_cell_heq _ _ _

/-- The unit of a left mate followed by the twist is `mateUnit`. -/
theorem mateUnit_eq_twist {g : A ⟶ X} {k : X ⟶ A} (h : P.dual g = k) (h' : P.dual k = g)
    {θ : leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj g ⟶
      rightMate M V.dualObj V.coev V.ev g}
    (hθ : IsRightOverTwist M V.dualObj V.coev V.ev V.dualObj_dualObj P V.cuspC V.cuspD g θ) :
    V.mateUnit h = (V.isDual_rightMateWord h').symm.unit ≫
      Cell.post (V.mateCell θ) (V.rightMateWord k) := by
  subst h
  let L := V.leftMateWord g
  let R := V.rightMateWord g
  let R' := V.rightMateWord (P.dual g)
  let d := (V.isDual_rightMateWord (P.dual_dual g)).symm
  let η := V.mateUnit (g := g) rfl
  have hz : Cell.pre R' d.unit ≫ Cell.post d.counit R' = 𝟙 R'.eval :=
    eq_of_heq ((comp_cell_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (Cell.cast_heq _ _ _).symm
      HEq.rfl).trans d.zigzag_right)
  have hx : d.unit ≫ Cell.post η (L.append R') = η ≫ Cell.pre (R.append R') d.unit :=
    (((congrArg (· ≫ Cell.pre (R.append R') d.unit) (eq_of_heq (Cell.post_nil η)).symm).trans
      (Cell.exchange η d.unit)).trans (congrArg (· ≫ Cell.post η (L.append R'))
        (eq_of_heq (Cell.pre_nil d.unit)))).symm
  refine Eq.symm ?_
  refine (congrArg (fun c => d.unit ≫ Cell.post c R')
    (V.twist_eq_mateUnit hθ (V.mateCell_heq θ))).trans ?_
  refine (congrArg (d.unit ≫ ·) ((Cell.post_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (eq_of_heq (Cell.post_post η L R')) (eq_of_heq (Cell.pre_post R d.counit R'))))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hx)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (η ≫ ·) ((congrArg (· ≫ _) (eq_of_heq (Cell.pre_pre R R' d.unit)).symm).trans
    ((Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre R) hz).trans
      (Cell.pre_id _ _))))).trans (Category.comp_id _)

/-- The twist of the chosen adjoint gives both cells `mateUnit`. -/
theorem exists_twists (g : A ⟶ X) :
    ∃ (Θ' : Cell (V.leftMateWord (P.dual g)) (V.rightMateWord (P.dual g))),
      V.mateUnit (g := g) rfl = (V.isDual_rightMateWord (f := g) rfl).unit ≫
          Cell.pre (V.rightMateWord g) Θ' ∧
        V.mateUnit (P.dual_dual g) = (V.isDual_rightMateWord (f := g) rfl).symm.unit ≫
          Cell.post Θ' (V.rightMateWord g) := by
  obtain ⟨θ, θ', e₁, e₂, hθ, hθ', he⟩ := V.twist_eq g
  refine ⟨V.mateCell θ', ?_, V.mateUnit_eq_twist _ rfl hθ'⟩
  refine (V.mateUnit_eq_twist rfl (P.dual_dual g) hθ).trans (eq_of_heq ?_)
  let L := V.leftMateWord g
  let R := V.rightMateWord g
  let L' := V.leftMateWord (P.dual g)
  let R' := V.rightMateWord (P.dual g)
  let d := (V.isDual_rightMateWord (P.dual_dual g)).symm
  let d' := V.isDual_rightMateWord (f := g) rfl
  have key := P.toPlanarPivotal.unit_comp_conjugate θ'
  have hL' : HEq L'.eval (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj (P.dual g)) :=
    heq_of_eq (V.eval_leftMateWord _)
  have hR' : HEq R'.eval (rightMate M V.dualObj V.coev V.ev (P.dual g)) :=
    heq_of_eq (V.eval_rightMateWord _)
  have hL : HEq L.eval (P.dual (rightMate M V.dualObj V.coev V.ev (P.dual g))) :=
    (heq_of_eq (Eq.symm (IsDual.symm d))).trans (P.toPlanarPivotal.dual_heq rfl rfl hR')
  have hR : HEq R.eval (P.dual (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj (P.dual g))) :=
    (heq_of_eq (Eq.symm (IsDual.symm d'))).trans (P.toPlanarPivotal.dual_heq rfl rfl hL')
  have hLd := hR'.trans (heq_of_eq (P.dual_dual _).symm)
  have hRd := hL'.trans (heq_of_eq (P.dual_dual _).symm)
  have hΘ : HEq (V.mateCell θ) (conjugateEquiv
      (P.adj (rightMate M V.dualObj V.coev V.ev (P.dual g)))
      (P.adj (leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj (P.dual g))) θ') :=
    (V.mateCell_heq θ).trans ((heq_of_eq he).trans (eqToHom_conj_cell_heq _ _ _))
  refine (comp_cell_heq rfl rfl HEq.rfl ?_ ?_ ?_ ?_).trans ((heq_of_eq key.symm).trans
    (comp_cell_heq rfl rfl HEq.rfl ?_ ?_ ?_ ?_).symm)
  · exact (heq_of_eq (eval_append L R')).trans (comp_heq_comp rfl rfl rfl hL hLd)
  · exact (heq_of_eq (eval_append R R')).trans (comp_heq_comp rfl rfl rfl hR hLd)
  · exact (IsDual.unit_heq d).trans (P.toPlanarPivotal.unit_heq rfl rfl hL)
  · exact (Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl hL hR hΘ hLd)
  · exact (heq_of_eq (eval_append R L')).trans (comp_heq_comp rfl rfl rfl hR hRd)
  · exact (heq_of_eq (eval_append R R')).trans (comp_heq_comp rfl rfl rfl hR hLd)
  · exact (IsDual.unit_heq d').trans (P.toPlanarPivotal.unit_heq rfl rfl hR)
  · exact (Cell.pre_heq _ _).trans (whiskerLeft_cell_heq rfl rfl rfl hR hRd hLd
      ((V.mateCell_heq θ').trans (eqToHom_conj_cell_heq _ _ _).symm))

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
