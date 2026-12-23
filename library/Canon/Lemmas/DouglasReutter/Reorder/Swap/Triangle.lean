/-
Exchanging the two lowest vertices of a triangle.
-/
import Canon.Lemmas.Bicategory.PlanarTraceCyclic
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Fold

/-!
# Exchanging the two lowest vertices of a triangle

When the first two vertices of a triangle change places, its first edge `A` becomes `A#` and the
two others change places.  A 1-morphism `t : A □ X ⟶ Y` becomes the bend of its adjoint
`t* : Y ⟶ A □ X` by the fold of `A#`, a 1-morphism `A# □ Y ⟶ X`.  Bending is an equivalence and,
for a spherical structure, keeps back traces.

## Main definitions

* `DouglasReutter.Reorder.swapBend`: the bend by the fold of `A#`.
* `DouglasReutter.Reorder.swapTri`: the exchanged 1-morphism of a triangle.

## Main results

* `DouglasReutter.Reorder.isEquivalence_swapBend`: bending is an equivalence.
* `DouglasReutter.Reorder.backTrace_swapBend`: bending keeps back traces.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) (A X Y : B)

/-- The bend of a 1-morphism into `A □ X` by the fold of `A#`. -/
def swapBend : (Y ⟶ M.tensorObj A X) ⥤ (M.tensorObj (S.dualObj A) Y ⟶ X) :=
  M.tensorLeft (S.dualObj A) ⋙ postcomp _ (swapFold S A X)

variable {A X Y}

/-- The 1-morphism of a triangle with its two lowest vertices exchanged. -/
abbrev swapTri (t : M.tensorObj A X ⟶ Y) : M.tensorObj (S.dualObj A) Y ⟶ X :=
  (swapBend S A X Y).obj (P.dual t)

variable (A X Y)

/-- The 1-morphism from `(A □ X) □ X#` to `A` by the fold of `X`. -/
def midFold : M.tensorObj (M.tensorObj A X) (S.dualObj X) ⟶ A :=
  eqToHom (M.tensorObj_assoc _ _ _) ≫ (M.tensorLeft A).obj (S.ev X) ≫
    eqToHom (M.tensorObj_unit_right A)

/-- The bend of a 1-morphism into `A □ X` by the fold of `X`. -/
def midBend : (Y ⟶ M.tensorObj A X) ⥤ (M.tensorObj Y (S.dualObj X) ⟶ A) :=
  M.tensorRight (S.dualObj X) ⋙ postcomp _ (midFold S A X)

variable {A X Y}

/-- The middle fold is the fold tensored on the left. -/
theorem midFold_heq : HEq (midFold S A X) ((M.tensorLeft A).obj (S.ev X)) :=
  eqToHom_conj_hom_heq _ _ _

/-- The middle fold, tensored with `A#` on the left. -/
theorem tensorLeft_midFold_heq : HEq ((M.tensorLeft (S.dualObj A)).obj (midFold S A X))
    ((M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj (S.ev X))) :=
  M.tensorLeft_obj_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_unit_right A).symm
    (midFold_heq S)

/-- The bend by `e_X` of the bend by `e_{A#}`. -/
theorem bend_swapBend_heq (q : Y ⟶ M.tensorObj A X) :
    HEq ((M.tensorRight (S.dualObj X)).obj ((swapBend S A X Y).obj q) ≫ S.ev X)
      (((M.tensorLeft (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj q) ≫
        eqToHom (congrArg (M.tensorObj _) (M.tensorObj_assoc A X (S.dualObj X)))) ≫
          swapFold S A (M.tensorObj X (S.dualObj X)) ≫ S.ev X) := by
  rw [← Strict.assoc]
  refine comp_heq_comp (M.tensorObj_assoc _ _ _) rfl rfl ?_ HEq.rfl
  refine (heq_of_eq (M.tensorRight_comp _ _ _)).trans ?_
  exact comp_heq_comp (M.tensorObj_assoc _ _ _)
    ((M.tensorObj_assoc _ _ _).trans (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))) rfl
    ((M.tensorLeft_tensorRight_obj _ _ q).symm.trans (hom_comp_eqToHom_heq _ _).symm)
    (tensorRight_swapFold_heq S A X _)

/-- The bend by `e_{A#}` of the bend by `e_X`. -/
theorem bendLeft_midBend_heq (q : Y ⟶ M.tensorObj A X) :
    HEq ((M.tensorLeft (S.dualObj A)).obj ((midBend S A X Y).obj q) ≫ S.evDual A)
      (((M.tensorLeft (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj q) ≫
        eqToHom (congrArg (M.tensorObj _) (M.tensorObj_assoc A X (S.dualObj X)))) ≫
          (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj (S.ev X)) ≫
            swapFold S A M.tensorUnit) := by
  refine (comp_heq_comp rfl rfl rfl (heq_of_eq (M.tensorLeft_comp _ _ _)) HEq.rfl).trans ?_
  rw [Strict.assoc]
  exact comp_heq_comp rfl (congrArg _ (M.tensorObj_assoc A X (S.dualObj X))) rfl
    (hom_comp_eqToHom_heq _ _).symm
    (comp_heq_comp (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))
      (congrArg _ (M.tensorObj_unit_right A).symm) rfl (tensorLeft_midFold_heq S)
      (swapFold_unit_heq S A).symm)

/-- The two double bends are isomorphic by the slide through the fold of `A#`. -/
def bendBendIso (q : Y ⟶ M.tensorObj A X) :
    (homCast (M.tensorObj_assoc _ _ _) rfl).obj
        ((M.tensorRight (S.dualObj X)).obj ((swapBend S A X Y).obj q) ≫ S.ev X) ≅
      (M.tensorLeft (S.dualObj A)).obj ((midBend S A X Y).obj q) ≫ S.evDual A :=
  isoCast rfl rfl ((bend_swapBend_heq S q).symm.trans (homCast_obj _ _ _).symm)
    (bendLeft_midBend_heq S q).symm
    (whiskerLeftIso ((M.tensorLeft (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj q) ≫
        eqToHom (congrArg (M.tensorObj _) (M.tensorObj_assoc A X (S.dualObj X))))
      (foldSlide S A (S.ev X)).symm)

/-- The isomorphism of the two double bends is natural. -/
theorem bendBendIso_natural {q q' : Y ⟶ M.tensorObj A X} (γ : q ⟶ q') :
    (homCast (M.tensorObj_assoc _ _ _) rfl).map
          ((M.tensorRight (S.dualObj X)).map ((swapBend S A X Y).map γ) ▷ S.ev X) ≫
        (bendBendIso S q').hom =
      (bendBendIso S q).hom ≫
        (M.tensorLeft (S.dualObj A)).map ((midBend S A X Y).map γ) ▷ S.evDual A := by
  let pre := fun r : Y ⟶ M.tensorObj A X =>
    (M.tensorLeft (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj r) ≫
      eqToHom (congrArg (M.tensorObj _) (M.tensorObj_assoc A X (S.dualObj X)))
  let γ₀ : pre q ⟶ pre q' :=
    (M.tensorLeft (S.dualObj A)).map ((M.tensorRight (S.dualObj X)).map γ) ▷ _
  let s := swapFold S A (M.tensorObj X (S.dualObj X)) ≫ S.ev X
  let t := (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj (S.ev X)) ≫
    swapFold S A M.tensorUnit
  have hpre : ∀ r : Y ⟶ M.tensorObj A X, HEq
      ((M.tensorLeft (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj r)) (pre r) :=
    fun r => (hom_comp_eqToHom_heq _ _).symm
  have hγ₀ : HEq ((M.tensorLeft (S.dualObj A)).map ((M.tensorRight (S.dualObj X)).map γ)) γ₀ := by
    have : ∀ {x y y' : B} (e : y = y') {f g : x ⟶ y} (α : f ⟶ g), HEq α (α ▷ eqToHom e) := by
      intro x y y' e f g α
      subst e
      exact (whiskerRight_id_heq α).symm
    exact this _ _
  have h₁ : HEq ((M.tensorRight (S.dualObj X)).map ((swapBend S A X Y).map γ) ▷ S.ev X)
      (γ₀ ▷ s) := by
    refine HEq.trans ?_ (whiskerRight_comp_heq _ _ _).symm
    refine whiskerRight_cell_heq (M.tensorObj_assoc _ _ _) rfl rfl ?_ ?_ ?_ HEq.rfl
    · exact (heq_of_eq (M.tensorRight_comp _ _ _)).trans (comp_heq_comp (M.tensorObj_assoc _ _ _)
        ((M.tensorObj_assoc _ _ _).trans (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))) rfl
        ((M.tensorLeft_tensorRight_obj _ _ q).symm.trans (hpre q))
        (tensorRight_swapFold_heq S A X _))
    · exact (heq_of_eq (M.tensorRight_comp _ _ _)).trans (comp_heq_comp (M.tensorObj_assoc _ _ _)
        ((M.tensorObj_assoc _ _ _).trans (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))) rfl
        ((M.tensorLeft_tensorRight_obj _ _ q').symm.trans (hpre q'))
        (tensorRight_swapFold_heq S A X _))
    · refine (heq_of_eq (M.tensorRight_whiskerRight _ _ _)).trans
        ((eqToHom_conj_cell_heq _ _ _).trans (whiskerRight_cell_heq (M.tensorObj_assoc _ _ _)
          ((M.tensorObj_assoc _ _ _).trans (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))) rfl
          ((M.tensorLeft_tensorRight_obj _ _ q).symm.trans (hpre q))
          ((M.tensorLeft_tensorRight_obj _ _ q').symm.trans (hpre q'))
          ((M.tensorLeft_tensorRight_map _ _ γ).symm.trans hγ₀)
          (tensorRight_swapFold_heq S A X _)))
  have h₂ : HEq ((M.tensorLeft (S.dualObj A)).map ((midBend S A X Y).map γ) ▷ S.evDual A)
      (γ₀ ▷ t) := by
    refine HEq.trans ?_ (whiskerRight_comp_heq _ _ _).symm
    refine whiskerRight_cell_heq rfl (congrArg _ (M.tensorObj_unit_right A).symm) rfl ?_ ?_ ?_
      (swapFold_unit_heq S A).symm
    · exact (heq_of_eq (M.tensorLeft_comp _ _ _)).trans (comp_heq_comp rfl
        (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))
        (congrArg _ (M.tensorObj_unit_right A).symm) (hpre q) (tensorLeft_midFold_heq S))
    · exact (heq_of_eq (M.tensorLeft_comp _ _ _)).trans (comp_heq_comp rfl
        (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))
        (congrArg _ (M.tensorObj_unit_right A).symm) (hpre q') (tensorLeft_midFold_heq S))
    · refine (heq_of_eq (M.tensorLeft_whiskerRight _ _ _)).trans
        ((eqToHom_conj_cell_heq _ _ _).trans (whiskerRight_cell_heq rfl
          (congrArg _ (M.tensorObj_assoc A X (S.dualObj X)))
          (congrArg _ (M.tensorObj_unit_right A).symm) (hpre q) (hpre q') hγ₀
          (tensorLeft_midFold_heq S)))
  have hs := fun r => (homCast_obj (M.tensorObj_assoc _ _ _) rfl
    ((M.tensorRight (S.dualObj X)).obj ((swapBend S A X Y).obj r) ≫ S.ev X)).trans
      (bend_swapBend_heq S r)
  refine eq_of_heq ((comp_cell_heq rfl rfl (hs q) (hs q') (bendLeft_midBend_heq S q')
    ((homCast_map _ _ _).trans h₁) (isoCast_hom_heq _ _ _ _ _)).trans ?_)
  change HEq (γ₀ ▷ s ≫ pre q' ◁ (foldSlide S A (S.ev X)).inv) _
  rw [← whisker_exchange]
  have hi : HEq (bendBendIso S q).hom (pre q ◁ (foldSlide S A (S.ev X)).inv) :=
    isoCast_hom_heq _ _ _ _ _
  exact (comp_cell_heq rfl rfl (hs q) (bendLeft_midBend_heq S q) (bendLeft_midBend_heq S q')
    hi h₂).symm

/-- The bend by `e_A` of the bend by `e_X` is the bend by the fold of `A □ X`. -/
theorem bend_midBend_heq (q : Y ⟶ M.tensorObj A X) :
    HEq ((M.tensorRight (S.dualObj A)).obj ((midBend S A X Y).obj q) ≫ S.ev A)
      ((M.tensorRight (S.dualObj (M.tensorObj A X))).obj q ≫ S.ev (M.tensorObj A X)) := by
  rw [S.ev_tensorObj]
  have hd : M.tensorObj (S.dualObj X) (S.dualObj A) = S.dualObj (M.tensorObj A X) :=
    (S.dualObj_tensorObj A X).symm
  simp only [midBend, Functor.comp_obj, postcomp, midFold, M.tensorRight_comp,
    M.tensorRight_eqToHom, M.tensorLeft_tensorRight_obj_eq, Strict.assoc,
    M.tensorRight_tensorRight_obj_eq, eqToHom_trans_assoc]
  refine (eqToHom_comp_hom_heq _ _).trans (comp_heq_comp
    (congrArg (M.tensorObj Y) hd) (congrArg (M.tensorObj (M.tensorObj A X)) hd) rfl
    (M.tensorRight_obj_congr hd rfl rfl HEq.rfl) ?_)
  exact (eqToHom_comp_hom_heq _ _).trans (eqToHom_comp_hom_heq _ _).symm

/-- The fold of `A □ X` through the middle fold. -/
theorem tensorRight_midFold_comp_ev_heq :
    HEq ((M.tensorRight (S.dualObj A)).obj (midFold S A X) ≫ S.ev A)
      (S.ev (M.tensorObj A X)) := by
  rw [S.ev_tensorObj]
  simp only [midFold, M.tensorRight_comp, M.tensorRight_eqToHom,
    M.tensorLeft_tensorRight_obj_eq, Strict.assoc, eqToHom_trans_assoc]
  exact (eqToHom_comp_hom_heq _ _).trans (eqToHom_comp_hom_heq _ _).symm

/-- The bend by `e_A` of the bend by `e_X`, on 2-morphisms. -/
theorem bend_midBend_map_heq {q q' : Y ⟶ M.tensorObj A X} (γ : q ⟶ q') :
    HEq ((M.tensorRight (S.dualObj A)).map ((midBend S A X Y).map γ) ▷ S.ev A)
      ((M.tensorRight (S.dualObj (M.tensorObj A X))).map γ ▷ S.ev (M.tensorObj A X)) := by
  have hd := (S.dualObj_tensorObj A X).symm
  have hw := hd
  have hR : ∀ r : Y ⟶ M.tensorObj A X, HEq
      ((M.tensorRight (S.dualObj A)).obj ((M.tensorRight (S.dualObj X)).obj r))
      ((M.tensorRight (S.dualObj (M.tensorObj A X))).obj r) := fun r =>
    (M.tensorRight_tensorRight_obj _ _ r).trans (M.tensorRight_obj_congr hd rfl rfl HEq.rfl)
  have hY : ∀ Z : B, M.tensorObj (M.tensorObj Z (S.dualObj X)) (S.dualObj A) =
      M.tensorObj Z (S.dualObj (M.tensorObj A X)) := fun Z =>
    (M.tensorObj_assoc _ _ _).trans (congrArg _ hd)
  change HEq ((M.tensorRight (S.dualObj A)).map
    ((M.tensorRight (S.dualObj X)).map γ ▷ midFold S A X) ▷ S.ev A) _
  rw [M.tensorRight_whiskerRight]
  simp only [comp_whiskerRight, eqToHom_whiskerRight]
  refine (eqToHom_conj_cell_heq _ _ _).trans ((whiskerRight_comp_heq _ _ _).symm.trans ?_)
  exact whiskerRight_cell_heq (hY Y) (hY _) rfl (hR q) (hR q')
    ((M.tensorRight_tensorRight_map _ _ γ).trans
      (M.tensorRight_map_congr hd rfl rfl HEq.rfl HEq.rfl HEq.rfl))
    (tensorRight_midFold_comp_ev_heq S)

/-- Bending by `e_X` is an equivalence on the 1-morphisms into `A □ X`. -/
theorem isEquivalence_midBend : (midBend S A X Y).IsEquivalence := by
  have hY : M.tensorObj (M.tensorObj Y (S.dualObj X)) (S.dualObj A) =
      M.tensorObj Y (S.dualObj (M.tensorObj A X)) :=
    (M.tensorObj_assoc _ _ _).trans (congrArg _ (S.dualObj_tensorObj A X).symm)
  let G := (M.tensorRight (S.dualObj A) ⋙ postcomp _ (S.ev A) :
    (M.tensorObj Y (S.dualObj X) ⟶ A) ⥤ _) ⋙ homCast hY rfl
  have hG : G.IsEquivalence := by
    have := S.isEquivalence_bend M (M.tensorObj Y (S.dualObj X)) A
    have : (homCast hY (rfl : M.tensorUnit = M.tensorUnit)).IsEquivalence := by
      generalize hY = e
      revert e
      generalize M.tensorObj Y (S.dualObj (M.tensorObj A X)) = Z
      intro e
      subst e
      exact inferInstanceAs (𝟭 _).IsEquivalence
    infer_instance
  have e : midBend S A X Y ⋙ G ≅ M.tensorRight (S.dualObj (M.tensorObj A X)) ⋙
      postcomp _ (S.ev (M.tensorObj A X)) :=
    NatIso.ofComponents (fun q => eqToIso (eq_of_heq
      ((homCast_obj _ _ _).trans (bend_midBend_heq S q)))) fun {q q'} γ => by
        rw [eqToIso.hom, eqToIso.hom]
        exact eq_of_heq ((comp_eqToHom_cell_heq _ _).trans (((homCast_map _ _ _).trans
          (bend_midBend_map_heq S γ)).trans (eqToHom_comp_cell_heq _ _).symm))
  have := S.isEquivalence_bend M Y (M.tensorObj A X)
  have : (midBend S A X Y ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right (midBend S A X Y) G

/-- Bending by `e_{A#}` is an equivalence. -/
theorem isEquivalence_swapBend : (swapBend S A X Y).IsEquivalence := by
  let G := (M.tensorRight (S.dualObj X) ⋙ postcomp _ (S.ev X) :
    (M.tensorObj (S.dualObj A) Y ⟶ X) ⥤ _) ⋙ homCast (M.tensorObj_assoc _ _ _) rfl
  have hG : G.IsEquivalence := by
    have := S.isEquivalence_bend M (M.tensorObj (S.dualObj A) Y) X
    have : (homCast (M.tensorObj_assoc (S.dualObj A) Y (S.dualObj X))
        (rfl : M.tensorUnit = M.tensorUnit)).IsEquivalence := by
      generalize M.tensorObj_assoc (S.dualObj A) Y (S.dualObj X) = e
      revert e
      generalize M.tensorObj (S.dualObj A) (M.tensorObj Y (S.dualObj X)) = Z
      intro e
      subst e
      exact inferInstanceAs (𝟭 _).IsEquivalence
    infer_instance
  have e : swapBend S A X Y ⋙ G ≅ midBend S A X Y ⋙
      (M.tensorLeft (S.dualObj A) ⋙ postcomp _ (S.evDual A)) :=
    NatIso.ofComponents (bendBendIso S) fun γ => bendBendIso_natural S γ
  have := isEquivalence_midBend S (A := A) (X := X) (Y := Y)
  have := S.isEquivalence_bendLeft (M.tensorObj Y (S.dualObj X)) A
  have : (swapBend S A X Y ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right (swapBend S A X Y) G

/-- Bending by `e_{A#}` keeps back traces. -/
theorem backTrace_swapBend (hS : S.IsSpherical) {q : Y ⟶ M.tensorObj A X} (γ : q ⟶ q) :
    S.backTrace ((swapBend S A X Y).map γ) = S.backTrace γ := by
  have hY : M.tensorObj (M.tensorObj Y (S.dualObj X)) (S.dualObj A) =
      M.tensorObj Y (S.dualObj (M.tensorObj A X)) :=
    (M.tensorObj_assoc _ _ _).trans (congrArg _ (S.dualObj_tensorObj A X).symm)
  have h₁ : S.frontTrace ((midBend S A X Y).map γ) = S.backTrace γ :=
    (hS.frontTrace_eq_backTrace S _).trans
      (rightTrace_congr P.toPlanarPivotal hY (bend_midBend_heq S q) (bend_midBend_map_heq S γ))
  refine Eq.trans ?_ h₁
  let hA := M.tensorObj_assoc (S.dualObj A) Y (S.dualObj X)
  refine (rightTrace_congr P.toPlanarPivotal hA (homCast_obj hA rfl _).symm
    (homCast_map hA rfl _).symm).trans ?_
  have h₂ := bendBendIso_natural S γ
  rw [← Iso.eq_comp_inv] at h₂
  refine (congrArg P.rightTrace h₂).trans ?_
  rw [Category.assoc, P.toPlanarPivotal.rightTrace_comp_comm, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

end DouglasReutter.Reorder
