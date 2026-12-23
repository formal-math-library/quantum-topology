/-
Associativity of the product of discs in given labels, from one moved morphism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachPentagon
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Associativity in labels

Let the product of two labelled discs be the tensor product of their labels, through given
isomorphisms. The associativity of the product of discs is the associator of the labels as soon as
the isotopy moves the first product of three labelled discs, followed by the associator, to the
second.

* `DiskFunctor.AttachSite.ThriceData.assocDisc_labels`: the associativity in labels.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite.ThriceData

universe v u vC uC vL uL

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {O : AttachSite D} (T : O.ThriceData) {L : Type uL} [Category.{vL} L] [MonoidalCategory L]
  (I : L ⥤ F.obj D.disc)
  (μ : ∀ a b : L, (D.mul.obj (I.obj a)).obj (I.obj b) ≅ I.obj (a ⊗ b))

/-- Two labelled discs multiplied into the tensor product of the labels. -/
abbrev mulLabels (a b : L) : D.pair.pt (I.obj a) (I.obj b) ⟶ ⟨D.disc, I.obj (a ⊗ b)⟩ :=
  D.toMul (I.obj a) (I.obj b) ≫ lift (μ a b).hom

/-- Three labelled discs multiplied, the first two first. -/
abbrev firstLabels (a b c : L) :
    T.threePt (I.obj a) (I.obj b) (I.obj c) ⟶ ⟨D.disc, I.obj ((a ⊗ b) ⊗ c)⟩ :=
  (T.mulFirstMor (I.obj a) (I.obj b) (I.obj c) ≫ D.pair.liftMap (μ a b).hom (𝟙 _)) ≫
    mulLabels I μ (a ⊗ b) c

/-- Three labelled discs multiplied, the last two first. -/
abbrev lastLabels (a b c : L) :
    T.threePt (I.obj a) (I.obj b) (I.obj c) ⟶ ⟨D.disc, I.obj (a ⊗ (b ⊗ c))⟩ :=
  (T.mulLastMor (I.obj a) (I.obj b) (I.obj c) ≫ D.pair.liftMap (𝟙 _) (μ b c).hom) ≫
    mulLabels I μ a (b ⊗ c)

/-- **The product of discs is associative by the associator of the labels**, as soon as the
isotopy moves one product of three labelled discs to the other. -/
theorem assocDisc_labels (a b c : L) {g : (T.threePt (I.obj a) (I.obj b) (I.obj c)).base.1 ⟶ D.disc.1}
    (γ : Path (Hom.base (T.firstLabels I μ a b c)) g) (hγ : ∀ t, γ t = T.assocDiscPath t)
    (h : move (T.firstLabels I μ a b c) γ ≫ lift (I.map (α_ a b c).hom) =
      T.lastLabels I μ a b c) :
    (T.assocDisc (I.obj a) (I.obj b) (I.obj c)).hom ≫ (D.mul.obj (I.obj a)).map (μ b c).hom ≫
        (μ a (b ⊗ c)).hom =
      (D.mul.map (μ a b).hom).app (I.obj c) ≫ (μ (a ⊗ b) c).hom ≫ I.map (α_ a b c).hom := by
  let n := T.mulFirstMor (I.obj a) (I.obj b) (I.obj c) ≫ D.toMul _ (I.obj c)
  let n' := T.mulLastMor (I.obj a) (I.obj b) (I.obj c) ≫ D.toMul (I.obj a) _
  have := isIso_move n T.assocDiscPath
  refine lift_injective_comp (move n T.assocDiscPath) ?_
  have hlast : n' ≫ lift ((D.mul.obj (I.obj a)).map (μ b c).hom) ≫ lift (μ a (b ⊗ c)).hom =
      T.lastLabels I μ a b c := by
    simp only [n', lastLabels, mulLabels, Category.assoc]
    exact congrArg (T.mulLastMor _ _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ lift _) (D.pair.liftMap_id_toAlong D.mulMap (μ b c).hom).symm).trans
        (Category.assoc _ _ _)))
  have hfirst : n ≫ lift ((D.mul.map (μ a b).hom).app (I.obj c)) ≫ lift (μ (a ⊗ b) c).hom =
      T.firstLabels I μ a b c := by
    simp only [n, firstLabels, mulLabels, Category.assoc]
    refine congrArg (T.mulFirstMor _ _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ lift _) ?_).trans (Category.assoc _ _ _)))
    refine Eq.trans ?_ (D.pair.liftMap_toAlong D.mulMap (μ a b).hom (𝟙 _)).symm
    refine congrArg (D.toMul _ _ ≫ lift ·) ?_
    refine Eq.trans ?_ (D.pair.map_value_eq D.mulMap (μ a b).hom (𝟙 _)).symm
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hmove : move n T.assocDiscPath ≫ lift ((D.mul.map (μ a b).hom).app (I.obj c)) ≫
      lift (μ (a ⊗ b) c).hom = move (T.firstLabels I μ a b c) γ := by
    refine (move_comp n _ T.assocDiscPath).trans (move_ext hfirst _ γ fun t => ?_)
    exact (pathPostcomp_apply hC _ _ _ _ t).trans
      (((congrArg (T.assocDiscPath t ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).trans
        (hγ t).symm)
  have hassoc : move n T.assocDiscPath ≫ lift (T.assocDisc (I.obj a) (I.obj b) (I.obj c)).hom = n' :=
    move_comp_lift_pathCompare (n := n) (n' := n') T.assocDiscPath
  refine (congrArg (move n T.assocDiscPath ≫ ·) ((lift_comp_lift _ _).symm.trans
    (congrArg (lift _ ≫ ·) (lift_comp_lift _ _).symm))).trans
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hassoc).trans hlast)).trans
      (Eq.trans ?_ (congrArg (move n T.assocDiscPath ≫ ·) ((lift_comp_lift _ _).symm.trans
        (congrArg (lift _ ≫ ·) (lift_comp_lift _ _).symm))).symm))
  refine h.symm.trans ((congrArg (· ≫ lift _) hmove.symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end FactorizationHomology.Bridge.DiskFunctor.AttachSite.ThriceData

end
