/-
The words of round generators as moved words of strips.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripMultiplication

/-!
# Words at the ends of the standard motions

Read in one plane, the words of round generators at the ends of the motions of associativity, of
the units and of the half turn are the words of strips moved along the comparisons of the ends.

## Main results

* `StripMultiplication.assocLeft_π`, `assocRight_π`, `unitLeftWord_π`, `unitRightWord_π`,
  `braidRight_π`, `braidLeft_π`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

/-- The comparison beside a third plane, backwards. -/
def besideBack : Path mulLeftMap.toHom.{w}
    (besideEmbedding 1 (pairFamily 0)).toHom :=
  ((tamePath.{w} (isTame_besideEmbedding 1 isTame_pairFamily)).symm).cast
    (congrArg PlanesEmbedding.toHom
      ((congrArg (besideEmbedding 1) pairFamily_one).trans besideEmbedding_one_mulMap)).symm rfl

theorem isTame_besideRight : IsTame fun t : I => besideRight (pairFamily t) :=
  (isTame_const _).comp ((isTame_besideEmbedding 1 isTame_pairFamily).comp (isTame_const _))

/-- The comparison after a first plane, backwards. -/
def besideRightBack : Path mulRightMap.toHom.{w} (besideRight (pairFamily 0)).toHom :=
  ((tamePath.{w} isTame_besideRight).symm).cast
    (congrArg PlanesEmbedding.toHom
      ((congrArg besideRight pairFamily_one).trans besideRight_mulMap)).symm rfl

namespace StripMultiplication

variable (S : StripMultiplication K) (a b c : A)

omit [MonoidalCategory A] in
theorem comp_lift_one {X : F.Elements} {c d : A} (m : X ⟶ K.pt 1 (Fin.cons c Fin.elim0))
    (f : c ≅ d) :
    (m ≫ Elements.lift ((K.mult 1).map (DiscTuple.consIso f Fin.elim0).hom)) ≫
        K.πTo (Fin.cons d Fin.elim0) 0 rfl =
      (m ≫ K.πTo (Fin.cons c Fin.elim0) 0 rfl) ≫ Elements.lift (K.one.map f.hom) := by
  rw [Category.assoc, Category.assoc]
  exact congrArg (m ≫ ·) (K.lift_consIso_πTo_zero f _)

theorem assocLeft_π {g : planes.{w} 3 ⟶ planes.{w} 1}
    (ε : Path (Hom.base (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c))) g)
    (hε : ∀ t, ε t = (assocStart (σ t)).toHom) :
    S.toPlane.assocLeft a b c Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)) ε ≫
        Elements.lift (K.one.map (α_ a b c).hom) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (comp_lift_one
    (S.toPlane.fuseTo (pairObj (a ⊗ b) c) _ (merge_cons (a ⊗ b) c Fin.elim0))
    (α_ a b c))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg₂ (· ≫ ·) (S.fuseTo_beside a b c besideBack fun _ => rfl)
    (S.fuseTo_pairObj (a ⊗ b) c)).trans ?_
  exact move_comp_move (S.leftS (Fin.cons a (pairObj b c))) besideBack
    (S.mulS (pairObj (a ⊗ b) c)) pairBack ε fun t =>
    (hε t).trans (PlanesEmbedding.toHom_comp _ _)

theorem assocRight_π {g : planes.{w} 3 ⟶ planes.{w} 1}
    (ε : Path (Hom.base (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)))) g)
    (hε : ∀ t, ε t = (assocEnd (σ t)).toHom) :
    S.toPlane.assocRight a b c Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))) ε := by
  unfold PlaneMultiplication.assocRight
  simp only [Category.assoc]
  refine (congrArg (fun e => _ ≫ _ ≫ _ ≫ e) (S.fuseTo_pairObj a (b ⊗ c))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (S.rotate_fuseTo_swap a b c besideRightBack fun _ => rfl)).trans ?_
  exact move_comp_move (S.rightS (Fin.cons a (pairObj b c))) besideRightBack
    (S.mulS (pairObj a (b ⊗ c))) pairBack ε fun t =>
    (hε t).trans (PlanesEmbedding.toHom_comp _ _)

theorem dropTo_eq :
    S.toPlane.dropTo (Fin.cons a Fin.elim0) _ (addUnit_eq_cons _) =
      S.unitLeftS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (S.toPlane.dropTo_πTo_zero _ _ _ _).trans ((S.unitAt_eq _).trans ?_)
    exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_zero _ _ _ _ _)).symm
  · refine (S.toPlane.dropTo_πTo_succ _ _ _ 0 rfl).trans ((K.πTo_rfl _ _).trans ?_)
    exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_one _ _ _ _ _)).symm

theorem dropTo_swap_eq :
    S.toPlane.dropTo (Fin.cons a Fin.elim0) _ (addUnit_eq_cons _) ≫
        K.sel _ (swapFirst 0).symm.injective _ _ (cons_swapFirst_symm (𝟙_ A) a Fin.elim0) =
      S.unitRightS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ 0 rfl)).trans ?_)
    refine (S.toPlane.dropTo_πTo_succ _ _ _ 0 _).trans ((K.πTo_rfl _ _).trans ?_)
    exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_zero _ _ _ _ _)).symm
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ (Fin.succ 0) rfl)).trans ?_)
    refine (S.toPlane.dropTo_πTo_zero _ _ _ _).trans ((S.unitAt_eq _).trans ?_)
    exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_one _ _ _ _ _)).symm

theorem unitLeftWord_π {g : planes.{w} 1 ⟶ planes.{w} 1}
    (ε : Path (Hom.base (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a))) g)
    (hε : ∀ t, ε t = (unitLeftStart (σ t)).toHom) :
    S.toPlane.unitLeftWord a Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) ε ≫
        Elements.lift (K.one.map (λ_ a).hom) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (comp_lift_one
    (S.toPlane.fuseTo (pairObj (𝟙_ A) a) _ (merge_cons (𝟙_ A) a Fin.elim0)) (λ_ a))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg₂ (· ≫ ·) (S.dropTo_eq a) (S.fuseTo_pairObj (𝟙_ A) a)).trans ?_
  refine (comp_move _ _ _).trans (move_ext rfl _ _ fun t => ?_)
  refine Eq.trans ?_ (hε t).symm
  show unitLeftMap.toHom ≫ (pairFamily (σ t)).toHom = _
  rw [← spreadConfig_drop_one]
  exact (PlanesEmbedding.toHom_comp _ _).symm

theorem unitRightWord_π {g : planes.{w} 1 ⟶ planes.{w} 1}
    (ε : Path (Hom.base (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A)))) g)
    (hε : ∀ t, ε t = (unitRightStart (σ t)).toHom) :
    S.toPlane.unitRightWord a Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ε ≫
        Elements.lift (K.one.map (ρ_ a).hom) := by
  unfold PlaneMultiplication.unitRightWord
  rw [← Category.assoc (S.toPlane.dropTo _ _ _)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (comp_lift_one
    (S.toPlane.fuseTo (pairObj a (𝟙_ A)) _ (merge_cons a (𝟙_ A) Fin.elim0)) (ρ_ a))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg₂ (· ≫ ·) (S.dropTo_swap_eq a) (S.fuseTo_pairObj a (𝟙_ A))).trans ?_
  refine (comp_move _ _ _).trans (move_ext rfl _ _ fun t => ?_)
  refine Eq.trans ?_ (hε t).symm
  show unitRightMap.toHom ≫ (pairFamily (σ t)).toHom = _
  rw [← drop_one_comp_swap]
  exact ((congrArg PlanesEmbedding.toHom (comp_assoc _ _ _)).symm.trans
    (PlanesEmbedding.toHom_comp _ _)).symm

theorem braidLeft_π [BraidedCategory A] :
    S.toPlane.braidLeft a b Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (S.mulS (pairObj a b)) pairBack ≫ Elements.lift (K.one.map (β_ a b).hom) :=
  (comp_lift_one (S.toPlane.fuseTo (pairObj a b) _ (merge_cons a b Fin.elim0)) (β_ a b)).trans
    (congrArg (· ≫ _) (S.fuseTo_pairObj a b))

theorem braidRight_π {g : planes.{w} 2 ⟶ planes.{w} 1}
    (ε : Path (Hom.base (StripMultiplication.swapS K a b ≫ S.mulS (pairObj b a))) g)
    (hε : ∀ t, ε t = (halfTurnEnd (σ t)).toHom) :
    S.toPlane.braidRight a b Fin.elim0 ≫ K.πTo _ 0 rfl =
      Elements.move (StripMultiplication.swapS K a b ≫ S.mulS (pairObj b a)) ε := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.fuseTo_pairObj b a)).trans ?_)
  refine (comp_move _ _ _).trans (move_ext rfl _ _ fun t => ?_)
  refine Eq.trans ?_ (hε t).symm
  show pick _ ≫ (pairFamily (σ t)).toHom = _
  rw [← spreadConfig_relabel_toHom]
  exact (PlanesEmbedding.toHom_comp _ _).symm

end StripMultiplication

end FactorizationHomology.Bridge

end
