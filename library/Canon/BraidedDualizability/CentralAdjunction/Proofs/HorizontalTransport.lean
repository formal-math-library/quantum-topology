import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition

/-!
# Horizontal composites along isomorphisms of central structures

A horizontal composite of centred bimodules stays one when the central structure of the source or
of the target of one of the two factors is replaced by an isomorphic one. The composite, the two
composite algebras and the bifunctor are unchanged.

* `BraidedDualizability.CentralStructureIso.horizontalSourceFst`: the source of the first factor.
* `BraidedDualizability.CentralStructureIso.horizontalTargetFst`: the target of the first factor.
* `BraidedDualizability.CentralStructureIso.horizontalSourceSnd`: the source of the second factor.
* `BraidedDualizability.CentralStructureIso.horizontalTargetSnd`: the target of the second factor.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.CentralStructureIso

universe u

attribute [local instance] Canon.CenteredBimodule.outerRightAction
  Canon.CenteredBimodule.outerLeftAction

variable {k : Type u} [Field k] {A B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

section Naturality

variable {A₁ A₂ A₃ : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C₁ D₁ : Canon.CentralAlgebra A₁ A₂} {C₂ D₂ : Canon.CentralAlgebra A₂ A₃}
  {X Y : Canon.CentralAlgebra A₁ A₃} {g : Canon.CentralAlgebraComposition C₁ C₂ X}
  {g' : Canon.CentralAlgebraComposition D₁ D₂ Y} {M : Canon.CenteredBimodule C₁ D₁}
  {N : Canon.CenteredBimodule C₂ D₂} {Z : Canon.CenteredBimodule X Y}
  (h : Canon.HorizontalComposition g g' M N Z)

/-- The left componentwise action is natural in the first component. -/
theorem leftIso_naturality_fst {c c' : C₁.carrier} (f : c ⟶ c') (d : C₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    g.proj.map (f ×ₘ 𝟙 d) ⊵ₗ (h.toFunctor.obj m).obj n ≫ (h.leftIso (c', d) m n).hom =
      (h.leftIso (c, d) m n).hom ≫ (h.toFunctor.map (f ⊵ₗ m)).app (d ⊙ₗ n) := by
  simpa using h.leftIso_naturality (p := (c, d)) (p' := (c', d)) (f ×ₘ 𝟙 d) (𝟙 m) (𝟙 n)

/-- The left componentwise action is natural in the second component. -/
theorem leftIso_naturality_snd (c : C₁.carrier) {d d' : C₂.carrier} (f : d ⟶ d') (m : M.carrier)
    (n : N.carrier) :
    g.proj.map (𝟙 c ×ₘ f) ⊵ₗ (h.toFunctor.obj m).obj n ≫ (h.leftIso (c, d') m n).hom =
      (h.leftIso (c, d) m n).hom ≫ (h.toFunctor.obj (c ⊙ₗ m)).map (f ⊵ₗ n) := by
  simpa using h.leftIso_naturality (p := (c, d)) (p' := (c, d')) (𝟙 c ×ₘ f) (𝟙 m) (𝟙 n)

/-- The left componentwise action is natural in the object of the first bimodule. -/
theorem leftIso_naturality_left (p : C₁.carrier × C₂.carrier) {m m' : M.carrier} (f : m ⟶ m')
    (n : N.carrier) :
    g.proj.obj p ⊴ₗ (h.toFunctor.map f).app n ≫ (h.leftIso p m' n).hom =
      (h.leftIso p m n).hom ≫ (h.toFunctor.map (p.1 ⊴ₗ f)).app (p.2 ⊙ₗ n) := by
  simpa using h.leftIso_naturality (𝟙 p) f (𝟙 n)

/-- The left componentwise action is natural in the object of the second bimodule. -/
theorem leftIso_naturality_right (p : C₁.carrier × C₂.carrier) (m : M.carrier) {n n' : N.carrier}
    (f : n ⟶ n') :
    g.proj.obj p ⊴ₗ (h.toFunctor.obj m).map f ≫ (h.leftIso p m n').hom =
      (h.leftIso p m n).hom ≫ (h.toFunctor.obj (p.1 ⊙ₗ m)).map (p.2 ⊴ₗ f) := by
  simpa using h.leftIso_naturality (𝟙 p) (𝟙 m) f

/-- The right componentwise action is natural in the first component. -/
theorem rightIso_naturality_fst (m : M.carrier) (n : N.carrier) {c c' : D₁.carrier} (f : c ⟶ c')
    (d : D₂.carrier) :
    (h.toFunctor.obj m).obj n ⊴ᵣ g'.proj.map (f ×ₘ 𝟙 d) ≫ (h.rightIso m n (c', d)).hom =
      (h.rightIso m n (c, d)).hom ≫ (h.toFunctor.map (m ⊴ᵣ f)).app (n ⊙ᵣ d) := by
  simpa using h.rightIso_naturality (q := (c, d)) (q' := (c', d)) (𝟙 m) (𝟙 n) (f ×ₘ 𝟙 d)

/-- The right componentwise action is natural in the second component. -/
theorem rightIso_naturality_snd (m : M.carrier) (n : N.carrier) (c : D₁.carrier)
    {d d' : D₂.carrier} (f : d ⟶ d') :
    (h.toFunctor.obj m).obj n ⊴ᵣ g'.proj.map (𝟙 c ×ₘ f) ≫ (h.rightIso m n (c, d')).hom =
      (h.rightIso m n (c, d)).hom ≫ (h.toFunctor.obj (m ⊙ᵣ c)).map (n ⊴ᵣ f) := by
  simpa using h.rightIso_naturality (q := (c, d)) (q' := (c, d')) (𝟙 m) (𝟙 n) (𝟙 c ×ₘ f)

/-- The right componentwise action is natural in the object of the first bimodule. -/
theorem rightIso_naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier)
    (q : D₁.carrier × D₂.carrier) :
    (h.toFunctor.map f).app n ⊵ᵣ g'.proj.obj q ≫ (h.rightIso m' n q).hom =
      (h.rightIso m n q).hom ≫ (h.toFunctor.map (f ⊵ᵣ q.1)).app (n ⊙ᵣ q.2) := by
  simpa using h.rightIso_naturality f (𝟙 n) (𝟙 q)

/-- The right componentwise action is natural in the object of the second bimodule. -/
theorem rightIso_naturality_right (m : M.carrier) {n n' : N.carrier} (f : n ⟶ n')
    (q : D₁.carrier × D₂.carrier) :
    (h.toFunctor.obj m).map f ⊵ᵣ g'.proj.obj q ≫ (h.rightIso m n' q).hom =
      (h.rightIso m n q).hom ≫ (h.toFunctor.obj (m ⊙ᵣ q.1)).map (f ⊵ᵣ q.2) := by
  simpa using h.rightIso_naturality (𝟙 m) f (𝟙 q)

end Naturality

/-- A horizontal composite stays one when the source of the first factor is replaced by an
isomorphic one. -/
noncomputable def horizontalSourceFst (e : CentralStructureIso s t)
    {D₁ : Canon.CentralAlgebra A B} {C₂ D₂ : Canon.CentralAlgebra B E}
    {X Y : Canon.CentralAlgebra A E}
    {g : Canon.CentralAlgebraComposition (⟨T, s⟩ : Canon.CentralAlgebra A B) C₂ X}
    {g' : Canon.CentralAlgebraComposition D₁ D₂ Y}
    {M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D₁}
    {N : Canon.CenteredBimodule C₂ D₂} {Z : Canon.CenteredBimodule X Y}
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition (e.compositionFst g) g' (e.source M) N Z where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance := h.balance
  balance_naturality_left := h.balance_naturality_left
  balance_naturality_middle := h.balance_naturality_middle
  balance_naturality_right := h.balance_naturality_right
  pentagon := h.pentagon
  triangle := h.triangle
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance := h.leftIso_balance
  leftIso_middle a (m : M.carrier) n := by
    change (h.leftIso ((t.right.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map ((e.rightIso.inv.app a).f ⊵ₗ m ≫ (M.centeredRight.iso a m).hom)).app
              (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom ≫
              (h.balance m a n).hom =
        (g.proj.map ((e.rightIso.inv.app a).f ×ₘ 𝟙 (𝟙_ C₂.carrier)) ≫ g.middle.hom.app a) ⊵ₗ
            (h.toFunctor.obj m).obj n ≫
          (h.leftIso (𝟙_ T.carrier, (C₂.central.left.obj a).1) m n).hom ≫
            (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _
    have ho : (h.leftIso ((s.right.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map (M.centeredRight.iso a m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom ≫
              (h.balance m a n).hom =
        g.middle.hom.app a ⊵ₗ (h.toFunctor.obj m).obj n ≫
          (h.leftIso (𝟙_ T.carrier, (C₂.central.left.obj a).1) m n).hom ≫
            (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _ :=
      h.leftIso_middle a m n
    erw [MonoidalLeftAction.comp_actionHomLeft_assoc, ← ho,
      reassoc_of% (leftIso_naturality_fst h (e.rightIso.inv.app a).f (𝟙_ C₂.carrier) m n),
      Functor.map_comp, NatTrans.comp_app_assoc]
    rfl
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance := h.rightIso_balance
  rightIso_middle := h.rightIso_middle
  actions_commute := h.actions_commute
  universal := h.universal
  centeredLeft a (m : M.carrier) n := by
    have hi : (e.leftIso.hom.app a).f ≫ (e.leftIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)
    refine Eq.trans (h.centeredLeft a m n) ?_
    change g.leftIso.hom.app a ⊵ₗ _ ≫
        (h.leftIso ((s.left.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map (M.centeredLeft.iso a m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom =
      (g.leftIso.hom.app a ≫ g.proj.map ((e.leftIso.hom.app a).f ×ₘ 𝟙 (𝟙_ C₂.carrier))) ⊵ₗ _ ≫
        (h.leftIso ((t.left.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map ((e.leftIso.inv.app a).f ⊵ₗ m ≫ (M.centeredLeft.iso a m).hom)).app
              (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom
    erw [MonoidalLeftAction.comp_actionHomLeft_assoc,
      reassoc_of% (leftIso_naturality_fst h (e.leftIso.hom.app a).f (𝟙_ C₂.carrier) m n)]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, hi, MonoidalLeftAction.id_actionHomLeft,
      Category.id_comp]
    rfl
  centeredRight := h.centeredRight

section TargetFst

variable {C₁ : Canon.CentralAlgebra A B} {C₂ D₂ : Canon.CentralAlgebra B E}
  {X Y : Canon.CentralAlgebra A E} {g : Canon.CentralAlgebraComposition C₁ C₂ X}
  {g' : Canon.CentralAlgebraComposition (⟨T, s⟩ : Canon.CentralAlgebra A B) D₂ Y}
  {M : Canon.CenteredBimodule C₁ (⟨T, s⟩ : Canon.CentralAlgebra A B)}
  {N : Canon.CenteredBimodule C₂ D₂} {Z : Canon.CenteredBimodule X Y}

/-- The balanced functor of a horizontal composite after the change of the target of the first
factor. -/
@[reducible]
noncomputable def balancedTargetFst (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) :
    RestrictedBalanced k (t.right ⋙ Canon.DrinfeldCenter.forget T.carrier) C₂.leftFunctor
      M.carrier N.carrier Z.carrier :=
  haveI : NatTrans.IsMonoidal (Iso.refl C₂.leftFunctor).hom := NatTrans.IsMonoidal.id
  changeAction e.rightForget (Iso.refl C₂.leftFunctor) h.toBalancedFunctor

/-- The balancing after the change of the target of the first factor. -/
theorem balancedTargetFst_shift (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) (m : M.carrier) (a : B.carrier)
    (n : N.carrier) :
    @Eq ((h.toFunctor.obj (m ⊙ᵣ (t.right.obj a).1)).obj n ⟶
        (h.toFunctor.obj m).obj ((C₂.central.left.obj a).1 ⊙ₗ n))
      ((balancedTargetFst e h).shift m a n).hom
      ((h.toFunctor.map (m ⊴ᵣ (e.rightIso.inv.app a).f)).app n ≫ (h.balance m a n).hom) := by
  refine (congrArg (fun x => _ ≫ _ ≫ x) ?_).trans (congrArg (_ ≫ ·) (Category.comp_id _))
  change (h.toFunctor.obj m).map (𝟙 ((C₂.central.left.obj a).1) ⊵ₗ n) = _
  rw [MonoidalLeftAction.id_actionHomLeft]
  exact (h.toFunctor.obj m).map_id _

/-- A horizontal composite stays one when the target of the first factor is replaced by an
isomorphic one. -/
noncomputable def horizontalTargetFst (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition g (e.compositionFst g') (e.target M) N Z where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance m a n := (balancedTargetFst e h).shift m a n
  balance_naturality_left f a n := (balancedTargetFst e h).shift_naturality_left f a n
  balance_naturality_middle m _ _ f n := (balancedTargetFst e h).shift_naturality_middle m f n
  balance_naturality_right m a _ _ f := (balancedTargetFst e h).shift_naturality_right m a f
  pentagon m a a' n := (balancedTargetFst e h).shift_pentagon m a a' n
  triangle m n := (balancedTargetFst e h).shift_triangle m n
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance p (m : M.carrier) a n := by
    have hn := leftIso_naturality_left h p (m ⊴ᵣ (e.rightIso.inv.app a).f) n
    have hb := h.leftIso_balance p m a n
    have hm := Canon.BimoduleCategory.middle_naturality_right (k := k) p.1 m
      (e.rightIso.inv.app a).f
    change g.proj.obj p ⊴ₗ ((balancedTargetFst e h).shift m a n).hom ≫
        (h.leftIso p m ((C₂.central.left.obj a).1 ⊙ₗ n)).hom ≫
          (h.toFunctor.obj _).map ((MonoidalLeftAction.actionAssocIso _ _ n).inv ≫
            ((C₂.central.left.obj a).2.β p.2).inv ⊵ₗ n ≫
              (MonoidalLeftAction.actionAssocIso _ _ n).hom) =
      (h.leftIso p (m ⊙ᵣ (t.right.obj a).1) n).hom ≫
        (h.toFunctor.map (Canon.BimoduleCategory.middle k p.1 m (t.right.obj a).1).inv).app _ ≫
          ((balancedTargetFst e h).shift (p.1 ⊙ₗ m) a (p.2 ⊙ₗ n)).hom
    have hm' : p.1 ⊴ₗ (m ⊴ᵣ (e.rightIso.inv.app a).f) ≫
          (Canon.BimoduleCategory.middle k p.1 m (s.right.obj a).1).inv =
        (Canon.BimoduleCategory.middle k p.1 m (t.right.obj a).1).inv ≫
          (p.1 ⊙ₗ m) ⊴ᵣ (e.rightIso.inv.app a).f := by
      rw [Iso.comp_inv_eq, Category.assoc, hm, Iso.inv_hom_id_assoc]
    rw [balancedTargetFst_shift, balancedTargetFst_shift]
    erw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, hb, reassoc_of% hn]
    erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hm', Functor.map_comp,
      NatTrans.comp_app_assoc]
    rfl
  leftIso_middle a (m : M.carrier) n := by
    have ho : (h.leftIso ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map (M.centeredRight.iso a m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom ≫
              (h.balance m a n).hom = _ :=
      h.leftIso_middle a m n
    refine Eq.trans ?_ ho
    have hi : (e.rightIso.hom.app a).f ≫ (e.rightIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.rightIso.hom_inv_id_app a)
    change (h.leftIso ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map ((M.centeredRight.iso a m).hom ≫ m ⊴ᵣ (e.rightIso.hom.app a).f)).app
              (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj (m ⊙ᵣ (t.right.obj a).1)).map
                (MonoidalLeftAction.actionUnitIso n).hom ≫
              ((balancedTargetFst e h).shift m a n).hom = _
    rw [balancedTargetFst_shift]
    erw [Functor.map_comp, NatTrans.comp_app_assoc, NatTrans.naturality_assoc]
    congr 2
    erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← MonoidalRightAction.actionHomRight_comp,
      hi]
    simp
    rfl
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance (m : M.carrier) a n q := by
    have hc : (e.rightIso.inv.app a).f ▷ q.1 ≫ ((s.right.obj a).2.β q.1).hom =
        ((t.right.obj a).2.β q.1).hom ≫ q.1 ◁ (e.rightIso.inv.app a).f :=
      (e.rightIso.inv.app a).comm q.1
    have hs : (m ⊴ᵣ (e.rightIso.inv.app a).f) ⊵ᵣ q.1 ≫
          (MonoidalRightAction.actionAssocIso m (s.right.obj a).1 q.1).inv ≫
            m ⊴ᵣ ((s.right.obj a).2.β q.1).hom ≫
              (MonoidalRightAction.actionAssocIso m q.1 (s.right.obj a).1).hom =
        ((MonoidalRightAction.actionAssocIso m (t.right.obj a).1 q.1).inv ≫
            m ⊴ᵣ ((t.right.obj a).2.β q.1).hom ≫
              (MonoidalRightAction.actionAssocIso m q.1 (t.right.obj a).1).hom) ≫
          (m ⊙ᵣ q.1) ⊴ᵣ (e.rightIso.inv.app a).f := by
      have e₁ : (m ⊴ᵣ (e.rightIso.inv.app a).f) ⊵ᵣ q.1 ≫
            (MonoidalRightAction.actionAssocIso m (s.right.obj a).1 q.1).inv =
          (MonoidalRightAction.actionAssocIso m (t.right.obj a).1 q.1).inv ≫
            m ⊴ᵣ ((e.rightIso.inv.app a).f ▷ q.1) := by simp
      have e₂ : m ⊴ᵣ (q.1 ◁ (e.rightIso.inv.app a).f) ≫
            (MonoidalRightAction.actionAssocIso m q.1 (s.right.obj a).1).hom =
          (MonoidalRightAction.actionAssocIso m q.1 (t.right.obj a).1).hom ≫
            (m ⊙ᵣ q.1) ⊴ᵣ (e.rightIso.inv.app a).f := by simp
      simp only [Category.assoc]
      rw [reassoc_of% e₁, ← MonoidalRightAction.actionHomRight_comp_assoc, hc,
        MonoidalRightAction.actionHomRight_comp_assoc, e₂]
    have hn := rightIso_naturality_left h (m ⊴ᵣ (e.rightIso.inv.app a).f) n q
    change ((balancedTargetFst e h).shift m a n).hom ⊵ᵣ g'.proj.obj q ≫
        (h.rightIso m ((C₂.central.left.obj a).1 ⊙ₗ n) q).hom ≫
          (h.toFunctor.obj (m ⊙ᵣ q.1)).map
            (Canon.BimoduleCategory.middle k (C₂.central.left.obj a).1 n q.2).hom =
      (h.rightIso (m ⊙ᵣ (t.right.obj a).1) n q).hom ≫
        (h.toFunctor.map ((MonoidalRightAction.actionAssocIso m (t.right.obj a).1 q.1).inv ≫
          m ⊴ᵣ ((t.right.obj a).2.β q.1).hom ≫
            (MonoidalRightAction.actionAssocIso m q.1 (t.right.obj a).1).hom)).app (n ⊙ᵣ q.2) ≫
          ((balancedTargetFst e h).shift (m ⊙ᵣ q.1) a (n ⊙ᵣ q.2)).hom
    rw [balancedTargetFst_shift, balancedTargetFst_shift]
    erw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, h.rightIso_balance m a n q,
      reassoc_of% hn, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hs, Functor.map_comp,
      NatTrans.comp_app_assoc]
    rfl
  rightIso_middle a (m : M.carrier) n := by
    have ho : (h.rightIso m n ((s.right.obj a).1, 𝟙_ D₂.carrier)).hom ≫
          (h.toFunctor.obj _).map (MonoidalRightAction.actionUnitIso n).hom ≫
            (h.balance m a n).hom ≫ (h.toFunctor.obj m).map (N.centeredLeft.iso a n).hom = _ :=
      h.rightIso_middle a m n
    have hn := rightIso_naturality_fst h m n (e.rightIso.inv.app a).f (𝟙_ D₂.carrier)
    change (h.rightIso m n ((t.right.obj a).1, 𝟙_ D₂.carrier)).hom ≫
          (h.toFunctor.obj (m ⊙ᵣ (t.right.obj a).1)).map
              (MonoidalRightAction.actionUnitIso n).hom ≫
            ((balancedTargetFst e h).shift m a n).hom ≫
              (h.toFunctor.obj m).map (N.centeredLeft.iso a n).hom =
      (h.toFunctor.obj m).obj n ⊴ᵣ
          (g'.proj.map ((e.rightIso.inv.app a).f ×ₘ 𝟙 (𝟙_ D₂.carrier)) ≫ g'.middle.hom.app a) ≫
        (h.rightIso m n (𝟙_ T.carrier, (D₂.central.left.obj a).1)).hom ≫
          (h.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _
    rw [balancedTargetFst_shift]
    erw [MonoidalRightAction.actionHomRight_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ho)
    erw [reassoc_of% hn, Category.assoc, NatTrans.naturality_assoc]
  actions_commute := h.actions_commute
  universal :=
    have : NatTrans.IsMonoidal (Iso.refl C₂.leftFunctor).hom := NatTrans.IsMonoidal.id
    isBalancedDeligneKellyProduct_changeAction _ _ _ h.universal
  centeredLeft a (m : M.carrier) n := by
    have hn := rightIso_naturality_fst h m n (e.leftIso.hom.app a).f (𝟙_ D₂.carrier)
    have ho : (Z.centeredLeft.iso a ((h.toFunctor.obj m).obj n)).hom ≫
          _ ⊴ᵣ g'.leftIso.hom.app a ≫
            (h.rightIso m n ((s.left.obj a).1, 𝟙_ D₂.carrier)).hom ≫
              (h.toFunctor.obj _).map (MonoidalRightAction.actionUnitIso n).hom = _ :=
      h.centeredLeft a m n
    change (Z.centeredLeft.iso a ((h.toFunctor.obj m).obj n)).hom ≫
        _ ⊴ᵣ (g'.leftIso.hom.app a ≫
            g'.proj.map ((e.leftIso.hom.app a).f ×ₘ 𝟙 (𝟙_ D₂.carrier))) ≫
          (h.rightIso m n ((t.left.obj a).1, 𝟙_ D₂.carrier)).hom ≫
            (h.toFunctor.obj (m ⊙ᵣ (t.left.obj a).1)).map
              (MonoidalRightAction.actionUnitIso n).hom =
      g.leftIso.hom.app a ⊵ₗ (h.toFunctor.obj m).obj n ≫
        (h.leftIso ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (h.toFunctor.map ((M.centeredLeft.iso a m).hom ≫ m ⊴ᵣ (e.leftIso.hom.app a).f)).app
              (𝟙_ C₂.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj (m ⊙ᵣ (t.left.obj a).1)).map
              (MonoidalLeftAction.actionUnitIso n).hom
    erw [MonoidalRightAction.actionHomRight_comp, Category.assoc, reassoc_of% hn,
      Functor.map_comp, NatTrans.comp_app_assoc]
    simp only [← NatTrans.naturality]
    have h₂ := congrArg (fun x => x ≫ (h.toFunctor.map (m ⊴ᵣ (e.leftIso.hom.app a).f)).app n) ho
    refine Eq.trans (Eq.trans ?_ h₂) ?_
    · repeat erw [Category.assoc]
      rfl
    · repeat erw [Category.assoc]
      rfl
  centeredRight := h.centeredRight

end TargetFst

section SourceSnd

variable {C₁ D₁ : Canon.CentralAlgebra E A} {D₂ : Canon.CentralAlgebra A B}
  {X Y : Canon.CentralAlgebra E B}
  {g : Canon.CentralAlgebraComposition C₁ (⟨T, s⟩ : Canon.CentralAlgebra A B) X}
  {g' : Canon.CentralAlgebraComposition D₁ D₂ Y} {M : Canon.CenteredBimodule C₁ D₁}
  {N : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D₂}
  {Z : Canon.CenteredBimodule X Y}

/-- The balanced functor of a horizontal composite after the change of the source of the second
factor. -/
@[reducible]
noncomputable def balancedSourceSnd (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) :
    RestrictedBalanced k D₁.rightFunctor (t.left ⋙ Canon.DrinfeldCenter.forget T.carrier)
      M.carrier N.carrier Z.carrier :=
  haveI : NatTrans.IsMonoidal (Iso.refl D₁.rightFunctor).hom := NatTrans.IsMonoidal.id
  changeAction (Iso.refl D₁.rightFunctor) e.leftForget h.toBalancedFunctor

/-- The balancing after the change of the source of the second factor. -/
theorem balancedSourceSnd_shift (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) (m : M.carrier) (a : A.carrier)
    (n : N.carrier) :
    @Eq ((h.toFunctor.obj (m ⊙ᵣ (D₁.central.right.obj a).1)).obj n ⟶
        (h.toFunctor.obj m).obj ((t.left.obj a).1 ⊙ₗ n))
      ((balancedSourceSnd e h).shift m a n).hom
      ((h.balance m a n).hom ≫ (h.toFunctor.obj m).map ((e.leftIso.hom.app a).f ⊵ₗ n)) := by
  refine (congrArg (fun x => x ≫ _ ≫ _) ?_).trans (Category.id_comp _)
  change (h.toFunctor.map (m ⊴ᵣ 𝟙 ((D₁.central.right.obj a).1))).app n = _
  rw [MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- A horizontal composite stays one when the source of the second factor is replaced by an
isomorphic one. -/
noncomputable def horizontalSourceSnd (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition (e.compositionSnd g) g' M (e.source N) Z where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance m a n := (balancedSourceSnd e h).shift m a n
  balance_naturality_left f a n := (balancedSourceSnd e h).shift_naturality_left f a n
  balance_naturality_middle m _ _ f n := (balancedSourceSnd e h).shift_naturality_middle m f n
  balance_naturality_right m a _ _ f := (balancedSourceSnd e h).shift_naturality_right m a f
  pentagon m a a' n := (balancedSourceSnd e h).shift_pentagon m a a' n
  triangle m n := (balancedSourceSnd e h).shift_triangle m n
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance p m a (n : N.carrier) := by
    have hn := leftIso_naturality_right h p m ((e.leftIso.hom.app a).f ⊵ₗ n)
    have hc : (e.leftIso.hom.app a).f ▷ p.2 ≫ ((t.left.obj a).2.β p.2).hom =
        ((s.left.obj a).2.β p.2).hom ≫ p.2 ◁ (e.leftIso.hom.app a).f :=
      (e.leftIso.hom.app a).comm p.2
    have hc' : p.2 ◁ (e.leftIso.hom.app a).f ≫ ((t.left.obj a).2.β p.2).inv =
        ((s.left.obj a).2.β p.2).inv ≫ (e.leftIso.hom.app a).f ▷ p.2 := by
      rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
    have hs : p.2 ⊴ₗ ((e.leftIso.hom.app a).f ⊵ₗ n) ≫
          (MonoidalLeftAction.actionAssocIso p.2 (t.left.obj a).1 n).inv ≫
            ((t.left.obj a).2.β p.2).inv ⊵ₗ n ≫
              (MonoidalLeftAction.actionAssocIso (t.left.obj a).1 p.2 n).hom =
        ((MonoidalLeftAction.actionAssocIso p.2 (s.left.obj a).1 n).inv ≫
            ((s.left.obj a).2.β p.2).inv ⊵ₗ n ≫
              (MonoidalLeftAction.actionAssocIso (s.left.obj a).1 p.2 n).hom) ≫
          (e.leftIso.hom.app a).f ⊵ₗ (p.2 ⊙ₗ n) := by
      have e₁ : p.2 ⊴ₗ ((e.leftIso.hom.app a).f ⊵ₗ n) ≫
            (MonoidalLeftAction.actionAssocIso p.2 (t.left.obj a).1 n).inv =
          (MonoidalLeftAction.actionAssocIso p.2 (s.left.obj a).1 n).inv ≫
            (p.2 ◁ (e.leftIso.hom.app a).f) ⊵ₗ n := by simp
      have e₂ : ((e.leftIso.hom.app a).f ▷ p.2) ⊵ₗ n ≫
            (MonoidalLeftAction.actionAssocIso (t.left.obj a).1 p.2 n).hom =
          (MonoidalLeftAction.actionAssocIso (s.left.obj a).1 p.2 n).hom ≫
            (e.leftIso.hom.app a).f ⊵ₗ (p.2 ⊙ₗ n) := by simp
      simp only [Category.assoc]
      rw [reassoc_of% e₁, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hc',
        MonoidalLeftAction.comp_actionHomLeft_assoc, e₂]
    change g.proj.obj p ⊴ₗ ((balancedSourceSnd e h).shift m a n).hom ≫
        (h.leftIso p m ((t.left.obj a).1 ⊙ₗ n)).hom ≫
          (h.toFunctor.obj (p.1 ⊙ₗ m)).map
            ((MonoidalLeftAction.actionAssocIso p.2 (t.left.obj a).1 n).inv ≫
              ((t.left.obj a).2.β p.2).inv ⊵ₗ n ≫
                (MonoidalLeftAction.actionAssocIso (t.left.obj a).1 p.2 n).hom) =
      (h.leftIso p (m ⊙ᵣ (D₁.central.right.obj a).1) n).hom ≫
        (h.toFunctor.map
            (Canon.BimoduleCategory.middle k p.1 m (D₁.central.right.obj a).1).inv).app _ ≫
          ((balancedSourceSnd e h).shift (p.1 ⊙ₗ m) a (p.2 ⊙ₗ n)).hom
    rw [balancedSourceSnd_shift, balancedSourceSnd_shift]
    have ho := congrArg
      (fun x => x ≫ (h.toFunctor.obj (p.1 ⊙ₗ m)).map ((e.leftIso.hom.app a).f ⊵ₗ (p.2 ⊙ₗ n)))
      (h.leftIso_balance p m a n)
    erw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% hn,
      ← Functor.map_comp, hs, Functor.map_comp]
    refine Eq.trans (Eq.trans ?_ ho) ?_
    · repeat erw [Category.assoc]
      rfl
    · repeat erw [Category.assoc]
      rfl
  leftIso_middle a m (n : N.carrier) := by
    have hn := leftIso_naturality_snd h (𝟙_ C₁.carrier) (e.leftIso.hom.app a).f m n
    have ho := congrArg
      (fun x => x ≫ (h.toFunctor.obj m).map ((e.leftIso.hom.app a).f ⊵ₗ n))
      (h.leftIso_middle a m n)
    change (h.leftIso ((C₁.central.right.obj a).1, 𝟙_ T.carrier) m n).hom ≫
          (h.toFunctor.map (M.centeredRight.iso a m).hom).app (𝟙_ T.carrier ⊙ₗ n) ≫
            (h.toFunctor.obj (m ⊙ᵣ (D₁.central.right.obj a).1)).map
                (MonoidalLeftAction.actionUnitIso n).hom ≫
              ((balancedSourceSnd e h).shift m a n).hom =
      (g.middle.hom.app a ≫ g.proj.map (𝟙 (𝟙_ C₁.carrier) ×ₘ (e.leftIso.hom.app a).f)) ⊵ₗ
          (h.toFunctor.obj m).obj n ≫
        (h.leftIso (𝟙_ C₁.carrier, (t.left.obj a).1) m n).hom ≫
          (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _
    rw [balancedSourceSnd_shift]
    erw [MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% hn, NatTrans.naturality]
    refine Eq.trans (Eq.trans ?_ ho) ?_
    · repeat erw [Category.assoc]
      rfl
    · repeat erw [Category.assoc]
      rfl
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance m a (n : N.carrier) q := by
    have hn := rightIso_naturality_right h m ((e.leftIso.hom.app a).f ⊵ₗ n) q
    have hm : ((e.leftIso.hom.app a).f ⊵ₗ n) ⊵ᵣ q.2 ≫
          (Canon.BimoduleCategory.middle k (t.left.obj a).1 n q.2).hom =
        (Canon.BimoduleCategory.middle k (s.left.obj a).1 n q.2).hom ≫
          (e.leftIso.hom.app a).f ⊵ₗ (n ⊙ᵣ q.2) :=
      Canon.BimoduleCategory.middle_naturality_left _ _ _
    have ho := congrArg
      (fun x => x ≫ (h.toFunctor.obj (m ⊙ᵣ q.1)).map ((e.leftIso.hom.app a).f ⊵ₗ (n ⊙ᵣ q.2)))
      (h.rightIso_balance m a n q)
    change ((balancedSourceSnd e h).shift m a n).hom ⊵ᵣ g'.proj.obj q ≫
        (h.rightIso m ((t.left.obj a).1 ⊙ₗ n) q).hom ≫
          (h.toFunctor.obj (m ⊙ᵣ q.1)).map
            (Canon.BimoduleCategory.middle k (t.left.obj a).1 n q.2).hom =
      (h.rightIso (m ⊙ᵣ (D₁.central.right.obj a).1) n q).hom ≫
        (h.toFunctor.map
          ((MonoidalRightAction.actionAssocIso m (D₁.central.right.obj a).1 q.1).inv ≫
          m ⊴ᵣ ((D₁.central.right.obj a).2.β q.1).hom ≫
            (MonoidalRightAction.actionAssocIso m q.1 (D₁.central.right.obj a).1).hom)).app
              (n ⊙ᵣ q.2) ≫
          ((balancedSourceSnd e h).shift (m ⊙ᵣ q.1) a (n ⊙ᵣ q.2)).hom
    rw [balancedSourceSnd_shift, balancedSourceSnd_shift]
    erw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% hn,
      ← Functor.map_comp, hm, Functor.map_comp]
    refine Eq.trans (Eq.trans ?_ ho) ?_
    · repeat erw [Category.assoc]
      rfl
    · repeat erw [Category.assoc]
      rfl
  rightIso_middle a m (n : N.carrier) := by
    refine Eq.trans ?_ (h.rightIso_middle a m n)
    have hi : (e.leftIso.hom.app a).f ≫ (e.leftIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)
    change (h.rightIso m n ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)).hom ≫
        (h.toFunctor.obj (m ⊙ᵣ (D₁.central.right.obj a).1)).map
            (MonoidalRightAction.actionUnitIso n).hom ≫
          ((balancedSourceSnd e h).shift m a n).hom ≫
            (h.toFunctor.obj m).map
              ((e.leftIso.inv.app a).f ⊵ₗ n ≫ (N.centeredLeft.iso a n).hom) = _
    rw [balancedSourceSnd_shift]
    erw [Category.assoc, ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hi]
    simp
  actions_commute := h.actions_commute
  universal :=
    have : NatTrans.IsMonoidal (Iso.refl D₁.rightFunctor).hom := NatTrans.IsMonoidal.id
    isBalancedDeligneKellyProduct_changeAction _ _ _ h.universal
  centeredLeft := h.centeredLeft
  centeredRight a m (n : N.carrier) := by
    have hn := leftIso_naturality_snd h (𝟙_ C₁.carrier) (e.rightIso.hom.app a).f m n
    have hi : (e.rightIso.hom.app a).f ≫ (e.rightIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.rightIso.hom_inv_id_app a)
    refine Eq.trans (h.centeredRight a m n) ?_
    change g.rightIso.hom.app a ⊵ₗ (h.toFunctor.obj m).obj n ≫
        (h.leftIso (𝟙_ C₁.carrier, (s.right.obj a).1) m n).hom ≫
          (h.toFunctor.obj _).map (N.centeredRight.iso a n).hom ≫
            (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _ =
      (g.rightIso.hom.app a ≫ g.proj.map (𝟙 (𝟙_ C₁.carrier) ×ₘ (e.rightIso.hom.app a).f)) ⊵ₗ
          (h.toFunctor.obj m).obj n ≫
        (h.leftIso (𝟙_ C₁.carrier, (t.right.obj a).1) m n).hom ≫
          (h.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map
              ((e.rightIso.inv.app a).f ⊵ₗ n ≫ (N.centeredRight.iso a n).hom) ≫
            (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _
    erw [MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% hn]
    erw [← Functor.map_comp_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hi]
    simp
    rfl

end SourceSnd

section TargetSnd

variable {C₁ D₁ : Canon.CentralAlgebra E A} {C₂ : Canon.CentralAlgebra A B}
  {X Y : Canon.CentralAlgebra E B} {g : Canon.CentralAlgebraComposition C₁ C₂ X}
  {g' : Canon.CentralAlgebraComposition D₁ (⟨T, s⟩ : Canon.CentralAlgebra A B) Y}
  {M : Canon.CenteredBimodule C₁ D₁}
  {N : Canon.CenteredBimodule C₂ (⟨T, s⟩ : Canon.CentralAlgebra A B)}
  {Z : Canon.CenteredBimodule X Y}

/-- A horizontal composite stays one when the target of the second factor is replaced by an
isomorphic one. -/
noncomputable def horizontalTargetSnd (e : CentralStructureIso s t)
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition g (e.compositionSnd g') M (e.target N) Z where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance := h.balance
  balance_naturality_left := h.balance_naturality_left
  balance_naturality_middle := h.balance_naturality_middle
  balance_naturality_right := h.balance_naturality_right
  pentagon := h.pentagon
  triangle := h.triangle
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance := h.leftIso_balance
  leftIso_middle := h.leftIso_middle
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance := h.rightIso_balance
  rightIso_middle a m (n : N.carrier) := by
    have hn := rightIso_naturality_snd h m n (𝟙_ D₁.carrier) (e.leftIso.hom.app a).f
    have ho := congrArg
      (fun x => x ≫ (h.toFunctor.obj m).map (n ⊴ᵣ (e.leftIso.hom.app a).f))
      (h.rightIso_middle a m n)
    change (h.rightIso m n ((D₁.central.right.obj a).1, 𝟙_ T.carrier)).hom ≫
        (h.toFunctor.obj (m ⊙ᵣ (D₁.central.right.obj a).1)).map
            (MonoidalRightAction.actionUnitIso n).hom ≫
          (h.balance m a n).hom ≫
            (h.toFunctor.obj m).map
              ((N.centeredLeft.iso a n).hom ≫ n ⊴ᵣ (e.leftIso.hom.app a).f) =
      (h.toFunctor.obj m).obj n ⊴ᵣ
          (g'.middle.hom.app a ≫ g'.proj.map (𝟙 (𝟙_ D₁.carrier) ×ₘ (e.leftIso.hom.app a).f)) ≫
        (h.rightIso m n (𝟙_ D₁.carrier, (t.left.obj a).1)).hom ≫
          (h.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _
    erw [MonoidalRightAction.actionHomRight_comp, Category.assoc, reassoc_of% hn,
      NatTrans.naturality, Functor.map_comp]
    refine Eq.trans (Eq.trans ?_ ho) ?_
    · repeat erw [Category.assoc]
    · repeat erw [Category.assoc]
      rfl
  actions_commute := h.actions_commute
  universal := h.universal
  centeredLeft := h.centeredLeft
  centeredRight a m (n : N.carrier) := by
    have hn := rightIso_naturality_snd h m n (𝟙_ D₁.carrier) (e.rightIso.hom.app a).f
    have ho := congrArg
      (fun x => x ≫ (h.toFunctor.obj m).map (n ⊴ᵣ (e.rightIso.hom.app a).f))
      (h.centeredRight a m n)
    change (Z.centeredRight.iso a ((h.toFunctor.obj m).obj n)).hom ≫
        _ ⊴ᵣ (g'.rightIso.hom.app a ≫
            g'.proj.map (𝟙 (𝟙_ D₁.carrier) ×ₘ (e.rightIso.hom.app a).f)) ≫
          (h.rightIso m n (𝟙_ D₁.carrier, (t.right.obj a).1)).hom ≫
            (h.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _ =
      g.rightIso.hom.app a ⊵ₗ (h.toFunctor.obj m).obj n ≫
        (h.leftIso (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) m n).hom ≫
          (h.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map
              ((N.centeredRight.iso a n).hom ≫ n ⊴ᵣ (e.rightIso.hom.app a).f) ≫
            (h.toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _
    erw [MonoidalRightAction.actionHomRight_comp, Category.assoc, reassoc_of% hn,
      NatTrans.naturality, Functor.map_comp, Category.assoc, NatTrans.naturality]
    refine Eq.trans (Eq.trans ?_ ho) ?_
    · repeat erw [Category.assoc]
      rfl
    · repeat erw [Category.assoc]
      rfl

end TargetSnd

end BraidedDualizability.CentralStructureIso
