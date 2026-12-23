import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.FreeAlgebra
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.PrTensor.Bimodule
import Canon.PrTensor.InducedFunctor

/-!
# Centered bimodules with right action restricted to the product of the two objects

Along the extension `W → D` of the central functor of `D` the right action of a centered
bimodule category `M` from `C` to `D` becomes one from `C` to `W`.

* `BraidedDualizability.TwoCells.underlying`: the extension as a functor of tensor categories.
* `BraidedDualizability.TwoCells.restrictRight`: the restricted centered bimodule category.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {C D : CentralAlg X Y} (e : PairExtension π D.functor)

/-- A commutative square acting from the right. -/
theorem actionHom_comp_of_eq {K : Type*} [Category K] [MonoidalCategory K] {N : Type*}
    [Category N] [MonoidalRightAction K N] {n n' : N} {a a' b b' : K} (g : n ⟶ n') {x : a ⟶ a'}
    {y : a' ⟶ b'} {z : a ⟶ b} {w : b ⟶ b'} (h : x ≫ y = z ≫ w) :
    (g ⊙ᵣₘ x) ≫ n' ⊴ᵣ y = n ⊴ᵣ z ≫ (g ⊙ᵣₘ w) := by
  rw [← MonoidalRightAction.id_actionHom, ← MonoidalRightAction.id_actionHom,
    ← MonoidalRightAction.actionHom_comp, ← MonoidalRightAction.actionHom_comp, h,
    Category.comp_id, Category.id_comp]

/-- A half-braiding square moved across the associator of a right action. -/
theorem actionHomLeft_comp_of_eq {K : Type*} [Category K] [MonoidalCategory K] {N : Type*}
    [Category N] [MonoidalRightAction K N] (n : N) {a a' v : K} {x : a ⟶ a'}
    {y : a ⊗ v ⟶ v ⊗ a} {y' : a' ⊗ v ⟶ v ⊗ a'} (h : x ▷ v ≫ y' = y ≫ v ◁ x) :
    (αᵣ n a v).inv ≫ n ⊴ᵣ y ≫ (αᵣ n v a).hom ≫ (n ⊙ᵣ v) ⊴ᵣ x =
      (n ⊴ᵣ x) ⊵ᵣ v ≫ (αᵣ n a' v).inv ≫ n ⊴ᵣ y' ≫ (αᵣ n v a').hom := by
  have h' := congrArg (n ⊴ᵣ ·) h
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc] at h'
  simp only [MonoidalRightAction.action_actionHomRight, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h']
  simp

/-- A monoidal comparison moved across a middle associator and a right action. -/
theorem comp_actionHomRight_of_eq {J K N : Type (u + 1)} [Category.{u} J] [MonoidalCategory J]
    [Category.{u} K] [MonoidalCategory K] [Category.{u} N] [MonoidalLeftAction J N]
    [MonoidalRightAction K N] [TensorCat.BimoduleCategory J K N] {c : J} {n : N}
    {d d' u u' t t' t'' : K}
    {n₁ n₂ n₃ : N} (f₁ : n₁ ⟶ n₂) (f₂ : n₂ ⟶ n₃) (f : n₃ ⟶ c ⊙ₗ (n ⊙ᵣ u))
    (g : c ⊙ₗ n ⟶ n ⊙ᵣ d) {x : d ⟶ d'} {y : u ⟶ u'}
    {z : d ⊗ u ⟶ t} {w : t ⟶ t'} {z' : d' ⊗ u' ⟶ t''} {v : t'' ⟶ t'}
    (h : z ≫ w = (x ⊗ₘ y) ≫ z' ≫ v) :
    (f₁ ≫ f₂ ≫ f ≫ (TensorCat.BimoduleCategory.middleAssocIso c n u).inv ≫ g ⊵ᵣ u ≫
        (αᵣ n d u).inv ≫ n ⊴ᵣ z) ≫ n ⊴ᵣ w =
      f₁ ≫ f₂ ≫ (f ≫ c ⊴ₗ (n ⊴ᵣ y)) ≫ (TensorCat.BimoduleCategory.middleAssocIso c n u').inv ≫
        (g ≫ n ⊴ᵣ x) ⊵ᵣ u' ≫ ((αᵣ n d' u').inv ≫ n ⊴ᵣ z') ≫ n ⊴ᵣ v := by
  have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 n) y
  simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
    MonoidalRightAction.id_actionHom] at hm
  have hm' : c ⊴ₗ (n ⊴ᵣ y) ≫ (TensorCat.BimoduleCategory.middleAssocIso c n u').inv =
      (TensorCat.BimoduleCategory.middleAssocIso c n u).inv ≫ (c ⊙ₗ n) ⊴ᵣ y := by
    rw [Iso.comp_inv_eq, Category.assoc, hm, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hm', ← MonoidalRightAction.actionHomRight_comp n z w, h]
  simp only [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, MonoidalCategory.tensorHom_def,
    MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalRightAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.action_exchange_assoc]

/-- The extension of a central functor as a functor between the tensor categories. -/
noncomputable abbrev underlying : (productAlg π).carrier ⥤ D.carrier :=
  e.functor ⋙ Center.forget D.carrier

/-- The extension is monoidal as a functor between the tensor categories. -/
noncomputable instance underlyingMonoidal : (underlying e).Monoidal :=
  (inferInstance : (e.functor ⋙ Center.forget D.carrier).Monoidal)

/-- A centered bimodule category with right action restricted along the extension. -/
@[reducible]
noncomputable def restrictRight (M : CenteredBimod C D) : CenteredBimod C (productAlg π) where
  toBimodCatB :=
    TensBridge.restrictRight (underlying e) e.isCocontinuousLinear M.toBimodCatB
  centering p m := M.centering p m ≪≫
    (MonoidalRightAction.actionLeft D.carrier m).mapIso
      ((Center.forget D.carrier).mapIso (e.iso.app p).symm)
  centering_naturality {p p' m m'} f g := by
    have h : (D.functor.map f).f ≫ (e.iso.inv.app p').f =
        (e.iso.inv.app p).f ≫ (underlying e).map (π.functor.map f) :=
      congrArg Center.Hom.f (e.iso.inv.naturality f)
    change ((C.functor.map f).f ⊙ₗₘ g) ≫ (M.centering p' m').hom ≫
        (m' ⊴ᵣ (e.iso.inv.app p').f) =
      ((M.centering p m).hom ≫ (m ⊴ᵣ (e.iso.inv.app p).f)) ≫
        (g ⊙ᵣₘ (underlying e).map (π.functor.map f))
    rw [← Category.assoc, M.centering_naturality f g, Category.assoc, Category.assoc]
    exact congrArg ((M.centering p m).hom ≫ ·) (actionHom_comp_of_eq g h)
  centering_left p c m := by
    have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m)
      (e.iso.inv.app p).f
    simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      MonoidalRightAction.id_actionHom] at h
    change (M.centering p (c ⊙ₗ m)).hom ≫ (c ⊙ₗ m) ⊴ᵣ (e.iso.inv.app p).f =
      (αₗ (C.functor.obj p).1 c m).inv ≫ ((C.functor.obj p).2.β c).hom ⊵ₗ m ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫
          c ⊴ₗ ((M.centering p m).hom ≫ m ⊴ᵣ (e.iso.inv.app p).f) ≫
            (TensorCat.BimoduleCategory.middleAssocIso c m
              ((underlying e).obj (π.functor.obj p))).inv
    rw [M.centering_left, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    have h' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _))
    exact (congrArg (fun t => (αₗ (C.functor.obj p).1 c m).inv ≫
      ((C.functor.obj p).2.β c).hom ⊵ₗ m ≫ (αₗ c (C.functor.obj p).1 m).hom ≫
        c ⊴ₗ (M.centering p m).hom ≫ t) h').trans (congrArg (fun t =>
      (αₗ (C.functor.obj p).1 c m).inv ≫ ((C.functor.obj p).2.β c).hom ⊵ₗ m ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ t) (Category.assoc _ _ _).symm)
  centering_right p m w := by
    have hb := congrArg Center.Hom.f (e.map_braiding (π.functor.obj p) w)
    have hι := (e.iso.inv.app p).comm ((underlying e).obj w)
    have hμ : (μ e.functor w (π.functor.obj p)).f ≫ (δ e.functor w (π.functor.obj p)).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.μ_δ e.functor w (π.functor.obj p))
    change (M.centering p (m ⊙ᵣ (underlying e).obj w)).hom ≫
        (m ⊙ᵣ (underlying e).obj w) ⊴ᵣ (e.iso.inv.app p).f =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
          ((underlying e).obj w)).inv ≫
        ((M.centering p m).hom ≫ m ⊴ᵣ (e.iso.inv.app p).f) ⊵ᵣ (underlying e).obj w ≫
          ((αᵣ m (e.functor.obj (π.functor.obj p)).1 ((underlying e).obj w)).inv ≫
            m ⊴ᵣ (𝟙 _ ≫ (μ e.functor (π.functor.obj p) w).f)) ≫
            m ⊴ᵣ (e.functor.map (β_ (π.functor.obj p) w).hom).f ≫
              m ⊴ᵣ ((δ e.functor w (π.functor.obj p)).f ≫ 𝟙 _) ≫
                (αᵣ m ((underlying e).obj w) (e.functor.obj (π.functor.obj p)).1).hom
    have hb' : (μ e.functor (π.functor.obj p) w).f ≫
        (e.functor.map (β_ (π.functor.obj p) w).hom).f ≫
          (δ e.functor w (π.functor.obj p)).f =
        ((e.functor.obj (π.functor.obj p)).2.β ((underlying e).obj w)).hom := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) hb).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hμ).trans (Category.comp_id _))
    rw [M.centering_right]
    simp only [Category.comp_id, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    refine congrArg (fun t =>
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
          ((underlying e).obj w)).inv ≫
        (M.centering p m).hom ⊵ᵣ (underlying e).obj w ≫ t) ?_
    refine (actionHomLeft_comp_of_eq m hι).trans ?_
    refine congrArg (fun t => _ ≫ _ ≫ t) ?_
    have hb'' : m ⊴ᵣ ((e.functor.obj (π.functor.obj p)).2.β ((underlying e).obj w)).hom =
        m ⊴ᵣ (𝟙 _ ≫ (μ e.functor (π.functor.obj p) w).f) ≫
          m ⊴ᵣ (e.functor.map (β_ (π.functor.obj p) w).hom).f ≫
            m ⊴ᵣ (δ e.functor w (π.functor.obj p)).f := by
      rw [← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
        Category.id_comp, hb']
      rfl
    exact (congrArg (· ≫ _) hb'').trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  centering_tensor p q m := by
    have : NatTrans.IsMonoidal e.iso.inv :=
      have := e.isMonoidal_iso
      inferInstance
    have ht : (μ D.functor p q).f ≫ (e.iso.inv.app (p ⊗ q)).f =
        ((e.iso.inv.app p).f ⊗ₘ (e.iso.inv.app q).f) ≫
          (𝟙 _ ≫ (μ e.functor (π.functor.obj p) (π.functor.obj q)).f) ≫
            (e.functor.map (𝟙 _ ≫ μ π.functor p q)).f := by
      refine (congrArg Center.Hom.f (NatTrans.IsMonoidal.tensor (τ := e.iso.inv) p q)).trans ?_
      refine congrArg (_ ≫ ·) ?_
      exact congrArg₂ (· ≫ ·) (Category.id_comp _).symm
        (congrArg (fun t => (e.functor.map t).f) (Category.id_comp _).symm)
    change (M.centering (p ⊗ q) m).hom ≫ m ⊴ᵣ (e.iso.inv.app (p ⊗ q)).f =
      (δ C.functor p q).f ⊵ₗ m ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (C.functor.obj p).1 ⊴ₗ ((M.centering q m).hom ≫ m ⊴ᵣ (e.iso.inv.app q).f) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
            ((underlying e).obj (π.functor.obj q))).inv ≫
            ((M.centering p m).hom ≫ m ⊴ᵣ (e.iso.inv.app p).f) ⊵ᵣ
                (underlying e).obj (π.functor.obj q) ≫
              ((αᵣ m (e.functor.obj (π.functor.obj p)).1
                  ((underlying e).obj (π.functor.obj q))).inv ≫
                m ⊴ᵣ (𝟙 _ ≫ (μ e.functor (π.functor.obj p) (π.functor.obj q)).f)) ≫
                m ⊴ᵣ (e.functor.map (𝟙 _ ≫ μ π.functor p q)).f
    rw [M.centering_tensor, MonoidalLeftAction.actionHomRight_comp]
    exact comp_actionHomRight_of_eq ((δ C.functor p q).f ⊵ₗ m)
      (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom
      ((C.functor.obj p).1 ⊴ₗ (M.centering q m).hom) (M.centering p m).hom ht

end BraidedDualizability.TwoCells
