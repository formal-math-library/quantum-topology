import Canon.CategoryTheory.Monoidal.Module.Opposite


universe w v u u₁ u₂

namespace CategoryTheory.MonoidalCategory.MonoidalRightAction

open MonObj

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]

noncomputable def internalHom (m : M) [(actionLeft A m).IsLeftAdjoint] (n : M) : A :=
  (actionLeft A m).rightAdjoint.obj n

noncomputable def internalHomEv (m : M) [(actionLeft A m).IsLeftAdjoint] (n : M) :
    m ⊙ᵣ (actionLeft A m).rightAdjoint.obj n ⟶ n :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A m)).counit.app n

noncomputable def internalHomComp (m n p : M) [(actionLeft A m).IsLeftAdjoint]
    [(actionLeft A n).IsLeftAdjoint] :
    (actionLeft A m).rightAdjoint.obj n ⊗ (actionLeft A n).rightAdjoint.obj p ⟶
      (actionLeft A m).rightAdjoint.obj p :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv _ _
    ((αᵣ m _ _).hom ≫ internalHomEv m n ⊵ᵣ _ ≫ internalHomEv n p)

noncomputable instance monObjInternalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] :
    MonObj ((actionLeft A m).rightAdjoint.obj m) := by
  have key {X : A} (f g : X ⟶ (actionLeft A m).rightAdjoint.obj m)
      (h : m ⊴ᵣ f ≫ internalHomEv (A := A) m m = m ⊴ᵣ g ≫ internalHomEv m m) : f = g := by
    apply ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv X m).symm.injective
    simp only [Adjunction.homEquiv_counit, internalHomEv] at h ⊢
    exact h
  have tr {X : A} (f : (actionLeft A m).obj X ⟶ m) :
      m ⊴ᵣ ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv X m f) ≫
        internalHomEv m m = f := by
    have := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv X m).symm_apply_apply f
    simp only [Adjunction.homEquiv_counit, internalHomEv] at this ⊢
    exact this
  exact
  { one := (Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv _ _ (ρᵣ m).hom
    mul := internalHomComp m m m
    one_mul := key _ _ (by
      rw [actionHomRight_comp_assoc, internalHomComp, tr]
      erw [actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
        ← comp_actionHomLeft_assoc, tr]
      rw [actionHom_leftUnitor_assoc])
    mul_one := key _ _ (by
      rw [actionHomRight_comp_assoc, internalHomComp, tr]
      erw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        action_exchange_assoc, tr]
      rw [actionHom_rightUnitor_assoc, actionUnitIso_hom_naturality])
    mul_assoc := key _ _ (by
      rw [actionHomRight_comp_assoc, internalHomComp, tr]
      erw [actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
        ← comp_actionHomLeft_assoc, tr]
      rw [actionHomRight_comp_assoc, actionHomRight_comp_assoc]
      erw [tr, whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        action_exchange_assoc, tr]
      erw [comp_actionHomLeft_assoc, comp_actionHomLeft_assoc, actionHomLeft_tensor_assoc,
        Iso.inv_hom_id_assoc, actionHom_associator_assoc]) }

noncomputable def internalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] : Mon A :=
  Mon.mk ((actionLeft A m).rightAdjoint.obj m)

def IsActionGenerator (m : M) [(actionLeft A m).IsLeftAdjoint] : Prop :=
  (actionLeft A m).rightAdjoint.Faithful

def IsActionProjective (m : M) [(actionLeft A m).IsLeftAdjoint] : Prop :=
  Limits.PreservesColimitsOfSize.{v, v} (actionLeft A m).rightAdjoint

structure IsActionProgenerator (m : M) [(actionLeft A m).IsLeftAdjoint] : Prop where
  isActionProjective : IsActionProjective (A := A) m
  isActionGenerator : IsActionGenerator (A := A) m

end CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A]

noncomputable def leftActionHom (M : Pr.{w, v, u} k) [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] (a : A) : M ⟶ M :=
  have h := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := A)
    (M := M)).1 a
  { functor := (MonoidalLeftAction.curriedAction A M).obj a
    additive := h.fst
    linear := h.snd.1
    preservesColimits := h.snd.2 }

noncomputable def rightActionHom (N : Pr.{w, v, u} k) [MonoidalRightAction A N]
    [IsRightModuleCategory k A N] (a : A) : N ⟶ N :=
  have h := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A)
    (M := N)).2 a
  { functor := (MonoidalRightAction.curriedAction A N).flip.flip.obj a
    additive := h.fst
    linear := h.snd.1
    preservesColimits := h.snd.2 }

@[simps]
def zigLineatorι {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M] (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (f : n ⟶ n'),
      a ⊴ₗ (ev.obj m).map f ≫ μₗ (ev.flip.obj n') a m =
        μₗ (ev.flip.obj n) a m ≫ (ev.obj (a ⊙ₗ m)).map f)
    (a : A) (m : M) :
    (ev.obj m ⋙ MonoidalLeftAction.curriedAction A M) ⋙
        (Functor.whiskeringRight M M M).obj ((MonoidalLeftAction.curriedAction A M).obj a) ⟶
      ev.obj (a ⊙ₗ m) ⋙ MonoidalLeftAction.curriedAction A M where
  app n :=
    { app m' := (αₗ a ((ev.obj m).obj n) m').inv ≫ μₗ (ev.flip.obj n) a m ⊵ₗ m'
      naturality x x' g := by
        change a ⊴ₗ ((ev.obj m).obj n ⊴ₗ g) ≫ (αₗ a _ _).inv ≫ μₗ (ev.flip.obj n) a m ⊵ₗ x' =
          ((αₗ a _ _).inv ≫ μₗ (ev.flip.obj n) a m ⊵ₗ x) ≫ (ev.obj (a ⊙ₗ m)).obj n ⊴ₗ g
        rw [reassoc_of% (show a ⊴ₗ ((ev.obj m).obj n ⊴ₗ g) ≫ (αₗ a _ x').inv =
          (αₗ a _ x).inv ≫ (a ⊗ (ev.obj m).obj n) ⊴ₗ g by
            simp only [tensor_actionHomRight, Iso.inv_hom_id_assoc]), Category.assoc]
        congr 1
        exact MonoidalLeftAction.action_exchange _ _ }
  naturality n n' f := by
    ext m'
    change a ⊴ₗ ((ev.obj m).map f ⊵ₗ m') ≫ (αₗ a _ _).inv ≫ μₗ (ev.flip.obj n') a m ⊵ₗ m' =
      ((αₗ a _ _).inv ≫ μₗ (ev.flip.obj n) a m ⊵ₗ m') ≫ (ev.obj (a ⊙ₗ m)).map f ⊵ₗ m'
    rw [reassoc_of% (show a ⊴ₗ ((ev.obj m).map f ⊵ₗ m') ≫ (αₗ a _ m').inv =
      (αₗ a _ m').inv ≫ (a ◁ (ev.obj m).map f) ⊵ₗ m' by
        simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]), Category.assoc]
    congr 1
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft]
    congr 1
    exact hnat a m f

noncomputable def zigLineator {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (f : n ⟶ n'),
      a ⊴ₗ (ev.obj m).map f ≫ μₗ (ev.flip.obj n') a m =
        μₗ (ev.flip.obj n) a m ≫ (ev.obj (a ⊙ₗ m)).map f)
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : M ⥤ (T.pt ⟶ M))
    (Zι : Z ⋙ precomp T.ι.functor M ≅
      ev ⋙ (Functor.whiskeringRight N A (M ⥤ M)).obj (MonoidalLeftAction.curriedAction A M))
    (hZ : ∀ m : M, IsBalancedNatTrans A (Zι.app m).hom
      (fun n b m' => (Z.obj m).functor.mapIso (T.ι.balancing n b m'))
      (fun n b m' => (MonoidalLeftAction.actionRight A m').mapIso
        (Functor.RightLinear.μᵣIso (ev.obj m) n b).symm ≪≫ αₗ ((ev.obj m).obj n) b m'))
    (a : A) (m : M) : Z.obj m ≫ leftActionHom A M a ⟶ Z.obj (a ⊙ₗ m) :=
  (T.existsUnique_hom M (Z.obj m ≫ leftActionHom A M a) (Z.obj (a ⊙ₗ m))
    (Functor.whiskerRight (Zι.app m).hom
        ((Functor.whiskeringRight M M M).obj ((MonoidalLeftAction.curriedAction A M).obj a)) ≫
      zigLineatorι A ev hnat a m ≫ (Zι.app (a ⊙ₗ m)).inv)
    (by
      intro n b m'
      have h1 : (Z.obj m).functor.map (T.ι.balancing n b m').hom ≫
          (((Zι.app m).app n).app (b ⊙ₗ m')).hom =
          (((Zι.app m).app (n ⊙ᵣ b)).app m').hom ≫
            ((Functor.RightLinear.μᵣIso (ev.obj m) n b).inv ⊵ₗ m' ≫
              (αₗ ((ev.obj m).obj n) b m').hom) := hZ m n b m'
      have h2 : (((Zι.app (a ⊙ₗ m)).app (n ⊙ᵣ b)).app m').inv ≫
          (Z.obj (a ⊙ₗ m)).functor.map (T.ι.balancing n b m').hom =
          ((Functor.RightLinear.μᵣIso (ev.obj (a ⊙ₗ m)) n b).inv ⊵ₗ m' ≫
            (αₗ ((ev.obj (a ⊙ₗ m)).obj n) b m').hom) ≫
            (((Zι.app (a ⊙ₗ m)).app n).app (b ⊙ₗ m')).inv := by
        refine (Iso.inv_comp_eq _).2 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine (Iso.eq_comp_inv _).2 ?_
        exact hZ (a ⊙ₗ m) n b m'
      have key : μₗ (ev.flip.obj (n ⊙ᵣ b)) a m ≫
          (Functor.RightLinear.μᵣIso (ev.obj (a ⊙ₗ m)) n b).inv =
          a ◁ (Functor.RightLinear.μᵣIso (ev.obj m) n b).inv ≫
            (α_ a ((ev.obj m).obj n) b).inv ≫ μₗ (ev.flip.obj n) a m ▷ b := by
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc]
        erw [hmid a m n b]
        simp only [Iso.inv_hom_id_assoc]
        erw [← MonoidalCategory.whiskerLeft_comp_assoc]
        simp only [Functor.flip_obj_obj, selfLeftAction_actionObj, selRightfAction_actionObj,
          Functor.RightLinear.δᵣ_comp_μᵣ, whiskerLeft_id, Category.id_comp]
      have key' : μₗ (ev.flip.obj (n ⊙ᵣ b)) a m ⊵ₗ m' ≫
          (Functor.RightLinear.μᵣIso (ev.obj (a ⊙ₗ m)) n b).inv ⊵ₗ m' =
          (a ◁ (Functor.RightLinear.μᵣIso (ev.obj m) n b).inv) ⊵ₗ m' ≫
            (α_ a ((ev.obj m).obj n) b).inv ⊵ₗ m' ≫ (μₗ (ev.flip.obj n) a m ▷ b) ⊵ₗ m' := by
        rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
          ← MonoidalLeftAction.comp_actionHomLeft]
        erw [key]
      have hpq : a ⊴ₗ (Z.obj m).functor.map (T.ι.balancing n b m').hom ≫
          a ⊴ₗ (((Zι.app m).app n).app (b ⊙ₗ m')).hom =
          a ⊴ₗ (((Zι.app m).app (n ⊙ᵣ b)).app m').hom ≫
            a ⊴ₗ ((Functor.RightLinear.μᵣIso (ev.obj m) n b).inv ⊵ₗ m' ≫
              (αₗ ((ev.obj m).obj n) b m').hom) := by
        refine (MonoidalLeftAction.actionHomRight_comp a _ _).symm.trans ?_
        refine Eq.trans (congrArg (fun f => a ⊴ₗ f) h1) ?_
        exact MonoidalLeftAction.actionHomRight_comp a _ _
      have core : a ⊴ₗ ((Functor.RightLinear.μᵣIso (ev.obj m) n b).inv ⊵ₗ m' ≫
            (αₗ ((ev.obj m).obj n) b m').hom) ≫
          ((zigLineatorι A ev hnat a m).app n).app (b ⊙ₗ m') =
          ((zigLineatorι A ev hnat a m).app (n ⊙ᵣ b)).app m' ≫
            ((Functor.RightLinear.μᵣIso (ev.obj (a ⊙ₗ m)) n b).inv ⊵ₗ m' ≫
              (αₗ ((ev.obj (a ⊙ₗ m)).obj n) b m').hom) := by
        have pent : a ⊴ₗ (αₗ ((ev.obj m).obj n) b m').hom ≫
            (αₗ a ((ev.obj m).obj n) (b ⊙ₗ m')).inv =
            (αₗ a ((ev.obj m).obj n ⊗ b) m').inv ≫ (α_ a ((ev.obj m).obj n) b).inv ⊵ₗ m' ≫
              (αₗ (a ⊗ (ev.obj m).obj n) b m').hom := by
          rw [Iso.comp_inv_eq]
          simp only [Category.assoc]
          rw [← MonoidalLeftAction.associator_actionHom,
            MonoidalLeftAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc]
        have core0 : a ⊴ₗ ((Functor.RightLinear.μᵣIso (ev.obj m) n b).inv ⊵ₗ m' ≫
              (αₗ ((ev.obj m).obj n) b m').hom) ≫
            (αₗ a ((ev.obj m).obj n) (b ⊙ₗ m')).inv ≫ μₗ (ev.flip.obj n) a m ⊵ₗ (b ⊙ₗ m') =
            (αₗ a ((ev.obj m).obj (n ⊙ᵣ b)) m').inv ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m ⊵ₗ m' ≫
              (Functor.RightLinear.μᵣIso (ev.obj (a ⊙ₗ m)) n b).inv ⊵ₗ m' ≫
                (αₗ ((ev.obj (a ⊙ₗ m)).obj n) b m').hom := by
          rw [reassoc_of% key', MonoidalLeftAction.whiskerLeft_actionHomLeft,
            MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]
          rw [reassoc_of% pent]
          erw [Iso.inv_hom_id, Category.comp_id]
          rfl
        simp only [zigLineatorι_app_app]
        exact core0.trans (Category.assoc _ _ _).symm
      have abs : ∀ {P Q R S W R₀ S₀ U : M} (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ S) (s : S ⟶ W)
          (p' : P ⟶ R₀) (x : R₀ ⟶ R) (r' : R₀ ⟶ S₀) (y : S₀ ⟶ S) (s' : S₀ ⟶ U) (t : U ⟶ W),
          p ≫ q = p' ≫ x → x ≫ r = r' ≫ y → s' ≫ t = y ≫ s →
            p ≫ q ≫ r ≫ s = (p' ≫ r' ≫ s') ≫ t := by
        intro P Q R S W R₀ S₀ U p q r s p' x r' y s' t e1 e2 e3
        rw [reassoc_of% e1, reassoc_of% e2, Category.assoc, Category.assoc, e3]
      simp only [Functor.mapIso_hom, Pr.comp_functor, Functor.comp_map]
      erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
      exact abs _ _ _ _ _ _ _ _ _ _ hpq core h2
)).exists.choose

@[simps]
def zagLineatorι {M N : Pr.{w, v, u} k} [MonoidalRightAction A N] (ev : M ⥤ N ⥤ A)
    [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ {m m' : M} (f : m ⟶ m') (n : N) (b : A),
      (ev.map f).app n ⊵ᵣ b ≫ μᵣ (ev.obj m') n b = μᵣ (ev.obj m) n b ≫ (ev.map f).app (n ⊙ᵣ b))
    (b : A) (n : N) :
    (ev.flip.obj n ⋙ MonoidalRightAction.curriedAction A N).flip ⋙
        (Functor.whiskeringRight M N N).obj ((MonoidalRightAction.curriedAction A N).obj b) ⟶
      (ev.flip.obj (n ⊙ᵣ b) ⋙ MonoidalRightAction.curriedAction A N).flip where
  app n' :=
    { app m := (αᵣ n' ((ev.obj m).obj n) b).inv ≫ n' ⊴ᵣ μᵣ (ev.obj m) n b
      naturality x x' g := by
        change (n' ⊴ᵣ (ev.map g).app n) ⊵ᵣ b ≫ (αᵣ n' _ b).inv ≫ n' ⊴ᵣ μᵣ (ev.obj x') n b =
          ((αᵣ n' _ b).inv ≫ n' ⊴ᵣ μᵣ (ev.obj x) n b) ≫ n' ⊴ᵣ (ev.map g).app (n ⊙ᵣ b)
        rw [reassoc_of% (show (n' ⊴ᵣ (ev.map g).app n) ⊵ᵣ b ≫ (αᵣ n' _ b).inv =
            (αᵣ n' _ b).inv ≫ n' ⊴ᵣ ((ev.map g).app n ▷ b) by
          rw [MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]),
          Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
          ← MonoidalRightAction.actionHomRight_comp]
        congr 2
        exact hnat g n b }
  naturality n' n'' f := by
    ext m
    change (f ⊵ᵣ (ev.obj m).obj n) ⊵ᵣ b ≫ (αᵣ n'' _ b).inv ≫ n'' ⊴ᵣ μᵣ (ev.obj m) n b =
      ((αᵣ n' _ b).inv ≫ n' ⊴ᵣ μᵣ (ev.obj m) n b) ≫ f ⊵ᵣ (ev.obj m).obj (n ⊙ᵣ b)
    rw [reassoc_of% (show (f ⊵ᵣ (ev.obj m).obj n) ⊵ᵣ b ≫ (αᵣ n'' _ b).inv =
        (αᵣ n' _ b).inv ≫ f ⊵ᵣ ((ev.obj m).obj n ⊗ b) by
      rw [MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]),
      Category.assoc, MonoidalRightAction.action_exchange]

noncomputable def zagLineator {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ {m m' : M} (f : m ⟶ m') (n : N) (b : A),
      (ev.map f).app n ⊵ᵣ b ≫ μᵣ (ev.obj m') n b = μᵣ (ev.obj m) n b ≫ (ev.map f).app (n ⊙ᵣ b))
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : N ⥤ (T.pt ⟶ N))
    (Zι : Z ⋙ precomp T.ι.functor N ≅
      ev.flip ⋙ (Functor.whiskeringRight M A (N ⥤ N)).obj
        (MonoidalRightAction.curriedAction A N) ⋙ flipFunctor M N N)
    (hZ : ∀ n : N, IsBalancedNatTrans A (Zι.app n).hom
      (fun n' a m => (Z.obj n).functor.mapIso (T.ι.balancing n' a m))
      (fun n' a m => (αᵣ n' a ((ev.obj m).obj n)).symm ≪≫
        (MonoidalRightAction.actionLeft A n').mapIso
          (Functor.LeftLinear.μₗIso (ev.flip.obj n) a m)))
    (b : A) (n : N) : Z.obj n ≫ rightActionHom A N b ⟶ Z.obj (n ⊙ᵣ b) :=
  (T.existsUnique_hom N (Z.obj n ≫ rightActionHom A N b) (Z.obj (n ⊙ᵣ b))
    (Functor.whiskerRight (Zι.app n).hom
        ((Functor.whiskeringRight M N N).obj ((MonoidalRightAction.curriedAction A N).obj b)) ≫
      zagLineatorι A ev hnat b n ≫ (Zι.app (n ⊙ᵣ b)).inv)
    (by
      intro n' a m
      have h1 : (Z.obj n).functor.map (T.ι.balancing n' a m).hom ≫
          (((Zι.app n).app n').app (a ⊙ₗ m)).hom =
          (((Zι.app n).app (n' ⊙ᵣ a)).app m).hom ≫
            ((αᵣ n' a ((ev.obj m).obj n)).inv ≫ n' ⊴ᵣ μₗ (ev.flip.obj n) a m) := hZ n n' a m
      have h2 : (((Zι.app (n ⊙ᵣ b)).app (n' ⊙ᵣ a)).app m).inv ≫
          (Z.obj (n ⊙ᵣ b)).functor.map (T.ι.balancing n' a m).hom =
          ((αᵣ n' a ((ev.obj m).obj (n ⊙ᵣ b))).inv ≫ n' ⊴ᵣ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m) ≫
            (((Zι.app (n ⊙ᵣ b)).app n').app (a ⊙ₗ m)).inv := by
        refine (Iso.inv_comp_eq _).2 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine (Iso.eq_comp_inv _).2 ?_
        exact hZ (n ⊙ᵣ b) n' a m
      have hpq : (Z.obj n).functor.map (T.ι.balancing n' a m).hom ⊵ᵣ b ≫
          (((Zι.app n).app n').app (a ⊙ₗ m)).hom ⊵ᵣ b =
          (((Zι.app n).app (n' ⊙ᵣ a)).app m).hom ⊵ᵣ b ≫
            ((αᵣ n' a ((ev.obj m).obj n)).inv ≫ n' ⊴ᵣ μₗ (ev.flip.obj n) a m) ⊵ᵣ b := by
        refine (MonoidalRightAction.comp_actionHomLeft _ _ b).symm.trans ?_
        refine Eq.trans (congrArg (fun f => f ⊵ᵣ b) h1) ?_
        exact MonoidalRightAction.comp_actionHomLeft _ _ b
      have core : ((αᵣ n' a ((ev.obj m).obj n)).inv ≫ n' ⊴ᵣ μₗ (ev.flip.obj n) a m) ⊵ᵣ b ≫
          ((zagLineatorι A ev hnat b n).app n').app (a ⊙ₗ m) =
          ((zagLineatorι A ev hnat b n).app (n' ⊙ᵣ a)).app m ≫
            ((αᵣ n' a ((ev.obj m).obj (n ⊙ᵣ b))).inv ≫
              n' ⊴ᵣ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m) := by
        have pent : (αᵣ n' a ((ev.obj m).obj n)).inv ⊵ᵣ b ≫
            (αᵣ n' (a ⊗ (ev.obj m).obj n) b).inv ≫ n' ⊴ᵣ (α_ a ((ev.obj m).obj n) b).hom =
            (αᵣ (n' ⊙ᵣ a) ((ev.obj m).obj n) b).inv ≫ (αᵣ n' a ((ev.obj m).obj n ⊗ b)).inv := by
          rw [show n' ⊴ᵣ (α_ a ((ev.obj m).obj n) b).hom =
              (αᵣ n' (a ⊗ (ev.obj m).obj n) b).hom ≫ (αᵣ n' a ((ev.obj m).obj n)).hom ⊵ᵣ b ≫
                (αᵣ (n' ⊙ᵣ a) ((ev.obj m).obj n) b).inv ≫
                  (αᵣ n' a ((ev.obj m).obj n ⊗ b)).inv by
            rw [← MonoidalRightAction.actionHom_associator_assoc]
            simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]]
          simp only [Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
        have core0 : ((αᵣ n' a ((ev.obj m).obj n)).inv ≫ n' ⊴ᵣ μₗ (ev.flip.obj n) a m) ⊵ᵣ b ≫
            (αᵣ n' ((ev.obj (a ⊙ₗ m)).obj n) b).inv ≫ n' ⊴ᵣ μᵣ (ev.obj (a ⊙ₗ m)) n b =
            (αᵣ (n' ⊙ᵣ a) ((ev.obj m).obj n) b).inv ≫ (n' ⊙ᵣ a) ⊴ᵣ μᵣ (ev.obj m) n b ≫
              (αᵣ n' a ((ev.obj m).obj (n ⊙ᵣ b))).inv ≫
                n' ⊴ᵣ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m := by
          rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
            reassoc_of% (show (n' ⊴ᵣ μₗ (ev.flip.obj n) a m) ⊵ᵣ b ≫
                (αᵣ n' ((ev.obj (a ⊙ₗ m)).obj n) b).inv =
                (αᵣ n' (a ⊗ (ev.obj m).obj n) b).inv ≫ n' ⊴ᵣ (μₗ (ev.flip.obj n) a m ▷ b) by
              rw [MonoidalRightAction.actionHomRight_whiskerRight]
              erw [Iso.inv_hom_id_assoc]
              rfl),
            ← MonoidalRightAction.actionHomRight_comp]
          erw [hmid a m n b]
          rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp,
            reassoc_of% pent, MonoidalRightAction.action_actionHomRight]
          erw [MonoidalRightAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp only [zagLineatorι_app_app]
        exact core0.trans (Category.assoc _ _ _).symm
      have abs : ∀ {P Q R S W R₀ S₀ U : N} (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ S) (s : S ⟶ W)
          (p' : P ⟶ R₀) (x : R₀ ⟶ R) (r' : R₀ ⟶ S₀) (y : S₀ ⟶ S) (s' : S₀ ⟶ U) (t : U ⟶ W),
          p ≫ q = p' ≫ x → x ≫ r = r' ≫ y → s' ≫ t = y ≫ s →
            p ≫ q ≫ r ≫ s = (p' ≫ r' ≫ s') ≫ t := by
        intro P Q R S W R₀ S₀ U p q r s p' x r' y s' t e1 e2 e3
        rw [reassoc_of% e1, reassoc_of% e2, Category.assoc, Category.assoc, e3]
      simp only [Functor.mapIso_hom, Pr.comp_functor, Functor.comp_map]
      erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
      exact abs _ _ _ _ _ _ _ _ _ _ hpq core h2
)).exists.choose

structure RelativeDual (M : Pr.{w, v, u} k) [MonoidalLeftAction A M] [IsLeftModuleCategory k A M]
    where
  dual : Pr.{w, v, u} k
  [rightAction : MonoidalRightAction A dual]
  [isRightModuleCategory : IsRightModuleCategory k A dual]
  tensor : RelativeDeligneKellyTensor A dual M
  coev : tensor.pt
  ev : M ⥤ dual ⥤ A
  isBilinearCocontinuous_ev : IsBilinearCocontinuous k ev
  [leftLinear (n : dual) : (ev.flip.obj n).LeftLinear A]
  [rightLinear (m : M) : (ev.obj m).RightLinear A]
  μₗ_naturality_dual (a : A) (m : M) {n n' : dual} (f : n ⟶ n') :
    a ⊴ₗ (ev.obj m).map f ≫ μₗ (ev.flip.obj n') a m =
      μₗ (ev.flip.obj n) a m ≫ (ev.obj (a ⊙ₗ m)).map f
  μᵣ_naturality_module {m m' : M} (f : m ⟶ m') (n : dual) (a : A) :
    (ev.map f).app n ⊵ᵣ a ≫ μᵣ (ev.obj m') n a = μᵣ (ev.obj m) n a ≫ (ev.map f).app (n ⊙ᵣ a)
  μ_middle (a : A) (m : M) (n : dual) (b : A) :
    μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
      (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m
  zigFunctor : M ⥤ (tensor.pt ⟶ M)
  zigι : zigFunctor ⋙ precomp tensor.ι.functor M ≅
    ev ⋙ (Functor.whiskeringRight dual A (M ⥤ M)).obj (MonoidalLeftAction.curriedAction A M)
  zigι_balanced (m : M) : IsBalancedNatTrans A (zigι.app m).hom
    (fun n a m' => (zigFunctor.obj m).functor.mapIso (tensor.ι.balancing n a m'))
    (fun n a m' => (MonoidalLeftAction.actionRight A m').mapIso
      (Functor.RightLinear.μᵣIso (ev.obj m) n a).symm ≪≫ αₗ ((ev.obj m).obj n) a m')
  zig (m : M) : (zigFunctor.obj m).functor.obj coev ≅ m
  zig_naturality {m m' : M} (f : m ⟶ m') :
    NatTrans.app (zigFunctor.map f) coev ≫ (zig m').hom = (zig m).hom ≫ f
  zagFunctor : dual ⥤ (tensor.pt ⟶ dual)
  zagι : zagFunctor ⋙ precomp tensor.ι.functor dual ≅
    ev.flip ⋙ (Functor.whiskeringRight M A (dual ⥤ dual)).obj
      (MonoidalRightAction.curriedAction A dual) ⋙ flipFunctor M dual dual
  zagι_balanced (n : dual) : IsBalancedNatTrans A (zagι.app n).hom
    (fun n' a m => (zagFunctor.obj n).functor.mapIso (tensor.ι.balancing n' a m))
    (fun n' a m => (αᵣ n' a ((ev.obj m).obj n)).symm ≪≫
      (MonoidalRightAction.actionLeft A n').mapIso (Functor.LeftLinear.μₗIso (ev.flip.obj n) a m))
  zag (n : dual) : (zagFunctor.obj n).functor.obj coev ≅ n
  zag_naturality {n n' : dual} (f : n ⟶ n') :
    NatTrans.app (zagFunctor.map f) coev ≫ (zag n').hom = (zag n).hom ≫ f
  zig_leftLinear (a : A) (m : M) :
    NatTrans.app (zigLineator A tensor ev μₗ_naturality_dual μ_middle zigFunctor zigι
      zigι_balanced a m) coev ≫ (zig (a ⊙ₗ m)).hom = a ⊴ₗ (zig m).hom
  zag_rightLinear (b : A) (n : dual) :
    NatTrans.app (zagLineator A tensor ev μᵣ_naturality_module μ_middle zagFunctor zagι
      zagι_balanced b n) coev ≫ (zag (n ⊙ᵣ b)).hom = (zag n).hom ⊵ᵣ b

attribute [instance] RelativeDual.rightAction RelativeDual.isRightModuleCategory
  RelativeDual.leftLinear RelativeDual.rightLinear

def IsDualizableModule (M : Pr.{w, v, u} k) [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] : Prop :=
  Nonempty (RelativeDual A M)

variable {A}

def RelativeDeligneKellyTensor.point {M N : Pr.{w, v, u} k} [MonoidalRightAction A M]
    [MonoidalLeftAction A N] [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A M N) (m₀ : M) (n₀ : N) : T.pt :=
  (T.ι.functor.obj m₀).obj n₀

end CategoryTheory.Pr
