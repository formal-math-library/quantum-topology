/-
Bimodule categories over the monoidal opposite as bimodule categories over the multiplication
opposite.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.MopProduct
import Canon.Lemmas.TensorCat.Lineators
import Canon.PrTensor.ExternalProduct
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# From the monoidal opposite to the multiplication opposite: bimodule categories

An action of `TensDual.mop C` is an action of `C.mulOpposite`, by the same functors and
isomorphisms.

* `restrictLeft`, `restrictRight`: the bimodule categories.
* `nonempty_composite_restrict`: composites are kept.
* `nonempty_equivalence_restrict_regular`: the identity bimodule category of `mop C` becomes
  equivalent to that of `C.mulOpposite`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] (C : TensCat k)

section Action

variable (M : Type (u + 1)) [Category.{u} M]

/-- An action of `mop C` on the left, as an action of `C.mulOpposite`. -/
@[instance_reducible]
def leftActionOfMop [MonoidalLeftAction (mop C).carrier M] :
    MonoidalLeftAction C.mulOpposite.carrier M where
  actionObj c m := (toMop C).obj c ⊙ₗ m
  actionHomLeft f m := (toMop C).map f ⊵ₗ m
  actionHomRight c _ _ g := (toMop C).obj c ⊴ₗ g
  actionHom f g := (toMop C).map f ⊙ₗₘ g
  actionAssocIso c c' m := αₗ ((toMop C).obj c) ((toMop C).obj c') m
  actionUnitIso m := λₗ[(mop C).carrier] m
  actionHom_def f g := MonoidalLeftAction.actionHom_def ((toMop C).map f) g
  actionHomRight_id c m := MonoidalLeftAction.actionHomRight_id ((toMop C).obj c) m
  id_actionHomLeft c m := MonoidalLeftAction.id_actionHomLeft ((toMop C).obj c) m
  actionHom_comp f f' g g' :=
    MonoidalLeftAction.actionHom_comp ((toMop C).map f) ((toMop C).map f') g g'
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality ((toMop C).map f) ((toMop C).map g) h
  actionUnitIso_hom_naturality g :=
    MonoidalLeftAction.actionUnitIso_hom_naturality (C := (mop C).carrier) g
  whiskerLeft_actionHomLeft c _ _ f m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft ((toMop C).obj c) ((toMop C).map f) m
  whiskerRight_actionHomLeft c f m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft ((toMop C).obj c) ((toMop C).map f) m
  associator_actionHom c₁ c₂ c₃ m :=
    MonoidalLeftAction.associator_actionHom ((toMop C).obj c₁) ((toMop C).obj c₂)
      ((toMop C).obj c₃) m
  leftUnitor_actionHom c m := MonoidalLeftAction.leftUnitor_actionHom ((toMop C).obj c) m
  rightUnitor_actionHom c m := MonoidalLeftAction.rightUnitor_actionHom ((toMop C).obj c) m

/-- An action of `mop C` on the right, as an action of `C.mulOpposite`. -/
@[instance_reducible]
def rightActionOfMop [MonoidalRightAction (mop C).carrier M] :
    MonoidalRightAction C.mulOpposite.carrier M where
  actionObj m c := m ⊙ᵣ (toMop C).obj c
  actionHomLeft g c := g ⊵ᵣ (toMop C).obj c
  actionHomRight m _ _ f := m ⊴ᵣ (toMop C).map f
  actionHom g f := g ⊙ᵣₘ (toMop C).map f
  actionAssocIso m c c' := αᵣ m ((toMop C).obj c) ((toMop C).obj c')
  actionUnitIso m := ρᵣ[(mop C).carrier] m
  actionHom_def g f := MonoidalRightAction.actionHom_def g ((toMop C).map f)
  actionHomRight_id c m := MonoidalRightAction.actionHomRight_id ((toMop C).obj c) m
  id_actionHomLeft c m := MonoidalRightAction.id_actionHomLeft ((toMop C).obj c) m
  actionHom_comp g g' f f' :=
    MonoidalRightAction.actionHom_comp g g' ((toMop C).map f) ((toMop C).map f')
  actionAssocIso_hom_naturality g f f' :=
    MonoidalRightAction.actionAssocIso_hom_naturality g ((toMop C).map f) ((toMop C).map f')
  actionUnitIso_hom_naturality g :=
    MonoidalRightAction.actionUnitIso_hom_naturality (C := (mop C).carrier) g
  actionHomRight_whiskerRight f c m :=
    MonoidalRightAction.actionHomRight_whiskerRight ((toMop C).map f) ((toMop C).obj c) m
  whiskerRight_actionHomLeft c _ _ f m :=
    MonoidalRightAction.whiskerRight_actionHomLeft ((toMop C).obj c) ((toMop C).map f) m
  actionHom_associator c₁ c₂ c₃ m :=
    MonoidalRightAction.actionHom_associator ((toMop C).obj c₁) ((toMop C).obj c₂)
      ((toMop C).obj c₃) m
  actionHom_leftUnitor c m := MonoidalRightAction.actionHom_leftUnitor ((toMop C).obj c) m
  actionHom_rightUnitor c m := MonoidalRightAction.actionHom_rightUnitor ((toMop C).obj c) m

attribute [local instance] leftActionOfMop rightActionOfMop

variable (D : TensCat k)

/-- A middle associator for a left action of `mop C` is one for `C.mulOpposite`. -/
@[instance_reducible]
def bimoduleLeftOfMop [MonoidalLeftAction (mop C).carrier M] [MonoidalRightAction D.carrier M]
    [TensorCat.BimoduleCategory (mop C).carrier D.carrier M] :
    TensorCat.BimoduleCategory C.mulOpposite.carrier D.carrier M where
  middleAssocIso c m d := TensorCat.BimoduleCategory.middleAssocIso ((toMop C).obj c) m d
  middleAssocIso_hom_naturality f g h :=
    TensorCat.BimoduleCategory.middleAssocIso_hom_naturality ((toMop C).map f) g h
  pentagon_left c c' m d :=
    TensorCat.BimoduleCategory.pentagon_left ((toMop C).obj c) ((toMop C).obj c') m d
  pentagon_right c m d d' :=
    TensorCat.BimoduleCategory.pentagon_right ((toMop C).obj c) m d d'
  triangle_left m d := TensorCat.BimoduleCategory.triangle_left (C := (mop C).carrier) m d
  triangle_right c m :=
    TensorCat.BimoduleCategory.triangle_right (D := D.carrier) ((toMop C).obj c) m

/-- A middle associator for a right action of `mop C` is one for `C.mulOpposite`. -/
@[instance_reducible]
def bimoduleRightOfMop [MonoidalLeftAction D.carrier M] [MonoidalRightAction (mop C).carrier M]
    [TensorCat.BimoduleCategory D.carrier (mop C).carrier M] :
    TensorCat.BimoduleCategory D.carrier C.mulOpposite.carrier M where
  middleAssocIso d m c := TensorCat.BimoduleCategory.middleAssocIso d m ((toMop C).obj c)
  middleAssocIso_hom_naturality h g f :=
    TensorCat.BimoduleCategory.middleAssocIso_hom_naturality h g ((toMop C).map f)
  pentagon_left d d' m c :=
    TensorCat.BimoduleCategory.pentagon_left d d' m ((toMop C).obj c)
  pentagon_right d m c c' :=
    TensorCat.BimoduleCategory.pentagon_right d m ((toMop C).obj c) ((toMop C).obj c')
  triangle_left m c :=
    TensorCat.BimoduleCategory.triangle_left (C := D.carrier) m ((toMop C).obj c)
  triangle_right d m :=
    TensorCat.BimoduleCategory.triangle_right (D := (mop C).carrier) d m

end Action

variable {C} {A B D : TensCat k}

/-- A bimodule category from `mop C` as one from `C.mulOpposite`. -/
def restrictLeft (M : BimodCatB (mop C) D) : BimodCatB C.mulOpposite D where
  carrier := M.carrier
  leftAction := leftActionOfMop C M.carrier
  rightAction := M.rightAction
  bimodule := bimoduleLeftOfMop C M.carrier D
  isLocallyPresentable := M.isLocallyPresentable
  leftAction_bilinear :=
    ⟨fun c => M.leftAction_bilinear.1 ((toMop C).obj c),
      fun m => (isCocontinuousLinear_toMop C).comp k (M.leftAction_bilinear.2 m)⟩
  rightAction_bilinear := M.rightAction_bilinear

/-- A bimodule category to `mop C` as one to `C.mulOpposite`. -/
def restrictRight (M : BimodCatB D (mop C)) : BimodCatB D C.mulOpposite where
  carrier := M.carrier
  leftAction := M.leftAction
  rightAction := rightActionOfMop C M.carrier
  bimodule := bimoduleRightOfMop C M.carrier D
  isLocallyPresentable := M.isLocallyPresentable
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear :=
    ⟨fun c => M.rightAction_bilinear.1 ((toMop C).obj c),
      fun m => (isCocontinuousLinear_toMop C).comp k (M.rightAction_bilinear.2 m)⟩

/-- A composite of bimodule categories between copies of `mop C` is one between the
corresponding copies of `C.mulOpposite`. -/
theorem nonempty_composite_restrict {M : BimodCatB (mop C) B} {N : BimodCatB B (mop C)}
    {Q : BimodCatB (mop C) (mop C)} (c : BimodCatB.Composite M N Q) :
    Nonempty (BimodCatB.Composite (restrictLeft M) (restrictRight N)
      (restrictRight (restrictLeft Q))) := by
  let S : c.functor.BimoduleStructure (mop C).carrier (mop C).carrier := c.bimoduleStructure
  let F : TensorCat.BalancedFunctor k B.carrier (restrictLeft M).carrier
      (restrictRight N).carrier (restrictRight (restrictLeft Q)).carrier := c.functor
  let sl : ∀ n : N.carrier,
      (F.functor.flip.obj n).LeftLinear C.mulOpposite.carrier := fun n =>
    { μₗ := fun a m => μₗ (c.functor.functor.flip.obj n) ((toMop C).obj a) m
      δₗ := fun a m => δₗ (c.functor.functor.flip.obj n) ((toMop C).obj a) m
      μₗ_naturality_left := fun f m => (S.1.1 n).μₗ_naturality_left ((toMop C).map f) m
      μₗ_naturality_right := fun a _ _ g =>
        (S.1.1 n).μₗ_naturality_right ((toMop C).obj a) g
      μₗ_associativity := fun a a' m =>
        (S.1.1 n).μₗ_associativity ((toMop C).obj a) ((toMop C).obj a') m
      μₗ_unitality := fun m => (S.1.1 n).μₗ_unitality m
      δₗ_naturality_left := fun f m => (S.1.1 n).δₗ_naturality_left ((toMop C).map f) m
      δₗ_naturality_right := fun a _ _ g =>
        (S.1.1 n).δₗ_naturality_right ((toMop C).obj a) g
      δₗ_associativity := fun a a' m =>
        (S.1.1 n).δₗ_associativity ((toMop C).obj a) ((toMop C).obj a') m
      δₗ_unitality_inv := fun m => (S.1.1 n).δₗ_unitality_inv m
      μₗ_comp_δₗ := fun a m => (S.1.1 n).μₗ_comp_δₗ ((toMop C).obj a) m
      δₗ_comp_μₗ := fun a m => (S.1.1 n).δₗ_comp_μₗ ((toMop C).obj a) m }
  let sr : ∀ m : M.carrier,
      (F.functor.obj m).RightLinear C.mulOpposite.carrier := fun m =>
    { μᵣ := fun n a => μᵣ (c.functor.functor.obj m) n ((toMop C).obj a)
      δᵣ := fun n a => δᵣ (c.functor.functor.obj m) n ((toMop C).obj a)
      μᵣ_naturality_right := fun n _ _ f =>
        (S.1.2 m).μᵣ_naturality_right n ((toMop C).map f)
      μᵣ_naturality_left := fun g a => (S.1.2 m).μᵣ_naturality_left g ((toMop C).obj a)
      μᵣ_associativity := fun n a a' =>
        (S.1.2 m).μᵣ_associativity n ((toMop C).obj a) ((toMop C).obj a')
      μᵣ_unitality := fun n => (S.1.2 m).μᵣ_unitality n
      δᵣ_naturality_right := fun n _ _ f =>
        (S.1.2 m).δᵣ_naturality_right n ((toMop C).map f)
      δᵣ_naturality_left := fun g a => (S.1.2 m).δᵣ_naturality_left g ((toMop C).obj a)
      δᵣ_associativity := fun n a a' =>
        (S.1.2 m).δᵣ_associativity n ((toMop C).obj a) ((toMop C).obj a')
      δᵣ_unitality_inv := fun n => (S.1.2 m).δᵣ_unitality_inv n
      μᵣ_comp_δᵣ := fun n a => (S.1.2 m).μᵣ_comp_δᵣ n ((toMop C).obj a)
      δᵣ_comp_μᵣ := fun n a => (S.1.2 m).δᵣ_comp_μᵣ n ((toMop C).obj a) }
  refine ⟨{ functor := F
            bimoduleStructure := ⟨(sl, sr), ?_⟩
            isRelativeDeligneKellyProduct := c.isRelativeDeligneKellyProduct }⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := S.2
  exact ⟨fun a m _ _ g => h₁ ((toMop C).obj a) m g,
    fun f n a => h₂ f n ((toMop C).obj a),
    fun a m n a' => h₃ ((toMop C).obj a) m n ((toMop C).obj a'),
    fun a m b n => h₄ ((toMop C).obj a) m b n,
    fun m b n a => h₅ m b n ((toMop C).obj a)⟩

variable (C) in
/-- The identity bimodule category of `mop C`, over `C.mulOpposite`, is equivalent to the
identity bimodule category of `C.mulOpposite`. -/
theorem nonempty_equivalence_restrict_regular :
    Nonempty (Bicategory.Equivalence (restrictRight (restrictLeft (BimodCatB.regular (mop C))))
      (BimodCatB.regular C.mulOpposite)) := by
  let M := restrictRight (restrictLeft (BimodCatB.regular (mop C)))
  let N := BimodCatB.regular C.mulOpposite
  let G : M.carrier ⥤ N.carrier := ofMop C
  let l : G.LeftLinear C.mulOpposite.carrier :=
    TensorCat.leftLinearOfLineator G (fun _ _ => Iso.refl _)
      (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun (c c' : C.carrier) (m : C.carrierᴹᵒᵖ) => by
        change 𝟙 _ ≫ (α_ m.unmop c' c).inv =
          (α_ m.unmop c' c).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c
        simp)
      (fun (m : C.carrierᴹᵒᵖ) => by
        change 𝟙 (m.unmop ⊗ 𝟙_ C.carrier) ≫ (ρ_ m.unmop).hom = (ρ_ m.unmop).hom
        simp)
  let r : G.RightLinear C.mulOpposite.carrier :=
    TensorCat.rightLinearOfLineator G (fun _ _ => Iso.refl _)
      (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun (m : C.carrierᴹᵒᵖ) (c c' : C.carrier) => by
        change 𝟙 _ ≫ (α_ c' c m.unmop).hom = (α_ c' c m.unmop).hom ≫ 𝟙 _ ≫ (c' ◁ 𝟙 (c ⊗ m.unmop))
        simp)
      (fun (m : C.carrierᴹᵒᵖ) => by
        change 𝟙 (𝟙_ C.carrier ⊗ m.unmop) ≫ (λ_ m.unmop).hom = (λ_ m.unmop).hom
        simp)
  let F : M ⟶ N :=
    { toBimoduleFunctor :=
        { toFunctor := G
          leftLinear := l
          rightLinear := r
          isRightExactLinear := (isCocontinuousLinear_ofMop C).isRightExactLinear k
          middle := fun (c : C.carrier) (m : C.carrierᴹᵒᵖ) (d : C.carrier) => by
            change (α_ d m.unmop c).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c =
              𝟙 _ ≫ d ◁ 𝟙 _ ≫ (α_ d m.unmop c).inv
            simp }
      preservesColimits := (isCocontinuousLinear_ofMop C).2.2 }
  let G' : N.carrier ⥤ M.carrier := toMop C
  let l' : G'.LeftLinear C.mulOpposite.carrier :=
    TensorCat.leftLinearOfLineator G' (fun _ _ => Iso.refl _)
      (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun (c c' : C.carrier) (m : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change 𝟙 _ ≫ (α_ m c' c).inv = (α_ m c' c).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c
        simp)
      (fun (m : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change 𝟙 (m ⊗ 𝟙_ C.carrier) ≫ (ρ_ m).hom = (ρ_ m).hom
        simp)
  let r' : G'.RightLinear C.mulOpposite.carrier :=
    TensorCat.rightLinearOfLineator G' (fun _ _ => Iso.refl _)
      (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun (m : C.carrier) (c c' : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change 𝟙 _ ≫ (α_ c' c m).hom = (α_ c' c m).hom ≫ 𝟙 _ ≫ (c' ◁ 𝟙 (c ⊗ m))
        simp)
      (fun (m : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change 𝟙 (𝟙_ C.carrier ⊗ m) ≫ (λ_ m).hom = (λ_ m).hom
        simp)
  let F' : N ⟶ M :=
    { toBimoduleFunctor :=
        { toFunctor := G'
          leftLinear := l'
          rightLinear := r'
          isRightExactLinear := (isCocontinuousLinear_toMop C).isRightExactLinear k
          middle := fun (c : C.carrier) (m : C.carrier) (d : C.carrier) => by
            apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
            change (α_ d m c).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c = 𝟙 _ ≫ d ◁ 𝟙 _ ≫ (α_ d m c).inv
            simp }
      preservesColimits := (isCocontinuousLinear_toMop C).2.2 }
  let u : 𝟙 M ≅ F ≫ F' :=
    { hom := ⟨{ app := fun x => 𝟙 x
                naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
        by
          constructor
          · intro c x
            change 𝟙 _ ≫ c ⊴ₗ 𝟙 x = 𝟙 _ ≫ G'.map (𝟙 _) ≫ 𝟙 _
            simp
            exact (G'.map_id _).symm
          · intro x c
            change 𝟙 _ ≫ 𝟙 x ⊵ᵣ c = 𝟙 _ ≫ G'.map (𝟙 _) ≫ 𝟙 _
            simp
            exact (G'.map_id _).symm⟩
      inv := ⟨{ app := fun x => 𝟙 x
                naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
        by
          constructor
          · intro c x
            change (G'.map (𝟙 _) ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 x = 𝟙 _ ≫ 𝟙 _
            simp
            exact (Category.comp_id _).trans (G'.map_id _)
          · intro x c
            change (G'.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 x ⊵ᵣ c = 𝟙 _ ≫ 𝟙 _
            simp
            exact (Category.comp_id _).trans (G'.map_id _)⟩
      hom_inv_id := TensorCat.BimoduleFunctor.hom_ext
        (NatTrans.ext (funext fun _ => Category.comp_id _))
      inv_hom_id := TensorCat.BimoduleFunctor.hom_ext
        (NatTrans.ext (funext fun _ => Category.comp_id _)) }
  let v : F' ≫ F ≅ 𝟙 N :=
    { hom := ⟨{ app := fun x => 𝟙 x
                naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
        by
          constructor
          · intro c x
            change (G.map (𝟙 _) ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 x = 𝟙 _ ≫ 𝟙 _
            simp
            exact (Category.comp_id _).trans (G.map_id _)
          · intro x c
            change (G.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 x ⊵ᵣ c = 𝟙 _ ≫ 𝟙 _
            simp
            exact (Category.comp_id _).trans (G.map_id _)⟩
      inv := ⟨{ app := fun x => 𝟙 x
                naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
        by
          constructor
          · intro c x
            change 𝟙 _ ≫ c ⊴ₗ 𝟙 x = 𝟙 _ ≫ G.map (𝟙 _) ≫ 𝟙 _
            simp
            exact (G.map_id _).symm
          · intro x c
            change 𝟙 _ ≫ 𝟙 x ⊵ᵣ c = 𝟙 _ ≫ G.map (𝟙 _) ≫ 𝟙 _
            simp
            exact (G.map_id _).symm⟩
      hom_inv_id := TensorCat.BimoduleFunctor.hom_ext
        (NatTrans.ext (funext fun _ => Category.comp_id _))
      inv_hom_id := TensorCat.BimoduleFunctor.hom_ext
        (NatTrans.ext (funext fun _ => Category.comp_id _)) }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v⟩

end BraidedDualizability.TensDual
