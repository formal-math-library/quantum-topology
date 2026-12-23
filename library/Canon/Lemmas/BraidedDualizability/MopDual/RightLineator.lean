/-
Right lineators of a balanced functor from right lineators of its restriction to generators,
in the presentable setting.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedIso
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Dual.BalancedRightLineator
import Canon.PrTensor.Bimodule

/-!
# Right lineators on generators, for cocontinuous balanced functors

Let `B : M × N → L` be a cocontinuous `W`-balanced functor into a locally presentable
category, `N` a `W`–`C`-bimodule category and `C` act on `L` from the right, and let
`V : Y ⥤ M`, `V' : Y' ⥤ N` be generators that are dense for cocontinuous functors and commute
with the actions through a dense monoidal functor `U : X ⥤ W`. A right lineator of the
restriction of `B` to the generators extends to one of `B`
(`BraidedDualizability.TensDual.exists_rightLineator`). The laws are checked on the generators by
`BraidedDualizability.TensDual.IsCocontDense.hom_ext₂`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y'] [MonoidalRightAction C Y']
  [BimoduleCategory X C Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  [MonoidalRightAction C N] [BimoduleCategory W C N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalRightAction C L]
  [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

omit [MonoidalRightAction W M] [MonoidalLeftAction W N] [MonoidalRightAction C N]
  [BimoduleCategory W C N] [MonoidalRightAction C L] in
/-- Two families of morphisms between the values of two cocontinuous bilinear functors, each
natural in both variables, agree when they agree at the pairs of objects in the images of two
functors that are dense for cocontinuous functors. -/
theorem IsCocontDense.hom_ext₂ {Z Z' : Type (u + 1)} [Category.{u} Z] [Category.{u} Z']
    {V : Z ⥤ M} {V' : Z' ⥤ N} (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    {F G : M ⥤ N ⥤ L} (hF : PrTensor.IsCocontinuousBilinear k F)
    (hG : PrTensor.IsCocontinuousBilinear k G)
    {γ γ' : ∀ (m : M) (n : N), (F.obj m).obj n ⟶ (G.obj m).obj n}
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (F.map f).app n ≫ γ m' n = γ m n ≫ (G.map f).app n)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      (F.obj m).map g ≫ γ m n' = γ m n ≫ (G.obj m).map g)
    (h₁' : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (F.map f).app n ≫ γ' m' n = γ' m n ≫ (G.map f).app n)
    (h₂' : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      (F.obj m).map g ≫ γ' m n' = γ' m n ≫ (G.obj m).map g)
    (h : ∀ (z : Z) (z' : Z'), γ (V.obj z) (V'.obj z') = γ' (V.obj z) (V'.obj z')) (m : M)
    (n : N) : γ m n = γ' m n := by
  let Γ : F ⟶ G :=
    { app := fun m => { app := γ m, naturality := fun _ _ g => h₂ m g }
      naturality := fun _ _ f => NatTrans.ext (funext fun n => h₁ f n) }
  let Γ' : F ⟶ G :=
    { app := fun m => { app := γ' m, naturality := fun _ _ g => h₂' m g }
      naturality := fun _ _ f => NatTrans.ext (funext fun n => h₁' f n) }
  have key : Γ = Γ' := hV.natTrans_ext₂ hV' hF hG h
  exact congrArg (fun t => (t.app m).app n) key

/-- A right lineator of the restriction to generators of a cocontinuous balanced functor `B`
extends to a right lineator of `B`. At the generators it is the given one, up to the
isomorphism `V' (y' ⊙ᵣ c) ≅ V' y' ⊙ᵣ c`. -/
theorem exists_rightLineator
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hCN : ∀ c : C, PrTensor.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction C N).obj c))
    (hCL : ∀ c : C, PrTensor.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction C L).obj c))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) {l : LeftLinearOver U V'} {ro : RightLinearOver (𝟭 C) V'}
    (hro : IsBilinearOver l ro) (B : BalancedFunctor k W M N L)
    (hB : PrTensor.IsCocontinuousBilinear k B.functor)
    (s : (B.restrictData r l).RightLineator C) :
    ∃ S : B.toBalancedData.RightLineator C, ∀ (y : Y) (y' : Y') (c : C),
      (S.iso (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (ro.iso y' c).inv ≫ (s.iso y y' c).hom := by
  have hCN' := fun c => (hCN c).isRightExactLinear k
  have hCL' := fun c => (hCL c).isRightExactLinear k
  -- the source and the target of a right lineator are cocontinuous in each variable
  have hsrc : ∀ c : C, PrTensor.IsCocontinuousBilinear k (B.functor ⋙
      (Functor.whiskeringLeft N N L).obj ((MonoidalRightAction.curriedAction C N).obj c)) :=
    fun c => ⟨fun m => (hCN c).comp k (hB.1 m), fun n => hB.2 (n ⊙ᵣ c)⟩
  have htgt : ∀ c : C, PrTensor.IsCocontinuousBilinear k (B.functor ⋙
      (Functor.whiskeringRight N L L).obj ((MonoidalRightAction.curriedAction C L).obj c)) :=
    fun c => ⟨fun m => (hB.1 m).comp k (hCL c), fun n => (hB.2 n).comp k (hCL c)⟩
  have hφ := fun c => exists_iso_of_restrictData hM hN hU hV hV' r l
    (B.precompRightAction hCN' c) (B.postcomp _ (hCL' c)) (hsrc c) (htgt c)
    (B.rightLineatorIso hCN' hCL' r hro s c)
  choose φ hφ using hφ
  -- the extension, with the naturality that each of the isomorphisms `φ c` carries
  obtain ⟨δ, hleft, hmid, hbal, hgen⟩ : ∃ δ : ∀ (m : M) (n : N) (c : C),
      (B.functor.obj m).obj (n ⊙ᵣ c) ≅ (B.functor.obj m).obj n ⊙ᵣ c,
      (∀ {m m' : M} (g : m ⟶ m') (n : N) (c : C),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (δ m' n c).hom =
          (δ m n c).hom ≫ (B.functor.map g).app n ⊵ᵣ c) ∧
      (∀ (m : M) {n n' : N} (h : n ⟶ n') (c : C),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (δ m n' c).hom =
          (δ m n c).hom ≫ (B.functor.obj m).map h ⊵ᵣ c) ∧
      (∀ (m : M) (w : W) (n : N) (c : C),
        (B.balancing m w (n ⊙ᵣ c)).hom ≫
            (B.functor.obj m).map (BimoduleCategory.middleAssocIso w n c).inv ≫
              (δ m (w ⊙ₗ n) c).hom =
          (δ (m ⊙ᵣ w) n c).hom ≫ (B.balancing m w n).hom ⊵ᵣ c) ∧
      ∀ (y : Y) (y' : Y') (c : C), (δ (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (ro.iso y' c).inv ≫ (s.iso y y' c).hom :=
    ⟨fun m n c => ((BalancedFunctor.functorIso (φ c)).app m).app n,
      fun g n c => congrArg (fun t => t.app n) ((φ c).hom.natTrans.naturality g),
      fun m _ _ h c => ((φ c).hom.natTrans.app m).naturality h,
      fun m w n c => (Category.assoc _ _ _).symm.trans ((φ c).hom.comm m w n),
      fun y y' c => hφ c y y'⟩
  -- the given data, with the values of `B` written out
  obtain ⟨ι, σ, hιr, hιa, hιu, hσr, hσa, hσu, hσ⟩ : ∃ (ι : ∀ (y' : Y') (c : C),
      V'.obj (y' ⊙ᵣ c) ≅ V'.obj y' ⊙ᵣ c)
      (σ : ∀ (y : Y) (y' : Y') (c : C), (B.functor.obj (V.obj y)).obj (V'.obj (y' ⊙ᵣ c)) ≅
        (B.functor.obj (V.obj y)).obj (V'.obj y') ⊙ᵣ c),
      (∀ (y' : Y') {c c' : C} (f : c ⟶ c'),
        V'.map (y' ⊴ᵣ f) ≫ (ι y' c').hom = (ι y' c).hom ≫ V'.obj y' ⊴ᵣ f) ∧
      (∀ (y' : Y') (c c' : C), (ι y' (c ⊗ c')).hom ≫ (αᵣ (V'.obj y') c c').hom =
        V'.map (αᵣ y' c c').hom ≫ (ι (y' ⊙ᵣ c) c').hom ≫ (ι y' c).hom ⊵ᵣ c') ∧
      (∀ y' : Y', (ι y' (𝟙_ C)).hom ≫ (ρᵣ (V'.obj y')).hom = V'.map (ρᵣ y').hom) ∧
      (∀ (y : Y) (y' : Y') {c c' : C} (f : c ⟶ c'),
        (B.functor.obj (V.obj y)).map (V'.map (y' ⊴ᵣ f)) ≫ (σ y y' c').hom =
          (σ y y' c).hom ≫ (B.functor.obj (V.obj y)).obj (V'.obj y') ⊴ᵣ f) ∧
      (∀ (y : Y) (y' : Y') (c c' : C), (σ y y' (c ⊗ c')).hom ≫
          (αᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y')) c c').hom =
        (B.functor.obj (V.obj y)).map (V'.map (αᵣ y' c c').hom) ≫ (σ y (y' ⊙ᵣ c) c').hom ≫
          (σ y y' c).hom ⊵ᵣ c') ∧
      (∀ (y : Y) (y' : Y'), (σ y y' (𝟙_ C)).hom ≫
          (ρᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.obj (V.obj y)).map (V'.map (ρᵣ y').hom)) ∧
      ∀ (y : Y) (y' : Y') (c : C), (δ (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (ι y' c).inv ≫ (σ y y' c).hom :=
    ⟨fun y' c => ro.iso y' c, fun y y' c => s.iso y y' c,
      fun y' _ _ f => ro.naturality_right y' f,
      fun y' c c' => by simpa using ro.associativity y' c c',
      fun y' => by simpa using ro.unitality y', fun y y' _ _ f => s.naturality_right y y' f,
      fun y y' c c' => s.associativity y y' c c', fun y y' => s.unitality y y', hgen⟩
  have hright : ∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
      (B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom =
        (δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f := by
    intro m n c c' f
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (B.functor.obj m').map (n ⊴ᵣ f) ≫ (δ m' n c').hom =
          ((B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom) ≫
            (B.functor.map g).app n ⊵ᵣ c' := fun g n => by
      rw [← reassoc_of% ((B.functor.map g).naturality (n ⊴ᵣ f)), hleft, Category.assoc]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (B.functor.obj m).map (n' ⊴ᵣ f) ≫ (δ m n' c').hom =
          ((B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom) ≫
            (B.functor.obj m).map h ⊵ᵣ c' := fun m _ _ h => by
      rw [← CategoryTheory.Functor.map_comp_assoc, ← MonoidalRightAction.action_exchange,
        CategoryTheory.Functor.map_comp, Category.assoc, hmid, Category.assoc]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (δ m' n c).hom ≫ (B.functor.obj m').obj n ⊴ᵣ f =
          ((δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f) ≫
            (B.functor.map g).app n ⊵ᵣ c' := fun g n => by
      rw [reassoc_of% (hleft g n c), Category.assoc, MonoidalRightAction.action_exchange]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (δ m n' c).hom ≫ (B.functor.obj m).obj n' ⊴ᵣ f =
          ((δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f) ≫
            (B.functor.obj m).map h ⊵ᵣ c' := fun m _ _ h => by
      rw [reassoc_of% (hmid m h c), Category.assoc, MonoidalRightAction.action_exchange]
    have hg : ∀ (y : Y) (y' : Y'),
        (B.functor.obj (V.obj y)).map (V'.obj y' ⊴ᵣ f) ≫ (δ (V.obj y) (V'.obj y') c').hom =
          (δ (V.obj y) (V'.obj y') c).hom ≫
            (B.functor.obj (V.obj y)).obj (V'.obj y') ⊴ᵣ f := fun y y' => by
      have e : V'.obj y' ⊴ᵣ f ≫ (ι y' c').inv = (ι y' c).inv ≫ V'.map (y' ⊴ᵣ f) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hιr]
      rw [hσ, hσ, ← CategoryTheory.Functor.map_comp_assoc, e,
        CategoryTheory.Functor.map_comp, Category.assoc, hσr, Category.assoc]
    exact hV.hom_ext₂ hV' (hsrc c) (htgt c') h₁ h₂ h₁' h₂' hg m n
  have hassoc : ∀ (m : M) (n : N) (c c' : C),
      (δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom =
        (B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
          (δ m n c).hom ⊵ᵣ c' := by
    intro m n c c'
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ (c ⊗ c')) ≫ (δ m' n (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj m').obj n) c c').hom =
          ((δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom) ≫
            ((B.functor.map g).app n ⊵ᵣ c) ⊵ᵣ c' := fun g n => by
      rw [reassoc_of% (hleft g n (c ⊗ c'))]
      simp
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ (c ⊗ c')) ≫ (δ m n' (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj m).obj n') c c').hom =
          ((δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom) ≫
            ((B.functor.obj m).map h ⊵ᵣ c) ⊵ᵣ c' := fun m _ _ h => by
      rw [reassoc_of% (hmid m h (c ⊗ c'))]
      simp
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ (c ⊗ c')) ≫ (B.functor.obj m').map (αᵣ n c c').hom ≫
            (δ m' (n ⊙ᵣ c) c').hom ≫ (δ m' n c).hom ⊵ᵣ c' =
          ((B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
            (δ m n c).hom ⊵ᵣ c') ≫ ((B.functor.map g).app n ⊵ᵣ c) ⊵ᵣ c' := fun g n => by
      rw [← reassoc_of% ((B.functor.map g).naturality (αᵣ n c c').hom),
        reassoc_of% (hleft g (n ⊙ᵣ c) c'), ← MonoidalRightAction.comp_actionHomLeft, hleft]
      simp
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ (c ⊗ c')) ≫ (B.functor.obj m).map (αᵣ n' c c').hom ≫
            (δ m (n' ⊙ᵣ c) c').hom ≫ (δ m n' c).hom ⊵ᵣ c' =
          ((B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
            (δ m n c).hom ⊵ᵣ c') ≫ ((B.functor.obj m).map h ⊵ᵣ c) ⊵ᵣ c' := fun m n n' h => by
      have e : h ⊵ᵣ (c ⊗ c') ≫ (αᵣ n' c c').hom = (αᵣ n c c').hom ≫ (h ⊵ᵣ c) ⊵ᵣ c' := by
        simp
      rw [← CategoryTheory.Functor.map_comp_assoc, e, CategoryTheory.Functor.map_comp,
        Category.assoc, reassoc_of% (hmid m (h ⊵ᵣ c) c'),
        ← MonoidalRightAction.comp_actionHomLeft, hmid]
      simp
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (V.obj y) (V'.obj y') (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y')) c c').hom =
          (B.functor.obj (V.obj y)).map (αᵣ (V'.obj y') c c').hom ≫
            (δ (V.obj y) (V'.obj y' ⊙ᵣ c) c').hom ≫
              (δ (V.obj y) (V'.obj y') c).hom ⊵ᵣ c' := fun y y' => by
      -- the lineator at `V' y' ⊙ᵣ c`, through `V' (y' ⊙ᵣ c)`
      have e₁ : (δ (V.obj y) (V'.obj y' ⊙ᵣ c) c').hom =
          (B.functor.obj (V.obj y)).map ((ι y' c).inv ⊵ᵣ c') ≫
            (δ (V.obj y) (V'.obj (y' ⊙ᵣ c)) c').hom ≫
              (B.functor.obj (V.obj y)).map (ι y' c).hom ⊵ᵣ c' := by
        rw [reassoc_of% (hmid (V.obj y) (ι y' c).inv c'),
          ← MonoidalRightAction.comp_actionHomLeft, ← CategoryTheory.Functor.map_comp]
        simp
      have e₂ : (ι y' (c ⊗ c')).inv ≫ V'.map (αᵣ y' c c').hom =
          (αᵣ (V'.obj y') c c').hom ≫ (ι y' c).inv ⊵ᵣ c' ≫ (ι (y' ⊙ᵣ c) c').inv := by
        rw [Iso.inv_comp_eq, reassoc_of% (hιa y' c c')]
        simp
      rw [e₁, hσ, hσ, hσ, Category.assoc, hσa]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [← CategoryTheory.Functor.map_comp_assoc, e₂]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      congr 4
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalRightAction.id_actionHomLeft,
        Category.id_comp]
    exact hV.hom_ext₂ hV' (hsrc (c ⊗ c'))
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalRightAction.curriedAction C L).obj c ⋙
          (MonoidalRightAction.curriedAction C L).obj c'))
      ⟨fun m => (hB.1 m).comp k ((hCL c).comp k (hCL c')),
        fun n => (hB.2 n).comp k ((hCL c).comp k (hCL c'))⟩ h₁ h₂ h₁' h₂' hg m n
  have hunit : ∀ (m : M) (n : N),
      (δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom =
        (B.functor.obj m).map (ρᵣ n).hom := by
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ 𝟙_ C) ≫ (δ m' n (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj m').obj n)).hom =
          ((δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.map g).app n := fun g n => by
      rw [reassoc_of% (hleft g n (𝟙_ C))]
      simp
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ 𝟙_ C) ≫ (δ m n' (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj m).obj n')).hom =
          ((δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.obj m).map h := fun m _ _ h => by
      rw [reassoc_of% (hmid m h (𝟙_ C))]
      simp
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ 𝟙_ C) ≫ (B.functor.obj m').map (ρᵣ n).hom =
          (B.functor.obj m).map (ρᵣ n).hom ≫ (B.functor.map g).app n :=
      fun g n => ((B.functor.map g).naturality (ρᵣ n).hom).symm
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ 𝟙_ C) ≫ (B.functor.obj m).map (ρᵣ n').hom =
          (B.functor.obj m).map (ρᵣ n).hom ≫ (B.functor.obj m).map h := fun m _ _ h => by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      simp
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (V.obj y) (V'.obj y') (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
          (B.functor.obj (V.obj y)).map (ρᵣ (V'.obj y')).hom := fun y y' => by
      have e : (ι y' (𝟙_ C)).inv ≫ V'.map (ρᵣ y').hom = (ρᵣ (V'.obj y')).hom := by
        rw [Iso.inv_comp_eq, hιu]
      rw [hσ, Category.assoc, hσu, ← CategoryTheory.Functor.map_comp, e]
    exact hV.hom_ext₂ hV' (hsrc (𝟙_ C)) hB h₁ h₂ h₁' h₂' hg
  exact ⟨{ iso := δ
           naturality_left := hleft
           naturality_middle := hmid
           naturality_right := hright
           associativity := hassoc
           unitality := hunit
           balancing := hbal }, hgen⟩

end BraidedDualizability.TensDual
