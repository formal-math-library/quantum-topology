/-
The bimodule structure of a cocontinuous balanced functor from compatible lineators of its
restriction to generators.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.LeftLineator
import Canon.Lemmas.BraidedDualizability.MopDual.RightLineator
import Canon.Lemmas.TensorCat.Lineators

/-!
# Bimodule structures of balanced functors from generators

Compatible left and right lineators of the restriction to dense generators of a cocontinuous
balanced functor `B` give `B` the bimodule structure asked of a composite of bimodule
categories (`BraidedDualizability.TensDual.nonempty_bimoduleStructure`).
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y] [MonoidalLeftAction A Y]
  [BimoduleCategory A X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y'] [MonoidalRightAction C Y']
  [BimoduleCategory X C Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  [MonoidalLeftAction A M] [BimoduleCategory A W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  [MonoidalRightAction C N] [BimoduleCategory W C N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction A L]
  [MonoidalRightAction C L] [BimoduleCategory A C L] [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- Compatible lineators of the restriction of a cocontinuous balanced functor `B` to dense
generators extend to a bimodule structure of `B`, for the outer actions of `A` on the first
variable and of `C` on the second. -/
theorem nonempty_bimoduleStructure
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hAM : ∀ a : A, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction A M).obj a))
    (hAL : ∀ a : A, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction A L).obj a))
    (hCN : ∀ c : C, PrTensor.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction C N).obj c))
    (hCL : ∀ c : C, PrTensor.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction C L).obj c))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    {r : RightLinearOver U V} {l : LeftLinearOver U V'} {lo : LeftLinearOver (𝟭 A) V}
    {ro : RightLinearOver (𝟭 C) V'} (hlo : IsBilinearOver lo r) (hro : IsBilinearOver l ro)
    (B : BalancedFunctor k W M N L) (hB : PrTensor.IsCocontinuousBilinear k B.functor)
    (t : (B.restrictData r l).LeftLineator A) (s : (B.restrictData r l).RightLineator C)
    (hts : t.IsCompatible s) :
    Nonempty (B.BimoduleStructure A C) := by
  obtain ⟨T, hT⟩ := exists_leftLineator hM hN hAM hAL hU hV hV' l hlo B hB t
  obtain ⟨S, hS⟩ := exists_rightLineator hM hN hCN hCL hU hV hV' r hro B hB s
  -- the data on generators, with the values of `B` written out
  obtain ⟨ι, κ, τ, σ, hτσ, hT, hS⟩ : ∃ (ι : ∀ (a : A) (y : Y), V.obj (a ⊙ₗ y) ≅ a ⊙ₗ V.obj y)
      (κ : ∀ (y' : Y') (c : C), V'.obj (y' ⊙ᵣ c) ≅ V'.obj y' ⊙ᵣ c)
      (τ : ∀ (a : A) (y : Y) (y' : Y'), (B.functor.obj (V.obj (a ⊙ₗ y))).obj (V'.obj y') ≅
        a ⊙ₗ (B.functor.obj (V.obj y)).obj (V'.obj y'))
      (σ : ∀ (y : Y) (y' : Y') (c : C), (B.functor.obj (V.obj y)).obj (V'.obj (y' ⊙ᵣ c)) ≅
        (B.functor.obj (V.obj y)).obj (V'.obj y') ⊙ᵣ c),
      (∀ (a : A) (y : Y) (y' : Y') (c : C),
        (τ a y (y' ⊙ᵣ c)).hom ≫ a ⊴ₗ (σ y y' c).hom =
          (σ (a ⊙ₗ y) y' c).hom ≫ (τ a y y').hom ⊵ᵣ c ≫
            (BimoduleCategory.middleAssocIso a
              ((B.functor.obj (V.obj y)).obj (V'.obj y')) c).hom) ∧
      (∀ (a : A) (y : Y) (y' : Y'), (T.iso a (V.obj y) (V'.obj y')).hom =
        (B.functor.map (ι a y).inv).app (V'.obj y') ≫ (τ a y y').hom) ∧
      ∀ (y : Y) (y' : Y') (c : C), (S.iso (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (κ y' c).inv ≫ (σ y y' c).hom :=
    ⟨fun a y => lo.iso a y, fun y' c => ro.iso y' c, fun a y y' => t.iso a y y',
      fun y y' c => s.iso y y' c, hts, hT, hS⟩
  -- the two lineators and their laws, for the functor of `B`
  obtain ⟨δ, Tl, Tm, Tr, Ta, Tu, Tb, hδ⟩ : ∃ δ : ∀ (a : A) (m : M) (n : N),
      (B.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (B.functor.obj m).obj n,
      (∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
        (B.functor.map (f ⊵ₗ m)).app n ≫ (δ a' m n).hom =
          (δ a m n).hom ≫ f ⊵ₗ (B.functor.obj m).obj n) ∧
      (∀ (a : A) {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map (a ⊴ₗ g)).app n ≫ (δ a m' n).hom =
          (δ a m n).hom ≫ a ⊴ₗ (B.functor.map g).app n) ∧
      (∀ (a : A) (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj (a ⊙ₗ m)).map h ≫ (δ a m n').hom =
          (δ a m n).hom ≫ a ⊴ₗ (B.functor.obj m).map h) ∧
      (∀ (a a' : A) (m : M) (n : N),
        (δ (a ⊗ a') m n).hom ≫ (αₗ a a' ((B.functor.obj m).obj n)).hom =
          (B.functor.map (αₗ a a' m).hom).app n ≫ (δ a (a' ⊙ₗ m) n).hom ≫
            a ⊴ₗ (δ a' m n).hom) ∧
      (∀ (m : M) (n : N),
        (δ (𝟙_ A) m n).hom ≫ (λₗ ((B.functor.obj m).obj n)).hom =
          (B.functor.map (λₗ m).hom).app n) ∧
      (∀ (a : A) (m : M) (w : W) (n : N),
        (B.balancing (a ⊙ₗ m) w n).hom ≫ (δ a m (w ⊙ₗ n)).hom =
          (B.functor.map (BimoduleCategory.middleAssocIso a m w).hom).app n ≫
            (δ a (m ⊙ᵣ w) n).hom ≫ a ⊴ₗ (B.balancing m w n).hom) ∧
      ∀ (a : A) (y : Y) (y' : Y'), (δ a (V.obj y) (V'.obj y')).hom =
        (B.functor.map (ι a y).inv).app (V'.obj y') ≫ (τ a y y').hom :=
    ⟨T.iso, T.naturality_left, T.naturality_middle, T.naturality_right, T.associativity,
      T.unitality, T.balancing, hT⟩
  obtain ⟨ε, Sl, Sm, Sr, Sa, Su, Sb, hε⟩ : ∃ ε : ∀ (m : M) (n : N) (c : C),
      (B.functor.obj m).obj (n ⊙ᵣ c) ≅ (B.functor.obj m).obj n ⊙ᵣ c,
      (∀ {m m' : M} (g : m ⟶ m') (n : N) (c : C),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (ε m' n c).hom =
          (ε m n c).hom ≫ (B.functor.map g).app n ⊵ᵣ c) ∧
      (∀ (m : M) {n n' : N} (h : n ⟶ n') (c : C),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (ε m n' c).hom =
          (ε m n c).hom ≫ (B.functor.obj m).map h ⊵ᵣ c) ∧
      (∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
        (B.functor.obj m).map (n ⊴ᵣ f) ≫ (ε m n c').hom =
          (ε m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f) ∧
      (∀ (m : M) (n : N) (c c' : C),
        (ε m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom =
          (B.functor.obj m).map (αᵣ n c c').hom ≫ (ε m (n ⊙ᵣ c) c').hom ≫
            (ε m n c).hom ⊵ᵣ c') ∧
      (∀ (m : M) (n : N),
        (ε m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom =
          (B.functor.obj m).map (ρᵣ n).hom) ∧
      (∀ (m : M) (w : W) (n : N) (c : C),
        (B.balancing m w (n ⊙ᵣ c)).hom ≫
            (B.functor.obj m).map (BimoduleCategory.middleAssocIso w n c).inv ≫
              (ε m (w ⊙ₗ n) c).hom =
          (ε (m ⊙ᵣ w) n c).hom ≫ (B.balancing m w n).hom ⊵ᵣ c) ∧
      ∀ (y : Y) (y' : Y') (c : C), (ε (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (κ y' c).inv ≫ (σ y y' c).hom :=
    ⟨S.iso, S.naturality_left, S.naturality_middle, S.naturality_right, S.associativity,
      S.unitality, S.balancing, hS⟩
  have hmidnat : ∀ (a : A) {p q : L} (φ : p ⟶ q) (c : C),
      (a ⊴ₗ φ) ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a q c).hom =
        (BimoduleCategory.middleAssocIso a p c).hom ≫ a ⊴ₗ (φ ⊵ᵣ c) := fun a p q φ c => by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) φ (𝟙 c)
  -- the two lineators commute: by density, from the generators
  have hmiddle : ∀ (a : A) (m : M) (n : N) (c : C),
      (δ a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (ε m n c).hom =
        (ε (a ⊙ₗ m) n c).hom ≫ (δ a m n).hom ⊵ᵣ c ≫
          (BimoduleCategory.middleAssocIso a ((B.functor.obj m).obj n) c).hom := by
    intro a m n c
    have h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
        (B.functor.map (a ⊴ₗ f)).app (n ⊙ᵣ c) ≫ (δ a m' (n ⊙ᵣ c)).hom ≫
            a ⊴ₗ (ε m' n c).hom =
          ((δ a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (ε m n c).hom) ≫
            a ⊴ₗ ((B.functor.map f).app n ⊵ᵣ c) := fun f n => by
      rw [reassoc_of% (Tm a f (n ⊙ᵣ c)), ← MonoidalLeftAction.actionHomRight_comp, Sl,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    have h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
        (B.functor.obj (a ⊙ₗ m)).map (g ⊵ᵣ c) ≫ (δ a m (n' ⊙ᵣ c)).hom ≫
            a ⊴ₗ (ε m n' c).hom =
          ((δ a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (ε m n c).hom) ≫
            a ⊴ₗ ((B.functor.obj m).map g ⊵ᵣ c) := fun m _ _ g => by
      rw [reassoc_of% (Tr a m (g ⊵ᵣ c)), ← MonoidalLeftAction.actionHomRight_comp, Sm,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    have h₁' : ∀ {m m' : M} (f : m ⟶ m') (n : N),
        (B.functor.map (a ⊴ₗ f)).app (n ⊙ᵣ c) ≫ (ε (a ⊙ₗ m') n c).hom ≫
            (δ a m' n).hom ⊵ᵣ c ≫
              (BimoduleCategory.middleAssocIso a ((B.functor.obj m').obj n) c).hom =
          ((ε (a ⊙ₗ m) n c).hom ≫ (δ a m n).hom ⊵ᵣ c ≫
              (BimoduleCategory.middleAssocIso a ((B.functor.obj m).obj n) c).hom) ≫
            a ⊴ₗ ((B.functor.map f).app n ⊵ᵣ c) := fun f n => by
      rw [reassoc_of% (Sl (a ⊴ₗ f) n c), ← MonoidalRightAction.comp_actionHomLeft_assoc, Tm,
        MonoidalRightAction.comp_actionHomLeft_assoc, hmidnat]
      simp only [Category.assoc]
    have h₂' : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
        (B.functor.obj (a ⊙ₗ m)).map (g ⊵ᵣ c) ≫ (ε (a ⊙ₗ m) n' c).hom ≫
            (δ a m n').hom ⊵ᵣ c ≫
              (BimoduleCategory.middleAssocIso a ((B.functor.obj m).obj n') c).hom =
          ((ε (a ⊙ₗ m) n c).hom ≫ (δ a m n).hom ⊵ᵣ c ≫
              (BimoduleCategory.middleAssocIso a ((B.functor.obj m).obj n) c).hom) ≫
            a ⊴ₗ ((B.functor.obj m).map g ⊵ᵣ c) := fun m _ _ g => by
      rw [reassoc_of% (Sm (a ⊙ₗ m) g c), ← MonoidalRightAction.comp_actionHomLeft_assoc, Tr,
        MonoidalRightAction.comp_actionHomLeft_assoc, hmidnat]
      simp only [Category.assoc]
    have hg : ∀ (y : Y) (y' : Y'),
        (δ a (V.obj y) (V'.obj y' ⊙ᵣ c)).hom ≫ a ⊴ₗ (ε (V.obj y) (V'.obj y') c).hom =
          (ε (a ⊙ₗ V.obj y) (V'.obj y') c).hom ≫
            (δ a (V.obj y) (V'.obj y')).hom ⊵ᵣ c ≫
              (BimoduleCategory.middleAssocIso a
                ((B.functor.obj (V.obj y)).obj (V'.obj y')) c).hom := fun y y' => by
      -- the left lineator at `V' y' ⊙ᵣ c`, through `V' (y' ⊙ᵣ c)`
      have e₁ : (δ a (V.obj y) (V'.obj y' ⊙ᵣ c)).hom =
          (B.functor.obj (a ⊙ₗ V.obj y)).map (κ y' c).inv ≫
            (δ a (V.obj y) (V'.obj (y' ⊙ᵣ c))).hom ≫
              a ⊴ₗ (B.functor.obj (V.obj y)).map (κ y' c).hom := by
        rw [← Tr a (V.obj y) (κ y' c).hom, ← CategoryTheory.Functor.map_comp_assoc]
        simp
      -- the right lineator at `a ⊙ₗ V y`, through `V (a ⊙ₗ y)`
      have e₂ : (ε (a ⊙ₗ V.obj y) (V'.obj y') c).hom =
          (B.functor.map (ι a y).inv).app (V'.obj y' ⊙ᵣ c) ≫
            (ε (V.obj (a ⊙ₗ y)) (V'.obj y') c).hom ≫
              (B.functor.map (ι a y).hom).app (V'.obj y') ⊵ᵣ c := by
        rw [← Sl (ι a y).hom (V'.obj y') c, ← NatTrans.comp_app_assoc,
          ← CategoryTheory.Functor.map_comp]
        simp
      have e₃ := (B.functor.map (ι a y).inv).naturality (κ y' c).inv
      rw [e₁, e₂, hδ, hε, hε, hδ]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        MonoidalRightAction.comp_actionHomLeft]
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        MonoidalLeftAction.actionHomRight_id, Category.id_comp, reassoc_of% e₃,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp, hτσ]
    exact hV.hom_ext₂ hV'
      (F := (MonoidalLeftAction.curriedAction A M).obj a ⋙ B.functor ⋙
        (Functor.whiskeringLeft N N L).obj ((MonoidalRightAction.curriedAction C N).obj c))
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalRightAction.curriedAction C L).obj c ⋙
          (MonoidalLeftAction.curriedAction A L).obj a))
      ⟨fun m => (hCN c).comp k (hB.1 _), fun n => (hAM a).comp k (hB.2 _)⟩
      ⟨fun m => (hB.1 m).comp k ((hCL c).comp k (hAL a)),
        fun n => (hB.2 n).comp k ((hCL c).comp k (hAL a))⟩
      h₁ h₂ h₁' h₂' hg m n
  refine ⟨BalancedFunctor.Lineators.bimoduleStructure
    { leftLineator := δ
      leftLineator_naturality := fun {a a' m m' n n'} f g h => ?_
      leftLineator_assoc := Ta
      leftLineator_unit := Tu
      rightLineator := ε
      rightLineator_naturality := fun {m m' n n' c c'} g h f => ?_
      rightLineator_assoc := Sa
      rightLineator_unit := Su
      middle := hmiddle
      leftLineator_balancing := Tb
      rightLineator_balancing := Sb }⟩
  · rw [MonoidalLeftAction.actionHom_def f g, CategoryTheory.Functor.map_comp,
      NatTrans.comp_app, Category.assoc, Tr a' m' h, reassoc_of% (Tm a' g n),
      reassoc_of% (Tl f m n), MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_comp]
  · rw [MonoidalRightAction.actionHom_def h f, CategoryTheory.Functor.map_comp,
      Category.assoc, Sr m' n' f, reassoc_of% (Sm m' h c), reassoc_of% (Sl g n c),
      MonoidalRightAction.actionHom_def, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]

end BraidedDualizability.TensDual
