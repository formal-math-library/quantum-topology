import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Restriction

/-!
# Centered bimodules with left action restricted to the product of the two objects

Along the extension `W → C` of the central functor of `C` the left action of a centered
bimodule category `M` from `C` to `D` becomes one of `W`. The restriction of the regular
bimodule category of `C` composes with `M` to the restriction of `M`.

* `BraidedDualizability.TwoCells.restrictLeft`: the restricted centered bimodule category.
* `BraidedDualizability.TwoCells.two_restrictLeft`: in `BrFus` it is a 2-morphism.
* `BraidedDualizability.TwoCells.restrictLeftBimodComposite`: the composite with the restricted
  regular bimodule category.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {C D : CentralAlg X Y} (e : PairExtension π C.functor)

/-- A half-braiding square moved across the associator of a left action. -/
theorem actionHomRight_comp_of_eq {K : Type*} [Category K] [MonoidalCategory K] {N : Type*}
    [Category N] [MonoidalLeftAction K N] (n : N) {a a' v : K} {x : a ⟶ a'}
    {y : a ⊗ v ⟶ v ⊗ a} {y' : a' ⊗ v ⟶ v ⊗ a'} (h : x ▷ v ≫ y' = y ≫ v ◁ x) :
    x ⊵ₗ (v ⊙ₗ n) ≫ (αₗ a' v n).inv ≫ y' ⊵ₗ n ≫ (αₗ v a' n).hom =
      (αₗ a v n).inv ≫ y ⊵ₗ n ≫ (αₗ v a n).hom ≫ v ⊴ₗ (x ⊵ₗ n) := by
  have h' := congrArg (fun t => t ⊵ₗ n ≫ (αₗ v a' n).hom) h
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h'
  rw [MonoidalLeftAction.whiskerRight_actionHomLeft,
    MonoidalLeftAction.whiskerLeft_actionHomLeft] at h'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [Iso.eq_inv_comp]
  exact h'

/-- The centering of a left restriction at an object acted on from the left. -/
theorem restrictLeft_square {K : Type*} [Category K] [MonoidalCategory K] {N : Type*}
    [Category N] [MonoidalLeftAction K N] (n : N) {a a' v t t' : K} {x : a ⟶ a'}
    {y : a ⊗ v ⟶ v ⊗ a} {y' : a' ⊗ v ⟶ v ⊗ a'} (h : x ▷ v ≫ y' = y ≫ v ◁ x)
    {i : a ⊗ v ⟶ t} {j : t ⟶ t'} {l : t' ⟶ v ⊗ a} (hy : y = i ≫ j ≫ l) {o o' : N}
    (η : a' ⊙ₗ n ⟶ o) (r : v ⊙ₗ o ⟶ o') :
    x ⊵ₗ (v ⊙ₗ n) ≫ (αₗ a' v n).inv ≫ y' ⊵ₗ n ≫ (αₗ v a' n).hom ≫ v ⊴ₗ η ≫ r =
      ((αₗ a v n).inv ≫ (𝟙 _ ≫ i) ⊵ₗ n) ≫ j ⊵ₗ n ≫ ((l ≫ 𝟙 _) ⊵ₗ n ≫ (αₗ v a n).hom) ≫
        v ⊴ₗ (x ⊵ₗ n ≫ η) ≫ r := by
  rw [reassoc_of% (actionHomRight_comp_of_eq n h), hy]
  simp

/-- A morphism acting from the left, moved across a middle associator. -/
theorem actionHomLeft_middle_comp {J K N : Type (u + 1)} [Category.{u} J]
    [MonoidalCategory J] [Category.{u} K] [MonoidalCategory K] [Category.{u} N]
    [MonoidalLeftAction J N] [MonoidalRightAction K N] [TensorCat.BimoduleCategory J K N]
    {a a' : J} (x : a ⟶ a') (n : N) {b : K} {o o' : N} (g : a' ⊙ₗ n ⟶ o) (r : o ⊙ᵣ b ⟶ o') :
    x ⊵ₗ (n ⊙ᵣ b) ≫ (TensorCat.BimoduleCategory.middleAssocIso a' n b).inv ≫ g ⊵ᵣ b ≫ r =
      (TensorCat.BimoduleCategory.middleAssocIso a n b).inv ≫ (x ⊵ₗ n ≫ g) ⊵ᵣ b ≫ r := by
  have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality x (𝟙 n) (𝟙 b)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at hm
  have hm' : x ⊵ₗ (n ⊙ᵣ b) ≫ (TensorCat.BimoduleCategory.middleAssocIso a' n b).inv =
      (TensorCat.BimoduleCategory.middleAssocIso a n b).inv ≫ (x ⊵ₗ n) ⊵ᵣ b := by
    rw [Iso.comp_inv_eq, Category.assoc, hm, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hm', MonoidalRightAction.comp_actionHomLeft_assoc]

/-- A commutative square acting from the left. -/
theorem actionHom_comp_of_eq_left {K : Type*} [Category K] [MonoidalCategory K] {N : Type*}
    [Category N] [MonoidalLeftAction K N] {n n' : N} {a a' b b' : K} (g : n ⟶ n') {x : a ⟶ a'}
    {y : a' ⟶ b'} {z : a ⟶ b} {w : b ⟶ b'} (h : x ≫ y = z ≫ w) :
    (x ⊙ₗₘ g) ≫ y ⊵ₗ n' = z ⊵ₗ n ≫ (w ⊙ₗₘ g) := by
  rw [← MonoidalLeftAction.actionHom_id, ← MonoidalLeftAction.actionHom_id,
    ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, h,
    Category.comp_id, Category.id_comp]

/-- A monoidal comparison moved across a middle associator and a left action. -/
theorem actionHomLeft_comp_middle_of_eq {J K N : Type (u + 1)} [Category.{u} J]
    [MonoidalCategory J] [Category.{u} K] [MonoidalCategory K] [Category.{u} N]
    [MonoidalLeftAction J N] [MonoidalRightAction K N] [TensorCat.BimoduleCategory J K N]
    {d d' u u' t t' t'' : J} {n : N} {a b : K} (g₁ : u ⊙ₗ n ⟶ n ⊙ᵣ a)
    (g : d ⊙ₗ n ⟶ n ⊙ᵣ b) {o : N} (r : (n ⊙ᵣ b) ⊙ᵣ a ⟶ o) {x : d' ⟶ d} {y : u' ⟶ u}
    {z : t ⟶ d ⊗ u} {w : t' ⟶ t} {z' : t' ⟶ t''} {v : t'' ⟶ d' ⊗ u'}
    (h : w ≫ z = z' ≫ v ≫ (x ⊗ₘ y)) :
    w ⊵ₗ n ≫ z ⊵ₗ n ≫ (αₗ d u n).hom ≫ d ⊴ₗ g₁ ≫
        (TensorCat.BimoduleCategory.middleAssocIso d n a).inv ≫ g ⊵ᵣ a ≫ r =
      z' ⊵ₗ n ≫ (v ⊵ₗ n ≫ (αₗ d' u' n).hom) ≫ d' ⊴ₗ (y ⊵ₗ n ≫ g₁) ≫
        (TensorCat.BimoduleCategory.middleAssocIso d' n a).inv ≫ (x ⊵ₗ n ≫ g) ⊵ᵣ a ≫ r := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, tensorHom_def']
  rw [← actionHomLeft_middle_comp x n g r, MonoidalLeftAction.whiskerRight_actionHomLeft,
    MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.action_exchange_assoc]

/-- A centered bimodule category with left action restricted along the extension. -/
@[reducible]
noncomputable def restrictLeft (M : CenteredBimod C D) : CenteredBimod (productAlg π) D where
  toBimodCatB :=
    TensBridge.restrictLeft (underlying e) e.isCocontinuousLinear M.toBimodCatB
  centering p m :=
    (MonoidalLeftAction.actionRight C.carrier m).mapIso
      ((Center.forget C.carrier).mapIso (e.iso.app p)) ≪≫ M.centering p m
  centering_naturality {p p' m m'} f g := by
    have h : (underlying e).map (π.functor.map f) ≫ (e.iso.hom.app p').f =
        (e.iso.hom.app p).f ≫ (C.functor.map f).f :=
      congrArg Center.Hom.f (e.iso.hom.naturality f)
    change ((underlying e).map (π.functor.map f) ⊙ₗₘ g) ≫ (e.iso.hom.app p').f ⊵ₗ m' ≫
        (M.centering p' m').hom =
      ((e.iso.hom.app p).f ⊵ₗ m ≫ (M.centering p m).hom) ≫ (g ⊙ᵣₘ (D.functor.map f).f)
    rw [Category.assoc, ← M.centering_naturality f g]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (actionHom_comp_of_eq_left g h)).trans (Category.assoc _ _ _))
  centering_left p w m := by
    have hb := congrArg Center.Hom.f (e.map_braiding (π.functor.obj p) w)
    have hι := (e.iso.hom.app p).comm ((underlying e).obj w)
    have hμ : (μ e.functor w (π.functor.obj p)).f ≫ (δ e.functor w (π.functor.obj p)).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.μ_δ e.functor w (π.functor.obj p))
    have hb' : (μ e.functor (π.functor.obj p) w).f ≫
        (e.functor.map (β_ (π.functor.obj p) w).hom).f ≫
          (δ e.functor w (π.functor.obj p)).f =
        ((e.functor.obj (π.functor.obj p)).2.β ((underlying e).obj w)).hom := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) hb).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hμ).trans (Category.comp_id _))
    change (e.iso.hom.app p).f ⊵ₗ ((underlying e).obj w ⊙ₗ m) ≫
        (M.centering p ((underlying e).obj w ⊙ₗ m)).hom =
      ((αₗ (e.functor.obj (π.functor.obj p)).1 ((underlying e).obj w) m).inv ≫
          (𝟙 _ ≫ (μ e.functor (π.functor.obj p) w).f) ⊵ₗ m) ≫
        (e.functor.map (β_ (π.functor.obj p) w).hom).f ⊵ₗ m ≫
          (((δ e.functor w (π.functor.obj p)).f ≫ 𝟙 _) ⊵ₗ m ≫
            (αₗ ((underlying e).obj w) (e.functor.obj (π.functor.obj p)).1 m).hom) ≫
            (underlying e).obj w ⊴ₗ ((e.iso.hom.app p).f ⊵ₗ m ≫ (M.centering p m).hom) ≫
              (TensorCat.BimoduleCategory.middleAssocIso ((underlying e).obj w) m
                (D.functor.obj p).1).inv
    rw [M.centering_left]
    exact restrictLeft_square m hι hb'.symm _ _
  centering_right p m d := by
    change (e.iso.hom.app p).f ⊵ₗ (m ⊙ᵣ d) ≫ (M.centering p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (e.functor.obj (π.functor.obj p)).1 m d).inv ≫
        ((e.iso.hom.app p).f ⊵ₗ m ≫ (M.centering p m).hom) ⊵ᵣ d ≫
          (αᵣ m (D.functor.obj p).1 d).inv ≫ m ⊴ᵣ ((D.functor.obj p).2.β d).hom ≫
            (αᵣ m d (D.functor.obj p).1).hom
    rw [M.centering_right]
    exact actionHomLeft_middle_comp (e.iso.hom.app p).f m (M.centering p m).hom _
  centering_tensor p q m := by
    have := e.isMonoidal_iso
    have ht : (e.iso.hom.app (p ⊗ q)).f ≫ (δ C.functor p q).f =
        (e.functor.map (δ π.functor p q ≫ 𝟙 _)).f ≫
          ((δ e.functor (π.functor.obj p) (π.functor.obj q)).f ≫ 𝟙 _) ≫
            ((e.iso.hom.app p).f ⊗ₘ (e.iso.hom.app q).f) := by
      have h : δ (π.functor ⋙ e.functor) p q ≫ (e.iso.hom.app p ⊗ₘ e.iso.hom.app q) =
          e.iso.hom.app (p ⊗ q) ≫ δ C.functor p q := by
        rw [← cancel_mono (μ C.functor p q), Category.assoc, ← NatTrans.IsMonoidal.tensor,
          Functor.Monoidal.δ_μ_assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      rw [Category.comp_id, Category.comp_id]
      exact (congrArg Center.Hom.f h).symm.trans (Category.assoc _ _ _)
    change (e.iso.hom.app (p ⊗ q)).f ⊵ₗ m ≫ (M.centering (p ⊗ q) m).hom =
      (e.functor.map (δ π.functor p q ≫ 𝟙 _)).f ⊵ₗ m ≫
        (((δ e.functor (π.functor.obj p) (π.functor.obj q)).f ≫ 𝟙 _) ⊵ₗ m ≫
          (αₗ (e.functor.obj (π.functor.obj p)).1 (e.functor.obj (π.functor.obj q)).1 m).hom) ≫
          (e.functor.obj (π.functor.obj p)).1 ⊴ₗ
              ((e.iso.hom.app q).f ⊵ₗ m ≫ (M.centering q m).hom) ≫
            (TensorCat.BimoduleCategory.middleAssocIso (e.functor.obj (π.functor.obj p)).1 m
              (D.functor.obj q).1).inv ≫
              ((e.iso.hom.app p).f ⊵ₗ m ≫ (M.centering p m).hom) ⊵ᵣ (D.functor.obj q).1 ≫
                (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                  m ⊴ᵣ (μ D.functor p q).f
    rw [M.centering_tensor]
    exact actionHomLeft_comp_middle_of_eq _ _ _ ht

/-- In `BrFus` the left restriction of a 2-morphism is a 2-morphism. -/
theorem two_restrictLeft {S : SubBrTens k} (hS : S.IsBrFus) (hX : S.obj X) (hY : S.obj Y)
    {M : CenteredBimod C D} (hM : S.two M) : S.two (restrictLeft e M) :=
  (hS.2.2.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨productAlg π, one_productAlg π hS hX hY⟩)
      (D := ⟨D, S.one_target hM⟩) (restrictLeft e M)).2
    ((hS.2.2.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨C, S.one_source hM⟩)
      (D := ⟨D, S.one_target hM⟩) M).1 hM :)

section Linear

variable {J K P Q : Type*} [Category J] [MonoidalCategory J] [Category K] [MonoidalCategory K]
  [Category P] [MonoidalLeftAction K P] [Category Q] [MonoidalLeftAction K Q]

/-- A functor linear for left actions is linear for their restrictions along a monoidal
functor. -/
@[instance_reducible]
def restrictLeftLinear (F : J ⥤ K) [F.Monoidal] (G : P ⥤ Q) [G.LeftLinear K] :
    letI := Canon.restrictLeftAction F P
    letI := Canon.restrictLeftAction F Q
    G.LeftLinear J :=
  letI := Canon.restrictLeftAction F P
  letI := Canon.restrictLeftAction F Q
  TensorCat.leftLinearOfLineator G
    (fun j x =>
      { hom := δₗ G (F.obj j) x
        inv := μₗ G (F.obj j) x
        hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ G (F.obj j) x
        inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ G (F.obj j) x })
    (fun f x => δₗ_naturality_left (F := G) (F.map f) x)
    (fun j _ _ f => δₗ_naturality_right (F := G) (F.obj j) f)
    (fun j j' x => by
      change δₗ G (F.obj (j ⊗ j')) x ≫ δ F j j' ⊵ₗ G.obj x ≫
          (αₗ (F.obj j) (F.obj j') (G.obj x)).hom =
        G.map (δ F j j' ⊵ₗ x ≫ (αₗ (F.obj j) (F.obj j') x).hom) ≫
          δₗ G (F.obj j) (F.obj j' ⊙ₗ x) ≫ F.obj j ⊴ₗ δₗ G (F.obj j') x
      rw [Functor.map_comp, Category.assoc, ← δₗ_associativity (F := G),
        ← δₗ_naturality_left_assoc (F := G)])
    (fun x => by
      change δₗ G (F.obj (𝟙_ J)) x ≫ η F ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom =
        G.map (η F ⊵ₗ x ≫ (λₗ x).hom)
      rw [← δₗ_naturality_left_assoc (F := G), Functor.map_comp,
        ← δₗ_unitality_hom (F := G)])

end Linear

variable (M : CenteredBimod C D)

/-- The left action presents the left restriction of `M` as the composite of the restricted
regular bimodule category with `M`. -/
@[reducible]
noncomputable def restrictLeftBimodComposite :
    BimodCatB.Composite (restrictLeft e (CenteredBimod.regular C)).toBimodCatB M.toBimodCatB
      (restrictLeft e M).toBimodCatB where
  functor := TensorCat.BalancedFunctor.ofLeftAction k C.carrier M.carrier
    M.toBimodCatB.leftAction_bilinear.isRightExactBilinear
  bimoduleStructure :=
    let h := M.toBimodCatB.leftAction_bilinear.isRightExactBilinear
    let b := TensorCat.BalancedFunctor.isBimoduleBalanced_ofLeftAction k C.carrier D.carrier
      M.carrier h
    ⟨(fun m => restrictLeftLinear (underlying e)
        ((TensorCat.BalancedFunctor.ofLeftAction k C.carrier M.carrier h).functor.flip.obj m),
      fun c => TensorCat.BalancedFunctor.ofLeftAction.rightLinear k C.carrier D.carrier M.carrier
        h c),
      fun w c {_ _} g => b.1 ((underlying e).obj w) c g, b.2.1,
      fun w c m d => b.2.2.1 ((underlying e).obj w) c m d,
      fun w c c' m => b.2.2.2.1 ((underlying e).obj w) c c' m, b.2.2.2.2⟩
  isRelativeDeligneKellyProduct :=
    isRelativeDeligneKellyProduct_ofLeftAction M.toBimodCatB.isLocallyPresentable
      M.toBimodCatB.leftAction_bilinear

end BraidedDualizability.TwoCells
