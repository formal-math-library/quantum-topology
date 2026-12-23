/-
Partial traces and lifts for the squares of the multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Squares
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.PartialTrace
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Partial traces and lifts for the squares

For the trace of a ribbon structure and its product on `A ⊠ A` the left and right squares of the
multiplication have partial traces (`hasPartialTraces_leftSquare`, `hasPartialTraces_rightSquare`),
and every morphism `z ⊗ w ⟶ x ⊗ y` comes through them from a morphism of pure tensors
(`exists_lift_leftSquare`, `exists_lift_rightSquare`).
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

section Conj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] (t : LinearTrace k C)

/-- A trace is invariant under conjugation by an isomorphism. -/
theorem tr_conj {X Y : C} (e : X ≅ Y) (h : Y ⟶ Y) :
    t.tr X (e.hom ≫ h ≫ e.inv) = t.tr Y h := by
  rw [t.comm, Category.assoc, e.inv_hom_id, Category.comp_id]

end Conj

variable [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
  [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] (K : V.BraidedCells A)
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ) (tA : LinearTrace k A.carrier)
  (ω : ((𝟙_ A.carrier) ⟶ (𝟙_ A.carrier)) → k)
  (htA : ∀ (x : A) (f : x ⟶ x), tA.tr x f = ω (TensorCat.ribbonTrace θ f))
  (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
    t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)

include hθ htA ht₂ in
/-- The left square has partial traces. -/
theorem hasPartialTraces_leftSquare (x : A) :
    HasPartialTraces t₂ tA (leftSquare K x) := by
  refine hasPartialTraces_of_generates t₂ tA (leftSquare K x) V.box.generates_pure ?_
  rintro ⟨u, v⟩ ⟨u', v'⟩ q
  obtain ⟨L, hL⟩ : ∃ L : (leftAct K x).obj (V.box.pure u v) ≅ V.box.pure (x ⊗ u) v,
      L = leftActPure K x u v := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : (leftAct K x).obj (V.box.pure u' v') ≅ V.box.pure (x ⊗ u') v',
      L' = leftActPure K x u' v' := ⟨_, rfl⟩
  dsimp only at q ⊢
  obtain ⟨q0, rfl⟩ : ∃ q0 : V.box.pure (x ⊗ u) v ⟶ V.box.pure (x ⊗ u') v',
      L.hom ≫ q0 ≫ L'.inv = q :=
    ⟨L.inv ≫ q ≫ L'.hom, by simp⟩
  induction q0 using V.box.pure_induction with
  | zero => exact ⟨0, fun a => by simp, fun b => by simp⟩
  | add q1 q2 h1 h2 =>
    obtain ⟨p1, hp1, hb1⟩ := h1
    obtain ⟨p2, hp2, hb2⟩ := h2
    refine ⟨p1 + p2, fun a => ?_, fun b => ?_⟩
    · simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]
      exact congrArg₂ (· + ·) (hp1 a) (hp2 a)
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Functor.map_add, map_add]
      exact congrArg₂ (· + ·) (hb1 b) (hb2 b)
  | pure f g =>
    obtain ⟨p, hp, hpb⟩ := RibbonTraces.exists_leftPartial hθ tA ω htA x f
    refine ⟨V.box.pureHom p g, fun a => ?_, fun b => ?_⟩
    · induction a using V.box.pure_induction with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        rw [Functor.map_add, Preadditive.comp_add, map_add, h₁, h₂, Preadditive.comp_add, map_add]
      | pure a₁ a₂ =>
        have hn : (leftAct K x).map (V.box.pureHom a₁ a₂) =
            L'.hom ≫ V.box.pureHom (x ◁ a₁) a₂ ≫ L.inv := by
          rw [← Category.assoc, Iso.eq_comp_inv, hL, hL']
          exact leftActPure_natural K x a₁ a₂
        erw [hn, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (V.box.pureHom f g), ← DeligneBox.pureHom_comp]
        refine (tr_conj t₂ L _).trans ?_
        rw [ht₂, hp a₁, ← ht₂, DeligneBox.pureHom_comp]
    · let b0 : u' ⊗ v' ⟶ u ⊗ v := (K.μ u' v').hom ≫ b ≫ (K.μ u v).inv
      let e : K.m.functor.obj ((leftAct K x).obj (V.box.pure u v)) ≅ (x ⊗ u) ⊗ v :=
        K.m.functor.mapIso L ≪≫ (K.μ (x ⊗ u) v).symm
      have hσ : (leftSquare K x).hom.app (V.box.pure u' v') = _ :=
        congrArg Iso.hom (leftSquare_app K x u' v')
      have hσ' : (leftSquare K x).inv.app (V.box.pure u v) = _ :=
        congrArg Iso.inv (leftSquare_app K x u v)
      have h1 : K.m.functor.map (L.hom ≫ V.box.pureHom f g ≫ L'.inv) ≫
          (leftSquare K x).hom.app (V.box.pure u' v') ≫ (fixLeft K.m x).map b ≫
            (leftSquare K x).inv.app (V.box.pure u v) =
          e.hom ≫ ((f ⊗ₘ g) ≫ (α_ x u' v').hom ≫ x ◁ b0 ≫ (α_ x u v).inv) ≫ e.inv := by
        rw [hσ, hσ', ← hL, ← hL']
        change K.m.functor.map (L.hom ≫ V.box.pureHom f g ≫ L'.inv) ≫
          (K.m.functor.map L'.hom ≫ (K.μ (x ⊗ u') v').inv ≫ (α_ x u' v').hom ≫
            (K.μ x (u' ⊗ v')).hom ≫ K.mulMap (𝟙 x) (K.μ u' v').hom) ≫
          K.mulMap (𝟙 x) b ≫
          ((((K.mulMap (𝟙 x) (K.μ u v).inv ≫ (K.μ x (u ⊗ v)).inv) ≫ (α_ x u v).inv) ≫
            (K.μ (x ⊗ u) v).hom) ≫ K.m.functor.map L.inv) = _
        simp only [K.mulMap_eq, id_tensorHom, Functor.map_comp, Category.assoc,
          Iso.hom_inv_id_assoc, e, b0, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
          Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp]
        erw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        simp only [Iso.hom_inv_id_assoc]
      have h2 : K.m.functor.map (V.box.pureHom p g) ≫ b =
          (K.μ u v).inv ≫ ((p ⊗ₘ g) ≫ b0) ≫ (K.μ u v).hom := by
        simp only [b0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← reassoc_of% (K.mulMap_eq p g)]
      rw [h1, h2]
      exact (tr_conj tA e _).trans ((hpb g b0).trans (tr_conj tA (K.μ u v).symm _).symm)

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- Every morphism into a product with `x` on the left comes through the left square. -/
theorem exists_lift_leftSquare (x y : A) (p : A.carrier × A.carrier)
    (r : K.m.functor.obj (V.box.pure p.1 p.2) ⟶ (fixLeft K.m x).obj y) :
    ∃ (Z : (V.monoidal.tensorObj A A).carrier) (c : V.box.pure p.1 p.2 ⟶ (leftAct K x).obj Z)
      (s : K.m.functor.obj Z ⟶ y),
      K.m.functor.map c ≫ (leftSquare K x).hom.app Z ≫ (fixLeft K.m x).map s = r := by
  obtain ⟨z, w⟩ := p
  change K.mul z w ⟶ K.mul x y at r
  let c0 : z ⟶ x ⊗ ((xᘁ : A.carrier) ⊗ z) :=
    (λ_ z).inv ≫ η_ x (xᘁ : A.carrier) ▷ z ≫ (α_ _ _ _).hom
  let r0 : z ⊗ w ⟶ x ⊗ y := (K.μ z w).hom ≫ r ≫ (K.μ x y).inv
  let f : (xᘁ : A.carrier) ⊗ (z ⊗ w) ⟶ y :=
    (tensorLeftHomEquiv (z ⊗ w) x (xᘁ : A.carrier) y).symm r0
  let s0 : ((xᘁ : A.carrier) ⊗ z) ⊗ w ⟶ y := (α_ _ _ _).hom ≫ f
  have hs : c0 ▷ w ≫ (α_ _ _ _).hom ≫ x ◁ s0 = r0 := by
    refine Eq.trans ?_ ((tensorLeftHomEquiv (z ⊗ w) x (xᘁ : A.carrier) y).apply_symm_apply r0)
    change _ = (λ_ _).inv ≫ η_ x (xᘁ : A.carrier) ▷ (z ⊗ w) ≫ (α_ _ _ _).hom ≫ x ◁ f
    simp only [c0, s0]
    generalize f = f
    monoidal
  obtain ⟨L, hL⟩ : ∃ L : (leftAct K x).obj (V.box.pure ((xᘁ : A.carrier) ⊗ z) w) ≅
      V.box.pure (x ⊗ ((xᘁ : A.carrier) ⊗ z)) w, L = leftActPure K x _ w := ⟨_, rfl⟩
  refine ⟨V.box.pure ((xᘁ : A.carrier) ⊗ z) w, V.box.pureHom c0 (𝟙 w) ≫ L.inv,
    (K.μ _ w).inv ≫ s0, ?_⟩
  rw [show (leftSquare K x).hom.app (V.box.pure ((xᘁ : A.carrier) ⊗ z) w) = _ from
    congrArg Iso.hom (leftSquare_app K x _ w), ← hL]
  change K.m.functor.map (V.box.pureHom c0 (𝟙 w) ≫ L.inv) ≫
    (K.m.functor.map L.hom ≫ (K.μ _ w).inv ≫ (α_ _ _ _).hom ≫ (K.μ x _).hom ≫
      K.mulMap (𝟙 x) (K.μ ((xᘁ : A.carrier) ⊗ z) w).hom) ≫
    K.mulMap (𝟙 x) ((K.μ _ w).inv ≫ s0) = r
  erw [Functor.map_comp, Category.assoc]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc K.m.functor L.inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [K.mulMap_eq, tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% hs]
  simp [r0]

include hθ htA ht₂ in
omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- The right square has partial traces. -/
theorem hasPartialTraces_rightSquare (z : A) :
    HasPartialTraces t₂ tA (rightSquare K z) := by
  refine hasPartialTraces_of_generates t₂ tA (rightSquare K z) V.box.generates_pure ?_
  rintro ⟨v, w⟩ ⟨v', w'⟩ q
  obtain ⟨L, hL⟩ : ∃ L : (rightAct K z).obj (V.box.pure v w) ≅ V.box.pure v (w ⊗ z),
      L = rightActPure K z v w := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : (rightAct K z).obj (V.box.pure v' w') ≅ V.box.pure v' (w' ⊗ z),
      L' = rightActPure K z v' w' := ⟨_, rfl⟩
  dsimp only at q ⊢
  obtain ⟨q0, rfl⟩ : ∃ q0 : V.box.pure v (w ⊗ z) ⟶ V.box.pure v' (w' ⊗ z),
      L.hom ≫ q0 ≫ L'.inv = q :=
    ⟨L.inv ≫ q ≫ L'.hom, by simp⟩
  induction q0 using V.box.pure_induction with
  | zero => exact ⟨0, fun a => by simp, fun b => by simp⟩
  | add q1 q2 h1 h2 =>
    obtain ⟨p1, hp1, hb1⟩ := h1
    obtain ⟨p2, hp2, hb2⟩ := h2
    refine ⟨p1 + p2, fun a => ?_, fun b => ?_⟩
    · simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]
      exact congrArg₂ (· + ·) (hp1 a) (hp2 a)
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Functor.map_add, map_add]
      exact congrArg₂ (· + ·) (hb1 b) (hb2 b)
  | pure g f =>
    obtain ⟨p, hp, hpb⟩ := RibbonTraces.exists_rightPartial hθ tA ω htA z f
    refine ⟨V.box.pureHom g p, fun a => ?_, fun b => ?_⟩
    · induction a using V.box.pure_induction with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        rw [Functor.map_add, Preadditive.comp_add, map_add, h₁, h₂, Preadditive.comp_add, map_add]
      | pure a₁ a₂ =>
        have hn : (rightAct K z).map (V.box.pureHom a₁ a₂) =
            L'.hom ≫ V.box.pureHom a₁ (a₂ ▷ z) ≫ L.inv := by
          rw [← Category.assoc, Iso.eq_comp_inv, hL, hL']
          exact rightActPure_natural K z a₁ a₂
        erw [hn, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (V.box.pureHom g f), ← DeligneBox.pureHom_comp]
        refine (tr_conj t₂ L _).trans ?_
        rw [ht₂, hp a₂, ← ht₂, DeligneBox.pureHom_comp]
    · let b0 : v' ⊗ w' ⟶ v ⊗ w := (K.μ v' w').hom ≫ b ≫ (K.μ v w).inv
      let e : K.m.functor.obj ((rightAct K z).obj (V.box.pure v w)) ≅ v ⊗ (w ⊗ z) :=
        K.m.functor.mapIso L ≪≫ (K.μ v (w ⊗ z)).symm
      have hσ : (rightSquare K z).hom.app (V.box.pure v' w') = _ :=
        congrArg Iso.hom (rightSquare_app K z v' w')
      have hσ' : (rightSquare K z).inv.app (V.box.pure v w) = _ :=
        congrArg Iso.inv (rightSquare_app K z v w)
      have h1 : K.m.functor.map (L.hom ≫ V.box.pureHom g f ≫ L'.inv) ≫
          (rightSquare K z).hom.app (V.box.pure v' w') ≫ (fixRight K.m z).map b ≫
            (rightSquare K z).inv.app (V.box.pure v w) =
          e.hom ≫ ((g ⊗ₘ f) ≫ (α_ v' w' z).inv ≫ b0 ▷ z ≫ (α_ v w z).hom) ≫ e.inv := by
        rw [hσ, hσ', ← hL, ← hL']
        change K.m.functor.map (L.hom ≫ V.box.pureHom g f ≫ L'.inv) ≫
          (K.m.functor.map L'.hom ≫ (K.μ v' (w' ⊗ z)).inv ≫ (α_ v' w' z).inv ≫
            (K.μ (v' ⊗ w') z).hom ≫ K.mulMap (K.μ v' w').hom (𝟙 z)) ≫
          K.mulMap b (𝟙 z) ≫
          ((((K.mulMap (K.μ v w).inv (𝟙 z) ≫ (K.μ (v ⊗ w) z).inv) ≫ (α_ v w z).hom) ≫
            (K.μ v (w ⊗ z)).hom) ≫ K.m.functor.map L.inv) = _
        simp only [K.mulMap_eq, tensorHom_id, Functor.map_comp, Category.assoc,
          Iso.hom_inv_id_assoc, e, b0, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
          Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight]
        erw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        simp only [Iso.hom_inv_id_assoc]
      have h2 : K.m.functor.map (V.box.pureHom g p) ≫ b =
          (K.μ v w).inv ≫ ((g ⊗ₘ p) ≫ b0) ≫ (K.μ v w).hom := by
        simp only [b0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← reassoc_of% (K.mulMap_eq g p)]
      rw [h1, h2]
      exact (tr_conj tA e _).trans ((hpb g b0).trans (tr_conj tA (K.μ v w).symm _).symm)

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- Every morphism into a product with `z` on the right comes through the right square. -/
theorem exists_lift_rightSquare (z y : A) (p : A.carrier × A.carrier)
    (r : K.m.functor.obj (V.box.pure p.1 p.2) ⟶ (fixRight K.m z).obj y) :
    ∃ (Z : (V.monoidal.tensorObj A A).carrier) (c : V.box.pure p.1 p.2 ⟶ (rightAct K z).obj Z)
      (s : K.m.functor.obj Z ⟶ y),
      K.m.functor.map c ≫ (rightSquare K z).hom.app Z ≫ (fixRight K.m z).map s = r := by
  obtain ⟨v, w⟩ := p
  change K.mul v w ⟶ K.mul y z at r
  let _ : ExactPairing (zᘁ : A.carrier) z := BraidedCategory.exactPairing_swap z (zᘁ : A.carrier)
  let c0 : w ⟶ (w ⊗ (zᘁ : A.carrier)) ⊗ z :=
    (ρ_ w).inv ≫ w ◁ η_ (zᘁ : A.carrier) z ≫ (α_ _ _ _).inv
  let r0 : v ⊗ w ⟶ y ⊗ z := (K.μ v w).hom ≫ r ≫ (K.μ y z).inv
  let f : (v ⊗ w) ⊗ (zᘁ : A.carrier) ⟶ y :=
    (tensorRightHomEquiv (v ⊗ w) (zᘁ : A.carrier) z y).symm r0
  let s0 : v ⊗ (w ⊗ (zᘁ : A.carrier)) ⟶ y := (α_ _ _ _).inv ≫ f
  have hs : v ◁ c0 ≫ (α_ _ _ _).inv ≫ s0 ▷ z = r0 := by
    refine Eq.trans ?_
      ((tensorRightHomEquiv (v ⊗ w) (zᘁ : A.carrier) z y).apply_symm_apply r0)
    change _ = (ρ_ _).inv ≫ (v ⊗ w) ◁ η_ (zᘁ : A.carrier) z ≫ (α_ _ _ _).inv ≫ f ▷ z
    simp only [c0, s0]
    generalize f = f
    monoidal
  obtain ⟨L, hL⟩ : ∃ L : (rightAct K z).obj (V.box.pure v (w ⊗ (zᘁ : A.carrier))) ≅
      V.box.pure v ((w ⊗ (zᘁ : A.carrier)) ⊗ z), L = rightActPure K z v _ := ⟨_, rfl⟩
  refine ⟨V.box.pure v (w ⊗ (zᘁ : A.carrier)), V.box.pureHom (𝟙 v) c0 ≫ L.inv,
    (K.μ v _).inv ≫ s0, ?_⟩
  rw [show (rightSquare K z).hom.app (V.box.pure v (w ⊗ (zᘁ : A.carrier))) = _ from
    congrArg Iso.hom (rightSquare_app K z v _), ← hL]
  change K.m.functor.map (V.box.pureHom (𝟙 v) c0 ≫ L.inv) ≫
    (K.m.functor.map L.hom ≫ (K.μ v _).inv ≫ (α_ _ _ _).inv ≫ (K.μ _ z).hom ≫
      K.mulMap (K.μ v (w ⊗ (zᘁ : A.carrier))).hom (𝟙 z)) ≫
    K.mulMap ((K.μ v _).inv ≫ s0) (𝟙 z) = r
  erw [Functor.map_comp, Category.assoc]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc K.m.functor L.inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [K.mulMap_eq, tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
    comp_whiskerRight, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hs]
  simp [r0]

end ModularObjectOfCategory

end BordismPresentation
