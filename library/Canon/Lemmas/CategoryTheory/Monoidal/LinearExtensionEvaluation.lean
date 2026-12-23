import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtensionTransfer

/-!
# Evaluating an extended evaluation

Linear lifts of an evaluation, in the sense of `CategoryTheory.exists_linear_lifts`, are carried
by a braided functor, in the application evaluation at the right adjoint's value at the unit,
to the data of a dual: a transformation of such functors, in the application transport along a
morphism of objects, supplies the coevaluation, and the adjunct of an invertible projection map
tells which morphism to take.

## Main results

* `CategoryTheory.exists_exactPairing_of_linear_lifts`: the dual.
* `CategoryTheory.exists_isIso_map_comp`: the morphism from an invertible projection.
* `CategoryTheory.exists_isIso_eval_of_extension`: the coevaluation below restriction.
* `CategoryTheory.evaluation_fixed`: evaluations pulled back along a fixed functor are fixed.
-/

universe v v' u u'

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] {A : Type u'} [Category.{v'} A]
  [MonoidalCategory A]

/-- An evaluation pulled back along `Q` is fixed by a functor that fixes `Q`. -/
theorem evaluation_fixed (Q : W ⥤ A) [Q.Monoidal] (S : A ⥤ A) [S.Monoidal] (κ : Q ⋙ S ⟶ Q)
    [NatTrans.IsMonoidal κ] {x y z : W} (f : x ⊗ y ⟶ z) {x' y' z' : A} (qx : x' ≅ Q.obj x)
    (qy : y' ≅ Q.obj y) (qz : Q.obj z ≅ z') :
    μ S x' y' ≫ S.map ((qx.hom ⊗ₘ qy.hom) ≫ μ Q x y ≫ Q.map f ≫ qz.hom) ≫
        (S.map qz.inv ≫ κ.app z ≫ qz.hom) =
      ((S.map qx.hom ≫ κ.app x ≫ qx.inv) ⊗ₘ (S.map qy.hom ≫ κ.app y ≫ qy.inv)) ≫
        (qx.hom ⊗ₘ qy.hom) ≫ μ Q x y ≫ Q.map f ≫ qz.hom := by
  have hκ := NatTrans.IsMonoidal.tensor (τ := κ) x y
  simp only [Functor.comp_obj, comp_μ, Category.assoc] at hκ
  have hn := κ.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  rw [← S.map_comp_assoc qz.hom, qz.hom_inv_id, S.map_id, Category.id_comp, reassoc_of% hn,
    ← Functor.LaxMonoidal.μ_natural_assoc, reassoc_of% hκ]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [SymmetricCategory W] [SymmetricCategory A]

/-- A braided functor commutes with the exchange of the first two of three factors. -/
theorem map_exchange (E : W ⥤ A) [E.Braided] (X Y Z : W) :
    μ E X (Y ⊗ Z) ≫ E.map ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) =
      E.obj X ◁ δ E Y Z ≫ (α_ _ _ _).inv ≫ (β_ (E.obj X) (E.obj Y)).hom ▷ E.obj Z ≫
        (α_ _ _ _).hom ≫ E.obj Y ◁ μ E X Z ≫ μ E Y (X ⊗ Z) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Functor.map_braiding, Functor.Monoidal.map_associator]
  simp only [Category.assoc, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- Evaluated linear lifts with a coevaluation give a dual. -/
theorem exists_exactPairing_of_linear_lifts [IsIdempotentComplete A] (T : W ⥤ W) [T.Monoidal]
    (E : W ⥤ A) [E.Braided] (Ep : W ⥤ A) [Ep.Monoidal] (θ : Ep ⟶ T ⋙ E) [NatTrans.IsMonoidal θ]
    {aW H M : W} (ct : T.obj aW ≅ aW) (L : aW ⊗ H ⟶ M) (l : T.obj H ⟶ aW ⊗ H)
    (ψ : T.obj M ⟶ aW ⊗ M)
    (hl : aW ◁ l ≫ (α_ aW aW H).inv ≫ (β_ aW aW).hom ▷ H ≫ (α_ aW aW H).hom ≫ aW ◁ L =
      ct.inv ▷ T.obj H ≫ μ T aW H ≫ T.map L ≫ ψ)
    {a : A} (κ : E.obj aW ≅ a) (κp : Ep.obj aW ≅ a)
    (hκ : θ.app aW ≫ E.map ct.hom ≫ κ.hom = κp.hom)
    (ε : E.obj M ⟶ 𝟙_ A) (e : 𝟙_ A ⟶ Ep.obj H)
    (h₁ : IsIso (a ◁ e ≫ κp.inv ▷ Ep.obj H ≫ μ Ep aW H ≫ Ep.map L))
    (h₂ : IsIso (θ.app M ≫ E.map ψ ≫ δ E aW M ≫ (κ.hom ⊗ₘ ε))) :
    ∃ b : A, Nonempty (ExactPairing a b) := by
  let Lq : a ⊗ E.obj (T.obj H) ⟶ E.obj (T.obj M) :=
    (κ.inv ≫ E.map ct.inv) ▷ E.obj (T.obj H) ≫ μ E (T.obj aW) (T.obj H) ≫
      E.map (μ T aW H ≫ T.map L)
  let Ld : a ⊗ E.obj H ⟶ E.obj M := κ.inv ▷ E.obj H ≫ μ E aW H ≫ E.map L
  let l' : E.obj (T.obj H) ⟶ a ⊗ E.obj H := E.map l ≫ δ E aW H ≫ κ.hom ▷ E.obj H
  let ψ' : E.obj (T.obj M) ⟶ a ⊗ E.obj M := E.map ψ ≫ δ E aW M ≫ κ.hom ▷ E.obj M
  let Lp : a ⊗ Ep.obj H ⟶ Ep.obj M := κp.inv ▷ Ep.obj H ≫ μ Ep aW H ≫ Ep.map L
  have nat : a ◁ θ.app H ≫ Lq = Lp ≫ θ.app M := by
    have hθ := NatTrans.IsMonoidal.tensor (τ := θ) aW H
    simp only [Functor.comp_obj, comp_μ] at hθ
    have hn := θ.naturality L
    simp only [Functor.comp_obj, Functor.comp_map] at hn
    have hκ' : κp.inv ≫ θ.app aW = κ.inv ≫ E.map ct.inv := by
      rw [← cancel_mono (E.map ct.hom ≫ κ.hom), Category.assoc, hκ, Iso.inv_hom_id,
        Category.assoc, ← E.map_comp_assoc, Iso.inv_hom_id, E.map_id, Category.id_comp,
        Iso.inv_hom_id]
    simp only [Lp, Lq, Functor.map_comp, Category.assoc]
    rw [hn, reassoc_of% hθ, ← tensorHom_id κp.inv, tensorHom_comp_tensorHom_assoc, hκ',
      Category.id_comp, tensorHom_def', Category.assoc]
  have hE : E.obj aW ◁ (E.map l ≫ δ E aW H) ≫ (α_ _ _ _).inv ≫
      (β_ (E.obj aW) (E.obj aW)).hom ▷ E.obj H ≫ (α_ _ _ _).hom ≫
        E.obj aW ◁ (μ E aW H ≫ E.map L) =
      μ E aW (T.obj H) ≫ E.map (ct.inv ▷ T.obj H ≫ μ T aW H ≫ T.map L ≫ ψ) ≫ δ E aW M := by
    have h := congrArg (fun f => μ E aW (T.obj H) ≫ E.map f ≫ δ E aW M) hl
    rw [← h, E.map_comp (aW ◁ l), ← Category.assoc (α_ aW aW H).inv,
      ← Category.assoc ((α_ aW aW H).inv ≫ _), Category.assoc (α_ aW aW H).inv, E.map_comp,
      Category.assoc, Category.assoc, ← reassoc_of% μ_natural_right E aW l,
      reassoc_of% map_exchange E aW aW H, ← reassoc_of% μ_natural_right E aW L,
      Functor.Monoidal.μ_δ, Category.comp_id]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have lin : a ◁ l' ≫ (α_ a a (E.obj H)).inv ≫ (β_ a a).hom ▷ E.obj H ≫ (α_ a a (E.obj H)).hom ≫
      a ◁ Ld = Lq ≫ ψ' := by
    rw [← cancel_epi (κ.hom ▷ E.obj (T.obj H))]
    have hr : κ.hom ▷ E.obj (T.obj H) ≫ Lq ≫ ψ' =
        μ E aW (T.obj H) ≫ E.map (ct.inv ▷ T.obj H ≫ μ T aW H ≫ T.map L ≫ ψ) ≫ δ E aW M ≫
          κ.hom ▷ E.obj M := by
      simp only [Lq, ψ', comp_whiskerRight, Functor.map_comp, Category.assoc,
        hom_inv_whiskerRight_assoc]
      rw [reassoc_of% μ_natural_left E ct.inv (T.obj H)]
    rw [hr, ← reassoc_of% hE]
    have hconj : E.obj aW ◁ κ.hom ▷ E.obj H ≫ κ.hom ▷ (a ⊗ E.obj H) ≫
        (α_ a a (E.obj H)).inv ≫ (β_ a a).hom ▷ E.obj H ≫ (α_ a a (E.obj H)).hom =
      (α_ _ _ _).inv ≫ (β_ (E.obj aW) (E.obj aW)).hom ▷ E.obj H ≫ (α_ _ _ _).hom ≫
        E.obj aW ◁ κ.hom ▷ E.obj H ≫ κ.hom ▷ (a ⊗ E.obj H) := by
      rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id κ.hom (a ⊗ E.obj H),
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
        associator_inv_naturality_assoc, ← tensorHom_id (β_ a a).hom,
        tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, ← associator_naturality,
        ← tensorHom_id (β_ (E.obj aW) (E.obj aW)).hom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id]
    simp only [l', Ld, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [reassoc_of% hconj]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← whisker_exchange_assoc, ← whisker_exchange]
  have := isIso_leftTriangle_of_linear (a := a) ε Lp Lq Ld l' (θ.app H) (θ.app M) ψ' e nat lin
    (by
      have := h₁
      have := h₂
      have he : a ◁ e ≫ Lp ≫ θ.app M ≫ ψ' ≫ a ◁ ε =
          (a ◁ e ≫ Lp) ≫ (θ.app M ≫ E.map ψ ≫ δ E aW M ≫ (κ.hom ⊗ₘ ε)) := by
        simp only [ψ', Category.assoc, tensorHom_def κ.hom ε]
      rw [he]
      infer_instance)
  exact exists_exactPairing_of_isIso_leftTriangle (e ≫ θ.app H ≫ l') ((β_ _ a).hom ≫ Ld ≫ ε)

/-- An invertible projection gives a morphism whose image followed by the projected counit is
invertible. -/
theorem exists_isIso_map_comp (F : W ⥤ A) [F.Braided] {d x₀ r : W} {u v : A}
    (c : F.obj d ⟶ u) (c' : F.obj r ⟶ v)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r => F.map z ≫ c')
    (k : v ≅ u ⊗ F.obj x₀) (p : d ⊗ x₀ ≅ r)
    (hp : F.map p.hom ≫ c' ≫ k.hom = δ F d x₀ ≫ c ▷ F.obj x₀)
    {a : A} (κ : F.obj x₀ ≅ a) (i : u ≅ 𝟙_ A) {q : W} (j : F.obj q ≅ a ⊗ 𝟙_ A) :
    ∃ z : q ⟶ x₀ ⊗ d, IsIso (F.map z ≫ δ F x₀ d ≫ (κ.hom ⊗ₘ (c ≫ i.hom))) := by
  let I : v ≅ a ⊗ 𝟙_ A := k ≪≫ (i ⊗ᵢ κ) ≪≫ β_ _ _
  obtain ⟨z₀, hz₀ : F.map z₀ ≫ c' = j.hom ≫ I.inv⟩ := (hc' q).2 (j.hom ≫ I.inv)
  refine ⟨z₀ ≫ p.inv ≫ (β_ d x₀).hom, ?_⟩
  have h : F.map p.inv ≫ F.map (β_ d x₀).hom ≫ δ F x₀ d ≫ (κ.hom ⊗ₘ (c ≫ i.hom)) =
      c' ≫ I.hom := by
    rw [← cancel_epi (F.map p.hom), ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp]
    simp only [I, Iso.trans_hom, tensorIso_hom, reassoc_of% hp]
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      ← BraidedCategory.braiding_naturality, ← tensorHom_id c, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [h, reassoc_of% hz₀, Iso.inv_hom_id, Category.comp_id]
  infer_instance

omit [SymmetricCategory W] in
/-- The coevaluation of an extended evaluation, evaluated below restriction. -/
theorem exists_isIso_eval_of_extension {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [SymmetricCategory K] (Pre : W ⥤ K) [Pre.Monoidal] (E : K ⥤ A) [E.Braided] (Ep : W ⥤ A)
    [Ep.Monoidal] (η : Pre ⋙ E ⟶ Ep) [IsIso η] [NatTrans.IsMonoidal η] {aW H M : W}
    {a' N G M₁ : K} (c : Pre.obj aW ≅ a') (φH : Pre.obj H ≅ N ⊗ G) (φM : Pre.obj M ≅ N ⊗ M₁)
    (ev : a' ⊗ G ⟶ M₁) (L : aW ⊗ H ⟶ M)
    (hL : μ Pre aW H ≫ Pre.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ a' N G).inv ≫
      (β_ a' N).hom ▷ G ≫ (α_ N a' G).hom ≫ N ◁ ev)
    {a : A} (κ : E.obj a' ≅ a) (κp : Ep.obj aW ≅ a)
    (hκ : η.app aW ≫ κp.hom = E.map c.hom ≫ κ.hom)
    (i : 𝟙_ A ≅ E.obj N) (e : 𝟙_ A ⟶ E.obj G)
    (he : IsIso (a ◁ e ≫ κ.inv ▷ E.obj G ≫ μ E a' G ≫ E.map ev)) :
    ∃ e' : 𝟙_ A ⟶ Ep.obj H, IsIso (a ◁ e' ≫ κp.inv ▷ Ep.obj H ≫ μ Ep aW H ≫ Ep.map L) := by
  let ηi := asIso η
  let φH' : Ep.obj H ≅ E.obj N ⊗ E.obj G :=
    (ηi.app H).symm ≪≫ E.mapIso φH ≪≫ (Functor.Monoidal.μIso E N G).symm
  let φM' : Ep.obj M ≅ E.obj N ⊗ E.obj M₁ :=
    (ηi.app M).symm ≪≫ E.mapIso φM ≪≫ (Functor.Monoidal.μIso E N M₁).symm
  refine ⟨_, isIso_of_extension φH' φM' (κ.inv ▷ E.obj G ≫ μ E a' G ≫ E.map ev) i e _ ?_
    (by simpa only [Category.assoc] using he)⟩
  have hη := NatTrans.IsMonoidal.tensor (τ := η) aW H
  simp only [Functor.comp_obj, comp_μ, Category.assoc] at hη
  have hn := η.naturality L
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  have hs : μ Ep aW H ≫ Ep.map L ≫ (ηi.app M).inv =
      ((ηi.app aW).inv ⊗ₘ (ηi.app H).inv) ≫ μ E (Pre.obj aW) (Pre.obj H) ≫
        E.map (μ Pre aW H ≫ Pre.map L) := by
    rw [← cancel_epi ((ηi.app aW).hom ⊗ₘ (ηi.app H).hom), tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
      ← cancel_mono (ηi.app M).hom]
    simp only [ηi, Iso.app_hom, asIso_hom, Category.assoc, Functor.map_comp]
    rw [hn, reassoc_of% hη]
    simp
  have hc : κp.inv ≫ (ηi.app aW).inv ≫ E.map c.hom = κ.inv := by
    rw [← cancel_mono κ.hom, Category.assoc, Category.assoc, ← hκ, ← Category.assoc _ _ κp.hom]
    simp [ηi]
  have hE := congrArg E.map hL
  simp only [Functor.map_comp] at hE
  simp only [φH', φM', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Functor.Monoidal.μIso_inv]
  rw [reassoc_of% hs]
  have hx := map_exchange E a' N G
  simp only [Functor.map_comp] at hx
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hE, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    ← tensorHom_id κp.inv, tensorHom_comp_tensorHom_assoc, Category.id_comp, hc,
    reassoc_of% hx, ← reassoc_of% μ_natural_right E N ev,
    Functor.Monoidal.μ_δ, tensorHom_def' κ.inv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, Category.comp_id]

end CategoryTheory
