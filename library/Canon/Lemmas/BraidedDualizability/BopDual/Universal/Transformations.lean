/-
Balanced transformations out of a chain are their values on the first slot.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Universal.Slots

/-!
# Uniqueness and existence of transformations out of a chain

For cocontinuous balanced functors `G` and `G'` out of a chain (`ChainSlots`), a balanced
transformation is determined by its values at `(V (a, d₀), e)` (`ChainSlots.hom_ext`), and
every natural family of morphisms there extends to one (`ChainSlots.exists_hom`).
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor TensDual

open scoped MonoidalLeftAction MonoidalRightAction

universe u v₀ u₀ v₁ u₁ v₂ u₂

variable {k : Type u} [Field k]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {X : Type u₀} [Category.{v₀} X] {A : Type u₁} [Category.{v₁} A]
  {D : Type u₂} [Category.{v₂} D]
  {σ : ActionSection W N} {U : X ⥤ W} {V : A × D ⥤ M}

namespace ChainSlots

variable (S : ChainSlots σ U V) (G : TensorCat.BalancedFunctor k W M N L)

/-- The value at `(V (a, d), e)` is, through the two balancings, the one at the first slot of
the product of `a` and `d`. -/
def reduceIso (a : A) (d : D) :
    (G.functor.obj (V.obj (a, d))).obj σ.e ≅
      (G.functor.obj (V.obj (S.mult.obj (a, d), S.d₀))).obj σ.e :=
  (G.functor.mapIso (S.split a d)).app σ.e ≪≫ G.balancing _ _ _ ≪≫
    (G.functor.obj _).mapIso (σ.iso _).symm ≪≫ (G.balancing _ _ _).symm ≪≫
      (G.functor.mapIso (S.slideIso a d)).app σ.e

omit [Preadditive W] [Linear k W] in
/-- The reduction to the first slot is natural. -/
theorem reduceIso_naturality {a a' : A} {d d' : D} (f : a ⟶ a') (g : d ⟶ d') :
    (G.functor.map (V.map (Prod.mkHom f g))).app σ.e ≫ (S.reduceIso G a' d').hom =
      (S.reduceIso G a d).hom ≫
        (G.functor.map (S.fstMap (S.mult.map (Prod.mkHom f g)))).app σ.e := by
  have h₁ := G.balancing_naturality (V.map (Prod.mkHom f (𝟙 S.d₀))) (S.j.map g) (𝟙 σ.e)
  have h₂ := G.balancing_naturality (V.map (Prod.mkHom f (𝟙 S.d₀)))
    (σ.ι.map (S.j.map g ⊵ₗ σ.e)) (𝟙 σ.e)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalLeftAction.actionHom_id] at h₁ h₂
  have h₁' := reassoc_of% h₁
  have h₃ : (G.functor.map (V.map (Prod.mkHom f (𝟙 S.d₀)))).app (S.j.obj d ⊙ₗ σ.e) ≫
      (G.functor.obj _).map (S.j.map g ⊵ₗ σ.e) ≫ (G.functor.obj _).map (σ.iso _).inv =
        (G.functor.obj _).map (σ.iso _).inv ≫
          (G.functor.map (V.map (Prod.mkHom f (𝟙 S.d₀)))).app
              (σ.ι.obj (S.j.obj d ⊙ₗ σ.e) ⊙ₗ σ.e) ≫
            (G.functor.obj _).map (σ.ι.map (S.j.map g ⊵ₗ σ.e) ⊵ₗ σ.e) := by
    have key : (S.j.map g ⊵ₗ σ.e) ≫ (σ.iso _).inv =
        (σ.iso _).inv ≫ (σ.ι.map (S.j.map g ⊵ₗ σ.e) ⊵ₗ σ.e) := by
      rw [Iso.eq_inv_comp, ← reassoc_of% σ.iso_naturality, Iso.hom_inv_id, Category.comp_id]
    rw [← NatTrans.naturality_assoc, ← NatTrans.naturality, ← Functor.map_comp_assoc, key,
      Functor.map_comp_assoc, NatTrans.naturality]
  simp only [reduceIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, S.split_naturality f g]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [h₁', reassoc_of% h₃]
  have h₅ : (G.functor.map (V.map (Prod.mkHom f (𝟙 S.d₀)))).app
        (σ.ι.obj (S.j.obj d ⊙ₗ σ.e) ⊙ₗ σ.e) ≫
      (G.functor.obj _).map (σ.ι.map (S.j.map g ⊵ₗ σ.e) ⊵ₗ σ.e) ≫ (G.balancing _ _ _).inv =
        (G.balancing _ _ _).inv ≫
          (G.functor.map (V.map (Prod.mkHom f (𝟙 S.d₀)) ⊙ᵣₘ
            σ.ι.map (S.j.map g ⊵ₗ σ.e))).app σ.e := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h₅]
  simp only [← NatTrans.comp_app, ← Functor.map_comp, S.slideIso_naturality f g]

omit [Preadditive W] [Linear k W] in
/-- At the neutral slot the reduction is the unit law of the product. -/
theorem reduceIso_d₀ (a : A) :
    (S.reduceIso G a S.d₀).hom =
      (G.functor.map (S.fstMap (S.multUnit a).inv)).app σ.e := by
  have h := PrTensorLemmas.balancing_hom_naturality_middle G (V.obj (a, S.d₀)) S.unitSlot.hom σ.e
  rw [S.unitSlot_hom] at h
  simp only [reduceIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc]
  simp only [← NatTrans.comp_app, ← Functor.map_comp, S.split_slideIso]

variable [IsLocallyPresentable.{u} L] {G} {G' : TensorCat.BalancedFunctor k W M N L}

omit [Preadditive W] [Linear k W] in
/-- Balanced transformations of cocontinuous balanced functors out of a chain agree as soon as
they agree at the first slot. -/
theorem hom_ext (hV : IsCocontDense k V) (hG : IsCocontinuousBilinear k G.functor)
    (hG' : IsCocontinuousBilinear k G'.functor) {η η' : TensorCat.BalancedFunctor.Hom G G'}
    (h : ∀ a, (η.natTrans.app (V.obj (a, S.d₀))).app σ.e =
      (η'.natTrans.app (V.obj (a, S.d₀))).app σ.e) : η = η' := by
  have hmap : ∀ (m : M) {n n' : N} (i : n ≅ n'),
      (η.natTrans.app m).app n = (η'.natTrans.app m).app n →
        (η.natTrans.app m).app n' = (η'.natTrans.app m).app n' := by
    intro m n n' i hn
    rw [← cancel_epi ((G.functor.obj m).map i.hom), NatTrans.naturality, NatTrans.naturality, hn]
  have hmap' : ∀ {m m' : M} (i : m ≅ m') (n : N),
      (η.natTrans.app m).app n = (η'.natTrans.app m).app n →
        (η.natTrans.app m').app n = (η'.natTrans.app m').app n := by
    intro m m' i n hn
    rw [← cancel_epi ((G.functor.map i.hom).app n), ← NatTrans.comp_app, ← NatTrans.comp_app,
      η.natTrans.naturality, η'.natTrans.naturality, NatTrans.comp_app, NatTrans.comp_app, hn]
  have hbal : ∀ (m : M) (w : W), (η.natTrans.app (m ⊙ᵣ w)).app σ.e =
      (η'.natTrans.app (m ⊙ᵣ w)).app σ.e ↔
        (η.natTrans.app m).app (w ⊙ₗ σ.e) = (η'.natTrans.app m).app (w ⊙ₗ σ.e) := by
    intro m w
    rw [← cancel_epi (G.balancing m w σ.e).hom, η.comm, η'.comm, cancel_mono]
  have he : ((flipFunctor M N L).map η.natTrans).app σ.e =
      ((flipFunctor M N L).map η'.natTrans).app σ.e := by
    refine (hV L _ _ (hG.2 σ.e) (hG'.2 σ.e)).1 ?_
    ext ⟨a, d⟩
    refine hmap' (S.split a d).symm σ.e ((hbal _ _).2 (hmap _ (σ.iso _) ((hbal _ _).1 ?_)))
    exact hmap' (S.slideIso a d).symm σ.e (h _)
  ext m n
  exact hmap m (σ.iso n) ((hbal _ _).1 (congrArg (fun t => t.app (m ⊙ᵣ σ.ι.obj n)) he))

/-- Natural morphisms at the first slot are the values of a balanced transformation of
cocontinuous balanced functors out of a chain. -/
theorem exists_hom (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hG : IsCocontinuousBilinear k G.functor) (hG' : IsCocontinuousBilinear k G'.functor)
    (ψ : ∀ a, (G.functor.obj (V.obj (a, S.d₀))).obj σ.e ⟶
      (G'.functor.obj (V.obj (a, S.d₀))).obj σ.e)
    (hψ : ∀ {a a' : A} (f : a ⟶ a'), (G.functor.map (S.fstMap f)).app σ.e ≫ ψ a' =
      ψ a ≫ (G'.functor.map (S.fstMap f)).app σ.e) :
    ∃ η : TensorCat.BalancedFunctor.Hom G G',
      ∀ a, (η.natTrans.app (V.obj (a, S.d₀))).app σ.e = ψ a := by
  let τ : V ⋙ G.functor.flip.obj σ.e ⟶ V ⋙ G'.functor.flip.obj σ.e :=
    { app := fun p => (S.reduceIso G p.1 p.2).hom ≫ ψ (S.mult.obj p) ≫
        (S.reduceIso G' p.1 p.2).inv
      naturality := fun {p p'} f => by
        obtain ⟨a, d⟩ := p
        obtain ⟨a', d'⟩ := p'
        obtain ⟨f, g⟩ := f
        change (G.functor.map (V.map (Prod.mkHom f g))).app σ.e ≫ _ =
          _ ≫ (G'.functor.map (V.map (Prod.mkHom f g))).app σ.e
        simp only [Category.assoc]
        rw [reassoc_of% (S.reduceIso_naturality G f g), reassoc_of% (hψ (S.mult.map _))]
        congr 2
        rw [← cancel_mono (S.reduceIso G' a' d').hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          S.reduceIso_naturality G' f g, Iso.inv_hom_id_assoc] }
  obtain ⟨θ, hθ⟩ := (hV L _ _ (hG.2 σ.e) (hG'.2 σ.e)).2 τ
  have hθV : ∀ a d, θ.app (V.obj (a, d)) = (S.reduceIso G a d).hom ≫
      ψ (S.mult.obj (a, d)) ≫ (S.reduceIso G' a d).inv :=
    fun a d => congrArg (fun t => t.app (a, d)) hθ
  have hθ₀ : ∀ a, θ.app (V.obj (a, S.d₀)) = ψ a := by
    intro a
    rw [hθV, S.reduceIso_d₀, ← Category.assoc, Iso.comp_inv_eq, S.reduceIso_d₀, hψ]
  -- the middle slots next to the first slot
  have c₀ : ∀ a d, σ.IsCompatibleAt θ (V.obj (a, S.d₀)) (S.j.obj d) := by
    intro a d
    have n₁ := θ.naturality (S.split a d).hom
    have n₂ := θ.naturality (S.slideIso a d).hom
    dsimp only [Functor.flip_obj_obj, Functor.flip_obj_map] at n₁ n₂
    rw [hθ₀] at n₂
    unfold ActionSection.IsCompatibleAt
    rw [← cancel_epi ((G.functor.map (S.split a d).hom).app σ.e), reassoc_of% n₁, hθV,
      ← cancel_mono ((G'.functor.obj _).map (σ.iso (S.j.obj d ⊙ₗ σ.e)).inv ≫
        (G'.balancing _ _ _).inv ≫ (G'.functor.map (S.slideIso a d).hom).app σ.e)]
    simp only [ActionSection.extendApp, reduceIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      Iso.map_inv_hom_id_app, Iso.map_inv_hom_id_app_assoc, Iso.inv_hom_id, Category.comp_id,
      ← n₂]
  -- the middle slots everywhere
  have c₁ : ∀ m d, σ.IsCompatibleAt θ m (S.j.obj d) := by
    intro m d
    let F : M ⥤ L :=
      (MonoidalRightAction.curriedAction W M).obj (S.j.obj d) ⋙ G.functor.flip.obj σ.e
    let F' : M ⥤ L := G'.functor.flip.obj (S.j.obj d ⊙ₗ σ.e)
    have nα : ∀ {m m' : M} (f : m ⟶ m'), (G.functor.map (f ⊵ᵣ S.j.obj d)).app σ.e ≫
        (G.balancing m' (S.j.obj d) σ.e).hom ≫ σ.extendApp θ m' (S.j.obj d ⊙ₗ σ.e) =
          ((G.balancing m (S.j.obj d) σ.e).hom ≫ σ.extendApp θ m (S.j.obj d ⊙ₗ σ.e)) ≫
            (G'.functor.map f).app (S.j.obj d ⊙ₗ σ.e) := fun {m m'} f => by
      rw [reassoc_of% (PrTensorLemmas.balancing_hom_naturality_left G f (S.j.obj d) σ.e),
        σ.extendApp_naturality_left θ f, Category.assoc]
    have nβ : ∀ {m m' : M} (f : m ⟶ m'), (G.functor.map (f ⊵ᵣ S.j.obj d)).app σ.e ≫
        θ.app (m' ⊙ᵣ S.j.obj d) ≫ (G'.balancing m' (S.j.obj d) σ.e).hom =
          (θ.app (m ⊙ᵣ S.j.obj d) ≫ (G'.balancing m (S.j.obj d) σ.e).hom) ≫
            (G'.functor.map f).app (S.j.obj d ⊙ₗ σ.e) := fun {m m'} f => by
      have e := θ.naturality (f ⊵ᵣ S.j.obj d)
      dsimp only [Functor.flip_obj_obj, Functor.flip_obj_map] at e
      rw [reassoc_of% e, PrTensorLemmas.balancing_hom_naturality_left G' f (S.j.obj d) σ.e,
        Category.assoc]
    let α : F ⟶ F' :=
      { app := fun m => (G.balancing m (S.j.obj d) σ.e).hom ≫
          σ.extendApp θ m (S.j.obj d ⊙ₗ σ.e)
        naturality := fun _ _ f => nα f }
    let β : F ⟶ F' :=
      { app := fun m => θ.app (m ⊙ᵣ S.j.obj d) ≫ (G'.balancing m (S.j.obj d) σ.e).hom
        naturality := fun _ _ f => nβ f }
    suffices hαβ : α = β from congrArg (fun t : F ⟶ F' => t.app m) hαβ
    refine (hV L _ _ ((hM.1 _).comp k (hG.2 _)) (hG'.2 _)).1 ?_
    ext ⟨a, d'⟩
    suffices hc : σ.IsCompatibleAt θ (V.obj (a, d')) (S.j.obj d) from hc
    obtain ⟨d'', ⟨i⟩⟩ := S.tensor_j d' d
    obtain ⟨n, d₃, ⟨i'⟩, hn⟩ := S.swap d' d
    obtain ⟨a', ⟨i''⟩⟩ := hn a
    obtain ⟨n₃, ⟨i₃⟩⟩ := S.tensor_ι n (S.j.obj d₃ ⊙ₗ σ.e)
    refine (ActionSection.IsCompatibleAt.of_tensor ((c₀ a d'').of_iso i.symm) ?_).of_iso_left
      (S.split a d').symm
    refine ActionSection.isBalancedAt_of_isCompatibleAt
      ((ActionSection.IsCompatibleAt.tensor ((c₀ a' d₃).of_iso_left i''.symm) ?_).of_iso i'.symm)
    exact ActionSection.isBalancedAt_of_isCompatibleAt
      ((ActionSection.isCompatibleAt_ι _ n₃).of_iso i₃.symm)
  -- every place
  have hbal : ∀ m w n, σ.IsBalancedAt θ m w n := by
    intro m w n
    let F : W ⥤ L :=
      (MonoidalRightAction.curriedAction W M).flip.obj m ⋙ G.functor.flip.obj n
    let F' : W ⥤ L := (MonoidalLeftAction.curriedAction W N).flip.obj n ⋙ G'.functor.obj m
    have nα : ∀ {w w' : W} (g : w ⟶ w'), (G.functor.map (m ⊴ᵣ g)).app n ≫
        (G.balancing m w' n).hom ≫ σ.extendApp θ m (w' ⊙ₗ n) =
          ((G.balancing m w n).hom ≫ σ.extendApp θ m (w ⊙ₗ n)) ≫
            (G'.functor.obj m).map (g ⊵ₗ n) := fun {w w'} g => by
      rw [reassoc_of% (PrTensorLemmas.balancing_hom_naturality_middle G m g n),
        σ.extendApp_naturality_right θ m, Category.assoc]
    have nβ : ∀ {w w' : W} (g : w ⟶ w'), (G.functor.map (m ⊴ᵣ g)).app n ≫
        σ.extendApp θ (m ⊙ᵣ w') n ≫ (G'.balancing m w' n).hom =
          (σ.extendApp θ (m ⊙ᵣ w) n ≫ (G'.balancing m w n).hom) ≫
            (G'.functor.obj m).map (g ⊵ₗ n) := fun {w w'} g => by
      rw [reassoc_of% (σ.extendApp_naturality_left θ (m ⊴ᵣ g) n),
        PrTensorLemmas.balancing_hom_naturality_middle G' m g n, Category.assoc]
    let α : F ⟶ F' :=
      { app := fun w => (G.balancing m w n).hom ≫ σ.extendApp θ m (w ⊙ₗ n)
        naturality := fun _ _ g => nα g }
    let β : F ⟶ F' :=
      { app := fun w => σ.extendApp θ (m ⊙ᵣ w) n ≫ (G'.balancing m w n).hom
        naturality := fun _ _ g => nβ g }
    suffices hαβ : α = β from congrArg (fun t : F ⟶ F' => t.app w) hαβ
    refine (hU L _ _ ((hM.2 m).comp k (hG.2 n)) ((hN.2 n).comp k (hG'.1 m))).1 ?_
    ext x
    suffices hc : σ.IsBalancedAt θ m (U.obj x) n from hc
    obtain ⟨n', d, ⟨i⟩⟩ := S.decompose x n
    obtain ⟨n₃, ⟨i₃⟩⟩ := S.tensor_ι n' (S.j.obj d ⊙ₗ σ.e)
    refine ActionSection.isBalancedAt_of_isCompatibleAt
      ((ActionSection.IsCompatibleAt.tensor (c₁ _ d) ?_).of_iso i.symm)
    exact ActionSection.isBalancedAt_of_isCompatibleAt
      ((ActionSection.isCompatibleAt_ι _ n₃).of_iso i₃.symm)
  refine ⟨⟨σ.extend θ, hbal⟩, fun a => ?_⟩
  change σ.extendApp θ (V.obj (a, S.d₀)) σ.e = ψ a
  rw [← hθ₀]
  have hc : σ.IsCompatibleAt θ (V.obj (a, S.d₀)) (𝟙_ W) :=
    (((ActionSection.isCompatibleAt_ι (V.obj (a, S.d₀)) S.n₀).of_iso
        (ρ_ (σ.ι.obj S.n₀)).symm).of_tensor
      (hbal (V.obj (a, S.d₀)) (σ.ι.obj S.n₀) (𝟙_ W ⊙ₗ σ.e))).of_iso_left
      (S.split a S.d₀ ≪≫ rightActIso (V.obj (a, S.d₀)) S.unitIso).symm
  have hn := θ.naturality (ρᵣ[W] (V.obj (a, S.d₀))).hom
  dsimp only [Functor.flip_obj_obj, Functor.flip_obj_map] at hn
  unfold ActionSection.IsCompatibleAt at hc
  have hl := σ.extendApp_naturality_right θ (V.obj (a, S.d₀)) (λₗ[W] σ.e).hom
  rw [← cancel_epi ((G.functor.map (ρᵣ[W] (V.obj (a, S.d₀))).hom).app σ.e), hn, ← G.triangle,
    Category.assoc, hl, reassoc_of% hc, G'.triangle]

end ChainSlots

end BraidedDualizability.BrDual
