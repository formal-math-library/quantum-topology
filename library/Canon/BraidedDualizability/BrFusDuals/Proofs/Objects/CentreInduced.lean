import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.CentreTranslation

/-!
# Morphisms of translations come from morphisms of the centre

Let `M` from `C` to `D` be invertible and centred for central functors `R` and `G` of one
category, where every object of `D` is a value of `G`. For objects of the centre of `C` with
trivial double braiding with the values of `R`, a morphism of the translating objects is induced
by exactly one morphism of the centre, and determines it.

* `BraidedDualizability.Objects.Induces`: the morphism of `C` matching a morphism of `D`.
* `BraidedDualizability.Objects.exists_induces`: existence in the centre.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.Objects

open Canon

universe w v u v₁ u₁

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}

variable (T₁) in
/-- An object of the centre acting on a pure tensor, as the translating object acting on its
second factor. -/
noncomputable def Translation.image {W : DrinfeldCenter C.carrier} (t : Translation M W)
    (m : M.carrier) (n : N.carrier) :
    W.1 ⊙ₗ (T₁.toFunctor.obj m).obj n ≅ (T₁.toFunctor.obj m).obj (t.obj ⊙ₗ n) :=
  T₁.leftIso W.1 m n ≪≫ (T₁.toFunctor.mapIso (t.iso m)).app n ≪≫ T₁.balance m t.obj n

/-- The morphism of `C` matches the morphism of the translating objects on pure tensors. -/
def Induces (T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier
      C.carrier)
    {W W' : DrinfeldCenter C.carrier} (t : Translation M W) (t' : Translation M W')
    (g : t.obj ⟶ t'.obj) (f : W.1 ⟶ W'.1) : Prop :=
  ∀ m n, f ⊵ₗ (T₁.toFunctor.obj m).obj n ≫ (t'.image T₁ m n).hom =
    (t.image T₁ m n).hom ≫ (T₁.toFunctor.obj m).map (g ⊵ₗ n)

section

variable {W W' W'' : DrinfeldCenter C.carrier} {t : Translation M W} {t' : Translation M W'}
  {t'' : Translation M W''}

/-- Identities match identities. -/
theorem Induces.id (t : Translation M W) : Induces T₁ t t (𝟙 t.obj) (𝟙 W.1) := fun m n => by
  simp

/-- Composites match composites. -/
theorem Induces.comp {g : t.obj ⟶ t'.obj} {f : W.1 ⟶ W'.1} (h : Induces T₁ t t' g f)
    {g' : t'.obj ⟶ t''.obj} {f' : W'.1 ⟶ W''.1} (h' : Induces T₁ t' t'' g' f') :
    Induces T₁ t t'' (g ≫ g') (f ≫ f') := fun m n => by
  simp only [MonoidalLeftAction.comp_actionHomLeft, Functor.map_comp, Category.assoc, h' m n,
    reassoc_of% h m n]

variable (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
include hT₁

/-- At most one morphism of `C` matches a morphism of `D`. -/
theorem Induces.eq {g : t.obj ⟶ t'.obj} {f f' : W.1 ⟶ W'.1} (h : Induces T₁ t t' g f)
    (h' : Induces T₁ t t' g f') : f = f' := by
  have := C.isLocallyPresentable
  have e := hT₁.hom_ext (C.isCocontinuousLinear_tensorLeft W.1)
    (C.isCocontinuousLinear_tensorLeft W'.1)
    (fun x => f ▷ x) (fun x => f' ▷ x)
    (fun u => whisker_exchange f u) (fun u => whisker_exchange f' u)
    (fun m n => (cancel_mono (t'.image T₁ m n).hom).1 ((h m n).trans (h' m n).symm))
    (𝟙_ C.carrier)
  simpa using e

/-- Matched morphisms add. -/
theorem Induces.add {g g' : t.obj ⟶ t'.obj} {f f' : W.1 ⟶ W'.1} (h : Induces T₁ t t' g f)
    (h' : Induces T₁ t t' g' f') : Induces T₁ t t' (g + g') (f + f') := fun m n => by
  have := (hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).additive
  have := (N.isCocontinuousLinear_left' n).additive
  have e₁ : (g + g') ⊵ₗ n = g ⊵ₗ n + g' ⊵ₗ n :=
    (MonoidalLeftAction.actionRight D.carrier n).map_add
  change (f + f') ▷ _ ≫ _ = _
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, e₁, Functor.map_add,
    Preadditive.comp_add, ← h m n, ← h' m n]
  rfl

/-- Matched morphisms scale. -/
theorem Induces.smul (r : k) {g : t.obj ⟶ t'.obj} {f : W.1 ⟶ W'.1} (h : Induces T₁ t t' g f) :
    Induces T₁ t t' (r • g) (r • f) := fun m n => by
  have := (hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).additive
  have := (hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).linear
  have := (N.isCocontinuousLinear_left' n).additive
  have := (N.isCocontinuousLinear_left' n).linear
  have e₁ : (r • g) ⊵ₗ n = r • g ⊵ₗ n :=
    (MonoidalLeftAction.actionRight D.carrier n).map_smul r g
  change (r • f) ▷ _ ≫ _ = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, e₁, Functor.map_smul,
    Linear.comp_smul, ← h m n]
  rfl

/-- At most one morphism of `D` matches a morphism of `C`. -/
theorem Induces.eq_left (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    {g g' : t.obj ⟶ t'.obj} {f : W.1 ⟶ W'.1} (h : Induces T₁ t t' g f)
    (h' : Induces T₁ t t' g' f) : g = g' := by
  have := D.isLocallyPresentable
  have hn : ∀ n : N.carrier, g ⊵ₗ n = g' ⊵ₗ n := fun n => eq_of_whisker hT₂ hT₁ fun m =>
    (cancel_epi (t.image T₁ m n).hom).1 ((h m n).symm.trans (h' m n))
  have e := hT₂.hom_ext (D.isCocontinuousLinear_tensorLeft t.obj)
    (D.isCocontinuousLinear_tensorLeft t'.obj)
    (fun x => g ▷ x) (fun x => g' ▷ x)
    (fun u => whisker_exchange g u) (fun u => whisker_exchange g' u)
    (fun n m => (cancel_mono (T₂.leftIso t'.obj n m).hom).1
      ((T₂.leftIso_naturality_left g n m).trans
        ((congrArg (fun q => (T₂.leftIso t.obj n m).hom ≫ (T₂.toFunctor.map q).app m)
          (hn n)).trans (T₂.leftIso_naturality_left g' n m).symm)))
    (𝟙_ D.carrier)
  simpa using e

end

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {R : X ⥤ DrinfeldCenter C.carrier} [R.Monoidal]
  {G : X ⥤ DrinfeldCenter D.carrier} [G.Monoidal]

/-- Conjugating a morphism of translating objects gives transformations compatible with the
action of `D`. -/
theorem translation_right_comm (η : CenteredStructure k R G M.carrier)
    {W W' : DrinfeldCenter C.carrier}
    (hW : ∀ b, ((R.obj b).2.β W.1).hom ≫ (W.2.β (R.obj b).1).hom = 𝟙 _)
    (hW' : ∀ b, ((R.obj b).2.β W'.1).hom ≫ (W'.2.β (R.obj b).1).hom = 𝟙 _)
    (hsurj : ∀ y : D.carrier, ∃ b, Nonempty ((G.obj b).1 ≅ y))
    (ψ : ∀ m, W.1 ⊙ₗ m ⟶ W'.1 ⊙ₗ m)
    (hn : ∀ {m m' : M.carrier} (g : m ⟶ m'), W.1 ⊴ₗ g ≫ ψ m' = ψ m ≫ W'.1 ⊴ₗ g)
    (hl : ∀ (c : C.carrier) (m : M.carrier),
      c ⊴ₗ ψ m ≫ (centreCross M W' c m).hom = (centreCross M W c m).hom ≫ ψ (c ⊙ₗ m))
    (m : M.carrier) (y : D.carrier) :
    (BimoduleCategory.middle k W.1 m y).inv ≫ ψ m ⊵ᵣ y =
      ψ (m ⊙ᵣ y) ≫ (BimoduleCategory.middle k W'.1 m y).inv := by
  have key : ∀ b, (BimoduleCategory.middle k W.1 m (G.obj b).1).inv ≫ ψ m ⊵ᵣ (G.obj b).1 =
      ψ (m ⊙ᵣ (G.obj b).1) ≫ (BimoduleCategory.middle k W'.1 m (G.obj b).1).inv := fun b => by
    have hη : ∀ V : DrinfeldCenter C.carrier,
        ((R.obj b).2.β V.1).hom ≫ (V.2.β (R.obj b).1).hom = 𝟙 _ →
        (η.iso b (V.1 ⊙ₗ m)).hom = (centreCross M V (R.obj b).1 m).hom ≫
          V.1 ⊴ₗ (η.iso b m).hom ≫ (BimoduleCategory.middle k V.1 m (G.obj b).1).inv :=
      fun V hV => by
        have e : ((R.obj b).2.β V.1).hom = (V.2.β (R.obj b).1).inv := by
          rw [← cancel_mono (V.2.β (R.obj b).1).hom, hV, Iso.inv_hom_id]
        rw [η.iso_left_action b V.1 m, e]
        simp [centreCross_hom]
    have h := η.naturality_right b (ψ m)
    rw [hη W (hW b), hη W' (hW' b), reassoc_of% hl, Category.assoc, Category.assoc,
      cancel_epi, ← reassoc_of% hn] at h
    exact ((cancel_epi (W.1 ⊴ₗ (η.iso b m).hom)).1 h).symm
  obtain ⟨b, ⟨e⟩⟩ := hsurj y
  rw [← cancel_epi (W.1 ⊴ₗ (m ⊴ᵣ e.hom))]
  have h₁ : W.1 ⊴ₗ (m ⊴ᵣ e.hom) ≫ (BimoduleCategory.middle k W.1 m y).inv =
      (BimoduleCategory.middle k W.1 m (G.obj b).1).inv ≫ (W.1 ⊙ₗ m) ⊴ᵣ e.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (BimoduleCategory.middle_naturality_right W.1 m e.hom).symm
  have h₂ : W'.1 ⊴ₗ (m ⊴ᵣ e.hom) ≫ (BimoduleCategory.middle k W'.1 m y).inv =
      (BimoduleCategory.middle k W'.1 m (G.obj b).1).inv ≫ (W'.1 ⊙ₗ m) ⊴ᵣ e.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (BimoduleCategory.middle_naturality_right W'.1 m e.hom).symm
  rw [reassoc_of% h₁, MonoidalRightAction.action_exchange, reassoc_of% key b, reassoc_of% hn,
    h₂]

/-- A morphism of translating objects is matched by a morphism of the centre. -/
theorem exists_induces (η : CenteredStructure k R G M.carrier)
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    {W W' : DrinfeldCenter C.carrier} (t : Translation M W) (t' : Translation M W')
    (hW : ∀ b, ((R.obj b).2.β W.1).hom ≫ (W.2.β (R.obj b).1).hom = 𝟙 _)
    (hW' : ∀ b, ((R.obj b).2.β W'.1).hom ≫ (W'.2.β (R.obj b).1).hom = 𝟙 _)
    (hsurj : ∀ y : D.carrier, ∃ b, Nonempty ((G.obj b).1 ≅ y)) (g : t.obj ⟶ t'.obj) :
    ∃ f : W ⟶ W', Induces T₁ t t' g f.f := by
  have := C.isLocallyPresentable
  let ψ : ∀ m, W.1 ⊙ₗ m ⟶ W'.1 ⊙ₗ m := fun m => (t.iso m).hom ≫ m ⊴ᵣ g ≫ (t'.iso m).inv
  have hψ : ∀ {m m' : M.carrier} (u : m ⟶ m'), W.1 ⊴ₗ u ≫ ψ m' = ψ m ≫ W'.1 ⊴ₗ u :=
    fun {m m'} u => by
      simp only [ψ, Category.assoc, reassoc_of% t.naturality]
      have h : u ⊵ᵣ t'.obj ≫ (t'.iso m').inv = (t'.iso m).inv ≫ W'.1 ⊴ₗ u := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (t'.naturality u).symm
      rw [← h, MonoidalRightAction.action_exchange_assoc]
  have hl : ∀ (c : C.carrier) (m : M.carrier),
      c ⊴ₗ ψ m ≫ (centreCross M W' c m).hom = (centreCross M W c m).hom ≫ ψ (c ⊙ₗ m) :=
    fun c m => by
      have h' : c ⊴ₗ (t'.iso m).inv ≫ (centreCross M W' c m).hom =
          (BimoduleCategory.middle k c m t'.obj).inv ≫ (t'.iso (c ⊙ₗ m)).inv := by
        rw [← cancel_epi (c ⊴ₗ (t'.iso m).hom), reassoc_of% t'.iso_left_action]
        simp
      have hg : c ⊴ₗ (m ⊴ᵣ g) ≫ (BimoduleCategory.middle k c m t'.obj).inv =
          (BimoduleCategory.middle k c m t.obj).inv ≫ (c ⊙ₗ m) ⊴ᵣ g := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (BimoduleCategory.middle_naturality_right c m g).symm
      simp only [ψ, MonoidalLeftAction.actionHomRight_comp, Category.assoc, h', reassoc_of% hg,
        reassoc_of% t.iso_left_action]
  have hr := translation_right_comm η hW hW' hsurj ψ hψ hl
  let φ : ∀ m n, W.1 ⊙ₗ (T₁.toFunctor.obj m).obj n ⟶ W'.1 ⊙ₗ (T₁.toFunctor.obj m).obj n :=
    fun m n => (T₁.leftIso W.1 m n).hom ≫ (T₁.toFunctor.map (ψ m)).app n ≫
      (T₁.leftIso W'.1 m n).inv
  obtain ⟨α, hα⟩ := hT₁.exists_natTrans (C.isCocontinuousLinear_tensorLeft W.1)
    (C.isCocontinuousLinear_tensorLeft W'.1) φ
    (fun {m m'} u n => by
      refine (cancel_mono (T₁.leftIso W'.1 m' n).hom).1 ?_
      change (W.1 ⊴ₗ (T₁.toFunctor.map u).app n ≫ _) ≫ _ =
        (_ ≫ W'.1 ⊴ₗ (T₁.toFunctor.map u).app n) ≫ _
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T₁.leftIso_naturality_middle W.1 u n, T₁.leftIso_naturality_middle W'.1 u n,
        ← NatTrans.comp_app, ← Functor.map_comp, hψ u, Iso.inv_hom_id_assoc])
    (fun m {n n'} h => by
      refine (cancel_mono (T₁.leftIso W'.1 m n').hom).1 ?_
      change (W.1 ⊴ₗ (T₁.toFunctor.obj m).map h ≫ _) ≫ _ =
        (_ ≫ W'.1 ⊴ₗ (T₁.toFunctor.obj m).map h) ≫ _
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T₁.leftIso_naturality_right W.1 m h, T₁.leftIso_naturality_right W'.1 m h,
        NatTrans.naturality, Iso.inv_hom_id_assoc])
    (fun m y n => by
      refine (cancel_mono (T₁.leftIso W'.1 m (y ⊙ₗ n)).hom).1 ?_
      change (W.1 ⊴ₗ (T₁.balance m y n).hom ≫ _) ≫ _ =
        (_ ≫ W'.1 ⊴ₗ (T₁.balance m y n).hom) ≫ _
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T₁.leftIso_balance W.1 m y n, T₁.leftIso_balance W'.1 m y n,
        Iso.inv_hom_id_assoc, ← T₁.balance_naturality_left (ψ m) y n,
        ← NatTrans.comp_app_assoc, ← Functor.map_comp, hr m y])
  have hR : ∀ (e x : C.carrier),
      α.app (x ⊗ e) = (α_ W.1 x e).inv ≫ α.app x ▷ e ≫ (α_ W'.1 x e).hom := fun e =>
    hT₁.hom_ext
      ((C.isCocontinuousLinear_tensorRight e).comp (C.isCocontinuousLinear_tensorLeft W.1))
      ((C.isCocontinuousLinear_tensorRight e).comp (C.isCocontinuousLinear_tensorLeft W'.1))
      (fun x => α.app (x ⊗ e)) (fun x => (α_ W.1 x e).inv ≫ α.app x ▷ e ≫ (α_ W'.1 x e).hom)
      (fun u => α.naturality (u ▷ e))
      (fun {x x'} u => by
        have hu : W.1 ◁ u ≫ α.app x' = α.app x ≫ W'.1 ◁ u := α.naturality u
        change W.1 ◁ (u ▷ e) ≫ _ = _ ≫ W'.1 ◁ (u ▷ e)
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hu,
          comp_whiskerRight_assoc, Category.assoc, Category.assoc, associator_naturality_middle])
      fun m n => by
        have h := α.naturality (T₁.rightIso m n e).hom
        change W.1 ◁ (T₁.rightIso m n e).hom ≫ α.app _ =
          α.app ((T₁.toFunctor.obj m).obj n ⊗ e) ≫ W'.1 ◁ (T₁.rightIso m n e).hom at h
        simp only [hα] at h ⊢
        have hlr : ∀ V, (T₁.leftIso V m n).hom ▷ e ≫ (T₁.rightIso (V ⊙ₗ m) n e).hom =
            (α_ V ((T₁.toFunctor.obj m).obj n) e).hom ≫ V ◁ (T₁.rightIso m n e).hom ≫
              (T₁.leftIso V m (n ⊙ᵣ e)).hom := fun V => T₁.leftIso_rightIso V m n e
        have hrn : (T₁.toFunctor.map (ψ m)).app n ▷ e ≫ (T₁.rightIso (W'.1 ⊙ₗ m) n e).hom =
            (T₁.rightIso (W.1 ⊙ₗ m) n e).hom ≫ (T₁.toFunctor.map (ψ m)).app (n ⊙ᵣ e) :=
          T₁.rightIso_naturality_left (ψ m) n e
        refine (cancel_mono (W'.1 ◁ (T₁.rightIso m n e).hom)).1 (h.symm.trans ?_)
        refine (cancel_mono (T₁.leftIso W'.1 m (n ⊙ᵣ e)).hom).1 ?_
        simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight,
          ← hlr W'.1, inv_hom_whiskerRight_assoc, hrn, reassoc_of% hlr W.1,
          Iso.inv_hom_id_assoc]
  let f := (ρ_ W.1).inv ≫ α.app (𝟙_ C.carrier) ≫ (ρ_ W'.1).hom
  have key : ∀ x, α.app x = f ▷ x := fun x => by
    have h : W.1 ◁ (λ_ x).hom ≫ α.app x = α.app (𝟙_ C.carrier ⊗ x) ≫ W'.1 ◁ (λ_ x).hom :=
      α.naturality (λ_ x).hom
    rw [hR, Category.assoc, Category.assoc, triangle] at h
    rw [← cancel_epi (W.1 ◁ (λ_ x).hom), h, ← cancel_epi (α_ W.1 (𝟙_ C.carrier) x).hom,
      triangle_assoc]
    simp [f]
  have hf : ∀ m n, f ⊵ₗ (T₁.toFunctor.obj m).obj n ≫ (T₁.leftIso W'.1 m n).hom =
      (T₁.leftIso W.1 m n).hom ≫ (T₁.toFunctor.map (ψ m)).app n := fun m n => by
    change f ▷ _ ≫ _ = _
    rw [← key, hα]
    simp [φ]
  -- the two ways of passing an object, on pure tensors
  have hcomm : ∀ c, c ◁ f ≫ (W'.2.β c).inv = (W.2.β c).inv ≫ f ▷ c := fun c => by
    have e := hT₁.hom_ext (C.isCocontinuousLinear_tensorLeft (c ⊗ W.1))
      (C.isCocontinuousLinear_tensorLeft (W'.1 ⊗ c))
      (fun x => (c ◁ f ≫ (W'.2.β c).inv) ▷ x) (fun x => ((W.2.β c).inv ≫ f ▷ c) ▷ x)
      (fun u => whisker_exchange _ u) (fun u => whisker_exchange _ u)
      (fun m n => by
        let x := (T₁.toFunctor.obj m).obj n
        have h₁ : (c ◁ f) ⊵ₗ x ≫ (T₁.leftIso (c ⊗ W'.1) m n).hom ≫
            (T₁.toFunctor.map (αₗ c W'.1 m).hom).app n =
          (T₁.leftIso (c ⊗ W.1) m n).hom ≫
            (T₁.toFunctor.map ((αₗ c W.1 m).hom ≫ c ⊴ₗ ψ m)).app n := by
          rw [T₁.leftIso_assoc, Functor.map_comp, NatTrans.comp_app,
            reassoc_of% T₁.leftIso_assoc c W.1 m n, ← T₁.leftIso_naturality_middle c (ψ m) n,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, ← hf]
          simp [x]
        have h₂ : (f ▷ c) ⊵ₗ x ≫ (T₁.leftIso (W'.1 ⊗ c) m n).hom ≫
            (T₁.toFunctor.map (αₗ W'.1 c m).hom).app n =
          (T₁.leftIso (W.1 ⊗ c) m n).hom ≫
            (T₁.toFunctor.map ((αₗ W.1 c m).hom ≫ ψ (c ⊙ₗ m))).app n := by
          rw [T₁.leftIso_assoc, Functor.map_comp, NatTrans.comp_app,
            reassoc_of% T₁.leftIso_assoc W.1 c m n, ← hf, MonoidalLeftAction.action_exchange_assoc]
          simp [x]
        refine (cancel_mono ((T₁.leftIso (W'.1 ⊗ c) m n).hom ≫
          (T₁.toFunctor.map (αₗ W'.1 c m).hom).app n)).1 ?_
        change (c ◁ f ≫ (W'.2.β c).inv) ⊵ₗ x ≫ _ = ((W.2.β c).inv ≫ f ▷ c) ⊵ₗ x ≫ _
        simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h₂]
        have h₃ : (αₗ c W.1 m).hom ≫ c ⊴ₗ ψ m ≫ (αₗ c W'.1 m).inv ≫ (W'.2.β c).inv ⊵ₗ m ≫
            (αₗ W'.1 c m).hom =
              (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom ≫ ψ (c ⊙ₗ m) :=
          (congrArg ((αₗ c W.1 m).hom ≫ ·) (hl c m)).trans (by simp [centreCross_hom])
        rw [reassoc_of% T₁.leftIso_naturality_left (W.2.β c).inv m n,
          reassoc_of% T₁.leftIso_naturality_left (W'.2.β c).inv m n,
          ← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp, ← h₃]
        simp only [Functor.map_comp, NatTrans.comp_app]
        have h₁' := h₁
        simp only [Functor.map_comp, NatTrans.comp_app] at h₁'
        rw [← reassoc_of% h₁', ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp])
      (𝟙_ C.carrier)
    simpa using e
  refine ⟨⟨f, fun c => ?_⟩, fun m n => ?_⟩
  · rw [← cancel_epi (W.2.β c).inv, Iso.inv_hom_id_assoc, ← reassoc_of% hcomm c,
      Iso.inv_hom_id, Category.comp_id]
  · simp only [Translation.image, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
      ← T₁.balance_naturality_middle m g n, reassoc_of% hf m n, ψ, Functor.map_comp,
      NatTrans.comp_app]
    simp

end BraidedDualizability.Objects
