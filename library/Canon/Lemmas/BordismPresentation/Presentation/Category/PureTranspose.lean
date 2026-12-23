/-
Transposition between pure tensors in the category of a modular object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Duals
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Transposes at pure tensors

A morphism `G : u ⊗ v ⟶ u' ⊗ v'` has a transpose `u ⊠ v ⟶ u' ⊠ v'` for adjoints of the
multiplication on both sides (`CategoryOfModularObject.pureTranspose`).

* `CategoryOfModularObject.pureTranspose_whiskerLeft`: by the left Rigidity relation it commutes
  with tensoring by an object on the left.
* `CategoryOfModularObject.existsUnique_pureHom_id`: a morphism `u ⊠ b ⟶ u' ⊠ b` is `g ⊠ 1` for
  exactly one `g` when the endomorphisms of `b ≠ 0` are the scalars.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod TensorProduct

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- A morphism between pure tensors with a common second factor whose endomorphisms are the
scalars is a morphism of the first factors tensored with the identity, uniquely. -/
theorem existsUnique_pureHom_id {u u' b : A.carrier} (hb : ∀ f : b ⟶ b, ∃ c : k, f = c • 𝟙 b)
    (hb0 : 𝟙 b ≠ 0) (φ : V.box.pure u b ⟶ V.box.pure u' b) :
    ∃! g : u ⟶ u', φ = V.box.pureHom g (𝟙 b) := by
  obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv u u' b b
  refine existsUnique_of_exists_of_unique ?_ fun g g' hg hg' => ?_
  · induction φ using V.box.pure_induction with
    | zero => exact ⟨0, (V.box.pureHom_zero_left _).symm⟩
    | pure f g =>
      obtain ⟨c, rfl⟩ := hb g
      exact ⟨c • f, (V.pureHom_smul_swap c f (𝟙 b)).symm⟩
    | add φ ψ hφ hψ =>
      obtain ⟨g, rfl⟩ := hφ
      obtain ⟨g', rfl⟩ := hψ
      exact ⟨g + g', (V.box.pureHom_add_left g g' _).symm⟩
  · obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hb0
    have h1 : t (g ⊗ₜ[k] 𝟙 b) = t (g' ⊗ₜ[k] 𝟙 b) :=
      ((ht g (𝟙 b)).trans (hg.symm.trans hg')).trans (ht g' (𝟙 b)).symm
    have h2 := congrArg ((TensorProduct.rid k (u ⟶ u')).toLinearMap.comp
      (LinearMap.lTensor (u ⟶ u') l)) (t.injective h1)
    simpa [hl] using h2

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (K : V.BraidedCells A)
  {Δ : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor)
  (adjd : Δ.functor ⊣ K.m.functor)

/-- The transpose of a morphism between products, as a morphism between pure tensors. -/
def pureTranspose {u v u' v' : A.carrier} (G : u ⊗ v ⟶ u' ⊗ v') :
    V.box.pure u v ⟶ V.box.pure u' v' :=
  transpose adjm adjd ((K.μ u v).inv ≫ G ≫ (K.μ u' v').hom)

/-- The transpose at pure tensors is natural. -/
theorem pureTranspose_natural {u₀ v₀ u v u' v' u₁ v₁ : A.carrier} (f : u₀ ⟶ u) (g : v₀ ⟶ v)
    (G : u ⊗ v ⟶ u' ⊗ v') (f' : u' ⟶ u₁) (g' : v' ⟶ v₁) :
    pureTranspose K adjm adjd ((f ⊗ₘ g) ≫ G ≫ (f' ⊗ₘ g')) =
      V.box.pureHom f g ≫ pureTranspose K adjm adjd G ≫ V.box.pureHom f' g' := by
  rw [pureTranspose, pureTranspose, ← transpose_map_comp_map]
  refine congrArg (transpose adjm adjd) ?_
  change _ = K.mulMap f g ≫ _ ≫ K.mulMap f' g'
  simp [K.mulMap_eq]

/-- The left Rigidity relation: transposition commutes with tensoring on the left. -/
theorem pureTranspose_whiskerLeft (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _)
    (x : A.carrier) {u v u' v' : A.carrier} (G : u ⊗ v ⟶ u' ⊗ v') {g : u ⟶ u'} {g' : v ⟶ v'}
    (hG : pureTranspose K adjm adjd G = V.box.pureHom g g') :
    pureTranspose K adjm adjd ((α_ x u v).hom ≫ x ◁ G ≫ (α_ x u' v').inv) =
      V.box.pureHom (x ◁ g) g' := by
  have h1 := transpose_mateSquare adjm adjd (leftSquare K x)
    (mate_comp_transposedMate_left K adjm adjd h x)
    (P := V.box.pure u v) (Q := V.box.pure u' v') ((K.μ u v).inv ≫ G ≫ (K.μ u' v').hom)
  rw [show transpose adjm adjd ((K.μ u v).inv ≫ G ≫ (K.μ u' v').hom) =
    V.box.pureHom g g' from hG] at h1
  have hl := congrArg Iso.hom (leftSquare_app K x u v)
  have hr := congrArg Iso.inv (leftSquare_app K x u' v')
  simp only [Iso.app_hom, Iso.app_inv] at hl hr
  rw [hl, hr] at h1
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, pureIso, Iso.refl_hom, Iso.refl_inv] at h1
  have hn := leftActPure_natural K x g g'
  refine Eq.trans ?_ ((Iso.inv_comp_eq _).2 hn)
  rw [← h1, pureTranspose]
  refine Eq.trans ?_ (transpose_map_comp_map adjm adjd _ _ _)
  refine congrArg (transpose adjm adjd) ?_
  change _ = K.m.functor.map (leftActPure K x u v).inv ≫
    ((K.m.functor.map (leftActPure K x u v).hom ≫ (K.μ (x ⊗ u) v).inv ≫ (α_ x u v).hom ≫
        (K.μ x (u ⊗ v)).hom ≫ K.mulMap (𝟙 x) (K.μ u v).hom) ≫
      K.mulMap (𝟙 x) ((K.μ u v).inv ≫ G ≫ (K.μ u' v').hom) ≫
        (((((K.mulMap (𝟙 x) (K.μ u' v').inv) ≫ (K.μ x (u' ⊗ v')).inv) ≫ (α_ x u' v').inv) ≫
          (K.μ (x ⊗ u') v').hom) ≫ K.m.functor.map (leftActPure K x u' v').inv)) ≫
      K.m.functor.map (leftActPure K x u' v').hom
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [K.mulMap_eq, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryOfModularObject

end BordismPresentation
