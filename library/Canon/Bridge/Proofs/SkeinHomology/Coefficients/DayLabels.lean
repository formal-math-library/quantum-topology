/-
The labels of a Day convolution extension: linear presheaves with tensor products cocontinuous
and linear in each variable, and a balancing.
-/
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Bridge.Proofs.FactorizationHomology.Products.Tests
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Labels of a Day convolution extension

In a Day convolution extension of a small linear braided category to its linear presheaves,
morphisms out of a tensor product are determined by their composites with the universal maps.
Hence tensoring with a presheaf is cocontinuous linear, and the extended automorphism of a twist
is a twist; it agrees with the twist on representables.

## Main results

* `CategoryTheory.Linear.IsDayConvolutionExtension.isCocontinuousLinear_tensorLeft`,
  `CategoryTheory.Linear.IsDayConvolutionExtension.isCocontinuousLinear_tensorRight`.
* `CategoryTheory.Linear.IsDayConvolutionExtension.app_yonedaModule`: the twist of representables.
* `CategoryTheory.Linear.IsDayConvolutionExtension.isTwist`: the balancing.
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped ExternalProduct

universe w

noncomputable section

namespace CategoryTheory.Linear

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  {θ : 𝟭 A ≅ 𝟭 A} [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)]
  {ϑ : 𝟭 (LeftModule k A) ≅ 𝟭 (LeftModule k A)}

namespace IsDayConvolutionExtension

variable (h : IsDayConvolutionExtension k A)

include h

theorem exists_eta : ∃ η : ∀ F G : LeftModule k A, F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (F ⊗ G).obj,
    (∀ (F G H : LeftModule k A) (b b' : F ⊗ G ⟶ H),
      (∀ X Y, (η F G).app (op X, op Y) ≫ b.hom.app (op (X ⊗ Y)) =
        (η F G).app (op X, op Y) ≫ b'.hom.app (op (X ⊗ Y))) → b = b') ∧
    (∀ {F F' G G' : LeftModule k A} (f : F ⟶ F') (g : G ⟶ G') (X Y : A),
      (η F G).app (op X, op Y) ≫ (f ⊗ₘ g).hom.app (op (X ⊗ Y)) =
        (f.hom.app (op X) ⊗ₘ g.hom.app (op Y)) ≫ (η F' G').app (op X, op Y)) ∧
    ∀ (F G : LeftModule k A) (X Y : A),
      (η F G).app (op X, op Y) ≫ (β_ F G).hom.hom.app (op (X ⊗ Y)) =
        (β_ (F.obj.obj (op X)) (G.obj.obj (op Y))).hom ≫ (η G F).app (op Y, op X) ≫
          (G ⊗ F).obj.map (β_ X Y).hom.op := by
  obtain ⟨-, -, -, η, u, hd, hn, -, hb, -⟩ := h.isExtension
  refine ⟨η, fun F G H b b' hbb => ?_, hn, hb⟩
  obtain ⟨d, e, he⟩ := hd F G
  obtain ⟨β, -, hu⟩ := d.existsUnique_desc H (d.unit ≫
    Functor.whiskerLeft (tensor Aᵒᵖ) (e.inv ≫ b).hom)
  have h₁ : e.inv ≫ b = e.inv ≫ b' := by
    refine (hu _ rfl).trans (hu _ ?_).symm
    rw [← he]
    ext ⟨⟨X⟩, ⟨Y⟩⟩ : 2
    simpa using (hbb X Y).symm
  exact (cancel_epi e.inv).1 h₁

/-- Tensoring with a presheaf on the left is cocontinuous linear. -/
theorem isCocontinuousLinear_tensorLeft (F : LeftModule k A) :
    Canon.IsCocontinuousLinear k (tensorLeft F) := by
  obtain ⟨η, hext, hn, -⟩ := h.exists_eta
  have hl : ∀ {G G' : LeftModule k A} (g : G ⟶ G') (X Y : A),
      (η F G).app (op X, op Y) ≫ (F ◁ g).hom.app (op (X ⊗ Y)) =
        F.obj.obj (op X) ◁ g.hom.app (op Y) ≫ (η F G').app (op X, op Y) := fun g X Y => by
    rw [← id_tensorHom, hn (𝟙 F) g X Y, ← id_tensorHom]
    rfl
  have hadd : (tensorLeft F).Additive := ⟨fun {G G' g g'} => hext _ _ _ _ _ fun X Y => by
    calc (η F G).app (op X, op Y) ≫ (F ◁ (g + g')).hom.app (op (X ⊗ Y))
      _ = F.obj.obj (op X) ◁ (g.hom.app (op Y) + g'.hom.app (op Y)) ≫
            (η F G').app (op X, op Y) := hl (g + g') X Y
      _ = (η F G).app (op X, op Y) ≫
            ((F ◁ g).hom.app (op (X ⊗ Y)) + (F ◁ g').hom.app (op (X ⊗ Y))) := by
          rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add, hl,
            hl]⟩
  exact ⟨hadd, ⟨fun {G G'} g r => hext _ _ _ _ _ fun X Y => by
    calc (η F G).app (op X, op Y) ≫ (F ◁ (r • g)).hom.app (op (X ⊗ Y))
      _ = F.obj.obj (op X) ◁ (r • g.hom.app (op Y)) ≫ (η F G').app (op X, op Y) := hl (r • g) X Y
      _ = (η F G).app (op X, op Y) ≫ (r • (F ◁ g).hom.app (op (X ⊗ Y))) := by
          rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hl]⟩,
    h.isExtension.2.1 F⟩

/-- Tensoring with a presheaf on the right is cocontinuous linear. -/
theorem isCocontinuousLinear_tensorRight (F : LeftModule k A) :
    Canon.IsCocontinuousLinear k (tensorRight F) := by
  obtain ⟨η, hext, hn, -⟩ := h.exists_eta
  have hr : ∀ {G G' : LeftModule k A} (g : G ⟶ G') (X Y : A),
      (η G F).app (op X, op Y) ≫ (g ▷ F).hom.app (op (X ⊗ Y)) =
        g.hom.app (op X) ▷ F.obj.obj (op Y) ≫ (η G' F).app (op X, op Y) := fun g X Y => by
    rw [← tensorHom_id, hn g (𝟙 F) X Y, ← tensorHom_id]
    rfl
  have hadd : (tensorRight F).Additive := ⟨fun {G G' g g'} => hext _ _ _ _ _ fun X Y => by
    calc (η G F).app (op X, op Y) ≫ ((g + g') ▷ F).hom.app (op (X ⊗ Y))
      _ = (g.hom.app (op X) + g'.hom.app (op X)) ▷ F.obj.obj (op Y) ≫
            (η G' F).app (op X, op Y) := hr (g + g') X Y
      _ = (η G F).app (op X, op Y) ≫
            ((g ▷ F).hom.app (op (X ⊗ Y)) + (g' ▷ F).hom.app (op (X ⊗ Y))) := by
          rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, hr,
            hr]⟩
  exact ⟨hadd, ⟨fun {G G'} g r => hext _ _ _ _ _ fun X Y => by
    calc (η G F).app (op X, op Y) ≫ ((r • g) ▷ F).hom.app (op (X ⊗ Y))
      _ = (r • g.hom.app (op X)) ▷ F.obj.obj (op Y) ≫ (η G' F).app (op X, op Y) := hr (r • g) X Y
      _ = (η G F).app (op X, op Y) ≫ (r • (g ▷ F).hom.app (op (X ⊗ Y))) := by
          rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hr]⟩,
    h.isExtension.2.2.1 F⟩

omit h in
/-- The automorphism at a representable is the image of the twist, when it acts through it. -/
theorem app_yonedaModule
    (hϑ : ∀ (F : LeftModule k A) (X : A),
      (ϑ.hom.app F).hom.app (op X) = F.obj.map (θ.hom.app X).op) (X : A) :
    ϑ.hom.app ((yonedaModule k A).obj X) = (yonedaModule k A).map (θ.hom.app X) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨Z⟩ => ?_))
  rw [hϑ]
  refine ModuleCat.hom_ext (LinearMap.ext fun (f : Z ⟶ X) => ?_)
  exact (θ.hom.naturality f).symm

/-- A twist extends to a twist. -/
theorem isTwist (hθ : TensorCat.IsTwist θ)
    (hϑ : ∀ (F : LeftModule k A) (X : A),
      (ϑ.hom.app F).hom.app (op X) = F.obj.map (θ.hom.app X).op) :
    TensorCat.IsTwist ϑ := by
  obtain ⟨η, hext, hn, hb⟩ := h.exists_eta
  intro F G
  refine hext _ _ _ _ _ fun X Y => ?_
  rw [hϑ, hθ]
  change _ = _ ≫ (β_ F G).hom.hom.app _ ≫ (β_ G F).hom.hom.app _ ≫
    (ϑ.hom.app F ⊗ₘ ϑ.hom.app G).hom.app _
  rw [reassoc_of% hb F G X Y]
  rw [(β_ G F).hom.hom.naturality_assoc (β_ X Y).hom.op, reassoc_of% hb G F Y X]
  have n : ∀ {a b : Aᵒᵖ} (u : a ⟶ b), (F ⊗ G).obj.map u ≫
      (ϑ.hom.app F ⊗ₘ ϑ.hom.app G).hom.app b =
      (ϑ.hom.app F ⊗ₘ ϑ.hom.app G).hom.app a ≫ (F ⊗ G).obj.map u := fun u =>
    (ϑ.hom.app F ⊗ₘ ϑ.hom.app G).hom.naturality u
  have e : (η F G).app (op X, op Y) ≫ (ϑ.hom.app F ⊗ₘ ϑ.hom.app G).hom.app (op (X ⊗ Y)) =
      (F.obj.map (θ.hom.app X).op ⊗ₘ G.obj.map (θ.hom.app Y).op) ≫
        (η F G).app (op X, op Y) := by
    rw [← hϑ F X, ← hϑ G Y]
    exact hn (ϑ.hom.app F) (ϑ.hom.app G) X Y
  rw [SymmetricCategory.symmetry_assoc, n, reassoc_of% n (β_ Y X).hom.op, reassoc_of% e]
  have hnat : (F.obj.map (θ.hom.app X).op ⊗ₘ G.obj.map (θ.hom.app Y).op) ≫
      (η F G).app (op X, op Y) =
      (η F G).app (op X, op Y) ≫ (F ⊗ G).obj.map (θ.hom.app X ⊗ₘ θ.hom.app Y).op := by
    have h₀ := (η F G).naturality (X := (op X, op Y)) (Y := (op X, op Y))
      ((θ.hom.app X).op, (θ.hom.app Y).op)
    exact ((tensorHom_def _ _) =≫ _).trans h₀
  rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    Category.assoc]

end IsDayConvolutionExtension

end CategoryTheory.Linear

end
