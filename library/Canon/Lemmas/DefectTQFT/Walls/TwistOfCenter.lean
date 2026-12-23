/-
A product of twists that is a twist restricts to a twist.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Canon.TensorCat.Ribbon
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Twists along a Deligne product

* `DefectTQFT.Walls.isTwist_of_isProdTwist`: if `θ ⊠ θ'` is a twist of a braided Deligne product
  and `θ'` is one, then so is `θ`.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal
open scoped TensorProduct

universe w v u u' u''

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  {Z : Type u''} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- If the product of `θ` and the twist `θ'` along a braided Deligne product is a twist then `θ`
is one. -/
theorem isTwist_of_isProdTwist (T : C × D ⥤ Z) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {τ : 𝟭 Z ≅ 𝟭 Z} (hτ : IsTwist τ)
    (hθ' : IsTwist θ') (hD : (𝟙 (𝟙_ D) : 𝟙_ D ⟶ 𝟙_ D) ≠ 0)
    (ht : IsProdTwist T θ θ' τ) : IsTwist θ := by
  intro X X'
  let φ : 𝟙_ D ⊗ 𝟙_ D ≅ 𝟙_ D := λ_ _
  have hb₂ : (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by
    simp [unitors_inv_equal]
  have hn := τ.hom.naturality (μ T (X, 𝟙_ D) (X', 𝟙_ D))
  simp only [Functor.id_map] at hn
  rw [ht, hτ, ht, ht, Category.assoc, Category.assoc] at hn
  erw [Functor.LaxMonoidal.μ_natural] at hn
  simp only [Functor.id_obj] at hn
  rw [← reassoc_of% (hb X' X (𝟙_ D) (𝟙_ D)), ← reassoc_of% (hb X X' (𝟙_ D) (𝟙_ D))] at hn
  simp only [← T.map_comp] at hn
  have h := (cancel_epi (μ T (X, 𝟙_ D) (X', 𝟙_ D))).1 hn
  obtain ⟨e, he⟩ := hT.exists_homEquiv (X ⊗ X') (X ⊗ X') (𝟙_ D ⊗ 𝟙_ D) (𝟙_ D ⊗ 𝟙_ D)
  let g : 𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D := θ'.hom.app (𝟙_ D ⊗ 𝟙_ D)
  have hg : g = 𝟙 _ := by
    change θ'.hom.app (𝟙_ D ⊗ 𝟙_ D) = 𝟙 _
    rw [hθ', hθ'.app_unit]
    erw [id_tensorHom_id]
    rw [Category.comp_id]
    exact hb₂
  have hne : (𝟙 (𝟙_ D ⊗ 𝟙_ D) : 𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D) ≠ 0 := fun h0 => hD (by
    rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h0, Limits.zero_comp, Limits.comp_zero])
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hne
  have h' : e (θ.hom.app (X ⊗ X') ⊗ₜ[k] 𝟙 _) =
      e (((β_ X X').hom ≫ (β_ X' X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app X')) ⊗ₜ[k] 𝟙 _) := by
    rw [he, he]
    refine Eq.trans ?_ (h.trans ?_) <;> refine congrArg T.map (Prod.ext ?_ ?_)
    · rfl
    · exact hg.symm
    · simp
    · simp only [prod_comp_snd]
      rw [hθ'.app_unit]
      change (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (𝟙 (𝟙_ D) ⊗ₘ 𝟙 (𝟙_ D)) = _
      rw [id_tensorHom_id, Category.comp_id]
      exact hb₂
  have h'' := congrArg (TensorProduct.lift ((LinearMap.lsmul k _).flip.compl₂ l)) (e.injective h')
  simp only [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.flip_apply,
    LinearMap.lsmul_apply] at h''
  exact smul_right_injective _ hl h''

end DefectTQFT.Walls

end
