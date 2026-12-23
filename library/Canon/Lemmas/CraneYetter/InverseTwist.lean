/-
The inverse of the twist of the three anyons of the cyclic group of order three.
-/
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Modular

/-!
# The inverse of a twist

If a twist and its inverse are both balanced for one braiding, all double braidings are
involutions. This fails for the three anyons of the cyclic group of order three, so the inverse
of their twist is no twist, and the state sum of Crane, Kauffman and Yetter tells a twist from
its inverse.

* `CraneYetter.double_braiding_sq_of_isTwist_symm`: the general fact.
* `CraneYetter.not_isTwist_symm_cyclicThreeComplex`: the example.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG
open groupCohomology groupCohomology.mulAbelianCocycles₃

namespace CraneYetter

/-- Two twists that are inverse to one another force every double braiding to be an
involution. -/
theorem double_braiding_sq_of_isTwist_symm {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (h' : IsTwist θ.symm) (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  have h1 : θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫
      (θ.hom.app X ⊗ₘ θ.hom.app Y) := h X Y
  have h2 : θ.inv.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫
      (θ.inv.app X ⊗ₘ θ.inv.app Y) := h' X Y
  have hn : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
    have e1 := BraidedCategory.braiding_naturality (θ.hom.app X) (θ.hom.app Y)
    have e2 := BraidedCategory.braiding_naturality (θ.hom.app Y) (θ.hom.app X)
    simp only [Functor.id_obj] at e1 e2 ⊢
    rw [reassoc_of% e1, e2]
  have h3 : θ.hom.app (X ⊗ Y) ≫ θ.inv.app (X ⊗ Y) = 𝟙 _ := Iso.hom_inv_id_app θ _
  have hT : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) = 𝟙 (X ⊗ Y) := by
    rw [tensorHom_comp_tensorHom]
    simp
  rw [h1, h2] at h3
  simp only [Category.assoc] at h3 ⊢
  rw [reassoc_of% hn, hT] at h3
  simpa using h3

/-- The inverse of the twist of the three anyons is no twist of that braiding. -/
theorem not_isTwist_symm_cyclicThreeComplex : ¬ IsTwist (twist cyclicThreeComplex).symm := by
  intro h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have h1 := double_braiding_sq_of_isTwist_symm (isPremodular_twist cyclicThreeComplex).2.1 h
    (single ℂ (toCocycle cyclicThreeComplex) g) (single ℂ (toCocycle cyclicThreeComplex) g)
  rw [braiding_single_self, cyclicThreeComplex_braid] at h1
  have hg : (g.toAdd.val * g.toAdd.val : ℕ) = 1 := by decide
  rw [hg, pow_one] at h1
  simp only [Linear.comp_smul, Category.comp_id, smul_smul] at h1
  obtain ⟨m⟩ : Nonempty (single ℂ (toCocycle cyclicThreeComplex) g ⊗
      single ℂ (toCocycle cyclicThreeComplex) g ≅
        single ℂ (toCocycle cyclicThreeComplex) (g * g)) :=
    nonempty_single_tensor_single_iso g g
  have : Simple (single ℂ (toCocycle cyclicThreeComplex) g ⊗
      single ℂ (toCocycle cyclicThreeComplex) g) := Simple.of_iso m
  have h2 := smul_id_injective_of_simple _ (h1.trans (one_smul ℂ _).symm)
  have h4 : cubeRootUnit ^ 4 = cubeRootUnit ^ 0 := by
    rw [pow_zero]
    refine Units.ext ?_
    push_cast
    linear_combination h2
  exact absurd (cubeRootUnit_pow_eq_pow_iff.1 h4) (by decide)

end CraneYetter
