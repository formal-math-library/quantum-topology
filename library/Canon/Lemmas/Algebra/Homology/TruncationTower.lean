import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The tower of truncations and isomorphisms of total complexes

The canonical truncations `≥ a` of a complex form a tower under it, and in each degree the maps
from the complex are isomorphisms far enough down. A map of bicomplexes is an isomorphism on a
degree of the total complexes if it is one on the components of that degree.

## Main results

* `CochainComplex.truncGETransition`: the transition of the tower.
* `CochainComplex.isIso_πTruncGE_f`: stabilisation.
* `HomologicalComplex₂.isIso_total_map_f`, `HomologicalComplex₂.isZero_total_X`.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- Above the bound of the truncation the map to it is an isomorphism. -/
theorem isIso_πTruncGE_f {a b : ℤ} (h : b < a) : IsIso ((K.πTruncGE b).f a) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (ComplexShape.embeddingUpIntGE b).f i = a :=
    ⟨(a - b).toNat, by simp only [ComplexShape.embeddingUpIntGE_f]; omega⟩
  dsimp [πTruncGE, HomologicalComplex.πTruncGE]
  rw [(ComplexShape.embeddingUpIntGE b).isIso_liftExtend_f_iff _ _ hi]
  refine K.isIso_restrictionToTruncGE' (ComplexShape.embeddingUpIntGE b) i fun hb ↦ ?_
  rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff] at hb
  simp only [ComplexShape.embeddingUpIntGE_f] at hi
  omega

/-- The transition between two truncations. -/
def truncGETransition {a b : ℤ} (h : a ≤ b) : K.truncGE a ⟶ K.truncGE b :=
  haveI : (K.truncGE b).IsStrictlyGE a := isStrictlyGE_of_ge _ a b h
  truncGEMap (K.πTruncGE b) a ≫ inv ((K.truncGE b).πTruncGE a)

/-- The truncations form a tower under the complex. -/
@[reassoc]
theorem πTruncGE_truncGETransition {a b : ℤ} (h : a ≤ b) :
    K.πTruncGE a ≫ K.truncGETransition h = K.πTruncGE b := by
  have : (K.truncGE b).IsStrictlyGE a := isStrictlyGE_of_ge _ a b h
  rw [truncGETransition, πTruncGE_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]

end CochainComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂} [DecidableEq I₁₂]
  [TotalComplexShape c₁ c₂ c₁₂] {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c₁₂]
  [L.HasTotal c₁₂]

/-- A degree of a total complex whose components vanish is zero. -/
theorem isZero_total_X (m : I₁₂)
    (h : ∀ a b, ComplexShape.π c₁ c₂ c₁₂ (a, b) = m → IsZero ((K.X a).X b)) :
    IsZero ((K.total c₁₂).X m) :=
  (IsZero.iff_id_eq_zero _).2 (total.hom_ext _ fun a b hab ↦ (h a b hab).eq_of_src _ _)

/-- A map of bicomplexes that is an isomorphism on the components of a total degree is one on
that degree. -/
theorem isIso_total_map_f (φ : K ⟶ L) (m : I₁₂)
    (h : ∀ a b, ComplexShape.π c₁ c₂ c₁₂ (a, b) = m → IsIso ((φ.f a).f b)) :
    IsIso ((total.map φ c₁₂).f m) := by
  let g : (L.total c₁₂).X m ⟶ (K.total c₁₂).X m := L.toGradedObject.descMapObj _ fun i hi ↦
    @inv C _ _ _ _ (h i.1 i.2 hi) ≫ K.ιTotal c₁₂ i.1 i.2 m hi
  have hg (a : I₁) (b : I₂) (hab : ComplexShape.π c₁ c₂ c₁₂ (a, b) = m) :
      L.ιTotal c₁₂ a b m hab ≫ g =
        @inv C _ _ _ _ (h a b hab) ≫ K.ιTotal c₁₂ a b m hab :=
    L.toGradedObject.ι_descMapObj _ _ (a, b) hab
  refine ⟨g, total.hom_ext _ fun a b hab ↦ ?_, total.hom_ext _ fun a b hab ↦ ?_⟩
  · have := h a b hab
    rw [← Category.assoc, ιTotal_map, Category.assoc, hg, IsIso.hom_inv_id_assoc, Category.comp_id]
  · have := h a b hab
    rw [← Category.assoc, hg, Category.assoc, ιTotal_map, IsIso.inv_hom_id_assoc, Category.comp_id]

end HomologicalComplex₂
