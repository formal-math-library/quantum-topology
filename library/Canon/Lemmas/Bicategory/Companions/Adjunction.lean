/-
Adjunctions and mates of canonical 2-morphisms are canonical.
-/
import Canon.Lemmas.Bicategory.Companions.Coherence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Canonical adjunctions

An adjunction between marked 1-morphisms is canonical when its unit and counit are.  Identity
adjunctions and composites of canonical adjunctions are canonical, and the mate of a canonical
2-morphism along canonical adjunctions is canonical.

## Main definitions

* `CategoryTheory.Bicategory.Companions.IsCanonicalAdjunction`.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a b c : B}

/-- An adjunction between marked 1-morphisms is canonical when its unit and counit are. -/
class IsCanonicalAdjunction {f : a ⟶ b} {g : b ⟶ a} [K.Marked f] [K.Marked g] (adj : f ⊣ g) :
    Prop where
  unit : K.IsCanonical adj.unit
  counit : K.IsCanonical adj.counit

/-- The identity adjunction is canonical. -/
instance isCanonicalAdjunction_id (a : B) : K.IsCanonicalAdjunction (Adjunction.id a) :=
  ⟨isCanonical_inv K (ρ_ (𝟙 a)), isCanonical_rightUnitor K (𝟙 a)⟩

/-- A composite of canonical adjunctions is canonical. -/
instance isCanonicalAdjunction_comp {f : a ⟶ b} {g : b ⟶ a} {f' : b ⟶ c} {g' : c ⟶ b}
    [K.Marked f] [K.Marked g] [K.Marked f'] [K.Marked g'] (adj : f ⊣ g) (adj' : f' ⊣ g')
    [h : K.IsCanonicalAdjunction adj] [h' : K.IsCanonicalAdjunction adj'] :
    K.IsCanonicalAdjunction (adj.comp adj') := by
  have := h.unit; have := h.counit; have := h'.unit; have := h'.counit
  constructor
  · change K.IsCanonical (adj.unit ⊗≫ f ◁ adj'.unit ▷ g ⊗≫ 𝟙 _)
    infer_instance
  · change K.IsCanonical (𝟙 _ ⊗≫ g' ◁ adj.counit ▷ f' ⊗≫ adj'.counit)
    infer_instance

/-- The mate of a canonical isomorphism along canonical adjunctions is canonical. -/
instance isCanonical_conjugateIsoEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} [K.Marked l₁]
    [K.Marked l₂] [K.Marked r₁] [K.Marked r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    [h₁ : K.IsCanonicalAdjunction adj₁] [h₂ : K.IsCanonicalAdjunction adj₂] (e : l₂ ≅ l₁)
    [K.IsCanonical e.hom] : K.IsCanonical (conjugateIsoEquiv adj₁ adj₂ e).hom := by
  have := h₁.counit; have := h₂.unit
  change K.IsCanonical (conjugateEquiv adj₁ adj₂ e.hom)
  rw [conjugateEquiv_apply']
  infer_instance

end CategoryTheory.Bicategory.Companions
