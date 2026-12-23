import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Mates that are isomorphisms
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type*} [Bicategory B]

/-- The mate of the canonical isomorphism `r ≫ 𝟙 ≅ 𝟙 ≫ r` is an isomorphism. -/
theorem isIso_mateEquiv_symm_unitors {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) :
    IsIso ((mateEquiv adj adj).symm ((ρ_ r).hom ≫ (λ_ r).inv)) := by
  have e := conjugateEquiv_symm_apply adj adj (𝟙 r)
  rw [conjugateEquiv_symm_id, Category.id_comp] at e
  have h : (mateEquiv adj adj).symm ((ρ_ r).hom ≫ (λ_ r).inv) = (λ_ l).hom ≫ (ρ_ l).inv := by
    rw [← cancel_epi (λ_ l).inv, ← cancel_mono (ρ_ l).hom, Category.assoc, ← e]
    simp
  rw [h]
  infer_instance

/-- The mate of the canonical isomorphism `𝟙 ≫ l ≅ l ≫ 𝟙`. -/
theorem mateEquiv_unitors {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) :
    mateEquiv adj adj ((λ_ l).hom ≫ (ρ_ l).inv) = (ρ_ r).hom ≫ (λ_ r).inv := by
  have e := conjugateEquiv_apply adj adj (𝟙 l)
  rw [Bicategory.conjugateEquiv_id, Category.id_comp] at e
  rw [← cancel_epi (ρ_ r).inv, ← cancel_mono (λ_ r).hom, Category.assoc, ← e]
  simp

/-- The mate of the canonical isomorphism `𝟙 ≫ l ≅ l ≫ 𝟙` is an isomorphism. -/
theorem isIso_mateEquiv_unitors {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) :
    IsIso (mateEquiv adj adj ((λ_ l).hom ≫ (ρ_ l).inv)) := by
  rw [mateEquiv_unitors]
  infer_instance

/-- The mate of an isomorphism is an isomorphism if the adjunctions are between identities. -/
theorem isIso_mateEquiv_symm_id {a b : B} {g h : a ⟶ b} (β : 𝟙 a ≫ g ⟶ h ≫ 𝟙 b) [IsIso β] :
    IsIso ((mateEquiv (Adjunction.id a) (Adjunction.id b)).symm β) := by
  rw [mateEquiv_symm_apply']
  dsimp only [Adjunction.id, bicategoricalComp]
  infer_instance

/-- The mate of an isomorphism is an isomorphism if the adjunctions are between identities. -/
theorem isIso_mateEquiv_id {a b : B} {g h : a ⟶ b} (α : g ≫ 𝟙 b ⟶ 𝟙 a ≫ h) [IsIso α] :
    IsIso (mateEquiv (Adjunction.id a) (Adjunction.id b) α) := by
  rw [mateEquiv_apply']
  dsimp only [Adjunction.id, bicategoricalComp]
  infer_instance

/-- The exchange map of a square with identities for the other two sides. -/
theorem exists_isIso_mateEquiv {a b : B} {l : a ⟶ a} {l' : b ⟶ b} {g : a ⟶ b} (hl : l = 𝟙 a)
    (hl' : l' = 𝟙 b) (e : l ≫ g = g ≫ l') : ∃ (r : a ⟶ a) (r' : b ⟶ b) (adj : l ⊣ r)
      (adj' : l' ⊣ r'), IsIso (mateEquiv adj adj' (eqToIso e).inv) := by
  subst hl hl'
  exact ⟨_, _, Adjunction.id a, Adjunction.id b, isIso_mateEquiv_id _⟩

/-- An adjunction between two 1-morphisms that are identities. -/
def adjunctionOfEqId {a : B} {l r : a ⟶ a} (hl : l = 𝟙 a) (hr : r = 𝟙 a) : l ⊣ r := by
  subst hl hr
  exact Adjunction.id a

/-- A composite that is an exchange map for an identity is isomorphic to the identity. -/
theorem nonempty_iso_id_of_exchange {a b : B} {r : a ⟶ b} {l : b ⟶ a} {v r' : a ⟶ a} (hv : v = 𝟙 a)
    (adj : v ⊣ r') (e : r ≫ l ≅ v ≫ r') : Nonempty (r ≫ l ≅ 𝟙 a) := by
  subst hv
  exact ⟨e ≪≫ λ_ r' ≪≫ conjugateIsoEquiv adj (Adjunction.id a) (Iso.refl _)⟩

section Strict

variable [Bicategory.Strict B]

/-- The mate of an equality, for adjunctions between identities. -/
theorem mateEquiv_adjunctionOfEqId {a b : B} {l r : a ⟶ a} {l' r' : b ⟶ b} {g h : a ⟶ b}
    (hl : l = 𝟙 a) (hr : r = 𝟙 a) (hl' : l' = 𝟙 b) (hr' : r' = 𝟙 b) (e : g ≫ l' = l ≫ h)
    (e' : r ≫ g = h ≫ r') :
    mateEquiv (adjunctionOfEqId hl hr) (adjunctionOfEqId hl' hr') (eqToHom e) = eqToHom e' := by
  subst hl hr hl' hr'
  obtain rfl : g = h := by simpa using e
  show mateEquiv (Adjunction.id a) (Adjunction.id b) _ = _
  rw [mateEquiv_apply']
  dsimp only [Bicategory.Adjunction.id, bicategoricalComp]
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]

/-- The mate of an equality, for a square with identities for two opposite sides. -/
theorem mateEquiv_eqToHom_of_id_sides {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {g : a ⟶ a}
    {h : b ⟶ b} (hg : g = 𝟙 a) (hh : h = 𝟙 b) (e : g ≫ l = l ≫ h) (e' : r ≫ g = h ≫ r) :
    mateEquiv adj adj (eqToHom e) = eqToHom e' := by
  subst hg hh
  have := mateEquiv_unitors adj
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso] at this
  simpa using this

/-- The exchange map of a square with identities for two opposite sides. -/
theorem isIso_mateEquiv_of_id_sides {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {g : a ⟶ a}
    {h : b ⟶ b} (hg : g = 𝟙 a) (hh : h = 𝟙 b) (e : l ≫ h = g ≫ l) :
    IsIso (mateEquiv adj adj (eqToIso e).inv) := by
  rw [eqToIso.inv, mateEquiv_eqToHom_of_id_sides adj hg hh _ (by simp [hg, hh])]
  infer_instance

/-- The exchange map of a pasted square is invertible if those of its two pieces are. -/
theorem isIso_mateEquiv_vcomp {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) {g : a ⟶ e} {h : b ⟶ f}
    (hg : g = g₁ ≫ g₂) (hh : h = h₁ ≫ h₂) (e₁ : l₁ ≫ h₁ = g₁ ≫ l₂) (e₂ : l₂ ≫ h₂ = g₂ ≫ l₃)
    (e : l₁ ≫ h = g ≫ l₃) (i₁ : IsIso (mateEquiv adj₁ adj₂ (eqToIso e₁).inv))
    (i₂ : IsIso (mateEquiv adj₂ adj₃ (eqToIso e₂).inv)) :
    IsIso (mateEquiv adj₁ adj₃ (eqToIso e).inv) := by
  subst hg hh
  have : (eqToIso e).inv = leftAdjointSquare.vcomp (eqToIso e₁).inv (eqToIso e₂).inv := by
    simp [leftAdjointSquare.vcomp, Strict.associator_eqToIso]
  rw [this, mateEquiv_vcomp _ adj₂, rightAdjointSquare.vcomp]
  infer_instance

/-- The exchange map of a pasted square is invertible if those of its two pieces are. -/
theorem isIso_mateEquiv_hcomp {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : d ⟶ e} {r₂ : e ⟶ d} {l₃ : b ⟶ c} {r₃ : c ⟶ b}
    {l₄ : e ⟶ f} {r₄ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄)
    {l : a ⟶ c} {l' : d ⟶ f} (hl : l = l₁ ≫ l₃) (hl' : l' = l₂ ≫ l₄) (e₁ : l₁ ≫ h = g ≫ l₂)
    (e₂ : l₃ ≫ k = h ≫ l₄) (e : l ≫ k = g ≫ l')
    (i₁ : IsIso (mateEquiv adj₁ adj₂ (eqToIso e₁).inv))
    (i₂ : IsIso (mateEquiv adj₃ adj₄ (eqToIso e₂).inv)) :
    ∃ (r : c ⟶ a) (r' : f ⟶ d) (adj : l ⊣ r) (adj' : l' ⊣ r'),
      IsIso (mateEquiv adj adj' (eqToIso e).inv) := by
  subst hl hl'
  refine ⟨_, _, adj₁.comp adj₃, adj₂.comp adj₄, ?_⟩
  have : (eqToIso e).inv = leftAdjointSquare.hcomp (eqToIso e₁).inv (eqToIso e₂).inv := by
    simp [leftAdjointSquare.hcomp, Strict.associator_eqToIso]
  rw [this, mateEquiv_hcomp, rightAdjointSquare.hcomp]
  infer_instance

end Strict

end ComplementaryLemmas
