import Canon.CategoryTheory.Bicategory.Monoidal.UniqueSerreTrivialisation
import Canon.Lemmas.Bicategory.CalabiYauTransport

/-!
# Unique trivialisations of the Serre automorphism and Calabi–Yau objects

The trivialisations of the Serre automorphism of an object `X`, formed with given duality data, are
a torsor under the automorphisms of the identity of `X`.  So there is exactly one for all duality
data when `X` underlies a Calabi–Yau object and its identity has no automorphism but the identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

variable {C : SymMonBicat.{w, v, u}}

/-- An object has a unique trivialisation of its Serre automorphism exactly when it underlies a
Calabi–Yau object and its identity has no automorphism but the identity. -/
theorem hasUniqueSerreTrivialisation_iff (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔
      (∃ X : C.CalabiYauObject, X.dual.pair.left = x) ∧ ∀ a : 𝟙 x ≅ 𝟙 x, a = Iso.refl (𝟙 x) := by
  constructor
  · rintro ⟨⟨P, rfl, ⟨Q, hQ, hev⟩, hP⟩, h⟩
    obtain ⟨-, r, -, ⟨adj⟩⟩ := hQ P.ev hev
    obtain ⟨⟨t⟩, ht⟩ := h ⟨P, r, adj⟩ rfl
    refine ⟨⟨⟨⟨P, r, adj⟩, ⟨P, rfl, ⟨Q, hQ, hev⟩, hP⟩, t⟩, rfl⟩, fun a => ?_⟩
    have h' : t ≪≫ a = t ≪≫ Iso.refl _ := (ht _).trans (ht _).symm
    exact Iso.ext ((cancel_epi t.hom).1 (congrArg Iso.hom h'))
  · rintro ⟨⟨X, rfl⟩, ha⟩
    refine ⟨X.fullyDualizable, fun D hD => ?_⟩
    obtain ⟨f, hf⟩ : ∃ f : X.dual.pair.left ⟶ D.pair.left, IsEquivalence f :=
      hD ▸ ⟨𝟙 _, IsEquivalence.id _⟩
    obtain ⟨t, -, -⟩ := X.existsUnique_triv_isCompatible D (hD ▸ X.fullyDualizable) hf
    refine ⟨⟨⟨t⟩, fun s => ?_⟩⟩
    rw [← hD] at ha
    exact Iso.ext (((Iso.inv_comp_eq t).1 (congrArg Iso.hom (ha (t.symm ≪≫ s)))).trans
      (Category.comp_id _))

end CategoryTheory.Bicategory.SymMonBicat
