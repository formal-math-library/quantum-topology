/-
Morphisms carried to the sources of equivalences along a commuting square of functors.
-/
import Mathlib.CategoryTheory.Equivalence

/-!
# Transport along inverses of equivalences

In a square of functors `Λ ⋙ Φ ≅ p ⋙ Λ'` with `Λ` and `Λ'` equivalences, an isomorphism
`a ≅ Φ b` gives an isomorphism of the preimages `Λ'⁻¹ a ≅ p (Λ⁻¹ b)`, naturally, and compatibly
with composition of squares.

## Main definitions

* `CategoryTheory.inverseTransport`: the isomorphism of the preimages.

## Main results

* `CategoryTheory.inverseTransport_natural`, `CategoryTheory.inverseTransport_comp`.
-/

namespace CategoryTheory

variable {X X' X'' E E' E'' : Type*} [Category X] [Category X'] [Category X''] [Category E]
  [Category E'] [Category E''] {Λ : X ⥤ E} {Λ' : X' ⥤ E'} {Λ'' : X'' ⥤ E''}
  [Λ.IsEquivalence] [Λ'.IsEquivalence] [Λ''.IsEquivalence] {Φ : E ⥤ E'} {Ψ : E' ⥤ E''}
  {Ω : E ⥤ E''} {p : X ⥤ X'} {q : X' ⥤ X''} {r : X ⥤ X''}

variable (Λ) in
/-- An object and the image of its preimage under an equivalence. -/
noncomputable def mapInvIso (a : E) : Λ.obj (Λ.inv.obj a) ≅ a :=
  Λ.asEquivalence.counitIso.app a

theorem map_inv_map_mapInvIso {a a' : E} (u : a ⟶ a') :
    Λ.map (Λ.inv.map u) ≫ (mapInvIso Λ a').hom = (mapInvIso Λ a).hom ≫ u :=
  Λ.asEquivalence.counitIso.hom.naturality u

theorem mapInvIso_inv_map {a a' : E} (u : a ⟶ a') :
    u ≫ (mapInvIso Λ a').inv = (mapInvIso Λ a).inv ≫ Λ.map (Λ.inv.map u) :=
  Λ.asEquivalence.counitIso.inv.naturality u

/-- An isomorphism `a ≅ Φ b` carried to the preimages along a square of equivalences. -/
noncomputable def inverseTransport (c : Λ ⋙ Φ ≅ p ⋙ Λ') {a : E'} {b : E} (η : a ≅ Φ.obj b) :
    Λ'.inv.obj a ≅ p.obj (Λ.inv.obj b) :=
  Λ'.preimageIso (mapInvIso Λ' a ≪≫ η ≪≫
    Φ.mapIso (mapInvIso Λ b).symm ≪≫ c.app (Λ.inv.obj b))

theorem map_inverseTransport_hom (c : Λ ⋙ Φ ≅ p ⋙ Λ') {a : E'} {b : E} (η : a ≅ Φ.obj b) :
    Λ'.map (inverseTransport c η).hom = (mapInvIso Λ' a).hom ≫ η.hom ≫
      Φ.map (mapInvIso Λ b).inv ≫ c.hom.app (Λ.inv.obj b) :=
  Λ'.map_preimage _

theorem inverseTransport_natural (c : Λ ⋙ Φ ≅ p ⋙ Λ') {a a' : E'} {b b' : E}
    (η : a ≅ Φ.obj b) (η' : a' ≅ Φ.obj b') (u : a ⟶ a') (v : b ⟶ b')
    (h : u ≫ η'.hom = η.hom ≫ Φ.map v) :
    Λ'.inv.map u ≫ (inverseTransport c η').hom =
      (inverseTransport c η).hom ≫ p.map (Λ.inv.map v) := by
  refine Λ'.map_injective ?_
  have h₂ := c.hom.naturality (Λ.inv.map v)
  have h₃ := congrArg Φ.map (mapInvIso_inv_map (Λ := Λ) v)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp] at h₂ h₃
  simp only [Functor.map_comp, map_inverseTransport_hom, Category.assoc]
  rw [reassoc_of% (map_inv_map_mapInvIso (Λ := Λ') u), reassoc_of% h, reassoc_of% h₃, h₂]

/-- The preimages of two isomorphisms in turn, through two squares, are the preimages of the
composite through a third square compatible with them. -/
theorem inverseTransport_comp (c : Λ ⋙ Φ ≅ p ⋙ Λ') (c' : Λ' ⋙ Ψ ≅ q ⋙ Λ'')
    (c'' : Λ ⋙ Ω ≅ r ⋙ Λ'') (φ : Ω ≅ Φ ⋙ Ψ) (γ : r ≅ p ⋙ q)
    (hc : ∀ x, c''.hom.app x ≫ Λ''.map (γ.hom.app x) =
      φ.hom.app (Λ.obj x) ≫ Ψ.map (c.hom.app x) ≫ c'.hom.app (p.obj x))
    {a : E''} {a' : E'} {b : E} (η' : a ≅ Ψ.obj a') (η : a' ≅ Φ.obj b) (η'' : a ≅ Ω.obj b)
    (h : η'.hom ≫ Ψ.map η.hom = η''.hom ≫ φ.hom.app b) :
    (inverseTransport c' η').hom ≫ q.map (inverseTransport c η).hom =
      (inverseTransport c'' η'').hom ≫ γ.hom.app (Λ.inv.obj b) := by
  refine Λ''.map_injective ?_
  have h₁ := c'.hom.naturality (inverseTransport c η).hom
  have h₂ := φ.hom.naturality (mapInvIso Λ b).inv
  have h₃ := hc (Λ.inv.obj b)
  simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  simp only [Functor.map_comp, map_inverseTransport_hom, Category.assoc]
  rw [← h₁, h₃, reassoc_of% h₂, ← reassoc_of% h, map_inverseTransport_hom]
  simp

end CategoryTheory
