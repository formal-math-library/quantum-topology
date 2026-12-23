/-
The arrows of the homotopy category of a Segal space.
-/
import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.Lemmas.HigherCat.InvertibleTriangle

/-!
# Arrows of the homotopy category of a Segal space

Composites exist and are unique, identities are units and invertible arrows compose.

* `FusionFieldTheory.Converse.exists_isComposite`: existence of composites.
* `FusionFieldTheory.Converse.eq_id_of_isComposite_left`,
  `FusionFieldTheory.Converse.eq_id_of_isComposite_right`: cancelling an identity.
* `FusionFieldTheory.Converse.exists_isComposite_isIso`: composites of invertible arrows.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FusionFieldTheory.Converse

variable {Y : SimplicialObject SSet.{u}} (h : IsSegalSpace Y)

include h

/-- Composable arrows of the homotopy category of a Segal space have a composite. -/
theorem exists_isComposite {u v : HoArrow Y} (huv : u.tgt = v.src) :
    ∃ w, HoArrow.IsComposite u v w := by
  obtain ⟨x, y, a⟩ := u
  obtain ⟨y', z, b⟩ := v
  change y = y' at huv
  subst huv
  obtain ⟨c, hc, -⟩ := SegalComposition.existsUnique h a b
  exact ⟨⟨x, z, c⟩, x, y, z, a, b, c, hc, rfl, rfl, rfl⟩

/-- An arrow followed by an identity is itself, so if it gives an identity it is one. -/
theorem eq_id_of_isComposite_left {u : HoArrow Y} {x : (Y _⦋0⦌) _⦋0⦌}
    (hu : HoArrow.IsComposite u (HoArrow.id x) (HoArrow.id x)) : u = HoArrow.id x := by
  obtain ⟨ht, hs, -⟩ := hu.endpoints
  obtain ⟨a, b, c⟩ := u
  change b = x at ht
  change x = a at hs
  subst ht hs
  exact HoArrow.IsComposite.unique_of_isSegalSpace h
    (⟨b, b, b, c, _, c, SegalComposition.id_right h c, rfl, rfl, rfl⟩ :
      HoArrow.IsComposite _ (HoArrow.id b) _) hu

/-- An identity followed by an arrow is that arrow, so if it gives an identity the arrow is
one. -/
theorem eq_id_of_isComposite_right {u : HoArrow Y} {x : (Y _⦋0⦌) _⦋0⦌}
    (hu : HoArrow.IsComposite (HoArrow.id x) u (HoArrow.id x)) : u = HoArrow.id x := by
  obtain ⟨hs, -, ht⟩ := hu.endpoints
  obtain ⟨a, b, c⟩ := u
  change x = a at hs
  change x = b at ht
  subst ht hs
  exact HoArrow.IsComposite.unique_of_isSegalSpace h
    (⟨x, x, x, _, c, c, SegalComposition.id_left h c, rfl, rfl, rfl⟩ :
      HoArrow.IsComposite (HoArrow.id x) _ _) hu

/-- The class of an invertible arrow is an isomorphism. -/
theorem isIso_class {x y : (Y _⦋0⦌) _⦋0⦌} {a : SSet.π₀ (mapSpace Y x y)}
    (ha : HoArrow.IsIso (⟨x, y, a⟩ : HoArrow Y)) :
    IsIso (X := (⟨x⟩ : SegalPoint h)) (Y := ⟨y⟩) a := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := ha
  obtain ⟨p, q, r, a₁, b₁, c₁, hc, e₁, e₂, e₃⟩ := hv
  cases e₁
  cases e₃
  obtain ⟨p', q', r', a₂, b₂, c₂, hc', e₁', e₂', e₃'⟩ := hv'
  cases e₂'
  cases e₃'
  let g : (⟨y⟩ : SegalPoint h) ⟶ ⟨x⟩ := b₁
  let g' : (⟨y⟩ : SegalPoint h) ⟶ ⟨x⟩ := a₂
  let f : (⟨x⟩ : SegalPoint h) ⟶ ⟨y⟩ := a
  have h₁ : f ≫ g = 𝟙 _ := SegalPoint.comp_eq hc
  have h₂ : g' ≫ f = 𝟙 _ := SegalPoint.comp_eq hc'
  have hg : g' = g := by rw [← Category.comp_id g', ← h₁, reassoc_of% h₂]
  exact ⟨g, h₁, hg ▸ h₂⟩

/-- Composable invertible arrows have an invertible composite. -/
theorem exists_isComposite_isIso {u v : HoArrow Y} (hu : u.IsIso) (hv : v.IsIso)
    (huv : u.tgt = v.src) : ∃ w, HoArrow.IsComposite u v w ∧ w.IsIso := by
  obtain ⟨x, y, a⟩ := u
  obtain ⟨y', z, b⟩ := v
  change y = y' at huv
  subst huv
  let f : (⟨x⟩ : SegalPoint h) ⟶ ⟨y⟩ := a
  let g : (⟨y⟩ : SegalPoint h) ⟶ ⟨z⟩ := b
  have : IsIso f := isIso_class h hu
  have : IsIso g := isIso_class h hv
  exact ⟨⟨x, z, f ≫ g⟩, ⟨x, y, z, a, b, _, SegalPoint.isComposite_comp f g, rfl, rfl, rfl⟩,
    ⟨⟨z, x, inv (f ≫ g)⟩, x, z, x, _, _, _,
      (SegalPoint.comp_eq_iff (f ≫ g) _ _).1 (IsIso.hom_inv_id _), rfl, rfl, rfl⟩,
    ⟨⟨z, x, inv (f ≫ g)⟩, z, x, z, _, _, _,
      (SegalPoint.comp_eq_iff (inv (f ≫ g)) _ _).1 (IsIso.inv_hom_id _), rfl, rfl, rfl⟩⟩

end FusionFieldTheory.Converse
