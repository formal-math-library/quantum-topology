/-
Naturality of the inverse of a natural family of squares.
-/
import Canon.Lemmas.Bicategory.Companions.Natural

/-!
# Naturality of inverse squares

Let two squares have inverse cores over inverse tight morphisms.  If the square in one direction
commutes with a pair of 2-morphisms, so does the square in the other direction: their pasting is
the identity square, which commutes with every 2-morphism, and whiskering by a companion with an
inverse is faithful.

## Main results

* `CategoryTheory.Bicategory.Companions.naturality₂_of_inverse`.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a b c a' b' : B}

/-- Whiskering on the left by a companion with a left inverse is faithful. -/
theorem whiskerLeft_companion_injective {φ : K.Tight a b} {ψ : K.Tight b a}
    (h : K.trans ψ φ = K.refl b) {g g' : b ⟶ c} {η θ : g ⟶ g'}
    (e : K.companion φ ◁ η = K.companion φ ◁ θ) : η = θ := by
  have key : ∀ ξ : g ⟶ g', 𝟙 b ◁ ξ = (K.cancelIso h).inv ▷ g ≫
      (α_ _ _ _).hom ≫ K.companion ψ ◁ K.companion φ ◁ ξ ≫ (α_ _ _ _).inv ≫
        (K.cancelIso h).hom ▷ g' := fun ξ => by
    rw [← comp_whiskerLeft_assoc, whisker_exchange, inv_hom_whiskerRight_assoc]
  have h' : 𝟙 b ◁ η = 𝟙 b ◁ θ := by rw [key η, key θ, e]
  simpa using h'

/-- The square with the inverse core commutes with a pair of 2-morphisms when the square does. -/
theorem naturality₂_of_inverse {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {θ : f' ⟶ g'}
    {φ : K.Tight a a'} {ψ : K.Tight b b'} {φ' : K.Tight a' a} {ψ' : K.Tight b' b}
    {p : K.Core f f'} {q : K.Core g g'} {p' : K.Core f' f} {q' : K.Core g' g}
    (hp : K.IsOver φ ψ p) (hq : K.IsOver φ ψ q) (hp' : K.IsOver φ' ψ' p')
    (hq' : K.IsOver φ' ψ' q') (hφ : K.trans φ φ' = K.refl a) (hψ : K.trans ψ ψ' = K.refl b)
    (hφ' : K.trans φ' φ = K.refl a') (hpp : K.transCore p p' = K.idCore f)
    (hqq : K.transCore q q' = K.idCore g)
    (h : η ▷ K.companion ψ ≫ (K.cell φ ψ q hq).hom =
      (K.cell φ ψ p hp).hom ≫ K.companion φ ◁ θ) :
    θ ▷ K.companion ψ' ≫ (K.cell φ' ψ' q' hq').hom =
      (K.cell φ' ψ' p' hp').hom ≫ K.companion φ' ◁ η := by
  have ep := (((K.isSquare_cell hp).paste (K.isSquare_cell hp')).congr hpp).modification
    (K.isSquare_idNat f) (K.cancelIso hφ).hom (K.cancelIso hψ).hom
  have eq := (((K.isSquare_cell hq).paste (K.isSquare_cell hq')).congr hqq).modification
    (K.isSquare_idNat g) (K.cancelIso hφ).hom (K.cancelIso hψ).hom
  -- the pasted squares commute with `η`, as identity squares do
  have hpaste : η ▷ (K.companion ψ ≫ K.companion ψ') ≫
      (pasteNat (K.cell φ ψ q hq) (K.cell φ' ψ' q' hq')).hom =
      (pasteNat (K.cell φ ψ p hp) (K.cell φ' ψ' p' hp')).hom ≫
        (K.companion φ ≫ K.companion φ') ◁ η := by
    rw [← cancel_mono ((K.cancelIso hφ).hom ▷ g), Category.assoc, Category.assoc, ← eq,
      whisker_exchange, ← reassoc_of% ep, ← whisker_exchange_assoc]
    simp [idNat]
  refine K.whiskerLeft_companion_injective hφ' ?_
  rw [← cancel_epi ((α_ f (K.companion ψ) (K.companion ψ')).inv ≫
      (K.cell φ ψ p hp).hom ▷ K.companion ψ' ≫ (α_ _ _ _).hom),
    ← cancel_mono (α_ (K.companion φ) (K.companion φ') g).inv]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hpaste
  calc _ = (α_ f (K.companion ψ) (K.companion ψ')).inv ≫
        ((K.cell φ ψ p hp).hom ≫ K.companion φ ◁ θ) ▷ K.companion ψ' ≫ (α_ _ _ _).hom ≫
          K.companion φ ◁ (K.cell φ' ψ' q' hq').hom ≫ (α_ _ _ _).inv := by simp
    _ = η ▷ (K.companion ψ ≫ K.companion ψ') ≫
        (α_ g (K.companion ψ) (K.companion ψ')).inv ≫
          (K.cell φ ψ q hq).hom ▷ K.companion ψ' ≫ (α_ _ _ _).hom ≫
            K.companion φ ◁ (K.cell φ' ψ' q' hq').hom ≫ (α_ _ _ _).inv := by
      rw [← h]; simp
    _ = _ := by rw [hpaste]; simp

end CategoryTheory.Bicategory.Companions
