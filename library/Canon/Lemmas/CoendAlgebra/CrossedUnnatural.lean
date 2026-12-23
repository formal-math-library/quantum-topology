/-
A family of automorphisms of two crossed sets beside the unit that is not natural.
-/
import Canon.Lemmas.CoendAlgebra.CrossedCharacter

/-!
# An unnatural loop

For the crossed sets of `ℤ/3` the automorphisms of `(𝟙 ⊗ a) ⊗ b` that are the identity when `a`
is dual to `b` and the translation of `b` by a generator otherwise are not natural in `a`.
-/

open CategoryTheory MonoidalCategory MomentMapModels

noncomputable section

namespace CategoryTheory.CrossedRel

/-- The identity when `a` is a right dual of `b`, and the translation of `b` otherwise. -/
def unnaturalLoop (a b : CrossedRel (Multiplicative (ZMod 3))) :
    (𝟙_ (CrossedRel (Multiplicative (ZMod 3))) ⊗ a) ⊗ b ≅
      (𝟙_ (CrossedRel (Multiplicative (ZMod 3))) ⊗ a) ⊗ b :=
  open scoped Classical in
  if Nonempty (ExactPairing b a) then Iso.refl _
  else whiskerLeftIso (𝟙_ _ ⊗ a) ((translate (Multiplicative.ofAdd (1 : ZMod 3))).app b)

/-- At dual pairs the family is the identity. -/
theorem unnaturalLoop_dual (a b : CrossedRel (Multiplicative (ZMod 3))) [ExactPairing b a] :
    unnaturalLoop a b = Iso.refl _ :=
  if_pos ⟨inferInstance⟩

/-- The unit is no right dual of the free crossed set on a point of degree `1`, whose group has
three elements. -/
theorem not_exactPairing_orbit_unit :
    ¬ Nonempty (ExactPairing (orbit (1 : Multiplicative (ZMod 3))) (𝟙_ (CrossedRel (Multiplicative (ZMod 3))))) := by
  rintro ⟨P⟩
  let X : CrossedRel (Multiplicative (ZMod 3)) := orbit 1
  let i : 𝟙_ (CrossedRel (Multiplicative (ZMod 3))) ≅ dual X :=
    rightDualIso P (exactPairingDual X)
  have h : ∀ x y : Multiplicative (ZMod 3), x = y := fun x y => by
    obtain ⟨⟨⟩, hx, -⟩ : Hom.rel (i.inv ≫ i.hom) x x := by rw [i.inv_hom_id]; exact rfl
    obtain ⟨⟨⟩, -, hy⟩ : Hom.rel (i.inv ≫ i.hom) y y := by rw [i.inv_hom_id]; exact rfl
    have h' : Hom.rel (i.inv ≫ i.hom) x y := ⟨PUnit.unit, hx, hy⟩
    rw [i.inv_hom_id] at h'
    exact h'
  exact absurd (h 1 (Multiplicative.ofAdd (1 : ZMod 3))) (by decide)

/-- The family does not commute with the map that relates the point to every element of the dual
of the free crossed set. -/
theorem unnaturalLoop_not_natural :
    ¬ ∀ {a a' b b' : CrossedRel (Multiplicative (ZMod 3))} (f : a ⟶ a') (g : b ⟶ b'),
      ((𝟙_ _ ◁ f) ⊗ₘ g) ≫ (unnaturalLoop a' b').hom =
        (unnaturalLoop a b).hom ≫ ((𝟙_ _ ◁ f) ⊗ₘ g) := by
  intro h
  let X : CrossedRel (Multiplicative (ZMod 3)) := orbit 1
  let f : 𝟙_ (CrossedRel (Multiplicative (ZMod 3))) ⟶ dual X :=
    (⟨fun _ _ => True, fun {_ y} _ => by
        exact (show ∀ t : Multiplicative (ZMod 3), 1 = (t * 1 * t⁻¹)⁻¹ by intro t; simp) y, fun _ _ _ _ => trivial⟩ : Hom (𝟙_ (CrossedRel (Multiplicative (ZMod 3)))) (dual X))
  have h' := h f (𝟙 X)
  rw [@unnaturalLoop_dual (dual X) X (exactPairingDual X), unnaturalLoop, if_neg not_exactPairing_orbit_unit] at h'
  have hr : Hom.rel (((𝟙_ _ ◁ f) ⊗ₘ 𝟙 X) ≫ (Iso.refl _).hom)
      (((PUnit.unit, PUnit.unit), 1) : (PUnit × PUnit) × Multiplicative (ZMod 3))
      (((PUnit.unit, 1), 1) : (PUnit × Multiplicative (ZMod 3)) × Multiplicative (ZMod 3)) :=
    ⟨_, ⟨⟨rfl, trivial⟩, rfl⟩, rfl⟩
  rw [h'] at hr
  obtain ⟨q, ⟨-, hq⟩, -, hq'⟩ := hr
  have hq₁ : Multiplicative.ofAdd (1 : ZMod 3) * 1 = q.2 := hq
  have hq₂ : q.2 = (1 : Multiplicative (ZMod 3)) := hq'
  rw [hq₂] at hq₁
  revert hq₁
  decide

end CategoryTheory.CrossedRel
