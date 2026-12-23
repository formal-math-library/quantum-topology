/-
Leaves in plat form under clasped arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.DoubleLeaves
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair

/-!
# Leaves in plat form

A morphism from the ends of the product and a row of arcs, the leaves, is a plat when it is a
morphism to bands, a pure braid of the bands and of the legs of the leaves, and caps on the
leaves beside a morphism from the bands.  A pure braid is put on the leaves by arcs which carry
it on their first legs and are clasped with them.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.plug`: a morphism of the leaves with a braid put on them.
* `FiniteTypeFoundations.LinkedRings.legsList`, `legsIso`, `capsList`: legs and caps.
* `FiniteTypeFoundations.LinkedRings.leafPlat`: a plat.
* `FiniteTypeFoundations.LinkedRings.splitArc`, `IsSplitting`: arcs split by middle cups.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The legs of `n` arcs as bands. -/
def legsList (s s' : C) : ℕ → List C
  | 0 => []
  | n + 1 => s :: s' :: legsList s s' n

omit [Category.{v} C] [MonoidalCategory C] in
theorem length_legsList (s s' : C) : ∀ n, (legsList s s' n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    simp only [legsList, List.length_cons, length_legsList s s' n]
    omega

/-- The product of the legs is the object of the arcs. -/
def legsIso (s s' : C) : ∀ n, prodList (legsList s s' n) ≅ arcsObj s s' n
  | 0 => Iso.refl _
  | n + 1 =>
    show s ⊗ (s' ⊗ prodList (legsList s s' n)) ≅ (s ⊗ s') ⊗ arcsObj s s' n from
    whiskerLeftIso s (whiskerLeftIso s' (legsIso s s' n)) ≪≫ (α_ s s' _).symm

/-- One cap on each arc of a row. -/
def capsList {s s' : C} : ∀ {n}, (Fin n → (s ⊗ s' ⟶ 𝟙_ C)) → (arcsObj s s' n ⟶ 𝟙_ C)
  | 0, _ => 𝟙 _
  | _ + 1, κ => (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom

/-- An arc split in two by a cup between its legs. -/
def splitArc {s s' : C} (η' : 𝟙_ C ⟶ s' ⊗ s) :
    ∀ {n}, Fin n → (arcsObj s s' n ⟶ arcsObj s s' (n + 1))
  | m + 1, ⟨0, _⟩ =>
    show (s ⊗ s') ⊗ arcsObj s s' m ⟶ (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' m) from
    (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ arcsObj s s' m ⊗≫
      𝟙 ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' m))
  | m + 1, ⟨i + 1, h⟩ =>
    show (s ⊗ s') ⊗ arcsObj s s' m ⟶ (s ⊗ s') ⊗ arcsObj s s' (m + 1) from
    (s ⊗ s') ◁ splitArc η' (⟨i, by omega⟩ : Fin m)

/-- A row of arcs split any number of times. -/
inductive IsSplitting {s s' : C} (η' : 𝟙_ C ⟶ s' ⊗ s) :
    ∀ {m n}, (arcsObj s s' m ⟶ arcsObj s s' n) → Prop
  | refl (m : ℕ) : IsSplitting η' (𝟙 (arcsObj s s' m))
  | step {m n : ℕ} {j : arcsObj s s' m ⟶ arcsObj s s' n} (hj : IsSplitting η' j) (i : Fin n) :
    IsSplitting η' (j ≫ splitArc η' i)

variable [BraidedCategory C] {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {Z T : C}

/-- A morphism of the leaves with the pure braid `c` on arcs clasped with them. -/
def plug {n : ℕ} (c : ↥(PureBraidGroup n)) (W : Z ⊗ arcsObj s s' n ⟶ T) : Z ⟶ T :=
  (ρ_ Z).inv ≫ Z ◁ clasped η ev n (braidMap (List.replicate n s) List.length_replicate c) ≫ W

/-- A plat: `ι` to the bands `L`, the pure braid `x` of them and the legs, then `τ` beside the
caps `κ`. -/
def leafPlat {L : List C} {n N : ℕ} (hN : (L ++ legsList s s' n).length = N)
    (ι : Z ⟶ prodList L) (x : ↥(PureBraidGroup N)) (τ : prodList L ⟶ T)
    (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) : Z ⊗ arcsObj s s' n ⟶ T :=
  (ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom ≫
    braidMap (L ++ legsList s s' n) hN x ≫ (appendIso L (legsList s s' n)).inv ≫
      (τ ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom

end FiniteTypeFoundations.LinkedRings

end
