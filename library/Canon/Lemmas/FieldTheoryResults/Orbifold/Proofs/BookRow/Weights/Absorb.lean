/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.LineMaps
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.Step

/-!
# Coupons that absorb endomorphisms of the lines before them

The two triangles that a flip replaces are two legs of its coupon, above or below it by the sign
and the order of the flip.  A coupon absorbs endomorphisms of those lines at these legs.

## Main definitions

* `FieldTheoryResults.Orbifold.IsKept`, `FieldTheoryResults.Orbifold.keptValue`: triangles no flip has replaced yet.
* `FieldTheoryResults.Orbifold.lineLeg`: which lower face of a flip a leg of its coupon is.
* `FieldTheoryResults.Orbifold.absorbCoupon`: the coupon with the endomorphisms at those legs.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### Kept triangles -/

section Kept

variable {V : Type*} {N : ℕ}

/-- None of the first `m` flips replaces the triangle `x`. -/
def IsKept (L : List (Flip V N)) (m : ℕ) (x : Fin N) : Prop :=
  ∀ f ∈ L.take m, ∀ c, f.pair c ≠ x

instance (L : List (Flip V N)) (m : ℕ) (x : Fin N) : Decidable (IsKept L m x) :=
  inferInstanceAs (Decidable (∀ f ∈ L.take m, ∀ c, f.pair c ≠ x))

/-- Of no flips all triangles are kept. -/
theorem isKept_zero (L : List (Flip V N)) (x : Fin N) : IsKept L 0 x := by
  simp [IsKept]

/-- Flips after renaming keep the renamed triangles. -/
theorem isKept_map {W : Type*} {M : ℕ} (e : V → W) (ι : Fin N ↪ Fin M) (L : List (Flip V N))
    (m : ℕ) (j : Fin N) : IsKept (L.map (Flip.map e ι)) m (ι j) ↔ IsKept L m j := by
  simp [IsKept, ← List.map_take, Flip.map, ι.injective.eq_iff]

variable {α : Type*} [One α]

/-- The value at a triangle that is still kept, and one elsewhere. -/
def keptValue (g : Fin N → α) (L : List (Flip V N)) (m : ℕ) (x : Fin N) : α :=
  if IsKept L m x then g x else 1

end Kept

/-! ### The legs of a coupon -/

/-- **The lower face that is the leg** at the place `p` above or below a coupon, if one is. -/
def lineLeg (ρ : Equiv.Perm (Fin 4)) (P top : Bool) (p : Fin 2) : Option Bool :=
  let hit := fun c => legTop (if P then -1 else 1) (lowerFace ρ c).rev == top &&
    legPos (lowerFace ρ c).rev == p
  if hit false then some false else if hit true then some true else none

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The endomorphism at a leg. -/
def legValue (ρ : Equiv.Perm (Fin 4)) (P : Bool) (h : Bool → End X) (top : Bool) (p : Fin 2) :
    End X :=
  (lineLeg ρ P top p).elim 1 h

/-- **The coupon with the endomorphisms `h` at the legs of the two lower faces.** -/
def absorbCoupon (ρ : Equiv.Perm (Fin 4)) (P : Bool) (h : Bool → End X) (t : X ⊗ X ⟶ X ⊗ X) :
    X ⊗ X ⟶ X ⊗ X :=
  ((legValue ρ P h false 0 : X ⟶ X) ⊗ₘ (legValue ρ P h false 1 : X ⟶ X)) ≫ t ≫
    ((legValue ρ P h true 0 : X ⟶ X) ⊗ₘ (legValue ρ P h true 1 : X ⟶ X))

/-- Without endomorphisms the coupon stays. -/
theorem absorbCoupon_one (ρ : Equiv.Perm (Fin 4)) (P : Bool) (t : X ⊗ X ⟶ X ⊗ X) :
    absorbCoupon ρ P (fun _ => (1 : End X)) t = t := by
  have e : ∀ top p, legValue ρ P (fun _ => (1 : End X)) top p = 𝟙 X := fun top p => by
    simp only [legValue]
    cases lineLeg ρ P top p <;> rfl
  rw [absorbCoupon, e, e, e, e, id_tensorHom_id, Category.id_comp, Category.comp_id]

/-! ### The turned coupons -/

section Turned

variable {ρ : Equiv.Perm (Fin 4)} {P : Bool} {h : Bool → End X} {t : X ⊗ X ⟶ X ⊗ X}

/-- The endomorphisms at the four legs, read from the table of the legs. -/
theorem absorbCoupon_eq {l₀ l₁ m₀ m₁ : Option Bool}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [l₀, l₁, m₀, m₁]) :
    absorbCoupon ρ P h t =
      ((l₀.elim (1 : End X) h : X ⟶ X) ⊗ₘ (l₁.elim (1 : End X) h : X ⟶ X)) ≫ t ≫
      ((m₀.elim (1 : End X) h : X ⟶ X) ⊗ₘ (m₁.elim (1 : End X) h : X ⟶ X)) := by
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨h₀, h₁, h₂, h₃⟩ := e
  simp only [absorbCoupon, legValue, h₀, h₁, h₂, h₃]

variable [RightRigidCategory C]

/-- Two lines without endomorphisms. -/
theorem signedEnd_pair_one (b b' : Bool) {u v : End X} (hu : u = 1) (hv : v = 1) :
    (signedEnd (X := X) u b ⊗ₘ signedEnd (X := X) v b') = 𝟙 _ := by
  subst hu hv
  exact (congrArg₂ (fun p q => p ⊗ₘ q) (signedEnd_id b) (signedEnd_id b')).trans
    (id_tensorHom_id _ _)

/-- Endomorphisms behind the coupon as it stands. -/
theorem plain_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [none, none, some c, some d]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v true) ≫ absorbCoupon ρ P h t =
      t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r true) := by
  subst hl hr
  refine (congrArg (· ≫ absorbCoupon ρ P h t) (signedEnd_pair_one true true hu hv)).trans
    ((Category.id_comp _).trans ((absorbCoupon_eq e).trans ?_))
  show ((𝟙 X : X ⟶ X) ⊗ₘ 𝟙 X) ≫ t ≫ _ = _
  rw [id_tensorHom_id, Category.id_comp]
  rfl

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Endomorphisms behind a turn to the right. -/
theorem rightTurn_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [none, some d, none, some c]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u false ⊗ₘ signedEnd (X := X) v true) ≫
        rightTurn θ X (absorbCoupon ρ P h t) =
      rightTurn θ X t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, rightTurn_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

/-- Endomorphisms behind a turn to the left. -/
theorem leftTurn_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [some c, none, some d, none]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v false) ≫
        leftTurn θ X (absorbCoupon ρ P h t) =
      leftTurn θ X t ≫ (signedEnd (X := X) l false ⊗ₘ signedEnd (X := X) r true) := by
  rw [signedEnd_pair_one _ _ hu hv, leftTurn_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

/-- Endomorphisms behind half a turn. -/
theorem halfTurn_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [some d, some c, none, none]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u false ⊗ₘ signedEnd (X := X) v false) ≫
        halfTurn θ X (absorbCoupon ρ P h t) =
      halfTurn θ X t ≫ (signedEnd (X := X) l false ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, halfTurn_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def, MonoidalCategory.tensorHom_def']

/-- Endomorphisms behind the saddle. -/
theorem saddleTurn_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [none, some d, some c, none]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v false) ≫
        saddleTurn θ X (absorbCoupon ρ P h t) =
      saddleTurn θ X t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, saddleTurn_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

/-- Endomorphisms behind the other saddle. -/
theorem saddleTurnBack_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [none, some d, some c, none]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v false) ≫
        saddleTurnBack θ X (absorbCoupon ρ P h t) =
      saddleTurnBack θ X t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, saddleTurnBack_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

/-- Endomorphisms behind two turns to the left about a crossing. -/
theorem crossTurn_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [some d, none, none, some c]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v false) ≫
        crossTurn θ X (absorbCoupon ρ P h t) =
      crossTurn θ X t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, crossTurn_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

/-- Endomorphisms behind two turns to the right about a crossing. -/
theorem crossTurnBack_absorb {c d : Bool} {u v l r : End X}
    (e : [lineLeg ρ P false 0, lineLeg ρ P false 1, lineLeg ρ P true 0, lineLeg ρ P true 1] =
      [some d, none, none, some c]) (hu : u = 1) (hv : v = 1) (hl : l = h c) (hr : r = h d) :
    (signedEnd (X := X) u true ⊗ₘ signedEnd (X := X) v false) ≫
        crossTurnBack θ X (absorbCoupon ρ P h t) =
      crossTurnBack θ X t ≫ (signedEnd (X := X) l true ⊗ₘ signedEnd (X := X) r false) := by
  rw [signedEnd_pair_one _ _ hu hv, crossTurnBack_legs, absorbCoupon_eq e, hl, hr]
  simp [End.one_def]

end Turned

end FieldTheoryResults.Orbifold

end
