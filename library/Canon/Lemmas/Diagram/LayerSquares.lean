/-
The squares of the dots at models.
-/
import Canon.Lemmas.Diagram.LayerModels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# The squares of the dots at models

A model above the empty row is made by adding a pair to a model.  The dots away from the new pair
are carried from the model below, and the squares of neighbouring dots agree.  So the squares of
all dots at models vanish as soon as that of the first dot of a pair added to the empty row does.
The latter holds when the morphism of that square at the object vanishes.

## Main results

* `Diagram.LayerFunctors.dotEnd_sq_eq_zero`: the field `square` of `HasModels`.
* `Diagram.LayerFunctors.dotEnd_sq_eq_zero_of_comp_eq_zero`: from a vanishing morphism.
-/

open CategoryTheory Limits

namespace Diagram.LayerFunctors

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {F : LayerFunctors.{w, v, v'} K C} {Base : C 0 → Prop}

/-- A dot that squares to zero does so at an isomorphic object. -/
theorem dotEnd_sq_eq_zero_of_iso (B : List LayerStep) {n : ℕ} {X Y : C n} (e : X ≅ Y) {p : ℕ × ℕ}
    (h : F.dotEnd B Y p * F.dotEnd B Y p = 0) : F.dotEnd B X p * F.dotEnd B X p = 0 := by
  refine LinearMap.ext fun v => ((F.along B n).mapIso e).toLinearEquiv.injective ?_
  show ((F.along B n).map e.hom).hom _ = ((F.along B n).map e.hom).hom _
  rw [Module.End.mul_apply, ← StepFunctors.dotEnd_map, ← StepFunctors.dotEnd_map,
    ← Module.End.mul_apply, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A dot that squares to zero under an added pair does so over it, if that pair carries it. -/
theorem dotEnd_sq_eq_zero_of_carried {s : LayerStep} {B : List LayerStep} {k a a' : ℕ} {X : C k}
    (hc : F.dotEnd (s :: B) X (B.length + 1, a) = F.dotEnd (s :: B) X (B.length, a'))
    (h : F.dotEnd (s :: B) X (B.length + 1, a) * F.dotEnd (s :: B) X (B.length + 1, a) = 0) :
    F.dotEnd B ((F.step s k).obj X) (B.length, a') *
      F.dotEnd B ((F.step s k).obj X) (B.length, a') = 0 := by
  rw [hc, StepFunctors.dotEnd_cons s B X le_rfl] at h
  exact h

/-- **The squares of the dots at models vanish**, given that added pairs carry the dots at
models, that neighbouring dots have equal squares there and that the square of the first dot of a
pair over the empty row vanishes. -/
theorem dotEnd_sq_eq_zero
    (hcarry : ∀ {i : ℕ} {B : List LayerStep} {k a : ℕ} {Y : C k},
      IsLayerPath (.inl (false, i) :: B) k → F.IsModel Base k Y → a < k →
        F.dotEnd (.inl (false, i) :: B) Y (B.length + 1, a) =
          F.dotEnd (.inl (false, i) :: B) Y (B.length, if a < i then a else a + 2))
    (hnext : ∀ {n : ℕ} {X : C n}, F.IsModel Base n X → ∀ a, a + 1 < n →
      ∀ (B : List LayerStep), IsLayerPath B n →
        F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) =
          F.dotEnd B X (B.length, a + 1) * F.dotEnd B X (B.length, a + 1))
    (hbase : ∀ X, Base X → ∀ (B : List LayerStep), IsLayerPath B 2 →
      F.dotEnd B ((F.flat.pairUp 0 0).obj X) (B.length, 0) *
        F.dotEnd B ((F.flat.pairUp 0 0).obj X) (B.length, 0) = 0)
    (n : ℕ) (X : C n) (hX : F.IsModel Base n X) :
    ∀ a, a < n → ∀ (B : List LayerStep), IsLayerPath B n →
      F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) = 0 := by
  induction hX with
  | base => intro a ha; omega
  | @pairUp n i X₀ Y hX₀ hi hY ih =>
    have hY' : F.IsModel Base (n + 2) Y := .pairUp hX₀ hi hY
    obtain ⟨e⟩ := hY
    intro a ha B hB
    -- all squares are that of one place
    have hchain : ∀ b, b < n + 2 → F.dotEnd B Y (B.length, b) * F.dotEnd B Y (B.length, b) =
        F.dotEnd B Y (B.length, 0) * F.dotEnd B Y (B.length, 0) := by
      intro b
      induction b with
      | zero => exact fun _ => rfl
      | succ b ihb => exact fun hb => (hnext hY' b hb B hB).symm.trans (ihb (by omega))
    suffices ∃ b, b < n + 2 ∧ F.dotEnd B Y (B.length, b) * F.dotEnd B Y (B.length, b) = 0 by
      obtain ⟨b, hb, h⟩ := this
      rw [hchain a ha, ← hchain b hb, h]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : i = 0 := by omega
      refine ⟨0, by omega, dotEnd_sq_eq_zero_of_iso B e ?_⟩
      cases hX₀ with
      | base hX₁ h =>
        obtain ⟨f⟩ := h
        exact dotEnd_sq_eq_zero_of_iso B ((F.flat.pairUp 0 0).mapIso f) (hbase _ hX₁ B hB)
    · have hW : IsLayerPath (.inl (false, i) :: B) n := ⟨⟨hi, rfl⟩, hB⟩
      refine ⟨if 0 < i then 0 else 2, by split_ifs <;> omega, dotEnd_sq_eq_zero_of_iso B e ?_⟩
      exact dotEnd_sq_eq_zero_of_carried (hcarry hW hX₀ hn) (ih 0 hn _ hW)

/-- Dots with one composite with their shifts have one square in every value. -/
theorem dotEnd_sq_eq_of_comp_eq (B : List LayerStep) {n a b : ℕ} {X : C n}
    (h : (F.dot n a).app X ≫ (F.shift n).map ((F.dot n a).app X) =
      (F.dot n b).app X ≫ (F.shift n).map ((F.dot n b).app X)) :
    F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) =
      F.dotEnd B X (B.length, b) * F.dotEnd B X (B.length, b) :=
  congrArg ModuleCat.Hom.hom (show (F.dotAt B n (B.length, a)).app X ≫
      (F.dotAt B n (B.length, a)).app X =
    (F.dotAt B n (B.length, b)).app X ≫ (F.dotAt B n (B.length, b)).app X by
      rw [F.dotAt_comp_bottom, F.dotAt_comp_bottom, h])

variable [∀ n, HasZeroMorphisms (C n)] [∀ s n, (F.step s n).PreservesZeroMorphisms]
  [∀ n, (F.value n).PreservesZeroMorphisms]

/-- The functor of a word keeps zero. -/
theorem along_map_zero : ∀ (B : List LayerStep) (n : ℕ) (X Y : C n),
    (F.along B n).map (0 : X ⟶ Y) = 0
  | [], n, X, Y => (F.value n).map_zero X Y
  | s :: B, n, X, Y => by
    show (F.along B _).map ((F.step s n).map (0 : X ⟶ Y)) = 0
    rw [Functor.map_zero]
    exact along_map_zero B _ _ _

/-- **A dot whose composite with its shift vanishes at an object squares to zero there in every
value.** -/
theorem dotEnd_sq_eq_zero_of_comp_eq_zero (B : List LayerStep) {n a : ℕ} {X : C n}
    (h : (F.dot n a).app X ≫ (F.shift n).map ((F.dot n a).app X) = 0) :
    F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) = 0 := by
  refine congrArg ModuleCat.Hom.hom (show (F.dotAt B n (B.length, a)).app X ≫
    (F.dotAt B n (B.length, a)).app X = 0 from ?_)
  rw [F.dotAt_comp_bottom, h, along_map_zero, zero_comp]

end Diagram.LayerFunctors
