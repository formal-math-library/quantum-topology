/-
The reflection of the torus that exchanges the left side and the upper side of a room.
-/
import Canon.Lemmas.FerromagneticPoint.BalancedGate
import Canon.Lemmas.FerromagneticPoint.WindowErrors

/-!
# A reflection of the torus

The reflection `(x, y) ↦ (a - y, a - x)` of the torus exchanges the left side and the upper side of
a square room.  It carries events, told sets and errors from one side to the other.

## Main definitions

* `AdditionalLemmas.RandomBond.flipFace`: the reflection of the faces.
* `AdditionalLemmas.RandomBond.flipBond`: the reflection of the bonds.

## Main results

* `AdditionalLemmas.RandomBond.edgeFaces_flipBond`: the faces at a reflected bond.
* `AdditionalLemmas.RandomBond.noiseMean_mul_setError_flip`: a reflected relative sign.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The reflection `(x, y) ↦ (a - y, a - x)` of the faces. -/
def flipFace {L : ℕ} (a : ZMod L) (v : ZMod L × ZMod L) : ZMod L × ZMod L :=
  (a - v.2, a - v.1)

/-- What the reflection `(x, y) ↦ (a - y, a - x)` of the faces does to the bonds. -/
def flipBond {L : ℕ} (a : ZMod L) (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L × Fin 2 :=
  if e.2.2 = 0 then (a - e.2.1 + 1, a - e.1, 1) else (a - e.2.1, a - e.1 + 1, 0)

variable {L : ℕ} (a : ZMod L)

/-- Two reflections. -/
theorem flipFace_flipFace (v : ZMod L × ZMod L) : flipFace a (flipFace a v) = v := by
  simp [flipFace]

/-- Two reflections. -/
theorem flipBond_flipBond (e : ZMod L × ZMod L × Fin 2) : flipBond a (flipBond a e) = e := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i <;> simp [flipBond] <;> ring

/-- The faces at a reflected bond. -/
theorem edgeFaces_flipBond (e : ZMod L × ZMod L × Fin 2) :
    edgeFaces L (flipBond a e) = (Prod.map (flipFace a) (flipFace a) (edgeFaces L e)).swap := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i <;> simp [flipBond, edgeFaces, flipFace] <;> ring

/-- Bonds in a reflected window. -/
theorem flipBond_mem_inside {e : ZMod L × ZMod L × Fin 2} {W : Set (ZMod L × ZMod L)} :
    flipBond a e ∈ inside (edgeFaces L) W ↔ e ∈ inside (edgeFaces L) (flipFace a ⁻¹' W) := by
  simp only [inside, Set.mem_ofPred_eq, edgeFaces_flipBond, Prod.fst_swap, Prod.snd_swap,
    Prod.map_fst, Prod.map_snd, Set.mem_preimage, and_comm]

/-- A reflected box. -/
theorem flipFace_mem_box {x y x₁ x₂ y₁ y₂ : ℕ} (hx : x₂ ≤ x + y ∧ x₂ < L) (hy : y₂ ≤ x + y ∧ y₂ < L)
    (hx₁ : x₁ ≤ x + y ∧ x + y < x₁ + L) (hy₁ : y₁ ≤ x + y ∧ x + y < y₁ + L)
    {v : ZMod L × ZMod L} : flipFace ((x + y : ℕ) : ZMod L) v ∈ box L x₁ x₂ y₁ y₂ ↔
      v ∈ box L (x + y - y₂) (x + y - y₁) (x + y - x₂) (x + y - x₁) := by
  have : NeZero L := ⟨by omega⟩
  have key : ∀ {z₁ z₂ : ℕ} (w : ZMod L), z₂ ≤ x + y → z₂ < L → z₁ ≤ x + y → x + y < z₁ + L →
      (z₁ ≤ (((x + y : ℕ) : ZMod L) - w).val ∧ (((x + y : ℕ) : ZMod L) - w).val ≤ z₂ ↔
        x + y - z₂ ≤ w.val ∧ w.val ≤ x + y - z₁) := fun {z₁ z₂} w h₁ h₂ h₃ h₄ => by
    have h₅ : ((((x + y : ℕ) : ZMod L) - w).val : ℤ) + w.val = (x + y : ℕ) +
        L * (((((x + y : ℕ) : ZMod L) - w).val + w.val - (x + y : ℕ)) / L) := by
      rw [Int.mul_ediv_cancel', add_sub_cancel]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id', id, id]
      ring
    generalize (((((x + y : ℕ) : ZMod L) - w).val + w.val - (x + y : ℕ)) / L : ℤ) = k at h₅
    have h₆ := ZMod.val_lt (((x + y : ℕ) : ZMod L) - w)
    have h₇ := ZMod.val_lt w
    generalize (((x + y : ℕ) : ZMod L) - w).val = u at *
    rcases lt_trichotomy k 0 with h₈ | rfl | h₈
    · have : (L : ℤ) * k ≤ -L := by nlinarith
      omega
    · omega
    · have : (L : ℤ) ≤ L * k := by nlinarith
      omega
  rw [mem_box, mem_box, flipFace, key _ hx.1 hx.2 hx₁.1 hx₁.2, key _ hy.1 hy.2 hy₁.1 hy₁.2,
    and_comm]

variable [NeZero L]

/-- The mean of a reflected function. -/
theorem noiseMean_flip (Q : ZMod L × ZMod L × Fin 2 → ℝ)
    (f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ) :
    noiseMean Q (fun t => f (t ∘ flipBond a)) = noiseMean (Q ∘ flipBond a) f :=
  noiseMean_comp (Function.Involutive.toPerm _ (flipBond_flipBond a)) (fun _ => rfl) f

/-- A reflected relative sign. -/
theorem setError_flip {Q : ZMod L × ZMod L × Fin 2 → ℝ} (hQ : ∀ e, 0 < Q e ∧ Q e < 1)
    (A S : Set (ZMod L × ZMod L)) (t : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    setError (edgeFaces L) (Q ∘ flipBond a) (flipFace a ⁻¹' A) (flipFace a ⁻¹' S)
      (t ∘ flipBond a) = setError (edgeFaces L) Q A S t := by
  have hQ' : ∀ e, 0 < (Q ∘ flipBond a) e ∧ (Q ∘ flipBond a) e < 1 := fun e => hQ _
  have h₁ := toldRatio_comp (ends := edgeFaces L) (ends' := edgeFaces L) (S := Set.univ)
    (K := A ∪ S) (U := A) (K' := flipFace a ⁻¹' A ∪ flipFace a ⁻¹' S) (U' := flipFace a ⁻¹' A)
    (φ := flipFace a) hQ hQ' (Function.Involutive.injective (flipBond_flipBond a)).injOn
    (fun _ _ => rfl) (fun e _ => .inr (edgeFaces_flipBond a e))
    (Function.Involutive.injective (flipFace_flipFace a)).injOn (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) t
  rw [Set.image_univ, (Function.Involutive.surjective (flipBond_flipBond a)).range_eq] at h₁
  have h₂ : ∀ P : ZMod L × ZMod L × Fin 2 → ℝ, seen P Set.univ = P := fun P =>
    funext fun e => if_pos (Set.mem_univ e)
  rw [h₂, h₂] at h₁
  rw [setError_eq hQ', setError_eq hQ, h₁]

/-- **A reflected event** and a reflected relative sign. -/
theorem noiseMean_mul_setError_flip {Q : ZMod L × ZMod L × Fin 2 → ℝ}
    (hQ : ∀ e, 0 < Q e ∧ Q e < 1) (f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ)
    (A S : Set (ZMod L × ZMod L)) :
    noiseMean Q (fun t => f (t ∘ flipBond a) * setError (edgeFaces L) Q A S t) =
      noiseMean (Q ∘ flipBond a) fun t => f t * setError (edgeFaces L) (Q ∘ flipBond a)
        (flipFace a ⁻¹' A) (flipFace a ⁻¹' S) t := by
  rw [← noiseMean_flip]
  exact congrArg _ (funext fun t => by rw [setError_flip a hQ])

end AdditionalLemmas.RandomBond
