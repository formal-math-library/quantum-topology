/-
Exactness of a cochain that is exact on every level of a family of intervals.
-/
import Canon.Lemmas.Combinatorics.FlagSurfaceCover
import Mathlib.Data.Rat.Floor
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Windows of levels

Every point of a surface given by flags has an interval of levels, every side one inside those of
its ends, and the sides of every polygon have a level in common.  If closed rational cochains are
exact, a cochain with values in `ZMod 2` that is exact on the points and sides of each level is
exact.  The potential is extended level by level: the disagreement with the next level splits, by
rational exactness, into a function constant on the sides below and one constant on the sides of
the next level, and rounding the two in opposite directions gives such a splitting modulo two.

## Main results

* `FlagSurface.isExact_of_levels`.
-/

open Equiv StateCircles

namespace FlagSurface

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- Rounding in opposite directions keeps an integral sum. -/
theorem floor_add_ceil {u v : ℚ} {z : ℤ} (h : u + v = z) : ⌊u⌋ + ⌈v⌉ = z := by
  rw [show v = ((z : ℤ) : ℚ) + -u by linarith, Int.ceil_intCast_add, Int.ceil_neg]
  ring

/-- **A cochain that is exact on every level is exact**, when closed rational cochains are
exact and the sides of every polygon have the level `m` in common. -/
theorem isExact_of_levels [Finite Φ] (h₀ : ∀ φ, r₀ (r₀ φ) = φ) (h₀₂ : ∀ φ, r₀ (r₂ φ) = r₂ (r₀ φ))
    (hrat : ∀ w : Φ → ℚ, IsCochain r₀ r₂ w → IsClosed r₀ r₁ w → IsExact r₀ r₁ r₂ w)
    {lo hi elo ehi m : Φ → ℤ} (hlo₁ : ∀ φ, lo (r₁ φ) = lo φ) (hlo₂ : ∀ φ, lo (r₂ φ) = lo φ)
    (hhi₁ : ∀ φ, hi (r₁ φ) = hi φ) (hhi₂ : ∀ φ, hi (r₂ φ) = hi φ)
    (helo₀ : ∀ φ, elo (r₀ φ) = elo φ) (helo₂ : ∀ φ, elo (r₂ φ) = elo φ)
    (hehi₀ : ∀ φ, ehi (r₀ φ) = ehi φ)
    (hm₀ : ∀ φ, m (r₀ φ) = m φ) (hm₁ : ∀ φ, m (r₁ φ) = m φ)
    (hlo : ∀ φ, lo φ ≤ elo φ) (hhi : ∀ φ, ehi φ ≤ hi φ)
    (hm : ∀ φ, elo φ ≤ m φ ∧ m φ ≤ ehi φ) {ω : Φ → ZMod 2}
    (hlevel : ∀ c : ℤ, ∃ Q : Φ → ZMod 2,
      (∀ φ, lo φ ≤ c → c ≤ hi φ → Q (r₁ φ) = Q φ ∧ Q (r₂ φ) = Q φ) ∧
        ∀ φ, elo φ ≤ c → c ≤ ehi φ → Q (r₀ φ) = Q φ + ω φ) :
    IsExact r₀ r₁ r₂ ω := by
  classical
  obtain ⟨low, hlow⟩ := (Set.finite_range elo).bddBelow
  obtain ⟨top, htop⟩ := (Set.finite_range elo).bddAbove
  suffices key : ∀ n : ℕ, ∃ R : Φ → ZMod 2, (∀ φ, R (r₁ φ) = R φ) ∧ (∀ φ, R (r₂ φ) = R φ) ∧
      ∀ φ, elo φ ≤ low - 1 + n → R (r₀ φ) = R φ + ω φ by
    obtain ⟨R, hR₁, hR₂, hR⟩ := key (top - low + 1).toNat
    refine ⟨R, hR₁, hR₂, fun φ => ?_⟩
    have h1 : elo φ ≤ top := htop ⟨φ, rfl⟩
    rw [hR φ (by omega), add_sub_cancel_left]
  intro n
  induction n with
  | zero => exact ⟨0, fun _ => rfl, fun _ => rfl, fun φ h => absurd (hlow ⟨φ, rfl⟩) (by omega)⟩
  | succ n ih =>
    obtain ⟨R, hR₁, hR₂, hR⟩ := ih
    set c : ℤ := low - 1 + n
    obtain ⟨Q, hQ, hQ₀⟩ := hlevel (c + 1)
    have hlo₀ : ∀ φ, elo φ ≤ c → lo (r₀ φ) ≤ c := fun φ h => (hlo _).trans ((helo₀ φ).trans_le h)
    have hhi₀ : ∀ φ, ehi φ ≤ hi (r₀ φ) := fun φ => (hehi₀ φ).symm.trans_le (hhi _)
    let g : Φ → ℤ := fun φ => ((R φ + Q φ).val : ℤ)
    let F : Φ → ℚ := fun φ => if lo φ ≤ c ∧ c < hi φ then (g φ : ℚ) else 0
    have hF₁ : ∀ φ, F (r₁ φ) = F φ := fun φ => by
      simp only [F, g, hlo₁, hhi₁]
      split_ifs with h
      · rw [hR₁, (hQ φ (by omega) (by omega)).1]
      · rfl
    have hF₂ : ∀ φ, F (r₂ φ) = F φ := fun φ => by
      simp only [F, g, hlo₂, hhi₂]
      split_ifs with h
      · rw [hR₂, (hQ φ (by omega) (by omega)).2]
      · rfl
    have hK : ∀ φ, elo φ ≤ c → c < ehi φ → F (r₀ φ) = F φ := fun φ h1 h2 => by
      have e1 := hlo₀ φ h1
      have e2 := hhi₀ φ
      have e3 := hhi φ
      have e4 := hlo φ
      simp only [F, g]
      rw [if_pos ⟨e1, by omega⟩, if_pos ⟨by omega, by omega⟩, hR φ h1, hQ₀ φ (by omega) (by omega),
        add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    let w : Φ → ℚ := fun φ => if elo φ ≤ c then F (r₀ φ) - F φ else 0
    have hw : IsCochain r₀ r₂ w := by
      refine ⟨fun φ => ?_, fun φ => ?_⟩ <;> simp only [w]
      · rw [helo₀, h₀]
        split_ifs <;> simp
      · rw [helo₂, h₀₂, hF₂, hF₂]
    have hwcl : IsClosed r₀ r₁ w := by
      refine isClosed_of_exists (P := fun φ => if m φ ≤ c then F φ else 0)
        (fun φ => by simp only [hm₁, hF₁]) fun φ => ?_
      have := hm φ
      simp only [w, hm₀]
      split_ifs with h1 h2 h2
      · rfl
      · rw [hK φ h1 (by omega), sub_self, sub_zero]
      · omega
      · rw [sub_zero]
    obtain ⟨G, hG₁, hG₂, hG⟩ := hrat w hw hwcl
    refine ⟨fun φ => if lo φ ≤ c then R φ + ((⌊F φ - G φ⌋ : ℤ) : ZMod 2)
      else if lo φ ≤ c + 1 ∧ c + 1 ≤ hi φ then Q φ + ((⌈G φ⌉ : ℤ) : ZMod 2) else 0,
      fun φ => ?_, fun φ => ?_, fun φ hφ => ?_⟩
    · simp only [hlo₁, hhi₁, hR₁, hG₁, hF₁]
      split_ifs with h1 h2
      · rfl
      · rw [(hQ φ h2.1 h2.2).1]
      · rfl
    · simp only [hlo₂, hhi₂, hR₂, hG₂, hF₂]
      split_ifs with h1 h2
      · rfl
      · rw [(hQ φ h2.1 h2.2).2]
      · rfl
    rw [Nat.cast_succ, ← add_assoc] at hφ
    have hwφ := hG φ
    simp only [w] at hwφ
    show ite _ _ _ = ite _ _ _ + _
    have e0 := hlo φ
    have e1 := hhi φ
    have e2 := hm φ
    by_cases h : elo φ ≤ c
    · rw [if_pos h] at hwφ
      rw [if_pos (hlo₀ φ h), if_pos (e0.trans h), hR φ h,
        show F (r₀ φ) - G (r₀ φ) = F φ - G φ by linarith]
      ring
    · rw [if_neg h] at hwφ
      have e3 := hhi₀ φ
      have e5 : lo (r₀ φ) ≤ c + 1 := (hlo _).trans ((helo₀ φ).trans_le hφ)
      have hval : ∀ ψ, lo ψ ≤ c + 1 → c + 1 ≤ hi ψ →
          ((if lo ψ ≤ c then R ψ + ((⌊F ψ - G ψ⌋ : ℤ) : ZMod 2)
            else if lo ψ ≤ c + 1 ∧ c + 1 ≤ hi ψ then Q ψ + ((⌈G ψ⌉ : ℤ) : ZMod 2) else 0) : ZMod 2) =
            Q ψ + ((⌈G ψ⌉ : ℤ) : ZMod 2) := by
        intro ψ h1 h2
        rw [if_pos (And.intro h1 h2)]
        split_ifs with hl
        · have hsum : ⌊F ψ - G ψ⌋ + ⌈G ψ⌉ = g ψ := floor_add_ceil (by
            simp only [F, if_pos (show lo ψ ≤ c ∧ c < hi ψ from ⟨hl, by omega⟩), sub_add_cancel])
          have hsum' := congrArg (fun z : ℤ => (z : ZMod 2)) hsum
          simp only [Int.cast_add, g, Int.cast_natCast, ZMod.natCast_zmod_val] at hsum'
          exact (by decide : ∀ a b r q : ZMod 2, a + b = r + q → r + a = q + b) _ _ _ _ hsum'
        · rfl
      rw [hval _ e5 (by omega), hval _ (by omega) (by omega), hQ₀ φ (by omega) (by omega),
        show G (r₀ φ) = G φ by linarith]
      ring

end FlagSurface
