/-
The value of a chain of framed unknots coloured by U(N).
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.ChainSign
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.AlternantChain

/-!
# The value of a chain coloured by `U(N)`

A chain is a list of framings `a`, each with the parity `d` of the colours of its component, which
lie in `d/2 + ℤ` modulo the level `l`.  When the parities satisfy the condition of a characteristic
vector, the sum over the colours of a chain hanging from colours `x` is an explicit constant times
the determinant of the kernel of the first column of the chain.  Its phase is the number `R / P`
times the squared length of the half sum of the roots, and its modulus the root of `lⁿ / |P|`.

## Main definitions

* `ChernSimons.chainDetValue`: the sum over the colours.
* `ChernSimons.ChainAdmissible`: the condition on the parities.

## Main results

* `ChernSimons.chainDetValue_eq`: the value of a chain.
-/

noncomputable section

open Finset Canon Matrix
open WRT (chainSign chainMatrix_cons det_chainMatrix_eq_one)

namespace ChernSimons

variable {N : ℕ}

/-- The sum over the colours of a chain that hangs from the colours `x`. -/
def chainDetValue (l : ℕ) : List (ℤ × ℤ) → (Fin N → ℚ) → ℂ
  | [], x => (Matrix.of fun i j => expPiI (-(2 * x i * rootHalf j) / l)).det
  | (a, d) :: cs, x => ∑ c : Fin N → Fin l,
      (∏ i, expPiI ((a : ℚ) * (((c i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
        (Matrix.of fun i j => expPiI (-(2 * x i * (((c j : ℕ) : ℚ) + d / 2)) / l)).det *
        chainDetValue l cs fun i => ((c i : ℕ) : ℚ) + d / 2

/-- The parity of the first component of a chain, that of `N - 1` past its end. -/
def headParity (N : ℕ) : List (ℤ × ℤ) → ℤ
  | [] => (N : ℤ) - 1
  | (_, d) :: _ => d

/-- The parities of a chain hanging from a component of parity `dx` satisfy the equations of a
characteristic vector: at each component `a (d + l)` plus the two neighbours is even. -/
def ChainAdmissible (N l : ℕ) : List (ℤ × ℤ) → ℤ → Prop
  | [], _ => True
  | (a, d) :: cs, dx => Even (a * (d + l) + headParity N cs + dx) ∧ ChainAdmissible N l cs d

/-- The squared length of the half sum of the roots. -/
theorem sum_rootHalf_sq : ∑ j : Fin N, rootHalf j ^ 2 = (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 := by
  refine Rat.cast_injective (α := ℂ) ?_
  push_cast
  rw [← SinhGaussian.sum_centred_sq]
  refine sum_congr rfl fun j _ => ?_
  rw [rootHalf, SinhGaussian.centred]
  push_cast
  ring

/-- **The value of a chain coloured by `U(N)`.** -/
theorem chainDetValue_eq {l : ℕ} (hl : 0 < l) : ∀ {cs : List (ℤ × ℤ)} {dx : ℤ},
    (∀ t, t <:+ cs.map Prod.fst → chainMatrix t 0 0 ≠ 0) → ChainAdmissible N l cs dx →
    Even (chainMatrix (cs.map Prod.fst) 0 0 * headParity N cs +
        chainMatrix (cs.map Prod.fst) 1 0 * dx +
        l * chainMatrix (cs.map Prod.fst) 0 0 * chainMatrix (cs.map Prod.fst) 1 0 +
        ((N : ℤ) - 1)) ∧
      ∀ x : Fin N → ℚ, (∀ i, ∃ e : ℤ, x i * 2 = e ∧ Even (e + dx)) →
        chainDetValue l cs x = (N.factorial : ℂ) ^ cs.length *
          ((Real.sqrt ((l : ℝ) ^ cs.length / (chainMatrix (cs.map Prod.fst) 0 0).natAbs) : ℂ) *
            Complex.exp (Real.pi * Complex.I / 4 * chainSign (cs.map Prod.fst))) ^ N *
          expPiI ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 *
            ((chainMatrix (cs.map Prod.fst) 0 1 : ℚ) / chainMatrix (cs.map Prod.fst) 0 0) / l) *
          (Matrix.of fun i j => chainKernel l (chainMatrix (cs.map Prod.fst) 0 0)
            (chainMatrix (cs.map Prod.fst) 1 0) (headParity N cs) (rootHalf j) (x i)).det := by
  intro cs
  induction cs with
  | nil =>
    intro dx _ _
    have h1 : chainMatrix ([] : List ℤ) = 1 := rfl
    refine ⟨?_, fun x _ => ?_⟩
    · simp [h1, headParity]
    · simp [h1, chainDetValue, chainSign, chainKernel_one_zero, headParity]
  | cons ad cs ih =>
    obtain ⟨a, d⟩ := ad
    intro dx ht hadm
    obtain ⟨hpar, hadm'⟩ := hadm
    have ht' : ∀ t, t <:+ cs.map Prod.fst → chainMatrix t 0 0 ≠ 0 := fun t h =>
      ht t (h.trans (List.suffix_cons a _))
    obtain ⟨hI, hval⟩ := ih ht' hadm'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := chainMatrix_cons a (cs.map Prod.fst)
    have hA0 := ht _ (List.suffix_refl ((((a, d) :: cs) : List (ℤ × ℤ)).map Prod.fst))
    have hp : chainMatrix (cs.map Prod.fst) 0 0 ≠ 0 := ht' _ (List.suffix_refl _)
    have hdet := det_chainMatrix_eq_one (cs.map Prod.fst)
    rw [det_fin_two] at hdet
    simp only [List.map_cons] at hA0 ⊢
    rw [h₁] at hA0
    rw [h₁, h₂, h₃, chainSign, h₁]
    set p := chainMatrix (cs.map Prod.fst) 0 0 with hpdef
    set q := chainMatrix (cs.map Prod.fst) 1 0
    set R := chainMatrix (cs.map Prod.fst) 0 1
    set V := chainMatrix (cs.map Prod.fst) 1 1
    set ε := headParity N cs
    have hε : Even (ε + a * d + a * l + dx) := by
      rw [show ε + a * d + a * l + dx = a * (d + l) + ε + dx by ring]; exact hpar
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := even_chainKernel_step a d hε hI
      exact ⟨i, by simp only [headParity]; linarith⟩
    choose e he hee using hx
    have hstep := sum_tuples_twist_mul_det_chainKernel (N := N) hl hp a d hA0 e
      (fun i => by
        obtain ⟨u, hu⟩ := hε
        obtain ⟨v, hv⟩ := hee i
        exact ⟨u + v - dx, by linarith⟩) hI he (y := rootHalf)
      (fun j => ⟨_, rootHalf_mul_two j, (j : ℤ), by ring⟩)
    rw [chainDetValue]
    have hinner : ∀ c : Fin N → Fin l,
        chainDetValue l cs (fun i => ((c i : ℕ) : ℚ) + d / 2) = _ := fun c =>
      hval _ fun i => ⟨2 * (c i : ℕ) + d, by push_cast; ring, (c i : ℕ) + d, by ring⟩
    simp only [hinner]
    rw [sum_congr rfl fun c _ => mul_left_comm _ _ _, ← mul_sum, hstep, sum_rootHalf_sq]
    have hsq : Real.sqrt ((l : ℝ) ^ cs.length / p.natAbs) *
        Real.sqrt ((l : ℝ) * p.natAbs / (a * p - q).natAbs) =
        Real.sqrt ((l : ℝ) ^ (cs.length + 1) / (a * p - q).natAbs) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have : (p.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hp)
      field_simp
      ring
    have hph : (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 * ((R : ℚ) / p) / l +
        -((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12) / (l * p * ((a * p - q : ℤ) : ℚ)) =
        (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 * (((a * R - V : ℤ) : ℚ) / ((a * p - q : ℤ) : ℚ)) / l := by
      have hd : (p : ℚ) * V - R * q = 1 := by exact_mod_cast hdet
      have : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
      have : ((a * p - q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hA0
      push_cast at this ⊢
      have : (p : ℚ) * a - q ≠ 0 := by rwa [mul_comm]
      field_simp
      linear_combination ((N : ℚ) * ((N : ℚ) ^ 2 - 1)) * hd
    rw [← hph, AddChar.map_add_eq_mul, List.length_cons, ← hsq, pow_succ,
      Complex.ofReal_mul, Int.cast_add, mul_add, Complex.exp_add]
    simp only [headParity]
    ring

end ChernSimons

end
