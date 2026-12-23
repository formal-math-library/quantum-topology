import Canon.CobordismGeneral.Generation.Proofs.Classes.ChartJets
import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Mathlib.Analysis.Convex.Basic

/-!
# The slope conditions of the steps

At the new points of a step of index `k` the differentials of the rows are paired with the rows of
the framing, that is the labels projected to the nonpositive directions, and the pairing is to be
positive on the nonzero vectors on which the Hessian is not positive.  At a birth the last framing
row is replaced by the kernel vector times its cubic term, which differs from the last row cleared
of the negative directions by a positive factor, and the last row is to rise along the kernel as
the cubic term does.  At `k = n + 1` the pairing is asked only where the untimed first framing row
vanishes.

The conditions are asked of all negative projections of rank `k`, hence of nothing where there is
none, and are convex in the differential of the times, of which they read only the lower ones.

## Main definitions

* `CobordismGeneral.CriticalData.morsePairing`, `birthPairing`: the pairings.
* `CobordismGeneral.CriticalData.IsMorseSlope k`: the condition of the step of Morse
  points of index `k`.
* `CobordismGeneral.CriticalData.IsBirthSlope j`: that of births of indices `j`, `j + 1`.

## Main results

* `CobordismGeneral.Generation.convex_isMorseSlope`, `convex_isBirthSlope`.
* `CobordismGeneral.Generation.isMorseSlope_congr`, `isBirthSlope_congr`: only lower times count.
* `CobordismGeneral.Generation.isKernelDetermined_isMorseSlope`,
  `isKernelDetermined_isBirthSlope`.
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.CriticalData

open Generation

variable {n k j : ℕ}

variable (J : CriticalData (n + 1))

/-- The rows of times paired with the framing rows at a Morse point of index `k`. -/
def morsePairing (hk : k ≤ n + 1) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Coord (n + 1)) : ℝ :=
  ∑ i : Fin k, J.slope u (rowDir i) * (P *ᵥ J.label (i.castLE hk) ⬝ᵥ u)

/-- The rows of times paired with the framing rows at a birth of indices `j` and `j + 1`, the last
one being the kernel vector times its cubic term. -/
def birthPairing (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v u : Coord (n + 1)) :
    ℝ :=
  ∑ i : Fin j, J.slope u (rowDir i.castSucc) *
      (P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u) +
    J.slope u (rowDir (Fin.last j)) * ((v ⬝ᵥ u) * J.cubic v)

/-- The framing rows without a time vanish at a vector: at `j = n` the first one, otherwise none. -/
def IsTimed (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u : Coord (n + 1)) : Prop :=
  ∀ i : Fin (j + 1), n + i < j + 1 → P *ᵥ J.label (i.castLE (Nat.succ_le_succ hj)) ⬝ᵥ u = 0

/-- The slope condition of the step of Morse points of index `k`: at the top index nothing. -/
def IsMorseSlope (k : ℕ) : Prop :=
  ∀ (h : k ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    IsNegativeProjection J.hessianMatrix k P → ∀ u, u ≠ 0 → J.hessian u u ≤ 0 →
      0 < J.morsePairing (h.trans n.le_succ) P u

/-- The slope condition of the step of births of indices `j` and `j + 1`. In dimension one there
is no lower time and nothing is asked. -/
def IsBirthSlope (j : ℕ) : Prop :=
  ∀ (h : j ≤ n), 0 < n → ∀ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Coord (n + 1)),
    IsNegativeProjection J.hessianMatrix (j + 1) P → P *ᵥ v = v → v ⬝ᵥ v = 1 →
      (∀ w, J.hessian v w = 0) →
        (∀ u, u ≠ 0 → J.hessian u u ≤ 0 → J.IsTimed h P u → 0 < J.birthPairing h P v u) ∧
          0 < J.slope v (rowDir (Fin.last j)) * J.cubic v

/-- The Morse pairing is linear in the differential of the times. -/
theorem morsePairing_slope (hk : k ≤ n + 1) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Coord (n + 1)) (a b : ℝ) (S T : Coord (n + 1) → Coord (n + 1)) :
    morsePairing { J with slope := a • S + b • T } hk P u =
      a * morsePairing { J with slope := S } hk P u +
        b * morsePairing { J with slope := T } hk P u := by
  simp only [morsePairing, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The birth pairing is linear in the differential of the times. -/
theorem birthPairing_slope (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v u : Coord (n + 1)) (a b : ℝ) (S T : Coord (n + 1) → Coord (n + 1)) :
    birthPairing { J with slope := a • S + b • T } hj P v u =
      a * birthPairing { J with slope := S } hj P v u +
        b * birthPairing { J with slope := T } hj P v u := by
  simp only [birthPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_ <;> ring

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

variable {n k j : ℕ}

open CriticalData

variable (J : CriticalData (n + 1))

/-- The Morse slope condition is convex in the differential of the times. -/
theorem convex_isMorseSlope (k : ℕ) :
    Convex ℝ {T : Coord (n + 1) → Coord (n + 1) | IsMorseSlope { J with slope := T } k} := by
  intro S hS T hT a b ha hb hab h P hP u hu hneg
  rw [morsePairing_slope]
  exact (convex_Ioi (0 : ℝ)) (hS h P hP u hu hneg) (hT h P hP u hu hneg) ha hb hab

/-- The birth slope condition is convex in the differential of the times. -/
theorem convex_isBirthSlope (j : ℕ) :
    Convex ℝ {T : Coord (n + 1) → Coord (n + 1) | IsBirthSlope { J with slope := T } j} := by
  intro S hS T hT a b ha hb hab h hn P v hP hv h₁ hker
  obtain ⟨hS₁, hS₂⟩ := hS h hn P v hP hv h₁ hker
  obtain ⟨hT₁, hT₂⟩ := hT h hn P v hP hv h₁ hker
  refine ⟨fun u hu hneg ht ↦ ?_, ?_⟩
  · rw [birthPairing_slope]
    exact (convex_Ioi (0 : ℝ)) (hS₁ u hu hneg ht) (hT₁ u hu hneg ht) ha hb hab
  · have h₀ := (convex_Ioi (0 : ℝ)) hS₂ hT₂ ha hb hab
    simpa [add_mul, mul_assoc] using h₀

/-- The Morse slope condition is convex among linear differentials of the times. -/
theorem convex_isMorseSlope_linear (k : ℕ) : Convex ℝ
    {T : Coord (n + 1) →L[ℝ] Coord (n + 1) | IsMorseSlope { J with slope := T } k} :=
  fun _ hS _ hT _ _ ha hb hab ↦ convex_isMorseSlope J k hS hT ha hb hab

/-- The birth slope condition is convex among linear differentials of the times. -/
theorem convex_isBirthSlope_linear (j : ℕ) : Convex ℝ
    {T : Coord (n + 1) →L[ℝ] Coord (n + 1) | IsBirthSlope { J with slope := T } j} :=
  fun _ hS _ hT _ _ ha hb hab ↦ convex_isBirthSlope J j hS hT ha hb hab

/-- The Morse slope condition reads only the lower times. -/
theorem isMorseSlope_congr {S T : Coord (n + 1) → Coord (n + 1)}
    (hST : ∀ u (i : Fin n), S u i.castSucc = T u i.castSucc)
    (hS : IsMorseSlope { J with slope := S } k) : IsMorseSlope { J with slope := T } k := by
  intro h P hP u hu hneg
  refine (hS h P hP u hu hneg).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨d, hd⟩ := Fin.exists_castSucc_eq.2
    (rowDir_ne_last (n := n) (i := i) (h.trans (Nat.le_add_right _ _)))
  simp only [← hd, hST]

/-- The birth slope condition reads only the lower times. -/
theorem isBirthSlope_congr {S T : Coord (n + 1) → Coord (n + 1)}
    (hST : ∀ u (i : Fin n), S u i.castSucc = T u i.castSucc)
    (hS : IsBirthSlope { J with slope := S } j) : IsBirthSlope { J with slope := T } j := by
  intro h hn P v hP hv h₁ hker
  obtain ⟨hS₁, hS₂⟩ := hS h hn P v hP hv h₁ hker
  have key : ∀ u (i : Fin (j + 1)), S u (rowDir i) = T u (rowDir i) := fun u i ↦ by
    obtain ⟨d, hd⟩ := Fin.exists_castSucc_eq.2 (rowDir_ne_last_of_pos hn i)
    simp only [← hd, hST]
  refine ⟨fun u hu hneg ht ↦ (hS₁ u hu hneg ht).trans_eq ?_, by simpa only [key] using hS₂⟩
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp only [key]) (by simp only [key])

/-- The Morse slope condition reads no cubic term. -/
theorem isKernelDetermined_isMorseSlope (k : ℕ) :
    IsKernelDetermined fun J : CriticalData (n + 1) ↦ J.IsMorseSlope k := by
  rintro ⟨H, C, T, L⟩ ⟨H', C', T', L'⟩ - rfl e - hz h P hP u hu hneg
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  exact hz h P hP u hu hneg

/-- The birth slope condition reads the cubic term only on the kernel. -/
theorem isKernelDetermined_isBirthSlope (j : ℕ) :
    IsKernelDetermined fun J : CriticalData (n + 1) ↦ J.IsBirthSlope j := by
  rintro ⟨H, C, T, L⟩ ⟨H', C', T', L'⟩ - rfl e hc hz h hn P v hP hv h₁ hker
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  have ec : C' v v v = C v v v := hc v (ContinuousLinearMap.ext hker)
  obtain ⟨hz₁, hz₂⟩ := hz h hn P v hP hv h₁ hker
  simp only [birthPairing, ofJet] at hz₁ hz₂ ⊢
  simp only [ec]
  exact ⟨hz₁, hz₂⟩

end CobordismGeneral.Generation
