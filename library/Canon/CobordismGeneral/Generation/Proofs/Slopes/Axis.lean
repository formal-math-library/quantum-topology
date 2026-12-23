import Canon.CobordismGeneral.Generation.Proofs.Slopes.Consequences

/-!
# The slope along the axis of a birth

On the vectors where the last row vanishes the pairing of a birth reads neither the cubic term nor
the change of the rows along the kernel, and on the negative and kernel vectors where the earlier
framing rows vanish it reads only the sign of the cubic term.  The slope condition restricted to
these vectors is what survives along the axis of a form of a birth, when its data are taken at one
point and its restriction to the axis at another.

## Main definitions

* `CobordismGeneral.CriticalData.IsAxisSlope j`: the restricted condition.

## Main results

* `CobordismGeneral.CriticalData.IsBirthSlope.isAxisSlope`: it follows from the slope condition.
* `CobordismGeneral.CriticalData.IsAxisSlope.rising`: the last row rises along the kernel.
* `CobordismGeneral.Generation.isKernelDetermined_isAxisSlope`, `isAxisSlope_congr`.
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.CriticalData

open Generation

variable {n j : ℕ}

/-- The slope condition of a birth of indices `j` and `j + 1` on the vectors where the last row
vanishes and on the negative and kernel vectors where the earlier framing rows vanish. -/
def IsAxisSlope (j : ℕ) (J : CriticalData (n + 1)) : Prop :=
  ∀ (h : j ≤ n), 0 < n → ∀ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Coord (n + 1)),
    IsNegativeProjection J.hessianMatrix (j + 1) P → P *ᵥ v = v → v ⬝ᵥ v = 1 →
      (∀ w, J.hessian v w = 0) →
        (∀ u, u ≠ 0 → J.hessian u u ≤ 0 → J.IsTimed h P u →
          (J.slope u (rowDir (Fin.last j)) = 0 ∨ P *ᵥ u = u ∧
            ∀ i : Fin j, P *ᵥ J.label (i.castLE (h.trans n.le_succ)) ⬝ᵥ u = 0) →
          0 < J.birthPairing h P v u) ∧
          0 < J.slope v (rowDir (Fin.last j)) * J.cubic v

variable {J : CriticalData (n + 1)}

/-- The slope condition gives the condition along the axis. -/
theorem IsBirthSlope.isAxisSlope (hJ : J.IsBirthSlope j) : J.IsAxisSlope j :=
  fun h hn P v hP hv h₁ hker ↦ ⟨fun u hu hneg ht _ ↦ (hJ h hn P v hP hv h₁ hker).1 u hu hneg ht,
    (hJ h hn P v hP hv h₁ hker).2⟩

namespace IsAxisSlope

variable {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {v u : Coord (n + 1)}
  (hJ : J.IsAxisSlope j) (hj : j ≤ n) (hn : 0 < n)
  (hP : IsNegativeProjection J.hessianMatrix (j + 1) P) (hPv : P *ᵥ v = v) (hv : v ⬝ᵥ v = 1)
  (hker : ∀ w, J.hessian v w = 0)
include hJ hj hn hP hPv hv hker

/-- The last row rises along the kernel as the cubic term does. -/
theorem rising : 0 < J.slope v (rowDir (Fin.last j)) * J.cubic v :=
  (hJ hj hn P v hP hPv hv hker).2

end IsAxisSlope

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

open CriticalData

variable {n j : ℕ}

/-- The condition along the axis reads only the lower times. -/
theorem isAxisSlope_congr (J : CriticalData (n + 1)) {S T : Coord (n + 1) → Coord (n + 1)}
    (hST : ∀ u (i : Fin n), S u i.castSucc = T u i.castSucc)
    (hS : IsAxisSlope j { J with slope := S }) : IsAxisSlope j { J with slope := T } := by
  intro h hn P v hP hv h₁ hker
  obtain ⟨hS₁, hS₂⟩ := hS h hn P v hP hv h₁ hker
  have key : ∀ u (i : Fin (j + 1)), S u (rowDir i) = T u (rowDir i) := fun u i ↦ by
    obtain ⟨d, hd⟩ := Fin.exists_castSucc_eq.2 (rowDir_ne_last_of_pos hn i)
    simp only [← hd, hST]
  refine ⟨fun u hu hneg ht hor ↦ ?_, by simpa only [key] using hS₂⟩
  refine (hS₁ u hu hneg ht (hor.imp_left fun e ↦ (key u _).trans e)).trans_eq ?_
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp only [key]) (by simp only [key])

/-- The condition along the axis reads the cubic term only on the kernel. -/
theorem isKernelDetermined_isAxisSlope (j : ℕ) :
    IsKernelDetermined fun J : CriticalData (n + 1) ↦ J.IsAxisSlope j := by
  rintro ⟨H, C, T, L⟩ ⟨H', C', T', L'⟩ - rfl e hc hz h hn P v hP hv h₁ hker
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  have ec : C' v v v = C v v v := hc v (ContinuousLinearMap.ext hker)
  obtain ⟨hz₁, hz₂⟩ := hz h hn P v hP hv h₁ hker
  simp only [birthPairing, ofJet] at hz₁ hz₂ ⊢
  simp only [ec]
  exact ⟨hz₁, hz₂⟩

end CobordismGeneral.Generation
