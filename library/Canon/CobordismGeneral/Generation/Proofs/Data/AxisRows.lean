import Canon.CobordismGeneral.Generation.Proofs.Data.BirthSteps

/-!
# What the condition along an axis reads of the data

Along the axis the slope condition of births looks only at vectors where the time before the last
vanishes, or where the earlier framing rows do.  So it reads neither the rows along the axis nor
more of the cubic coefficient than its sign: data taken at one point of the axis keep the
conditions with the change of the rows and the third derivative taken at another.

## Main results

* `CobordismGeneral.CriticalData.IsAxisSlope.of_slope`: what is read of the times.
* `CobordismGeneral.CriticalData.IsAllowed.smul_cubic`: only the sign of the cubic term counts.
* `CobordismGeneral.Generation.axisStep_birthJet_congr`: the conditions on jets of data.
-/

open Matrix Set

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.CriticalData

open Generation (Coord rowDir)

variable {n j k : ℕ} {r : ℝ}

/-- Allowed data stay allowed when the cubic term is multiplied by a positive number. -/
theorem IsAllowed.smul_cubic {J : CriticalData n} (h : J.IsAllowed k) (hr : 0 < r) :
    IsAllowed { J with cubic := r • J.cubic } k := by
  rcases h with ⟨i, hi, hle, P, hP, hpos, hlin⟩ |
    ⟨i, hi, hlt, P, v, z, hP, hPv, hv, hker, hpos, hlin, hc, hzero, hone, hcub⟩
  · exact Or.inl ⟨i, hi, hle, P, ⟨hP.idempotent, hP.symm, hP.finrank_range, hP.orth, hP.neg⟩,
      hpos, hlin⟩
  · refine Or.inr ⟨i, hi, hlt, P, v, z, ⟨hP.idempotent, hP.symm, hP.finrank_range, hP.orth, hP.neg⟩,
      hPv, hv, hker, hpos, hlin, hc, hzero, hone, ?_⟩
    change 0 < (z ⬝ᵥ v) * (r * J.cubic v)
    rw [mul_left_comm]
    exact mul_pos hr hcub

variable {J : CriticalData (n + 1)}

/-- The condition along the axis reads of the times that before the last, and the rows only where
that one vanishes. -/
theorem IsAxisSlope.of_slope (h : J.IsAxisSlope j) {S : Coord (n + 1) → Coord (n + 1)}
    (hlast : ∀ u, S u (rowDir (Fin.last j)) = J.slope u (rowDir (Fin.last j)))
    (hrows : ∀ u, J.slope u (rowDir (Fin.last j)) = 0 →
      ∀ i : Fin j, S u (rowDir i.castSucc) = J.slope u (rowDir i.castSucc)) :
    IsAxisSlope j { J with slope := S } := by
  intro hj hn P v hP hPv hv hker
  obtain ⟨h₁, h₂⟩ := h hj hn P v hP hPv hv hker
  refine ⟨fun u hu hneg ht hor ↦ ?_, show 0 < S v _ * _ by rw [hlast]; exact h₂⟩
  have hor' : J.slope u (rowDir (Fin.last j)) = 0 ∨ P *ᵥ u = u ∧
      ∀ i : Fin j, P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u = 0 :=
    hor.imp_left fun e ↦ (hlast u).symm.trans e
  refine (h₁ u hu hneg ht hor').trans_eq ?_
  simp only [birthPairing, hlast]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases hor' with he | ⟨-, hz⟩
  · rw [hrows u he i]
  · simp only [hz i, mul_zero]

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

open CriticalData
open CobordismGeneral.Shear (lowerTimes)

variable {n j : ℕ} {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}
  {T T' : Coord (n + 1) →L[ℝ] Coord n} {L : Fin (n + 1) → Coord (n + 1)} {c d d' : ℝ}

/-- **Along the axis data may take their rows and third derivative elsewhere**: the conditions read
the rows only on the kernel of the axis, and of the cubic coefficient only the sign. -/
theorem axisStep_birthJet_congr (hax : birthAxis T' = birthAxis T)
    (hker : ∀ u, birthAxis T u = 0 → T' u = T u) (hd : 0 < d) (hd' : 0 < d')
    (h : (ofJet (birthJet H T L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L c d)).IsAxisSlope j) :
    (ofJet (birthJet H T' L c d')).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T' L c d')).IsAxisSlope j := by
  have hr : 0 < d' / d := div_pos hd' hd
  have hJ : ofJet (birthJet H T' L c d') = { ofJet (birthJet H T L c d) with
      cubic := (d' / d) • (ofJet (birthJet H T L c d)).cubic
      slope := fun u ↦ lowerTimes (T' u) } := by
    have hcub : (ofJet (birthJet H T' L c d')).cubic =
        (d' / d) • (ofJet (birthJet H T L c d)).cubic := funext fun u ↦ by
      rw [Pi.smul_apply, smul_eq_mul, birthJet_cubic, birthJet_cubic, hax, ← mul_assoc,
        div_mul_cancel₀ _ hd.ne']
    have hh : (ofJet (birthJet H T' L c d')).hessian = (ofJet (birthJet H T L c d)).hessian :=
      funext fun u ↦ funext fun w ↦ by rw [birthJet_hessian, birthJet_hessian, hax]
    exact CriticalData.mk.injEq .. ▸ ⟨hh, hcub, rfl, rfl⟩
  rw [hJ]
  refine ⟨IsAllowed.congr (J := { ofJet (birthJet H T L c d) with
      cubic := (d' / d) • (ofJet (birthJet H T L c d)).cubic }) rfl rfl (fun _ _ ↦ rfl)
        (h.1.smul_cubic hr), (h.2.smul_cubic hr).of_slope (fun u ↦ ?_) fun u hu i ↦ ?_⟩
  · change lowerTimes (T' u) _ = lowerTimes (T u) _
    rw [← birthAxis_eq_rowDir, ← birthAxis_eq_rowDir, hax]
  · have hu' : birthAxis T u = 0 := (birthAxis_eq_rowDir T j u).trans hu
    change lowerTimes (T' u) _ = lowerTimes (T u) _
    rw [hker u hu']

end CobordismGeneral.Generation
