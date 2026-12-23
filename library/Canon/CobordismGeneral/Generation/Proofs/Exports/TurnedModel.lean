import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedProfile
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel

/-!
# Models of the corner of a pair turned round

Intervals in `j + 2` directions which avoid zero in the first `j`, with ends in the direction
before the last among those of the turned corner and in the last one among the lower two levels
of a pair, give models of the births of indices zero and one for the turned profile, as soon as
the cut is taken only over the middle level.  The only critical value over them is the minimum.

## Main definitions

* `CobordismGeneral.Generation.IsTurnedFace`: such intervals.

## Main results

* `CobordismGeneral.Generation.IsTurnedFace.isBirthModel`, `eq_of_critical`.
-/

open Set Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {c : C(P, ℝ)}

/-- The intervals of a face of the turned corner, with the vertices of the corner in the last two
directions; nothing is asked without a colour. -/
structure IsTurnedFace (D : MovingGrid P k) (c : C(P, ℝ)) (o : Option (Fin m)) : Prop where
  /-- The turning runs between one and minus one. -/
  mem_turn : ∀ s, c s ∈ Icc (-1 : ℝ) 1
  /-- Zero lies in no interval of the earlier directions. -/
  untimed : o.isSome → ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ i s, 0 ∉ Icc (D.lo r i s) (D.hi r i s)
  /-- In the last two directions the intervals are those of the corner. -/
  exists_vertices : o.isSome → ∃ (u : Fin (k (Fin.last j).castSucc + 1) → Fin 4)
    (v : Fin (k (Fin.last (j + 1)) + 1) → Fin 3),
      (∀ i s, D.lo (Fin.last j).castSucc i s = turnedLo (c s) (u i) ∧
        D.hi (Fin.last j).castSucc i s = turnedHi (c s) (u i)) ∧
      (∀ l s, D.lo (Fin.last (j + 1)) l s = ![-3, 1 / 16, 2] (v l) ∧
        D.hi (Fin.last (j + 1)) l s = ![-2, 1 / 8, 3] (v l)) ∧
      (∀ i, u i ≠ 0) ∧ (∀ l, v l ≠ 2) ∧ ∀ i l, u i = 2 → v l = 1

namespace IsTurnedFace

variable {D : MovingGrid P k} {o : Option (Fin m)} (h : IsTurnedFace D c o) (ho : o.isSome)
include h ho

/-- Over the intervals the minimum is the only critical point of the profile. -/
theorem eq_of_critical {s : P} {X : ℝ} (hX : X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s))
    (hd : deriv (fun x ↦ turnedProfile (c s) x) X = 0) :
    X = c s ∧ turnedProfile (c s) X = -1 := by
  obtain ⟨u, v, hu, -, hu0, -⟩ := h.exists_vertices ho
  obtain ⟨h₁, h₂⟩ := h.mem_turn s
  refine eq_of_turnedProfile_critical h₁ h₂ ?_ hd
  rw [(hu _ s).1, (hu _ s).2] at hX
  refine ⟨(monotone_turnedLo h₁ h₂ ?_).trans_lt hX.1,
    hX.2.trans_le (monotone_turnedHi h₁ h₂ (Fin.le_last _))⟩
  exact (by decide : ∀ a : Fin 4, a ≠ 0 → (1 : Fin 4) ≤ a) _ (hu0 0)

omit ho

/-- **Faces of the turned corner are models of births.** -/
theorem isBirthModel :
    IsBirthModel 1 D (fun q ↦ turnedProfile (c q.2) q.1) o where
  smooth := IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ turnedProfile z.2 z.1)
    contDiff_turnedProfile c.continuous univ
  untimed ho r hr := h.untimed ho r (by omega)
  row _ r hr hr' := absurd hr' (by omega)
  first ho s X hX hμ i hi := by
    obtain ⟨u, v, hu, hv, hu0, hv2, huv⟩ := h.exists_vertices ho
    obtain ⟨h₁, h₂⟩ := h.mem_turn s
    rw [(hu i s).1, (hu i s).2] at hi
    rw [(hv 0 s).1, (hv _ s).2] at hμ
    dsimp only at hμ
    have htop : (![-2, 1 / 8, 3] : Fin 3 → ℝ) (v (Fin.last _)) ≤ 1 / 8 := by
      rcases (by decide : ∀ b : Fin 3, b ≠ 2 → b = 0 ∨ b = 1) _ (hv2 (Fin.last _)) with e | e <;>
        rw [e] <;> norm_num
    by_cases hcut : u i = 2
    · have := turnedProfile_cut h₁ h₂ (hcut ▸ hi)
      have := hμ.1
      rw [huv i 0 hcut] at this
      norm_num at this
      linarith
    · have hend := turnedProfile_end h₁ h₂
        ((by decide : ∀ a : Fin 4, a ≠ 0 → a ≠ 2 → a = 1 ∨ a = 3) _ (hu0 i) hcut) hi
      linarith [hμ.2]
  last ho s X hX hμ hd i hi := by
    obtain ⟨u, v, -, hv, -, hv2, -⟩ := h.exists_vertices ho
    rw [(h.eq_of_critical ho hX hd).2, (hv i s).1, (hv i s).2] at hi
    rcases (by decide : ∀ b : Fin 3, b ≠ 2 → b = 0 ∨ b = 1) _ (hv2 i) with e | e <;>
      rw [e] at hi <;> norm_num at hi

end IsTurnedFace

end CobordismGeneral.Generation
