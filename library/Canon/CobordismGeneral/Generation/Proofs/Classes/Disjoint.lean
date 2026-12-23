import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses

/-!
# The new points of a step are outside the class before it

The data of a chart are regular, so the classes of framed critical points of different kinds are
disjoint there. A birth of the indices `k` and `k + 1` is in no middle of a step up to index
`k + 1` and a Morse point of index `k` in no class of the filtration up to `k`; a family with such
a point is outside the classes of labelled bordisms cut out by these conditions.

## Main results

* `CobordismGeneral.Generation.isRegular_criticalData`: data of charts are regular.
* `CobordismGeneral.CriticalData.IsBirth.not_isBeforeBirths`,
  `IsMorse.not_isInFiltration`.
* `CobordismGeneral.Generation.not_hasCriticalPointsIn`: one point outside a condition.
-/

open CategoryTheory Set Canon.Bordism CobordismLow Matrix
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ}

/-- **The data of a chart are regular.** -/
theorem isRegular_criticalData {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) (a : Fin (n + 1) → Coord (n + 1)) :
    (criticalData c a).IsRegular := by
  rw [criticalData_eq_ofJet hc]
  exact isRegular_ofJet ⟨_, chartJet_symm hc a⟩

end CobordismGeneral.Generation

namespace CobordismGeneral.CriticalData

open Generation (Coord)

variable {n : ℕ} {J : CriticalData n} {i k : ℕ}

/-- A birth of the indices `i` and `i + 1` is in no middle of a step up to index `i + 1`. -/
theorem IsBirth.not_isBeforeBirths (hJ : J.IsRegular) (h : J.IsBirth i) (hk : k ≤ i + 1) :
    ¬ J.IsBeforeBirths k :=
  fun h' ↦ (h.index_lt_of_isBeforeBirths hJ h').not_ge hk

/-- A Morse point of index `i` is in no class of the filtration up to `i`. -/
theorem IsMorse.not_isInFiltration (hJ : J.IsRegular) (h : J.IsMorse i) (hk : k ≤ i) :
    ¬ IsInFiltration k J := by
  rintro ⟨l, rfl, ⟨m, hm, hJm⟩ | ⟨m, -, hJm⟩⟩
  · exact absurd (h.eq_index hJ hJm ▸ hm) (by omega)
  · exact h.not_isBirth hJ hJm

/-- A Morse point of index at most `k` is in the middle of the step of index `k`. -/
theorem IsMorse.isBeforeBirths (h : J.IsMorse i) (hk : i ≤ k) : J.IsBeforeBirths k :=
  Or.inl ⟨i, hk, h⟩

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {r : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m r a} (p : σ.family.total)
  {c : Coord (n + 1) → Ambient (n + 1)}

/-- **A family with one point outside a condition.** A critical chart whose data have a property
which excludes the condition for regular data keeps the family out of the class of the
condition. -/
theorem not_hasCriticalPointsIn {P Q : CriticalData (n + 1) → Prop}
    (hPQ : ∀ J, J.IsRegular → P J → ¬ Q J)
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hP : P (criticalData c (value σ p).2)) : ¬ HasCriticalPointsIn Q σ :=
  fun h ↦ hPQ _ (isRegular_criticalData hc.contDiffAt_snd _) hP (h p c hc hcrit)

variable {i k : ℕ}

/-- A family with a Morse point is outside the classes of the filtration up to its index. -/
theorem not_hasCriticalPointsIn_isInFiltration
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hJ : (criticalData c (value σ p).2).IsMorse i) (hk : k ≤ i) :
    ¬ HasCriticalPointsIn (CriticalData.IsInFiltration k) σ :=
  not_hasCriticalPointsIn p (fun _ hr h ↦ CriticalData.IsMorse.not_isInFiltration hr h hk) hc
    hcrit hJ

end CobordismGeneral.Generation
