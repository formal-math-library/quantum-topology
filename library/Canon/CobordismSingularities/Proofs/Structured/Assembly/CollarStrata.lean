import Canon.CobordismSingularities.Structured.Proofs.Collar.Recorded
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedStrata

/-!
# The configuration under a collar family

A configuration is determined by its intervals and strata.  Forgetting the recorded collar of a
collar family gives the configuration whose strata are the moved wall of its shadow and the
products of the moved stratum next to it with the links, identified by the recorded walls.

## Main results

* `CobordismSingularities.Structured.eq_of_strata_eq`: strata determine a configuration.
* `CobordismSingularities.Structured.strata_forgetCollar`: the strata under a collar family.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue Walls configType collarType
  forgetCollar IsConfig IsConfigPart IsCollarFamily strata mkValue exists_mkValue codim foldedCoord
  foldedPoint productSet codim_le_of_mem_productSet)
open CobordismSingularities.Collar (IsShadow IsRecordedBy identifiedStrata mem_identifiedReps_iff
  pointShape)
open CobordismSingularities.Excision (collarPoint)

noncomputable section

namespace CobordismSingularities.Structured

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

section Config

variable {X : ConfigShape n k} {σ τ : StructuredFamily (fieldStructure (configType X)) m K a}
  {β : Fin m}

/-- A point of a part lies, with its value, in any part with the same strata. -/
theorem exists_value_eq_of_strata_eq (hσ : IsConfigPart σ β) (hτ : IsConfigPart τ β)
    (h : strata σ β = strata τ β) {p : Point n a.len} (hp : p ∈ σ.family.part β) :
    ∃ h : p ∈ τ.family.part β, value τ ⟨p, τ.family.mem_total_of_mem_part h⟩ =
      value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  let v : ConfigValue X := value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩
  obtain ⟨q, hq, hqp⟩ : ((((foldedCoord p.1.1 v, p.1.2), p.2), v) : Point n a.len × ConfigValue X) ∈
      strata τ β := h ▸ ⟨p, hp, rfl⟩
  obtain ⟨⟨y, t⟩, s⟩ := q
  obtain rfl : p.1.2 = t := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hqp
  obtain rfl : p.2 = s := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hqp
  have hv : value τ ⟨_, τ.family.mem_total_of_mem_part hq⟩ =
      value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := (congrArg Prod.snd hqp).symm
  obtain ⟨h', hh⟩ := hτ.invariant ⟨_, τ.family.mem_total_of_mem_part hq⟩ hq p.1.1
    (hv ▸ hσ.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp)
    ((congrArg (foldedCoord p.1.1) hv).trans
      (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hqp))
  exact ⟨h', hh.trans hv⟩

/-- **The strata determine a configuration** over given intervals. -/
theorem eq_of_strata_eq (hσ : IsConfig σ) (hτ : IsConfig τ)
    (hI : σ.family.intervals = τ.family.intervals) (h : ∀ β, strata σ β = strata τ β) :
    σ = τ := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦
    ⟨fun hp ↦ (exists_value_eq_of_strata_eq (hσ β) (hτ β) (h β) hp).1,
      fun hp ↦ (exists_value_eq_of_strata_eq (hτ β) (hσ β) (h β).symm hp).1⟩)) fun p hp hp' ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨_, e⟩ := exists_value_eq_of_strata_eq (hσ β) (hτ β) (h β) hβ
  exact e.symm

end Config

variable {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (Collar.classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}

/-- **The strata under a collar family** are those given by its shadow and its recorded walls. -/
theorem strata_forgetCollar (hs : IsShadow σ τ) (hω : IsRecordedBy τ ω) (hr : IsCollarFamily τ)
    (β : Fin m) : strata (forgetCollar τ) β = identifiedStrata σ ω β := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    let P : τ.family.total := ⟨p, τ.family.mem_total_of_mem_part hp⟩
    rcases le_or_gt (codim (value (forgetCollar τ) P)) k with hle | hlt
    · obtain ⟨r, -, -, hall, -⟩ := hr.product P hle (mem_univ _)
      obtain ⟨⟨w, hw, hmem⟩, hget⟩ := hall P rfl hle
      obtain rfl : w = (collarPoint k p, r) := hw
      refine Or.inr ⟨(collarPoint k p, r), mem_identifiedReps_iff.2 ⟨?_, ?_⟩, hmem⟩
      · rw [hs.collar]
        exact ⟨p, hp, r, hget (mem_univ _), rfl, rfl⟩
      · exact (hω.collar P r (hget (mem_univ _))).symm
    · obtain ⟨i, r, e⟩ := exists_mkValue (value (forgetCollar τ) P)
      obtain rfl : i = (Fin.last k).succ := Fin.ext <| by
        have h : codim (value (forgetCollar τ) P) = i := by rw [← e]; rfl
        have := i.isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega
      have hz : ((foldedPoint p (value (forgetCollar τ) P)).1, mkValue (Fin.last k).succ r) ∈
          strata (forgetCollar τ) β := ⟨p, hp, Prod.ext rfl e⟩
      refine Or.inl ⟨((foldedPoint p (value (forgetCollar τ) P)).1, r),
        mem_identifiedReps_iff.2 ⟨?_, (hω.top β _ r hz).symm⟩, rfl, e.symm⟩
      rw [hs.top]
      exact ⟨r, rfl, hz⟩
  · rintro ⟨z, v⟩ (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, hz⟩)
    · obtain ⟨hl, hwalls⟩ := mem_identifiedReps_iff.1 hw
      rw [hs.top] at hl
      obtain ⟨r, he, hmem⟩ := hl
      obtain rfl : r = w.2 := Excision.Rep.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
        ((hω.top β _ r hmem).symm.trans
          ((congrArg (ω w.1) (congrArg Prod.snd he)).trans hwalls.symm))
      exact hmem
    · obtain ⟨hl, hwalls⟩ := mem_identifiedReps_iff.1 hw
      rw [hs.collar] at hl
      obtain ⟨p, hp, r, hget, he, hpt⟩ := hl
      let P : τ.family.total := ⟨p, τ.family.mem_total_of_mem_part hp⟩
      obtain rfl : r = w.2 := Excision.Rep.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
        ((hω.collar P r hget).symm.trans
          ((congrArg₂ ω hpt (congrArg Prod.snd he)).trans hwalls.symm))
      have hle : codim (value (forgetCollar τ) P) ≤ k :=
        le_of_not_gt fun h ↦ nomatch hget.symm.trans (hr.off P (Or.inl h))
      obtain ⟨r₀, -, -, hall, hex⟩ := hr.product P hle (mem_univ _)
      have e : mkValue (Fin.last k).succ r₀ = mkValue (Fin.last k).succ w.2 :=
        congrArg (Sigma.mk (Fin.last k).succ) (Option.some_injective _
          (((hall P rfl hle).2 (mem_univ _)).symm.trans hget))
      have hz' : (z, v) ∈ productSet (Fin.last k) {(collarPoint k p, r₀)} := by
        rw [Excision.productSet_eq_of_mkValue_eq _ e]
        exact ⟨(collarPoint k p, w.2), rfl, by rw [hpt]; exact hz⟩
      obtain ⟨q, hq, hqz⟩ := hex _ hz'
      have hq' : q.1 ∈ τ.family.part β := hr.part P q hle (by
        rw [show value (forgetCollar τ) q = v from congrArg Prod.snd hqz]
        exact codim_le_of_mem_productSet hz') (mem_univ _) hq β hp
      exact ⟨q.1, hq', hqz.symm⟩

end CobordismSingularities.Structured
