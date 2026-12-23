import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Intervals

/-!
# Configurations as families of their members

A family of bordisms with fields over a topological simplex is a configuration exactly when its
members form a family of configurations.

## Main results

* `CobordismSingularities.Excision.isConfig_iff_isConfigFamily`
* `CobordismSingularities.Excision.exists_config_fieldMembers_eq`
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- The union of the members is the total space. -/
theorem union_fieldMembers (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (s : Canon.TopologicalSimplex a.len) :
    (fieldMembers σ s).base.union = fibre σ.family.total s :=
  Set.ext fun _ ↦ mem_fieldTuple σ

/-- A value of a member at a point of a part is that of the field. -/
theorem eq_value_of_fieldMembers {β : Fin m} {p : Point n a.len} (hp : p ∈ σ.family.part β)
    {v : ConfigValue X} (hv : (fieldMembers σ p.2).value p.1 = some v) :
    v = value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  Option.some_injective _ <| hv.symm.trans
    (fieldMembers_value σ (σ.family.mem_total_of_mem_part hp))

/-- The strata of the members are those of the family. -/
theorem mem_strata_iff {β : Fin m} {z : Point n a.len × ConfigValue X} :
    z ∈ strata σ β ↔ (z.1.1, z.2) ∈ memberStrata (fieldMembers σ z.1.2) β := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, hp, _, fieldMembers_value σ (σ.family.mem_total_of_mem_part hp), rfl⟩
  · rintro ⟨e, he, v, hv, h⟩
    obtain ⟨⟨x, s⟩, w⟩ := z
    obtain rfl : w = v := congrArg Prod.snd h
    obtain rfl : x = (foldedCoord e.1 w, e.2) := congrArg Prod.fst h
    dsimp only at he hv
    have := eq_value_of_fieldMembers (p := (e, s)) he hv
    subst this
    exact ⟨(e, s), he, rfl⟩

/-- The boxes of the members are the box of the family. -/
theorem mem_timeBox_iff {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} :
    q.1 ∈ timeBox (fieldMembers σ q.2).base ↔ q ∈ σ.family.intervals.box :=
  Iff.rfl

/-- A family of bordisms with fields is a configuration exactly when its members form a family of
configurations. -/
theorem isConfig_iff_isConfigFamily : IsConfig σ ↔ IsConfigFamily (fieldMembers σ) := by
  constructor
  · intro h
    refine ⟨isFieldMemberFamily_fieldMembers σ, fun s ↦ ⟨fun β e he v hv ↦ ?_,
      fun β e he v hv y hy hfold ↦ ?_, fun β e he v hv ↦ ?_, fun β e he v hv hpos ↦ ?_⟩,
      fun β i q hq ↦ ?_⟩
    · obtain rfl := eq_value_of_fieldMembers (p := (e, s)) he hv
      exact (h β).standIn ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he
    · obtain rfl := eq_value_of_fieldMembers (p := (e, s)) he hv
      obtain ⟨h', hv'⟩ :=
        (h β).invariant ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he y hy hfold
      exact ⟨h', (fieldMembers_value σ (σ.family.mem_total_of_mem_part h')).trans
        (congrArg some hv')⟩
    · obtain rfl := eq_value_of_fieldMembers (p := (e, s)) he hv
      exact (h β).support ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he
    · obtain rfl := eq_value_of_fieldMembers (p := (e, s)) he hv
      obtain ⟨hli, hd⟩ := (h β).frame ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he hpos
      refine ⟨hli, fun d ↦ ?_⟩
      rw [union_fieldMembers]
      exact hd d
    · obtain ⟨O, hO, hqO, c, hc, hiff⟩ := (h β).collar i q (mem_timeBox_iff.1 hq)
      refine ⟨c, hc, ?_⟩
      filter_upwards [hO.mem_nhds hqO] with q' hq' z ht hcd hlt
      have key := hiff ((z.1, q'.2), z.2) (by rw [timeParam, ht]; exact hq') hcd hlt
      rw [mem_strata_iff, mem_coneSet_iff] at key
      simp only [mem_strata_iff] at key
      exact key
  · intro h β
    have hv : ∀ p : σ.family.total, (fieldMembers σ p.1.2).value p.1.1 = some (value σ p) :=
      fun p ↦ fieldMembers_value σ p.2
    refine ⟨⟨fun p hp ↦ (h.member p.1.2).standIn β _ hp _ (hv p), fun p hp y hy hfold ↦ ?_,
      fun p hp ↦ (h.member p.1.2).support β _ hp _ (hv p)⟩, fun p hp hpos ↦ ?_, fun i q hq ↦ ?_⟩
    · obtain ⟨h', hv'⟩ := (h.member p.1.2).invariant β _ hp _ (hv p) y hy hfold
      refine ⟨h', (eq_value_of_fieldMembers (p := ((y, p.1.1.2), p.1.2)) h' hv').symm⟩
    · obtain ⟨hli, hd⟩ := (h.member p.1.2).frame β _ hp _ (hv p) hpos
      rw [union_fieldMembers] at hd
      exact ⟨hli, hd⟩
    · obtain ⟨c, hc, hev⟩ := h.collar β i q (mem_timeBox_iff.2 hq)
      obtain ⟨O, hsub, hO, hqO⟩ := mem_nhds_iff.1 hev
      refine ⟨O, hO, hqO, c, hc, fun z hzO hcd hlt ↦ ?_⟩
      rw [mem_coneSet_iff]
      simp only [mem_strata_iff]
      exact hsub hzO (z.1.1, z.2) rfl hcd hlt

/-- A family of configurations over a topological simplex comes from a configuration. -/
theorem exists_config_fieldMembers_eq {v : Canon.TopologicalSimplex a.len → ConfigMember X m K}
    (hv : IsConfigFamily v) :
    ∃ σ : StructuredFamily (fieldStructure (configType X)) m K a,
      IsConfig σ ∧ fieldMembers σ = v := by
  obtain ⟨σ, hσ⟩ := exists_fieldMembers_eq hv.fieldFamily
  exact ⟨σ, isConfig_iff_isConfigFamily.2 (hσ.symm ▸ hv), hσ⟩

end CobordismSingularities.Excision
