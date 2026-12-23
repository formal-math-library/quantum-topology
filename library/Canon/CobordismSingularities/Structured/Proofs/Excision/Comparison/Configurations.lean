import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members

/-!
# Structured configurations as families of their members

A family of bordisms with fields over a topological simplex is a structured configuration exactly
when its members form a family of configurations.

## Main results

* `CobordismSingularities.Structured.Excision.isConfig_iff_isConfigFamily`
* `CobordismSingularities.Structured.Excision.exists_config_fieldMembers_eq`
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {a : SimplexCategory}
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

/-- The walls of the members are those of the family. -/
theorem memberWalls_fieldMembers (β : Fin m) (i : Fin k) (j : ℕ) :
    memberWalls (fieldMembers σ) β i j = wallGraph σ β i j := by
  ext w
  constructor
  · rintro ⟨hp, r, hr, h⟩
    exact ⟨hp, r, (eq_value_of_fieldMembers hp hr).symm, h⟩
  · rintro ⟨hp, r, hr, h⟩
    exact ⟨hp, r, (fieldMembers_value σ (σ.family.mem_total_of_mem_part hp)).trans
      (congrArg some hr), h⟩

/-- A family of bordisms with fields is a configuration exactly when its members form a family of
configurations. -/
theorem isConfig_iff_isConfigFamily : IsConfig σ ↔ IsConfigFamily (fieldMembers σ) := by
  have hbox : ∀ {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len},
      q.1 ∈ timeBox (fieldMembers σ q.2).base ↔ q ∈ σ.family.intervals.box := Iff.rfl
  constructor
  · intro h
    refine ⟨isFieldMemberFamily_fieldMembers σ, fun s ↦ ⟨fun β e he v hv ↦ ?_,
      fun β e he v hv y hy hfold ↦ ?_, fun β e he v hv ↦ ?_, fun β e he v hv hpos j r hr ↦ ?_,
      fun β e he v hv i r hr ↦ ?_⟩,
      fun β i j ↦ (memberWalls_fieldMembers β i j).symm ▸ (h β).regular_walls i j,
      fun β i i' q hq ↦ ?_, fun β i q hq ↦ ?_⟩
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
      rw [union_fieldMembers]
      exact (h β).frame ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he hpos j r hr
    · obtain rfl := eq_value_of_fieldMembers (p := (e, s)) he hv
      exact (h β).walls ⟨(e, s), σ.family.mem_total_of_mem_part he⟩ he i r hr
    · obtain ⟨O, hO, hqO, c, hc, htr⟩ := (h β).translated i i' q (hbox.1 hq)
      refine ⟨c, hc, ?_⟩
      filter_upwards [hO.mem_nhds hqO] with q' hq' e he ht r hr
      exact htr ⟨(e, q'.2), σ.family.mem_total_of_mem_part he⟩ he
        (by rw [timeParam, ht]; exact hq') r
        (eq_value_of_fieldMembers (p := (e, q'.2)) he hr).symm
    · obtain ⟨O, hO, hqO, c, hc, hiff⟩ := (h β).collar i q (hbox.1 hq)
      refine ⟨c, hc, ?_⟩
      filter_upwards [hO.mem_nhds hqO] with q' hq' z ht hcd hlt
      have key := hiff ((z.1, q'.2), z.2) (by rw [timeParam, ht]; exact hq') hcd hlt
      rw [mem_strata_iff, mem_coneSet_iff] at key
      simp only [mem_strata_iff] at key
      exact key
  · intro h β
    have hv : ∀ p : σ.family.total, (fieldMembers σ p.1.2).value p.1.1 = some (value σ p) :=
      fun p ↦ fieldMembers_value σ p.2
    refine ⟨fun p hp ↦ (h.member p.1.2).standIn β _ hp _ (hv p), fun p hp y hy hfold ↦ ?_,
      fun p hp ↦ (h.member p.1.2).support β _ hp _ (hv p), fun p hp hpos j r hr ↦ ?_,
      fun p hp i r hr ↦ (h.member p.1.2).walls β _ hp _ (hv p) i r hr,
      fun i j ↦ memberWalls_fieldMembers (σ := σ) β i j ▸ h.walls β i j, fun i i' q hq ↦ ?_,
      fun i q hq ↦ ?_⟩
    · obtain ⟨h', hv'⟩ := (h.member p.1.2).invariant β _ hp _ (hv p) y hy hfold
      exact ⟨h', (eq_value_of_fieldMembers (p := ((y, p.1.1.2), p.1.2)) h' hv').symm⟩
    · have := (h.member p.1.2).frame β _ hp _ (hv p) hpos j r hr
      rw [union_fieldMembers] at this
      exact this
    · obtain ⟨c, hc, hev⟩ := h.translated β i i' q (hbox.2 hq)
      obtain ⟨O, hsub, hO, hqO⟩ := mem_nhds_iff.1 hev
      exact ⟨O, hO, hqO, c, hc, fun p hp hpO r hr ↦
        hsub hpO p.1.1 hp rfl r ((hv p).trans (congrArg some hr))⟩
    · obtain ⟨c, hc, hev⟩ := h.collar β i q (hbox.2 hq)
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

end CobordismSingularities.Structured.Excision
