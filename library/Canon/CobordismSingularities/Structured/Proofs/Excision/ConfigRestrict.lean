import Canon.CobordismSingularities.Proofs.Excision.Memberwise
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# Restrictions of structured configurations

Restrictions of families part by part keep structured configurations, with or without the deepest
stratum.  So both subdiagrams are kept by pullbacks along maps of parameters, by trimmings and by
insertions of valid chains of cuts.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfig.of_restriction`.
* `mem_strata_restriction_iff`: the strata of a restriction.
* `isRestrictionClosed_configSub`, `isRestrictionClosed_lowerSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (IsPartRestriction IsRestrictionClosed isMemberwise_valueSub)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n k} {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {τ : StructuredFamily (fieldStructure (configType X)) m' K' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {φ : Fin m → Option (Fin m')}

/-- The points of a restricted part are those of the parts sent to it, inside the box. -/
theorem part_restriction_iff (h : IsPartRestriction σ τ c φ) (γ : Fin m') (p : Point n b.len) :
    p ∈ τ.family.part γ ↔ timeParam p ∈ τ.family.intervals.box ∧
      ∃ β ∈ Finset.univ.filter (fun β ↦ φ β = some γ), (p.1, c p.2) ∈ σ.family.part β :=
  (h.part γ p).trans ⟨fun ⟨hb, β, hφ, hp⟩ ↦
    ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
    fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hβ).2, hp⟩⟩

/-- The strata of a restriction are the strata of the parts with that label over the box. -/
theorem mem_strata_restriction_iff (h : IsPartRestriction σ τ c φ) (γ : Fin m')
    (z : Point n b.len × ConfigValue X) :
    z ∈ strata τ γ ↔ timeParam z.1 ∈ τ.family.intervals.box ∧
      ∃ β, φ β = some γ ∧ ((z.1.1, c z.1.2), z.2) ∈ strata σ β :=
  (mem_strata_pullback_iff (part_restriction_iff h)
    (fun p hp ↦ h.value_eq p.1 p.2 hp) γ z).trans
    (and_congr_right' <| exists_congr fun β ↦ by simp)

/-- A restriction of a configuration is a configuration. -/
theorem IsConfig.of_restriction (h : IsPartRestriction σ τ c φ) (hσ : IsConfig σ) : IsConfig τ :=
  hσ.of_pullback τ c _ h.box (part_restriction_iff h) fun p hp ↦ h.value_eq p.1 p.2 hp

variable (X) in
/-- The configurations are kept by restrictions of families part by part. -/
theorem isRestrictionClosed_configSub : IsRestrictionClosed (configSub X) :=
  fun _ _ _ _ h hσ ↦ IsConfig.of_restriction h hσ

/-- The configurations without deepest stratum are kept by restrictions. -/
theorem isRestrictionClosed_lowerSub {k : ℕ} (X : ConfigShape n (k + 1)) :
    IsRestrictionClosed (lowerSub X) :=
  IsRestrictionClosed.inter (isRestrictionClosed_configSub X)
    (isMemberwise_valueSub _).isRestrictionClosed

end CobordismSingularities.Structured.Excision
