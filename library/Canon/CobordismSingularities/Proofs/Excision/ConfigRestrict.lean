import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Excision.Restrictions
import Canon.CobordismLow.Structured.Proofs.Tower.Robust

/-!
# Restrictions of configurations

Restrictions of families part by part keep configurations.  So the configurations are kept by
pullbacks along maps of parameters, by trimmings and by insertions of valid chains of cuts: three
of the properties of a class for excision.

## Main results

* `CobordismSingularities.Excision.IsConfig.of_restriction`: restrictions of configurations.
* `mem_pull_configSub`, `isTrimClosed_configSub`, `mem_insertFam_configSub`: the operations.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n k}

/-- A restriction of a configuration is a configuration. -/
theorem IsConfig.of_restriction {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m' K' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')} (h : IsPartRestriction σ τ c φ) (hσ : IsConfig σ) :
    IsConfig τ :=
  hσ.of_pullback τ c (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ) h.box
    (fun γ p ↦ (h.part γ p).trans ⟨fun ⟨hb, β, hφ, hp⟩ ↦
      ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hβ).2, hp⟩⟩)
    fun p hp ↦ h.value_eq p.1 p.2 hp

/-- Pullbacks along maps of parameters keep configurations. -/
theorem mem_pull_configSub {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((fieldBord (configType X)).obj d) _⦋l⦌} (hx : (configSub X).Mem x) :
    (configSub X).Mem ((Stage.fieldPullbacks (configType X)).pull u x) :=
  IsConfig.of_restriction (isPartRestriction_pullField _ u) hx

variable (X) in
/-- Trimmings keep configurations. -/
theorem isTrimClosed_configSub : Tower.IsTrimClosed (configSub X) :=
  fun r _ hx ↦ IsConfig.of_restriction (isPartRestriction_trim r _) hx

/-- Insertions of valid chains of cuts keep configurations. -/
theorem mem_insertFam_configSub {Y : Local.Sub (fieldBord (configType X))} {i : Fin n}
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord (configType X)).obj d).obj L}
    {T : Cuts.CutChain} (h : (Stage.validMarking Y i).Holds σ T) (hσ : (configSub X).Mem σ) :
    (configSub X).Mem (Stage.insertFam h) :=
  IsConfig.of_restriction (isPartRestriction_insertFam h) hσ

end CobordismSingularities.Excision
