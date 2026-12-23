import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Export
import Canon.CobordismSingularities.Structured.Proofs.Excision.Decode
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeInjective

/-!
# The encoding presents the structured configurations

The bordisms with structured singularities are, by their encoded members, the smooth families of
structured configurations: when the links are those of a singularity datum the encoding presents
the configurations with any strata.

## Main definitions

* `CobordismSingularities.Structured.Excision.encodePresentation`: the presentation.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : StructuredShape n k} (hk : k ≤ n) (hY : IsLinkData (ofShape X))
  (hf : ∀ i α, X.IsLinkFibre i α) (hB : ∀ i, X.IsLinkBundle i)

/-- **The encoding presents the configurations.** -/
def encodePresentation :
    SmoothPresentation (univ : Set (Fin (k + 1))) (encode X hk) where
  members z := encMembers hk z
  members_map g z := encMembers_spatial hk g.unop.toOrderHom z
  members_restrict z := fieldMembers_encodeFields hk z
  members_injective {_ _} := encMembers_injective hk
  exists_members_iff _ :=
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨⟨isConfigFamily_encMembers hk hf z, fun _ _ _ _ ↦ mem_univ _⟩,
      encodeTuple hk z, rfl⟩,
      fun ⟨⟨hv, _⟩, _, hq⟩ ↦ exists_encMembers_eq hk hY hf hB hv hq⟩

end CobordismSingularities.Structured.Excision
