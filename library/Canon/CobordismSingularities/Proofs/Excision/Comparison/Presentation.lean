import Canon.CobordismSingularities.Collar.Proofs.EmptyLinkEncode
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Export
import Canon.CobordismSingularities.Proofs.Excision.Decode
import Canon.CobordismSingularities.Proofs.Excision.EncodeLabels

/-!
# The encoding presents the configurations

The bordisms with singularities are, by their encoded members, the smooth families of
configurations: the encoding presents the configurations with any labels and it keeps the labels of
the strata.

## Main definitions

* `CobordismSingularities.Excision.encodePresentation`: the presentation.

## Main results

* `CobordismSingularities.Excision.keepsLabels_encodePresentation`: the labels are kept.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} {X : SingularityShape n k} (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x)

/-- **The encoding presents the configurations.** -/
def encodePresentation :
    SmoothPresentation (univ : Set (Σ j, X.Label j)) (encode X hk) where
  members z := encMembers hk z
  members_map g z := encMembers_spatial hk g.unop.toOrderHom z
  members_restrict z := fieldMembers_encodeFields hk z
  members_injective {_ _} := encMembers_injective hk
  exists_members_iff {_ _} _ :=
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨⟨isConfigFamily_encMembers hk hlink z, fun _ _ _ _ ↦ mem_univ _⟩,
      encodeTuple hk z, rfl⟩, fun ⟨⟨hv, _⟩, _, hq⟩ ↦ exists_encMembers_eq hk hlink hv hq⟩

/-- The presentation keeps the labels of the strata. -/
theorem keepsLabels_encodePresentation {X : SingularityDatum n (k + 1)} (hk : k + 1 ≤ n)
    (hlink : ∀ i x, X.toShape.IsLink i x) :
    Collar.KeepsLabels (encodePresentation hk hlink) :=
  fun S {_ _} z ↦ hasLabelsIn_encMembers_iff (X := X.toShape) hk z S

end CobordismSingularities.Excision
