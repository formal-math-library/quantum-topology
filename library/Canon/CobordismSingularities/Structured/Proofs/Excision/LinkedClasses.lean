import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigSplit

/-!
# The linkage of structured configurations as a linkage of a class

The structured configurations have linked labels and are closed under linked splittings for their
linkage, which is what the Gamma step asks of a class.

## Main results

* `CobordismSingularities.Structured.Excision.hasLinkedLabels_configSub`,
  `isSplitClosed_configSub`.
-/

open CobordismLow.Opens (fieldBord)
open CobordismSingularities.Excision (HasLinkedLabels IsSplitClosed)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n k)

/-- The labels of structured configurations respect the cone linkage. -/
theorem hasLinkedLabels_configSub : HasLinkedLabels (coneLinkage X) (configSub X) :=
  fun _ hσ ↦ IsConfig.isLinkedConst_part hσ

/-- Structured configurations split along linked colourings are configurations. -/
theorem isSplitClosed_configSub (hk : k ≤ n) : IsSplitClosed (coneLinkage X) (configSub X) :=
  fun _ hσ _ _ hc hlink ↦ IsConfig.splitField hk hσ hc hlink

end CobordismSingularities.Structured.Excision
