import Canon.CobordismLow.Structured.Proofs.Stage.LocalInParameter
import Canon.CobordismLow.Structured.Proofs.Tower.Robust

/-!
# The top of the tower of stages

The top of the tower over the locally small bordisms is local in all bordisms as soon as it has
margins and the union of its robust families is local in all bordisms: the locally small bordisms
are local in both.

## Main results

* `CobordismLow.Tower.isLocal_stageTowerι`.
-/

open Canon.Bordism

namespace CobordismLow.Tower

variable {n N : ℕ} (D : FieldType n) (U : Fin (N + 1) → D.Value → Prop)

/-- **The top of the tower.** With margins, the last stage is local in all bordisms when the
union of its robust families is. -/
theorem isLocal_stageTowerι
    (hmargin : HasMargin (Stage.stageTower (Opens.locallySmallSub D U) n))
    (hA : Local.IsLocal (robustUnion (Stage.stageTower (Opens.locallySmallSub D U) n)).ι) :
    Local.IsLocal (Stage.stageTower (Opens.locallySmallSub D U) n).ι := by
  have hY := Opens.isHereditary_locallySmallSub D U 0
  have htop := Stage.isHereditary_stageTower hY n le_rfl
  have hloc := Stage.isLocal_le_stageTower hY n le_rfl
  have hA₀ := (isLocal_le_robustUnion (Stage.le_stageTower hY n le_rfl)
    (isTrimClosed_of_isHereditary hY) (mem_pull_of_isHereditary hY) (mem_pull_of_isHereditary htop)
    (mem_trim_of_hasMargin (mem_pull_of_isHereditary htop)
      (Stage.isLocalInParameter_stageTower D U n) hmargin) hloc).comp hA
  rw [Local.Sub.homOfLE_ι] at hA₀
  refine hloc.of_comp_left ?_
  rwa [Local.Sub.homOfLE_ι]

end CobordismLow.Tower
