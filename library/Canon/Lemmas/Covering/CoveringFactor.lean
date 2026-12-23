/-
A map between covering spaces over the base.
-/
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Covering.PullbackAlong
import Mathlib.Topology.SeparatedMap

/-!
# Factors of coverings

A map of covering spaces over a locally connected base is a covering map: its graph is a clopen
part of the pull-back of the one covering along the other.

## Main results

* `IsCoveringMap.of_comp_eq`
-/

open Set Topology

variable {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]

/-- **A continuous map between covering spaces over a locally connected base is a covering map.** -/
theorem IsCoveringMap.of_comp_eq [LocallyConnectedSpace Y] {p : E → X} {p' : Y → X} {q : E → Y}
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p') (hq : Continuous q) (h : p' ∘ q = p) :
    IsCoveringMap q := by
  have hfst : IsCoveringMap fun w : p'.Pullback p => w.1.1 := hp.pullback_fst hp'.continuous
  have h₁ : Continuous fun w : p'.Pullback p => w.1.1 := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous fun w : p'.Pullback p => q w.1.2 :=
    hq.comp (continuous_snd.comp continuous_subtype_val)
  have he : p' ∘ (fun w : p'.Pullback p => w.1.1) = p' ∘ fun w : p'.Pullback p => q w.1.2 :=
    funext fun w => w.2.trans (congrFun h w.1.2).symm
  have hK : IsClopen {w : p'.Pullback p | w.1.1 = q w.1.2} :=
    ⟨hp'.isSeparatedMap.isClosed_eqLocus h₁ h₂ he,
      hp'.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus h₁ h₂ he⟩
  let e : E ≃ₜ {w : p'.Pullback p | w.1.1 = q w.1.2} :=
    { toFun := fun a => ⟨⟨(q a, a), congrFun h a⟩, rfl⟩
      invFun := fun w => w.1.1.2
      left_inv := fun a => rfl
      right_inv := fun w => Subtype.ext (Subtype.ext (Prod.ext w.2.symm rfl))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hfst.comp_subtypeVal_of_isClopen hK).comp_homeomorph e
