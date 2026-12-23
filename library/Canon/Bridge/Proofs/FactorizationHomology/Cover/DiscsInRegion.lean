/-
The discs in a region, as the discs of the region.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.DiscRegions
import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface

/-!
# Discs in an open region

The families of discs in an open region of a surface are the families of discs of the region as a
surface.

## Main definitions

* `FactorizationHomology.Bridge.regionHomeomorph`.
-/

open Set Canon Topology Metric

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M} {r : ℕ} {V : Set M}

theorem isPositiveEmbedding_codRestrict (hV : IsOpen V) (e : discsIn o fun _ : Fin r => V) :
    IsPositiveEmbedding (o.restrict hV)
      (⟨fun q => ⟨e.1.1 q, e.2 q.1 q.2⟩, e.1.1.continuous.subtype_mk _⟩ :
        C(Fin r × PlaneDisc, V)) := by
  refine ⟨IsOpenEmbedding.of_comp _ hV.isOpenEmbedding_subtypeVal e.1.2.1, fun i z hz => ?_⟩
  refine SurfaceOrientation.isPositiveAt_restrict ((e.1.2.2 i z hz).congr ?_)
  filter_upwards [isOpen_ball.eventually_mem hz] with w hw
  simp [discToPlane, hw]

/-- The discs in a region are the discs of the region. -/
def regionHomeomorph (hV : IsOpen V) :
    (discsIn o fun _ : Fin r => V) ≃ₜ DiscEmbeddings (o.restrict hV) r where
  toFun e := ⟨_, isPositiveEmbedding_codRestrict hV e⟩
  invFun e := ⟨DiscEmbeddings.includeOpen hV e, fun i z => (e.1 (i, z)).2⟩
  left_inv e := Subtype.ext (DiscEmbeddings.ext fun _ _ => rfl)
  right_inv e := DiscEmbeddings.ext fun _ _ => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((ContinuousMap.isInducing_postcomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M))
        IsInducing.subtypeVal).continuous_iff.2 ?_) _
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := ((DiscEmbeddings.includeOpen hV).continuous).subtype_mk _

end FactorizationHomology.Bridge

end
