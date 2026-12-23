import Canon.Bridge.Proofs.Export.Manifold.NonseparatingAnnulus
import Canon.Export.Manifold.NonseparatingBand.Statements
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Nonseparating bands: proof

A nonseparating open cylinder, reparametrised along its fibres.
-/

open Set Function Topology

namespace Export.Manifold

/-- A compact connected orientable surface without boundary which is not simply connected has an
open band about a nonseparating simple closed curve, and has positive genus.

Route: a smooth structure with an orientation, a transverse curve of the handlebody model with its
open cylinder (`Canon.ClosedOrientedManifold.exists_nonseparating_band`) and the genus from
`Canon.StandardSurface.exists_diffeomorph_standardSurface`, joined in
`Export.exists_nonseparating_annulus_of_isClosedManifold`; then the homeomorphism of the line
with the interval. -/
theorem exists_nonseparating_band_proved {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    (hsc : ¬ SimplyConnectedSpace S) :
    (∃ e : Circle × Set.Ioo (-1 : ℝ) 1 → S, Topology.IsOpenEmbedding e ∧
      Surface.IsSimpleClosedCurve
        (Set.range fun z : Circle => e (z, ⟨0, neg_one_lt_zero, one_pos⟩)) ∧
      IsConnected (Set.range fun z : Circle => e (z, ⟨0, neg_one_lt_zero, one_pos⟩))ᶜ) ∧
    ∃ g : ℕ, 1 ≤ g ∧ Surface.IsOfType S g 0 0 := by
  obtain ⟨⟨e, he, hc⟩, hg⟩ := exists_nonseparating_annulus_of_isClosedManifold hS ho hsc
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  have h0 : σ.symm ⟨0, neg_one_lt_zero, one_pos⟩ = 0 := by
    rw [σ.symm_apply_eq]
    exact Subtype.ext (Homeomorph.coe_unitBall_apply_zero).symm
  refine ⟨⟨e ∘ (Homeomorph.refl Circle).prodCongr σ.symm,
    he.comp (Homeomorph.isOpenEmbedding _), ?_⟩, hg⟩
  have hcore : ∀ z : Circle,
      e ((Homeomorph.refl Circle).prodCongr σ.symm (z, ⟨0, neg_one_lt_zero, one_pos⟩)) =
        e (z, 0) := fun z => congrArg e (Prod.ext rfl h0)
  simp only [Function.comp_apply, hcore]
  exact ⟨⟨_, he.isEmbedding.comp (isEmbedding_prodMkLeft 0), rfl⟩, hc⟩

end Export.Manifold
