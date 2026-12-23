/-
Spin linked bordisms cut along a connected level.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Components
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Cut
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.LevelPieces
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.LevelSurface

/-!
# Cutting along a level

A spin linked bordism without link and a function on it, negative where it enters and positive
where it leaves, with a regular connected level zero, is a composite through a connected spin
surface.

## Main results

* `Canon.SpinLinkedBordism.exists_levelCut`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T : BordismB.ExtendedSpinSurface}

/-- **Cutting along a level.**  A spin linked bordism without link is a composite through the
connected regular zero level of a function with the ends on its two sides. -/
theorem exists_levelCut (X : SpinLinkedBordism S T) (hl : X.link.support = ∅)
    {f : X.bordism.carrier → ℝ} (hf : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f)
    (hin : ∀ x, f (X.bordism.inCollar (x, 0)) < 0)
    (hout : ∀ y, 0 < f (X.bordism.outCollar (y, 0)))
    (hreg : ∀ x, f x = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hconn : IsConnected (f ⁻¹' {0})) :
    ∃ U : BordismB.ExtendedSpinSurface, ConnectedSpace U.toExtendedSurface.surface.carrier ∧
      ∃ (n : SpinLinkedBordism S U) (m : SpinLinkedBordism U T),
        n.link.support = ∅ ∧ m.link.support = ∅ ∧ (n.comp m).IsEquivalent X := by
  obtain ⟨F, e, he, hemb, hd, hrange, hor⟩ := X.bordism.exists_levelSurface hf hin hout hreg
  have hF : ConnectedSpace F.carrier := by
    have h : IsConnected (e '' univ) := by rwa [image_univ, hrange]
    exact connectedSpace_iff_univ.2 ⟨h.nonempty.of_image,
      hemb.isInducing.isPreconnected_image.1 h.isPreconnected⟩
  obtain ⟨A, B, φ, hφ, hφin, hφout⟩ := X.bordism.exists_levelDecomposition (S := F.toOther)
    hf hin hout he hemb.injective hd hrange
    (fun y => hreg _ (show f (e y) = 0 from hrange.le (mem_range_self y))) hor
  obtain ⟨L, hL⟩ := F.exists_isLagrangianB
  let E : BordismB.ExtendedSurface := ⟨F, L, hL⟩
  let a : WeightedBordism S.toExtendedSurface.toOther E.toOther := ⟨A, 0⟩
  let b : WeightedBordism E.toOther T.toExtendedSurface.toOther := ⟨B, 0⟩
  let n : LinkedBordism S.toExtendedSurface.toOther E.toOther :=
    { toWeightedBordism := ⟨A, X.weight - (a.comp b).weight⟩
      link := FramedLink.emptyLink _ _
      link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink] }
  let m : LinkedBordism E.toOther T.toExtendedSurface.toOther :=
    { toWeightedBordism := b
      link := FramedLink.emptyLink _ _
      link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink] }
  have hn : n.link.support = ∅ := by simp [n, FramedLink.support, FramedLink.emptyLink]
  have hm : m.link.support = ∅ := by simp [m, FramedLink.support, FramedLink.emptyLink]
  have hw : (n.comp m).weight = X.weight := by
    simp only [n, m, a, b, LinkedBordism.comp, WeightedBordism.comp]
    ring
  obtain ⟨σ, N, M, hN, hM, hNM⟩ := X.exists_cut n m hn hm hw φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ) hφin hφout hl
  exact ⟨⟨E, σ⟩, hF, N, M, hN ▸ hn, hM ▸ hm, hNM⟩

end Canon.SpinLinkedBordism

end
