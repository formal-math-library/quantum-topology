/-
The distinguished point of the winding family and the cores is a cycle.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta

/-!
# The differential of the winding family and the cores

The diagram of the winding family and the cores is nice, so where a path counts as in a nice
diagram its hat differential vanishes; in particular the distinguished point is a cycle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hatDifferential_theta`: the cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {t : ℝ}
variable (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0)

/-- **The distinguished point is a cycle** at a path that counts as in a nice diagram; indeed the
whole differential vanishes there. -/
theorem hatDifferential_theta
    (hpolygon : CodeCells.IndexOneDomainsArePolygons (F.thetaDiagram a b ht h0))
    {J : ℝ → ∀ p : SymmetricProductSpace (F.thetaDiagram a b ht h0).Surface
        (F.thetaDiagram a b ht h0).d,
      TangentSpace 𝓘(ℝ, Fin (F.thetaDiagram a b ht h0).d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (F.thetaDiagram a b ht h0).d → ℂ) p}
    (hcounts : CodeCells.CountsPolygons (F.thetaDiagram a b ht h0) J) :
    (F.thetaDiagram a b ht h0).hatDifferential J = 0 ∧
      (F.thetaDiagram a b ht h0).hatDifferential J
        (Finsupp.single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 := by
  obtain ⟨n, T, hq, hq', hn, -⟩ := F.exists_lensTable a b ht h0
  set D := (F.tripleAt a b ht h0).pair 1 2 (by decide)
  have h : D.hatDifferential J = 0 := by
    refine LensTable.hatDifferential_eq_zero Sum.inl_injective hq (fun c hc j => ?_)
      (fun x y φ => ⟨TR.existsUnique_isMaslovIndex φ,
        fun _ _ hμ hf => D.maslovIndex_eq_measures x y hμ hf⟩)
      (fun ⟨i⟩ x y v _ hK => D.exists_isDomain_of_hasCorners
        (hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) x y
        (fun p hp q hq => T.spread_constant v p hp q hq) hK)
      hpolygon hcounts
    rcases c with c | ⟨⟩
    exacts [absurd ⟨c, rfl⟩ hc, hq' j]
  exact ⟨h, by rw [h]; rfl⟩

end WindingFrame

end FloerAnalysis.Surgery

end
