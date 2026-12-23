/-
Proof of Freedman's theorem on knots with Alexander polynomial one.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Main.SheetDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.NodeStep
import Canon.Lemmas.Knot.AlexanderOne.Proofs.DiscInput
import Canon.Lemmas.Knot.AlexanderOne.Proofs.DiscOutput

/-!
# Proof of Freedman's theorem on Alexander polynomial one

A Seifert surface of the knot is pushed into the ball and half a basis of its curves is surgered
along flat discs in the exterior, which the disc embedding theorem with infinite cyclic group
provides.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace Knot

/-- Freedman's theorem on Alexander polynomial one.

Route: a pushed Seifert surface with half a basis of curves fit for surgery
(`Knot.AlexanderOne.exists_cutData`) gives generic discs on those curves in the exterior with
framed spheres algebraically dual to them over the infinite cyclic cover
(`exists_discInput`); the disc embedding theorem with cyclic group, its node step proved by rounds
and cap models (`DiscEmbedding.exists_flatDiscs_of_sheetDuals`, `DiscEmbedding.isNodeStep`),
makes them flat and disjoint with null meridians, and surgery on the surface along them leaves a
disc with infinite cyclic complement (`exists_sliceDisc_of_flatDiscs`). -/
theorem exists_sliceDisc_pi_one_int_of_isAlexanderPolynomial_one_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹])) :
    ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      TopManifold.IsSliceDisc D {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  obtain ⟨D⟩ := AlexanderOne.exists_cutData K hK
  obtain ⟨ρ, hρ, hd, hball, hcore, h⟩ := D.exists_discInput
  let _ := AlexanderOne.Rim.exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold
    (AlexanderOne.Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := AlexanderOne.Rim.isManifold_one_exterior hρ hd D.isOpen_ballCompl
  obtain ⟨f, F, r, g, E, _, _, p, fl, gl, hp, hsc, hdisj, hf, hfl, hgl, hfg, hgg, hμ⟩ := h
  have := hsc
  obtain ⟨e, r', he, hed, hm⟩ := DiscEmbedding.exists_flatDiscs_of_sheetDuals hp _ f F g fl gl
    (fun i => ⟨(hf i).1, (hf i).2.1⟩) hdisj hfl hgl
    (fun i j => (hfg i j).mono fun v hv => ⟨hv.1, fun x => by convert hv.2 x⟩) hgg hμ
    (DiscEmbedding.isNodeStep (AlexanderOne.Rim.exteriorOrientation hρ hd D.isOpen_ballCompl))
  exact D.exists_sliceDisc_of_flatDiscs hρ hd hball hcore F r (fun i => (hf i).2.2.1.1)
    (fun i => (hf i).2.2.1.2.1.continuous) (fun i => (hf i).2.2.1.2.2.1)
    (fun i => (hf i).2.2.1.2.2.2.1) (fun i => (hf i).2.2.1.2.2.2.2) (fun i => (hf i).2.2.2)
    e (fun i => (he i).1.isOpenEmbedding.continuous) (fun i => (he i).1.isOpenEmbedding.injective)
    (fun i j hij x y h => disjoint_left.1 (hed hij) ⟨(x, 0), rfl⟩ ⟨(y, 0), h.symm⟩)
    (fun i j hij v _ y h => disjoint_left.1 (hed hij) ⟨(_, v), rfl⟩ ⟨(y, 0), h.symm⟩)
    r' (fun i => (he i).2.1) (fun i => (he i).2.2.1) (fun i => (he i).2.2.2.1)
    (fun i => (he i).2.2.2.2.1) (fun i q hq => (he i).2.2.2.2.2 q.1 q.2 hq) hm

end Knot
