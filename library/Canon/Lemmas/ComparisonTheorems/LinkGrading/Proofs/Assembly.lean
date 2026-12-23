/-
The two normalisations of the gradings agree on every diagram of a link.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.GridModel
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.Joined
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.NoCircles
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.NormalisationOfEquivalence

/-!
# The two normalisations of the gradings of a diagram of a link

On an admissible diagram of a link with circles a generic path makes `CF⁻` the grid complex of a
presentation, so the two normalisations of the gradings agree.  A diagram without circles is one of
a knot, which has diagrams with circles.

## Main results

* `ComparisonTheorems.LinkGrading.holdsForGenericPath_normalisationsAgree`: diagrams with circles.
* `ComparisonTheorems.LinkGrading.holdsForGenericPath_normalisationsAgree_of_isLinkDiagram`: the theorem.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Link Metric
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

variable {k r : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
  {comp : Fin k → Fin r}

/-- **With circles** the two normalisations agree for a generic path. -/
theorem holdsForGenericPath_normalisationsAgree (hsurj : Surjective comp) (hr : 1 ≤ r)
    {P : LinkPointed k} (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L comp)
    (hadm : P.D.IsAdmissible) (A : NearlySymmetricData P.D)
    (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper))) :
    A.HoldsForGenericPath fun J =>
      NormalisationsAgree L (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J comp := by
  obtain ⟨U, hU, hd, h⟩ := holdsForGenericPath_exists_gridModel hsurj hP hadm A hA
  refine ⟨U, hU, hd, fun J hJ => ?_⟩
  obtain ⟨hpos, M, A', hML, hY, n, G, start, u, hG, hu, huc, hqi⟩ := h J hJ
  have := P.D.finite_generator
  exact normalisationsAgree_of_filteredQuasiIsomorphic hML.1 hML.2 hP.z_mem_offCurves hpos hY hG hu
    huc hqi hr hsurj (exists_class_of_isDiagramOfLink hP)

/-- **On every diagram** the two normalisations agree for a generic path. -/
theorem holdsForGenericPath_normalisationsAgree_of_isLinkDiagram (hsurj : Surjective comp) {g : ℕ}
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin (g + k - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w z : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L)
    (hcomp : ∀ i, w i ∈ range (L (comp i)) ∧ z i ∈ range (L (comp i)))
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g k H₁ H₂ α β w ι)
    {a b : Fin (g + k - 1) → Circle → S} {w' z' : Fin k → S}
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    {B : Set S} {W : Set (SymmetricProductSpace S (g + k - 1))}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) :
    HoldsForGenericPath hT fun J =>
      NormalisationsAgree L (range ∘ a) (range ∘ b) w' z' J comp := by
  have hk := hL.isPointed.1.basepoint_pos
  have hr : 1 ≤ r := (comp ⟨0, hk⟩).pos
  rcases Nat.eq_zero_or_pos (g + k - 1) with h0 | hd
  · -- a diagram without circles is one of a knot with one pair of basepoints
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ k = 1 := ⟨by omega, by omega⟩
    obtain rfl : r = 1 := le_antisymm (by simpa using Fintype.card_le_of_surjective comp hsurj) hr
    obtain rfl : comp = id := funext fun _ => Subsingleton.elim _ _
    exact ⟨univ, IsGδ.univ, dense_univ, fun J _ => normalisationsAgree_of_genus_zero
      (fun _ => holdsForGenericPath_normalisationsAgree surjective_id le_rfl) hL (range ∘ a)
      (range ∘ b) hι hwz J.1⟩
  · obtain rfl : z = ι ∘ z' := funext fun i => (hwz i).2.symm
    have hw := fun i => (hwz i).1
    exact holdsForGenericPath_normalisationsAgree hsurj hr
      (P := LinkPointed.ofComplex hι hd hab hw z')
      (LinkPointed.isDiagramOfLink_ofComplex hι hd hab hw (fun _ => rfl) hL hcomp)
      ((PointedDiagram.isAdmissible_ofComplex_iff hι hd hab hw).2 hadm)
      ⟨B, W, η, hT.elim fun _ h => h.1, hB⟩ hW

end ComparisonTheorems.LinkGrading
