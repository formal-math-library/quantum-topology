/-
Part one of grid homology computes knot Floer homology, for a diagram in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.KnotTilde

/-!
# Part one on a diagram in the three-sphere

A diagram of a knot on a Heegaard splitting of the three-sphere, with a complex structure and at
least one circle of each kind, is a doubly pointed diagram on its surface, and a triple with a
marked point in every region gives data for it.  So the comparison with the grid applies to the
data of the theorem of Manolescu, Ozsváth and Sarkar (Theorem 1.1, part one).

## Main results

* `FloerAnalysis.Link.holdsForGenericPath_knot_tensor`: part one.
-/

open Set Metric HeegaardFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}
  (hindex : ∀ (D : PointedDiagram) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∃ μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
  (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G.transpose).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))

include hindex hcmp hindep in
/-- **Part one**: for a diagram of a presented knot with at least one circle of each kind and any
triple, tilde grid homology is for a generic path and all normalised gradings hat knot Floer
homology tensored with a power of `V`. -/
theorem holdsForGenericPath_knot_tensor (hG : G.Presents K) {g : ℕ} (hd : 0 < g + 1 - 1)
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin (g + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : Manifold3.IsLinkDiagram g 1 H₁ H₂ α β w z K)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {a b : Fin (g + 1 - 1) → Circle → S} {w' z' : Fin 1 → S}
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    {B : Set S} {W : Set (SymmetricProductSpace S (g + 1 - 1))}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) :
    HoldsForGenericPath hT fun J =>
      ∀ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
        (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ)
        (hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A),
        ∀ (start : Fin 1 → Fin (m + 1)) (d : ℤ) (s : G.Component → ℚ),
          Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
            GradedModule.GradedTensor (ZMod 2)
              (fun q : ℤ × (Fin 1 → ℚ) =>
                hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA q.1 q.2)
              (fun q : ℤ × (Fin 1 → ℚ) =>
                HeegaardFloer.vSpacePower (fun _ : Fin 1 => m + 1 - 1) q.1 q.2)
              (d, fun i => s (G.comp (start i)))) := by
  obtain rfl : z = ι ∘ z' := funext fun i => ((hwz i).2).symm
  let D := PointedDiagram.ofComplex hc hd hab fun i => (hwz i).1
  let A : NearlySymmetricData D := ⟨B, W, η, hT.elim fun _ h => h.1, hB⟩
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K :=
    Grid.isKnotDiagramOf_ofComplex hc hd hab (fun i => (hwz i).1)
      (Grid.isKnotDiagram_of_isLinkDiagram hL)
  have hw0 : w' = fun _ => w' 0 := funext fun i => congrArg w' (Subsingleton.elim i 0)
  have hz0 : z' = fun _ => z' 0 := funext fun i => congrArg z' (Subsingleton.elim i 0)
  have key := holdsForGenericPath_forall_isGrading_tensor hindex hindep hG hcmp D rfl
    (0 : Fin 1) z' hK A hW
  rw [hw0, hz0]
  exact key

end FloerAnalysis.Link
