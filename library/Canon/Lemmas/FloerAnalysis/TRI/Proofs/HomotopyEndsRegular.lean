/-
Two regular families over the triangle are joined by spaces with evenly many ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyRegularPath
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.HomotopyEnds
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.HomotopyVertexGluing

/-!
# Even homotopy ends of two regular families

Two families over the triangle with regular triangles are the ends of a path with a space of
perturbations whose fields span along the first torus.  For a dense set of parameters every pair
of a time and a triangle is regular, and then the configurations glue at the three vertices.  So
the homotopy ends of the two families are evenly many (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasEvenHomotopyEnds_of_regular`: the parity.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K K' : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hK' : Δ.IsRegularFamily p J i j l K')

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK hK'

/-- **Homotopic families.**  Two families with regular triangles for good paths are joined by
spaces with a parameter that have evenly many ends in every class of index zero. -/
theorem hasEvenHomotopyEnds_of_regular (hadm : D.IsAdmissible) :
    Δ.HasEvenHomotopyEnds J i j l K K' := by
  obtain ⟨hreg₀, T₀, hT₀, hfam₀⟩ := id hK
  obtain ⟨hreg₁, T₁, _, hfam₁⟩ := id hK'
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T, H, hT, hH, hHs, hHc, hH₀, hH₁, hsurj⟩ := Δ.exists_regular_path hij hjl hil
    hJij.path hJjl.path hJil.path hp hp' hfred hT₀ hfam₀ hfam₁ hreg₀ hreg₁
  refine Δ.hasEvenHomotopyEnds_of_path hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK hK' hadm
    he hT hH hHs hHc (fun τ hτ => (hH₀ τ hτ).mono ball_subset_puncturedTriangle)
    (fun τ hτ => (hH₁ τ hτ).mono ball_subset_puncturedTriangle)
    (fun x y v ψ _ _ _ _ => hsurj x y v ψ) ?_ ?_ ?_
  · exact fun x x' y v c _ hc τ u hu d hd w hw => Δ.isPathVertexGluable_first he hp hp' hij hjl
      hil hJij hJjl hJil hH hHs (hfred T hT) (hindex T hT) hc hu
      (hsurj _ _ _ c ⟨(τ, u), hu⟩) hd hw
  · exact fun x y y' v c _ hc τ u hu d hd w hw => Δ.isPathVertexGluable_second he hp hp' hij hjl
      hil hJij hJjl hJil hH hHs (hfred T hT) (hindex T hT) hc hu
      (hsurj _ _ _ c ⟨(τ, u), hu⟩) hd hw
  · exact fun x y v' v c _ hc τ u hu d hd w hw => Δ.isPathVertexGluable_third he hp hp' hij hjl
      hil hJij hJjl hJil hH hHs (hfred T hT) (hindex T hT) hc hu
      (hsurj _ _ _ c ⟨(τ, u), hu⟩) hd hw

end FloerAnalysis.MultiAnalyticData

end
