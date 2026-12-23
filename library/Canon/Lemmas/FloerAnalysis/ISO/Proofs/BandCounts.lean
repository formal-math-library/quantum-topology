/-
The models of short steps from the Fredholm theory of triangles.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandMeets
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandModels
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandSmallCount
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTopCount

/-!
# The counts of short steps

The product of the small triangles at the tops is the only triangle of `Sym^d(j)` in the classes
that vanish outside them, and this set meets every region of the three pairs; so along families
that tend to the constant one the triangles there are odd in number.  The same holds at the
regions from a generator to its translate.  With the counts of discs in nice diagrams the models
of short steps exist once the linearised equation of a triangle is Fredholm with the index of the
class.

## Main results

* `FloerAnalysis.Isotopy.BandTriangles.eventually_odd_outside`: the odd count at the tops.
* `FloerAnalysis.Isotopy.eventually_bandComputations_of_fredholm`: the computations.
* `FloerAnalysis.Isotopy.hasBandModels_of_fredholm`: the models of short steps.
-/

noncomputable section

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real ENNReal

namespace FloerAnalysis.Isotopy

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The count at the tops.**  Along families that tend to the constant one, with their paths at
the vertices, the triangles of index zero in the classes that vanish outside the small triangles
are eventually odd in number. -/
theorem BandTriangles.eventually_odd_outside (hp : 2 < p) (hp' : p ≠ ⊤) {D : PointedDiagram}
    {z : Finset D.Surface} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
    {r φ η : ℝ}
    {h : IsBandModel D (z : Set D.Surface) Q G ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]}
    (T : BandTriangles h)
    (Δ : MultiAnalyticData (bandQuadruple h))
    (hfred : HasTriangleFredholm (range ∘ (bandQuadruple h).curve 1)
      (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (bandQuadruple h).curve 1)
      (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hL : ∀ n, IsTriangleFamily (range ∘ (bandQuadruple h).curve 1)
      (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, Odd {w | ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
        (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
        (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
      (∀ q ∈ T.outside, IsTriangleMultiplicity q ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ (bandQuadruple h).curve 1)
        (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) ψ μ ↔ μ = 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (L n) ψ}.ncard := by
  obtain ⟨hta, htb, htc⟩ := T.mem_torus
  have hoff : ∀ q ∈ T.outside, ∀ i : Fin 4, q ∉ ⋃ m, range ((bandQuadruple h).curve i m) :=
    fun q hq i hm => hq.2 (mem_iUnion.2 ⟨i, hm⟩)
  have hout : ∀ q ∈ T.outside, ∀ k, q ∉ T.K k := fun q hq k hk => hq.1 (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨v, hv, huniq⟩ := setOf_smallTriangle_eq
    (a := range ∘ (bandQuadruple h).curve 1) (b := range ∘ (bandQuadruple h).curve 2)
    (c := range ∘ (bandQuadruple h).curve 3) T.region hta htb htc T.top₁ T.top₂ T.top₃ T.disjoint
    T.compl_subset_closure (fun q hq => hoff q hq 1) (fun q hq => hoff q hq 2)
    (fun q hq => hoff q hq 3) hout
  obtain ⟨ψ, -, hW, -⟩ : v ∈ _ := huniq.superset rfl
  have hedge : ∀ k (w : ℂ), ‖w‖ = 1 → w.re ≤ 0 →
      (w.im ≤ 0 → T.Ψ k w ∈ ⋃ m, range ((bandQuadruple h).curve 2 m)) ∧
        (0 ≤ w.im → T.Ψ k w ∈ ⋃ m, range ((bandQuadruple h).curve 3 m)) := fun k w hw hre =>
    ⟨fun him => mem_iUnion_of_mem_points (htb w hw hre him)
        (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩),
      fun him => mem_iUnion_of_mem_points (htc w hw hre him)
        (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)⟩
  obtain ⟨hreg₁, hreg₂, hreg₃⟩ := MultiAnalyticData.meetsEveryRegion_smallTriangles
    (D := bandQuadruple h) (i := 1) (j := 2) (l := 3) (by decide) T.region T.disjoint
    (fun k w hw hre him => (hedge k w hw hre).1 him)
    (fun k w hw hre him => (hedge k w hw hre).2 him) T.compl_subset_closure
  exact Δ.eventually_odd_edgeTurns (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide)
    hp hp' hfred hindex T.region T.disjoint T.chart_mem T.subset_source (x := bandTop h 0 1)
    (y := bandTop h 1 2) (v := bandTop h 0 2) hW hv (isAdmissible_bandQuadruple h)
    (range_subset_iff.2 T.w_mem_outside)
    (fun q hq k => ⟨fun hm => hoff q hq 1 (mem_iUnion.2 ⟨k, hm⟩),
      fun hm => hoff q hq 2 (mem_iUnion.2 ⟨k, hm⟩), fun hm => hoff q hq 3 (mem_iUnion.2 ⟨k, hm⟩)⟩)
    hreg₁ hreg₂ hreg₃ huniq hJ hlim hL hLlim T.edges

/-- **The computations hold for all small third waves**, once the linearised equation of a triangle
is Fredholm with the index of the class. -/
theorem eventually_bandComputations_of_fredholm (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p)
    (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ) (hr : 0 < r) (hη₀ : 0 < η₀)
    (hφ : Real.sin φ ≠ 0) (hz : ∀ q ∈ z, q ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη) :=
  eventually_bandComputations_of_counts (fun E A hE => counts_in_nice_diagrams_polygonDomain E A hE)
    (fun D z Q G r φ η hr hη hφ h T Δ => by
      obtain ⟨hF, hI⟩ := hfred _ Δ 1 2 3 (by decide) (by decide) (by decide)
      exact exists_nhds_forall_odd_bandTop hr hη hφ T Δ fun J hJ hlim L hL hLlim =>
        T.eventually_odd_outside hp hp' Δ hF hI J hJ hlim L hL hLlim)
    (fun D z Q G r φ η₀ hη₀ hz h =>
      eventually_smallCounts (fun N Δ τ K E Φ Ψ χ x y v P hR hd ho hx hy hv hw hdense hoff hK hadm
          h₁ h₂ h₃ J hJ hlim L hL hLlim => by
        obtain ⟨hF, hI⟩ := hfred N Δ 0 1 3 (by decide) (by decide) (by decide)
        exact Δ.eventually_odd_translateTriangle hp hp' hF hI τ K E Φ Ψ χ x y v P hR hd ho hx hy
          hv hw hdense hoff hK hadm h₁ h₂ h₃ J hJ hlim L hL hLlim)
        hη₀ hz h (eventually_meetsEveryRegion_bandQuadruple hη₀ h))
    D z Q G r φ η₀ hr hη₀ hφ hz h

/-- **The models of short steps exist**, once the linearised equation of a triangle is Fredholm
with the index of the class. -/
theorem hasBandModels_of_fredholm (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p) :
    HasBandModels :=
  hasBandModels_of_computations fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
    eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h

end FloerAnalysis.Isotopy

end
