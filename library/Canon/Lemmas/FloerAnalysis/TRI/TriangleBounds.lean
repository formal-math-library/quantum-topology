/-
Bounds on all derivatives of holomorphic triangles in the three charts.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay
import Canon.Lemmas.FloerAnalysis.TRI.DomainBounds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSmallEnergy

/-!
# Derivative bounds for holomorphic triangles

One embedding of the symmetric product is a target for compactness for every pair of families.
In each of the three charts a compact family of families over the triangle is, away from the
boundary of the domain, a family for compactness.  With the bound on small squares this gives, at
every distance from the boundary of each domain, bounds on all derivatives that are uniform in the
generators, the classes free of the basepoints, the members of the family and the triangles.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_isStripTarget`: the target.
* `FloerAnalysis.MultiAnalyticData.isLocalStructureFamily_upper`, `isLocalStructureFamily_lower`,
  `isLocalStructureFamily_corner`: the families in the three charts.
* `FloerAnalysis.MultiAnalyticData.exists_deriv_bound_upper`, `exists_deriv_bound_lower`,
  `exists_deriv_bound_corner`: the bounds.
-/

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- A subfamily of a local family for compactness is one. -/
theorem IsLocalStructureFamily.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X}
    {U : Set (ℝ × ℝ)} {ι : Type*}
    {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsLocalStructureFamily T₀ T₁ U J) {κ : Type*} (f : κ → ι) :
    IsLocalStructureFamily T₀ T₁ U fun k => J (f k) := fun δ hδ =>
  let ⟨J', hJ', heq⟩ := h δ hδ
  ⟨fun k => J' (f k), hJ'.comp f, fun k => heq (f k)⟩

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

include Δ in
/-- The symmetric product embeds in a Euclidean space as a target for compactness for every pair
of families. -/
theorem exists_isStripTarget :
    ∃ (N : ℕ) (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)),
      ∀ i j, i ≠ j → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve i)) e := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Fin D.d → ℂ))
      (M := SymmetricProductSpace D.Surface D.d)
  refine ⟨N, e, fun i j hij => ?_⟩
  obtain ⟨N', e', t⟩ := (Δ.pairData i j hij).toNearlySymmetricData.exists_isStripTarget
  exact ⟨he, hemb, hinj, t.isClosed_zero, t.isClosed_one, t.finite_inter, t.straight_zero,
    t.straight_one, t.straight_inter⟩

variable {a b c : Fin n} {T : ℝ} {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {K : ι → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : Continuous K)
  (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
    Δ.marked Δ.nearDiagonal Δ.metric (Jab o) (Jbc o) (Jac o) T (K o))

section Families

include hK hfam in
/-- The families in the chart of the strip, away from the boundary of the upper domain. -/
theorem isLocalStructureFamily_upper (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) upperDomain
      fun o (p : ℝ × ℝ) => K o (discChart 1 (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz (not_le.1 fun h => ?_)⟩
  have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
  simp [upperDomain] at h0

include hK hfam in
/-- The families in the chart of the strip, away from the boundary of the lower domain. -/
theorem isLocalStructureFamily_lower (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) lowerDomain
      fun o (p : ℝ × ℝ) => K o (discChart 1 (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz (not_le.1 fun h => ?_)⟩
  have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
  simp [lowerDomain] at h0

include hK hfam in
/-- The families in the chart at `-1`, away from the boundary of its domain. -/
theorem isLocalStructureFamily_corner (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) cornerDomain
      fun o (p : ℝ × ℝ) => K o (discChart (-I) (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily_corner hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz
    (not_le.1 fun h => ?_) (not_le.1 fun h => ?_) ?_⟩
  · have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
    simp [cornerDomain] at h0
  · have h0 := hzD (mem_closedBall.2 ((dist_comm ((1 : ℝ), (0 : ℝ)) z).trans_le h))
    simp [cornerDomain] at h0
  · exact le_of_lt (show z.2 < 0 from hzD (mem_closedBall_self hδ.le))

end Families

section Bounds

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

include hK hfam in
/-- **Bounds on all derivatives in a chart.**  A chart that shows the families `i` and `j` and
in which the structures are locally a family for compactness has, at every distance from the
boundary of its domain, bounds on all derivatives of the triangles, uniform in all of them. -/
theorem exists_deriv_bound_triangle {i j : Fin n} (hij : i ≠ j)
    (hT : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve i)) e)
    {U : Set (ℝ × ℝ)} {r : ℂ} (hr : ‖r‖ = 1)
    (hUc : IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ)) (hedge : ∃ q ∈ U, q.1 = 0 ∨ q.1 = 1)
    (hloc : IsLocalStructureFamily (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve i)) U fun o (p : ℝ × ℝ) => K o (discChart r (p.1 + p.2 * I)))
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, ∀ (o : ι) (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
        IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
          (fun p => K o (discChart r (p.1 + p.2 * I))) U (cornerForm r (diskExtension u)) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z ρ ⊆ U →
          ‖iteratedFDerivWithin ℝ m (e ∘ cornerForm r (diskExtension u))
            (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let κ := {p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
    ∃ (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ ∧ p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) ψ ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun q => K p.1 (discChart r (q.1 + q.2 * I))) U (cornerForm r (diskExtension p.2))}
  have hsol : ∀ k : κ, IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
      (fun q => K k.1.1 (discChart r (q.1 + q.2 * I))) U
      (cornerForm r (diskExtension k.1.2)) := by
    rintro ⟨p, x, y, v, ψ, -, -, h⟩
    exact h
  refine (exists_deriv_bound_away hT (hloc.comp fun k : κ => k.1.1) hsol
    (fun η hη δ hδ => ?_) hρ m).imp fun C hC o x y v ψ hψ u hu h =>
      hC ⟨(o, u), x, y, v, ψ, hψ, hu, h⟩
  obtain ⟨s₀, hs₀, hsmall⟩ :=
    Δ.exists_small_energy_triangle hK hfam hT.contMDiff hij hr hUc hedge hδ hη
  refine ⟨s₀, hs₀, ?_⟩
  rintro ⟨⟨o, u⟩, x, y, v, ψ, hψ, hu, h⟩
  exact hsmall o x y v ψ hψ u hu h

variable (hne : a ≠ b) (hne' : b ≠ c) (hne'' : a ≠ c)
  (hT : ∀ i j, i ≠ j → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve i)) e)

include hK hfam hne'' hT in
/-- **Bounds in the upper chart** of the triangles smooth off the vertices. -/
theorem exists_deriv_bound_upper {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, ∀ (o : ι) (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u)
          (closedBall 0 1 \ triangleVertices) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z ρ ⊆ upperDomain →
          ‖iteratedFDerivWithin ℝ m (e ∘ cornerForm 1 (diskExtension u))
            (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := Δ.exists_deriv_bound_triangle hK hfam hne'' (hT a c hne'')
    norm_one isPreconnected_upperDomain_inter exists_edge_mem_domains.1
    (Δ.isLocalStructureFamily_upper hK hfam c a) hρ m
  exact ⟨C, fun o x y v ψ hψ u hu hsm =>
    hC o x y v ψ hψ u hu (Δ.isStripSolution_triangle (hfam o) hu hsm).1⟩

include hK hfam hne hT in
/-- **Bounds in the lower chart** of the triangles smooth off the vertices. -/
theorem exists_deriv_bound_lower {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, ∀ (o : ι) (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u)
          (closedBall 0 1 \ triangleVertices) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z ρ ⊆ lowerDomain →
          ‖iteratedFDerivWithin ℝ m (e ∘ cornerForm 1 (diskExtension u))
            (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := Δ.exists_deriv_bound_triangle hK hfam hne (hT a b hne)
    norm_one isPreconnected_lowerDomain_inter exists_edge_mem_domains.2.1
    (Δ.isLocalStructureFamily_lower hK hfam b a) hρ m
  exact ⟨C, fun o x y v ψ hψ u hu hsm =>
    hC o x y v ψ hψ u hu (Δ.isStripSolution_triangle (hfam o) hu hsm).2.1⟩

include hK hfam hne' hT in
/-- **Bounds in the chart at `-1`** of the triangles smooth off the vertices. -/
theorem exists_deriv_bound_corner {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, ∀ (o : ι) (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u)
          (closedBall 0 1 \ triangleVertices) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z ρ ⊆ cornerDomain →
          ‖iteratedFDerivWithin ℝ m (e ∘ cornerForm (-I) (diskExtension u))
            (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := Δ.exists_deriv_bound_triangle hK hfam hne' (hT b c hne')
    (by simp) isPreconnected_cornerDomain_inter exists_edge_mem_domains.2.2
    (Δ.isLocalStructureFamily_corner hK hfam c b) hρ m
  exact ⟨C, fun o x y v ψ hψ u hu hsm =>
    hC o x y v ψ hψ u hu (Δ.isStripSolution_triangle (hfam o) hu hsm).2.2⟩

end Bounds

end MultiAnalyticData

end FloerAnalysis
