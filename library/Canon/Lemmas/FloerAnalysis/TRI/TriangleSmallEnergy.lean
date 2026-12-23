/-
Small energy on small squares for holomorphic triangles of classes free of the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAvoid
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTaming

/-!
# Small squares of holomorphic triangles carry little energy

Each of the three charts of a triangle shows two of the three families, so the bound on small
squares for the strips of the diagram of that pair applies: the triangles miss a neighbourhood of
the basepoints and a compact family of families over the triangle has one constant of taming.
The radius depends neither on the generators, the class, the member of the family nor on the
triangle.

## Main results

* `FloerAnalysis.MultiAnalyticData.isStripSolution_triangle`: the three charts of a triangle.
* `FloerAnalysis.MultiAnalyticData.exists_small_energy_triangle`: the bound in a chart.
-/

open Complex Metric Set MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- A point of the open disc is not a vertex. -/
theorem mem_puncturedTriangle_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ puncturedTriangle :=
  ⟨ball_subset_closedBall hz, fun hv => by
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> simp at hz⟩

/-- The part of the upper domain in the open strip is connected. -/
theorem isPreconnected_upperDomain_inter :
    IsPreconnected (upperDomain ∩ Ioo (0 : ℝ) 1 ×ˢ univ) := by
  rw [inter_eq_right.2 fun p hp => show p ∈ upperDomain from Or.inl hp.1.1]
  exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected

/-- The part of the lower domain in the open strip is connected. -/
theorem isPreconnected_lowerDomain_inter :
    IsPreconnected (lowerDomain ∩ Ioo (0 : ℝ) 1 ×ˢ univ) := by
  rw [inter_eq_right.2 fun p hp => show p ∈ lowerDomain from Or.inl hp.1.1]
  exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected

/-- The part of the domain at `-1` in the open strip is connected. -/
theorem isPreconnected_cornerDomain_inter :
    IsPreconnected (cornerDomain ∩ Ioo (0 : ℝ) 1 ×ˢ univ) := by
  rw [show cornerDomain ∩ Ioo (0 : ℝ) 1 ×ˢ univ = Ioo (0 : ℝ) 1 ×ˢ Iio 0 by
    ext p; simp [cornerDomain, and_comm]]
  exact ((convex_Ioo (0 : ℝ) 1).prod (convex_Iio 0)).isPreconnected

/-- Each of the three domains meets an edge of the strip. -/
theorem exists_edge_mem_domains :
    (∃ q ∈ upperDomain, q.1 = 0 ∨ q.1 = 1) ∧ (∃ q ∈ lowerDomain, q.1 = 0 ∨ q.1 = 1) ∧
      ∃ q ∈ cornerDomain, q.1 = 0 ∨ q.1 = 1 :=
  ⟨⟨(1, 0), Or.inl one_pos, Or.inr rfl⟩, ⟨(1, 0), Or.inl one_pos, Or.inr rfl⟩,
    ⟨((0 : ℝ), (-1 : ℝ)), show (-1 : ℝ) < 0 by norm_num, Or.inl rfl⟩⟩

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {a b c : Fin n} {T : ℝ}

/-- A holomorphic triangle that is smooth off the vertices solves the equation in the three
charts, with the tori of the three pairs of families as boundary conditions. -/
theorem isStripSolution_triangle
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {x : D.Generator a b} {y : D.Generator b c} {v : D.Generator a c}
    {ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u)
      (closedBall 0 1 \ triangleVertices)) :
    IsStripSolution (torus (range ∘ D.curve c)) (torus (range ∘ D.curve a))
        (fun p => J (discChart 1 (p.1 + p.2 * I))) upperDomain (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve c)) (torus (range ∘ D.curve b))
        (fun p => J (discChart (-I) (p.1 + p.2 * I))) cornerDomain
        (cornerForm (-I) (diskExtension u)) := by
  obtain ⟨⟨-, -, -, hα, hβ, hγ⟩, -, -, heq⟩ := hu
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : SymmetricProductSpace D.Surface D.d)
      (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x), J z x (J z x v) = -v := fun z hz p w =>
    (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 (left_mem_Icc.2 zero_le_one) p w
  have hval : ∀ (z : ℂ) (hz : ‖z‖ = 1),
      diskExtension u z = u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ := fun z hz => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
  exact ⟨isStripSolution_upper hJ hsm heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h''),
    isStripSolution_lower hJ hsm heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hβ _ h h' h''),
    isStripSolution_corner hJ hsm heq (fun z h h' h'' => hval z h ▸ hβ _ h h' h'')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h'')⟩

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {K : ι → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : Continuous K)
  (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
    Δ.marked Δ.nearDiagonal Δ.metric (Jab o) (Jbc o) (Jac o) T (K o))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)

include hK hfam he in
/-- **Small squares of holomorphic triangles carry little energy**, uniformly in the generators,
the class free of the basepoints, the member of the family and the triangle, in a chart that
shows the families `i` and `j`. -/
theorem exists_small_energy_triangle {i j : Fin n} (hij : i ≠ j) {U : Set (ℝ × ℝ)} {r : ℂ}
    (hr : ‖r‖ = 1) (hUc : IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ))
    (hedge : ∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ > 0, ∀ (o : ι) (x : D.Generator a b) (y : D.Generator b c) (v : D.Generator a c)
      (ψ : TriangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
        IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
          (fun p => K o (discChart r (p.1 + p.2 * I))) U (cornerForm r (diskExtension u)) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm r (diskExtension u)) w‖ ^ 2) ≤
              ENNReal.ofReal η := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_taming_triangleFamily hg hV hdiag hK hfam
  obtain ⟨N, hNo, hwN, hN⟩ := Δ.exists_avoid_basepoints
  obtain ⟨ρ, hρ, hmain⟩ := Δ.exists_small_energy_solution hij hNo hwN he hC₁ hδ hη
  refine ⟨ρ, hρ, fun o x y v ψ hψ u hu hsol => hmain U _ _ hsol hUc hedge (fun w hw p hp => ?_)
    fun w hw => ?_⟩
  · have hb : discChart r ((w.1 : ℂ) + w.2 * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_discChart_le hr (by rw [re_coord]; exact hw.2.1))
    rw [cornerForm, diskExtension, dif_pos hb] at hp
    exact hN a b c (Jab o) (Jbc o) (Jac o) T _ (hfam o) x y v ψ hψ u hu ⟨_, hb⟩ p hp
  · have hmem := mem_puncturedTriangle_of_mem_ball (z := discChart r ((w.1 : ℂ) + w.2 * I))
      (mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hw.2.1)))
    have hpt := ((hfam o).2.1 _ hmem).1.2
    exact ⟨hpt.1.1 0 (left_mem_Icc.2 zero_le_one), hpt.2.1 0 (left_mem_Icc.2 zero_le_one),
      fun p hp v w hvw => (hC₁b o _ hmem p hp v w hvw).2⟩

end MultiAnalyticData

end FloerAnalysis
