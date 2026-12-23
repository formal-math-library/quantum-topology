/-
The invariant `Z` vanishes on graphs with a ribbon coloured by the zero module.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.Transport
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Zero colours

The zero module is projective and homogeneous of every degree, so it may colour a ribbon.  Every
value of the invariants `F'`, `N` and `Z` on a graph with such a ribbon is zero, and a decorated
cobordism that reaches a marked point coloured by zero has such a ribbon, as has each of its
gluings.

## Main results

* `CGP.IsColouredValue.eq_zero_of_colour`, `CGP.IsSurgeryValue.eq_zero_of_colour`,
  `CGP.IsTripleValue.eq_zero_of_colour`: the values of `F'` and `N` are zero.
* `CGP.DecoratedCobordism.IsValue.eq_zero_of_colour`: the values of `Z` are zero.
* `CGP.DecoratedCobordism.IsGluing.exists_colour`: the colour of a marked point of the middle
  surface is the colour of a point of the gluing.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Limits Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- A value of `F'` on a diagram with a point of colour zero, away from the recoloured ribbons,
is zero. -/
theorem IsColouredValue.eq_zero_of_colour {n : ℕ}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {c : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ}
    (h : IsColouredValue r Λ κ c x) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r}
    (hz : z ∈ Λ.figure.1) (hκ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s)
    (h0 : IsZero z.2.2.2) : x = 0 := by
  obtain ⟨-, v, hv, rfl⟩ := h
  refine Finset.sum_eq_zero fun V hV => ?_
  obtain ⟨Λ', hre, -, t, -, E, ⟨D, hD, hiso⟩, -, P, hP, T, hT, hx⟩ := hv V hV
  have hmem : z ∈ Λ'.figure.1 := by
    rw [hre.2]
    exact ⟨z.2.2.2, hz, Or.inl ⟨hκ, rfl⟩⟩
  have hcol : z.2.2.2 ∈ E.figure.colours := by
    rw [← hD, hiso.colours_eq]
    exact ⟨z, hmem, rfl⟩
  have hE := RibbonDiagramB.colours_figure_subset_strandColours E hcol
  rw [← hT.strandColours_eq] at hE
  have heval : RibbonDiagramB.eval (WeightModuleB.twist r) T = 0 := by
    by_cases hz0 : IsZero P
    · exact hz0.eq_of_src _ _
    · refine RibbonDiagramB.eval_eq_zero_of_mem_strandColours _ h0 T ?_
      simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
        RibbonDiagramB.dualRow, RibbonDiagramB.strandColours, RibbonDiagramB.endColours_of,
        Set.mem_union, Set.mem_singleton_iff] at hE
      have hne : z.2.2.2 ≠ P := fun e => hz0 (e ▸ h0)
      tauto
  rw [← hx]
  refine mul_eq_zero_of_right _ ?_
  exact (congrArg (t ⟨P, hP⟩) heval).trans (map_zero _)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- A value of `N` computed from a surgery presentation of a graph with a point of colour zero
is zero. -/
theorem IsSurgeryValue.eq_zero_of_colour {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) (h0 : ∃ z ∈ T.figure.1, IsZero z.2.2.2) : x = 0 := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, ⟨⟨⟨-, -, -, hfig⟩, -⟩, -⟩, -, hv, rfl⟩ := h
  obtain ⟨z, hz, hzero⟩ := h0
  rw [hfig] at hz
  obtain ⟨z₀, ⟨hz₀, hκ⟩, rfl⟩ := hz
  rw [IsColouredValue.eq_zero_of_colour hv hz₀ (fun i s _ => hκ i s) hzero, zero_div]

/-- A value of `N` of a triple with a point of colour zero is zero: a modification keeps a point
of colour zero. -/
theorem IsTripleValue.eq_zero_of_colour {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) (h0 : ∃ z ∈ T.figure.1, IsZero z.2.2.2) : x = 0 := by
  rcases h with h | ⟨-, T', w', hm, h⟩
  · exact h.eq_zero_of_colour h0
  refine h.eq_zero_of_colour ?_
  obtain ⟨P, W, α, f, g, N, β, -, -, -, -, -, -, -, -, hin, hin', hout, -, -⟩ := hm
  obtain ⟨z, hz, hzero⟩ := h0
  by_cases hK : z.1 ∈ β '' cube
  · have hz' : z ∈ (ManifoldFigure.part T.figure (β '' cube)).1 := ⟨hz, hK⟩
    rw [hin] at hz'
    obtain ⟨z₀, hz₀, rfl⟩ := hz'
    have hP : z₀.2.2.2 = P := by
      have hc := RibbonDiagramB.colours_figure_subset_strandColours _ ⟨z₀, hz₀, rfl⟩
      simpa [RibbonDiagramB.strandColours, RibbonDiagramB.endColours_of] using hc
    obtain ⟨z₁, hz₁, hP₁⟩ : P ∈ (RibbonDiagramB.figure
        ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
            ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
              (FreeMonoidalCategory.of (W, true))) f).comp
          (RibbonDiagramB.coupon _ (FreeMonoidalCategory.of (P, true)) g))).colours :=
      RibbonDiagramB.strandColours_subset_colours_figure _
        (Or.inl (Or.inl (by rw [RibbonDiagramB.endColours_of]; rfl)))
    have hmem := mem_image_of_mem (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
        WeightModuleB r => (⟨β z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
        hz₁
    refine ⟨_, ((congrArg Prod.fst hin').symm.subset hmem).1, ?_⟩
    show IsZero z₁.2.2.2
    rw [hP₁, ← hP]
    exact hzero
  · have hz' : z ∈ (ManifoldFigure.part T.figure (β '' cube)ᶜ).1 := ⟨hz, hK⟩
    rw [hout] at hz'
    exact ⟨z, hz'.1, hzero⟩

namespace DecoratedCobordism

variable {E E' : DecoratedSurface r}

/-- A value of `Z` on a closed decorated cobordism with a point of colour zero is zero. -/
theorem IsValue.eq_zero_of_colour {Y : DecoratedCobordism E E'} {v : ℂ} (h : Y.IsValue v)
    (h0 : ∃ z ∈ Y.graph.figure.1, IsZero z.2.2.2) : v = 0 := by
  obtain ⟨-, -, n, U, u, -, -, hU, hu, rfl⟩ := h
  obtain ⟨z, hz, hzero⟩ := h0
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ mem_univ z.1)
  obtain ⟨oU, T, w, -, hsame, -, hT⟩ := hu i
  have hz' : z ∈ (Y.graph.figure.part (U i)).1 := ⟨hz, hi⟩
  rw [← hsame.1] at hz'
  obtain ⟨z₀, hz₀, rfl⟩ := hz'
  have hu0 : u i = 0 := hT.eq_zero_of_colour ⟨z₀, hz₀, hzero⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hu0, mul_zero, mul_zero]

/-- The colour of a marked point of the outgoing surface is the colour of a point of the graph. -/
theorem exists_colour_of_mem_marks (M : DecoratedCobordism E E') {p : MarkedPoint r E'.surface}
    (hp : p ∈ E'.marks) : ∃ z ∈ M.graph.figure.1, z.2.2.2 = p.colour := by
  obtain ⟨a, ha, h, hcol, -, -⟩ := M.graph.marks_top p hp
  obtain ⟨b, hb, hba⟩ := M.graph.diagram.boundary_covered true a ha
  obtain ⟨top, a', ha', hcol', -, hend, -, -⟩ := M.graph.diagram.free_end b hb
  rw [hend] at hba
  simp only [Prod.mk.injEq] at hba
  have htop : top = true := by
    cases top
    · exact absurd hba.2.2 (by simp [level])
    · rfl
  subst htop
  obtain rfl := M.graph.top.position_injective a' ha' a ha (Prod.ext hba.1 hba.2.1)
  obtain ⟨z, hz, hzc⟩ := CobordismGraph.exists_mem_figure_colour_eq (T := M.graph) h b.1
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    (M.graph.diagram.strand_mem_openCube b.1 _ ⟨by norm_num, by norm_num⟩
      fun e _ => by cases e <;> norm_num [level])
  exact ⟨z, hz, hzc.trans (hcol'.trans hcol)⟩

/-- The colour of a marked point of the middle surface is the colour of a point of a gluing. -/
theorem IsGluing.exists_colour {E'' : DecoratedSurface r} {M₁ : DecoratedCobordism E E'}
    {M₂ : DecoratedCobordism E' E''} {Y : DecoratedCobordism E E''} (h : M₁.IsGluing M₂ Y)
    {p : MarkedPoint r E'.surface} (hp : p ∈ E'.marks) :
    ∃ z ∈ Y.graph.figure.1, z.2.2.2 = p.colour := by
  obtain ⟨j₁, j₂, -, -, hfig, -⟩ := h
  obtain ⟨z, hz, hzc⟩ := exists_colour_of_mem_marks M₁ hp
  have hmem := mem_image_of_mem (fun z : Σ x : M₁.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r =>
      (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Y.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)) hz
  have h1 := hfig.symm.subset (Or.inl hmem)
  exact ⟨_, h1.1, hzc⟩

end DecoratedCobordism

end CGP
