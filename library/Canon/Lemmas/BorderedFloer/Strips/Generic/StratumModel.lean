/-
Models at simple curves for the strata.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.BoundaryFibres
import Canon.Lemmas.BorderedFloer.Strips.East.ChordsAtHeight
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumLate
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelExistence
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections

/-!
# Models at simple curves

At a simple curve with nonempty sets of chords there is a model for the constant family of its
structure whose discs are about the branch points, with one moving height for each set of chords,
whose centre is the curve except where an angular field has no zero, and in whose flat charts the
curve is within half a change radius of the centre.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_branchModel_system`: the model in a given flat
  system, with the flat charts at the ends.
* `BorderedFloer.Strips.IsSimpleCurve.exists_branchModel`: the model.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {V : Set H.Surface} {W : H.Surface → ℂ}

/-- **The model at a simple curve, with the given flat system and the flat charts at its ends**,
of one radius however small the change radius asked for, so that models at two curves can be
glued. -/
theorem IsSimpleCurve.exists_branchModel_system (K : H.structuresSplitOver V)
    (h : IsSimpleCurve H (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hW : IsAngularField H W) (e : FlatSystem H) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (ι : Type) (_ : Fintype ι)
      (M : CurveModel H V (fun _ : ℝ => K.1) univ 0 u v Pm Pp E ι (Fin ρs.length))
      (s : Fin ρs.length → ℝ),
      M.radius = ρ ∧ StrictMono s ∧ (∀ l, M.data.centre l = 1 + s l * Complex.I) ∧
      (Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
        (closedBall (M.data.centre l') (M.data.bump l').rOut)) ∧
      (∀ q ∈ E, ∃ l, M.data.centre l = v q) ∧ (∀ i, 2 ≤ M.data.order i) ∧
      range M.data.value = criticalValues v ∧
      M.system = e ∧
      (∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ M.cover.nbhd i, M.cover.readingChart i = flatChartAt H (u q)) ∧
      (∀ p, M.centre =ᶠ[𝓝 p] u ∨ W (u p) ≠ 0 ∧ W (M.centre p) ≠ 0) ∧
      ∃ δ η : ℝ, δ ≤ ε ∧ M.IsChangeRadius δ ∧ 0 < η ∧
        ∀ i, Disjoint (M.cover.nbhd i) E → ∀ p ∈ closure (M.cover.nbhd i),
          let c := M.cover.readingChart i
          u p ∈ c.source ∧ (M.centre p, u p) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u p)‖ < η →
            z ∈ c.target ∧ (M.centre p, c.symm z) ∈ M.system.domain ∧
              ‖flatDifference M.system c (M.centre p) (c.symm z)‖ < δ / 2 ∧
              M.expMap i (c (M.centre p))
                (flatDifference M.system c (M.centre p) (c.symm z)) = z := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨t, ht, hcov, -, -⟩ := h.exists_chords_iff
  have hint : ∀ q, q ∉ (𝓡∂ 2).boundary X → u q ≠ H.puncture := fun q hq hu =>
    hq (h.punctures.2.1 (.inr ((h.eq_puncture_iff q).1 hu)))
  let N : X → Set X := fun q =>
    if q ∈ (𝓡∂ 2).boundary X then univ else u ⁻¹' (flatChartAt H (u q)).source
  have hN : ∀ q, N q ∈ 𝓝 q := fun q => by
    by_cases hq : q ∈ (𝓡∂ 2).boundary X
    · simp only [N, if_pos hq, univ_mem]
    · simp only [N, if_neg hq]
      exact h.continuous.1.continuousAt.preimage_mem_nhds
        ((flatChartAt H (u q)).open_source.mem_nhds (flatChartAt_spec (hint q hq)).1)
  obtain ⟨S, hS, D, hcen, hD, hsep⟩ := exists_deformationData h.isStripMap
    (c := fun l : Fin ρs.length => (1 : ℂ) + t l * Complex.I)
    (fun l l' e => ht.injective (by simpa using congrArg Complex.im e))
    (fun l => .inr (by simp)) hN
  have hE : ∀ q ∈ E, ∃ l, D.centre l = v q := fun q hq =>
    (hcov q hq).imp fun l hl => by rw [hcen]; exact hl.symm
  have hchart : ∀ i : S, ∃ b, IsFlatChart H b ∧ u '' D.core i ⊆ b.source ∧
      ∀ q ∈ b.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b q) := fun i => by
    obtain ⟨-, -, -, -, hsub⟩ := hD i
    have hi : (i : X) ∉ (𝓡∂ 2).boundary X := ((hS i).1 i.2).1
    obtain ⟨-, hflat, hpos⟩ := flatChartAt_spec (hint i hi)
    refine ⟨_, hflat, ?_, hpos⟩
    rintro _ ⟨p, ⟨z, hz, rfl⟩, rfl⟩
    have := hsub ((D.disc i).map_target (D.closedBall_subset i hz))
    simpa [N, if_neg hi] using this
  have hG₀x : ∀ q ∈ Pm ∪ Pp, u q ∈ {a | W a = 0}ᶜ := fun q hq => by
    have hne : u q ≠ H.puncture := fun hu =>
      disjoint_left.1 h.punctures.2.2.2 hq ((h.eq_puncture_iff q).1 hu)
    refine hW.ne_zero ?_ hne
    rcases hq with hq | hq
    · exact .inr (x.2.1 (h.asymptotic.1.2.subset ⟨q, hq, rfl⟩)).2
    · exact .inr (y.2.1 (h.asymptotic.2.2.subset ⟨q, hq, rfl⟩)).2
  obtain ⟨ρ, hρ, hM⟩ :=
    h.exists_curveModel_radius K.2 hV (Jf := fun _ : ℝ => K.1)
      (fun x₀ => (contDiffOn_coefficients_structure K x₀).comp contDiff_snd.contDiffOn
        fun q hq => hq.2)
      isOpen_univ (mem_univ 0) (fun _ _ => K.2) e D hsep hE hchart
      hW.finite_zeros.isClosed.isOpen_compl hG₀x
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  obtain ⟨M, hrad, hdata, hsys, hcentre, hread, δ, hδ, hδε, hδr, hch, η, hη, hclose⟩ := hM ε hε
  subst hdata
  exact ⟨S, inferInstance, M, t, hrad, ht, fun l => congrFun hcen l, hsep, hE,
    fun i => (hD i).2.2.2.1, range_value_eq_criticalValues hS fun i => (hD i).1,
    hsys, hread, hcentre, δ, η, hδε, ⟨hδ, hδr, hch⟩, hη, hclose⟩

/-- **The model at a simple curve.** -/
theorem IsSimpleCurve.exists_branchModel (K : H.structuresSplitOver V)
    (h : IsSimpleCurve H (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hW : IsAngularField H W) :
    ∃ (ι : Type) (_ : Fintype ι)
      (M : CurveModel H V (fun _ : ℝ => K.1) univ 0 u v Pm Pp E ι (Fin ρs.length))
      (s : Fin ρs.length → ℝ),
      StrictMono s ∧ (∀ l, M.data.centre l = 1 + s l * Complex.I) ∧
      (Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
        (closedBall (M.data.centre l') (M.data.bump l').rOut)) ∧
      (∀ q ∈ E, ∃ l, M.data.centre l = v q) ∧ (∀ i, 2 ≤ M.data.order i) ∧
      range M.data.value = criticalValues v ∧
      (∀ p, M.centre =ᶠ[𝓝 p] u ∨ W (u p) ≠ 0 ∧ W (M.centre p) ≠ 0) ∧
      ∃ δ η : ℝ, M.IsChangeRadius δ ∧ 0 < η ∧
        ∀ i, Disjoint (M.cover.nbhd i) E → ∀ p ∈ closure (M.cover.nbhd i),
          let c := M.cover.readingChart i
          u p ∈ c.source ∧ (M.centre p, u p) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u p)‖ < η →
            z ∈ c.target ∧ (M.centre p, c.symm z) ∈ M.system.domain ∧
              ‖flatDifference M.system c (M.centre p) (c.symm z)‖ < δ / 2 ∧
              M.expMap i (c (M.centre p))
                (flatDifference M.system c (M.centre p) (c.symm z)) = z := by
  obtain ⟨_, -, hM⟩ := h.exists_branchModel_system K hV hW (nonempty_flatSystem (H := H)).some
  obtain ⟨ι, iι, M, s, -, hs, hc, hsep, hE, hord, hrange, -, -, hcentre, δ, η, -, hrest⟩ :=
    hM 1 one_pos
  exact ⟨ι, iι, M, s, hs, hc, hsep, hE, hord, hrange, hcentre, δ, η, hrest⟩

end BorderedFloer.Strips
