/-
Small perturbations of a family over the triangle form a continuous family of such families.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.PerturbationTaming
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePerturbation

/-!
# Perturbed families over the triangle

Finitely many fields of endomorphisms, zero on `V`, with cut off functions supported in a compact
subset of the punctured triangle and zero on the three ends, give for small parameters a
continuous family, in the `C^∞` topology, of families of nearly symmetric structures over the
triangle with the same paths at the vertices.

## Main results

* `FloerAnalysis.uniqueDiffOn_puncturedTriangle`.
* `FloerAnalysis.continuousOn_familyTopology`: smooth coefficients give continuity.
* `FloerAnalysis.exists_perturbedFamily`: the perturbed families.
-/

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-- The punctured triangle has unique derivatives. -/
theorem uniqueDiffOn_puncturedTriangle : UniqueDiffOn ℝ puncturedTriangle := by
  have hb : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, by rw [interior_closedBall (0 : ℂ) one_ne_zero]; simp⟩
  simpa [puncturedTriangle, sdiff_eq] using hb.inter
    ((((Set.finite_singleton Complex.I).insert (-1)).insert (-Complex.I)).isClosed.isOpen_compl)

section Continuity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A family of families over the triangle with smooth coefficients in every chart depends
continuously on its parameter. -/
theorem continuousOn_familyTopology {U : Set P} (hU : IsOpen U)
    {J : P → EndomorphismFamily 𝓘(ℝ, E) X}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : P × (ℂ × E) => coefficients (fun _ => J b.1 b.2.1) x₀ (0, b.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) :
    ContinuousOn J U := by
  intro a₀ ha₀
  rw [ContinuousWithinAt]
  simp only [nhds_iInf, Filter.tendsto_iInf, nhds_induced, Filter.tendsto_comap_iff]
  intro x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro K hK
  have hco : ∀ a, familyInChart 𝓘(ℝ, E) (J a) x₀ =
      fun q : ℂ × E => coefficients (fun _ => J a q.1) x₀ (0, q.2) := fun a => by
    funext q
    exact congrFun (pathInChart_eq_coefficients (fun _ => J a q.1) x₀) (0, q.2)
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun, hco]
  exact tendstoUniformlyOn_iteratedFDerivWithin_section hU
    (uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    (hJ x₀) k ha₀ hK.1 hK.2

end Continuity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {ι : Type*} [Fintype ι]

/-- **Perturbed families over the triangle.** -/
theorem exists_perturbedFamily [CompactSpace S] [CompactSpace (SymmetricProductSpace S d)]
    {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTriangleFamily a b c B V g Jab Jbc Jac T J)
    {Y : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
    (hYV : ∀ i, ∀ x ∈ V, Y i 0 x = 0)
    {ψ : ι → ℂ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψI : ∀ i z, ψ i z ∈ Icc (0 : ℝ) 1)
    (hψc : ∀ i, HasCompactSupport (ψ i)) (hψP : ∀ i, tsupport (ψ i) ⊆ puncturedTriangle)
    (hψ0 : ∀ i, ∀ z ∈ puncturedTriangle,
      z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → ψ i z = 0) :
    ∃ (U : Set (ι → ℝ))
      (Jt : (ι → ℝ) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsOpen U ∧ 0 ∈ U ∧ Jt 0 = J ∧ ContinuousOn Jt U ∧
      (∀ r ∈ U, IsTriangleFamily a b c B V g Jab Jbc Jac T (Jt r)) ∧
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : (ι → ℝ) × (ℂ × (Fin d → ℂ)) =>
          coefficients (fun _ => Jt q.1 q.2.1) x₀ (0, q.2.2))
        (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
      ∀ (x₀ : SymmetricProductSpace S d) (q : ℂ × (Fin d → ℂ)),
        q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target → ∀ r : ι → ℝ,
          HasDerivAt (fun t : ℝ => coefficients (fun _ => Jt (t • r) q.1) x₀ (0, q.2))
            (∑ i, (r i * ψ i q.1) • ((coefficients (Y i) x₀ (0, q.2)).comp
                (coefficients (fun _ => J q.1) x₀ (0, q.2)) -
              (coefficients (fun _ => J q.1) x₀ (0, q.2)).comp
                (coefficients (Y i) x₀ (0, q.2)))) 0 := by
  obtain ⟨hsm, hns, he1, he2, he3⟩ := hJ
  rcases (puncturedTriangle : Set ℂ).eq_empty_or_nonempty with hne | ⟨z₀, hz₀⟩
  · exact absurd (show (0 : ℂ) ∈ puncturedTriangle by
      simp [puncturedTriangle, Complex.ext_iff]) (by simp [hne])
  obtain ⟨⟨hdata, -⟩, -⟩ := hns z₀ hz₀
  obtain ⟨hVo, hdiag, -, -, hg⟩ := hdata.2.2
  obtain ⟨U, Jt, hU, hU0, h0, hsq, hfix, hsmooth, hder⟩ :=
    exists_conjugate_family (J := J) (D := puncturedTriangle)
      (fun z hz x v => (hns z hz).1.2.1.1 0 (left_mem_Icc.2 zero_le_one) x v)
      (contDiffOn_coefficients_family hsm) hY hψ hψI
  have hfix' : ∀ r z x, z ∉ (⋃ i, tsupport (ψ i)) ∨ x ∈ V → Jt r z x = Jt 0 z x := by
    intro r z x hzx
    rw [h0]
    refine hfix r z x fun i => ?_
    rcases hzx with hz | hx
    · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.2 ⟨i, h⟩))
    · exact Or.inr (hYV i x hx)
  have hev := eventually_isNearlySymmetricPathFor_family (g := g) hVo hdiag hg
    (isCompact_iUnion fun i => hψc i) (iUnion_subset hψP) hU hU0 hsq hsmooth
    (fun z hz => by rw [h0]; exact (hns z hz).1.2) hfix'
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 hev
  have hsm' : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : (ι → ℝ) × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => Jt q.1 q.2.1) x₀ (0, q.2.2))
      ((U ∩ O) ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ =>
    (hsmooth x₀).mono (prod_mono inter_subset_left Subset.rfl)
  have hsym : ∀ r ∈ O, ∀ z ∈ puncturedTriangle,
      IsNearlySymmetric a b B V g (Jt r z) ∧ IsNearlySymmetric b c B V g (Jt r z) := by
    intro r hr z hz
    have h1 := hO r hr z hz
    unfold IsNearlySymmetric IsNearlySymmetric.model
    exact ⟨⟨(hns z hz).1.1, h1⟩, (hns z hz).2.1, h1⟩
  have hsec : ∀ r ∈ U, ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : ℂ × (Fin d → ℂ) => coefficients (fun _ => Jt r q.1) x₀ ((0 : ℝ), q.2))
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := by
    intro r hr x₀
    have := ((hsmooth x₀).comp
      ((contDiff_const (c := r)).prodMk
        (contDiff_id : ContDiff ℝ ∞ (id : ℂ × (Fin d → ℂ) → _))).contDiffOn
      (fun q hq => mk_mem_prod hr hq))
    exact this
  refine ⟨U ∩ O, Jt, hU.inter hOo, ⟨hU0, hO0⟩, h0,
    continuousOn_familyTopology (hU.inter hOo) hsm',
    fun r hr => ⟨?_, fun z hz => hsym r hr.2 z hz, ?_, ?_, ?_⟩, hsm', hder⟩
  · exact Scaling.contMDiffOn_of_coefficients_param (hsec r hr.1)
  all_goals intro z hz hend
  · rw [← he1 z hz hend]
    funext x
    exact hfix r z x fun i => Or.inl (hψ0 i z hz (Or.inl hend))
  · rw [← he2 z hz hend]
    funext x
    exact hfix r z x fun i => Or.inl (hψ0 i z hz (Or.inr (Or.inl hend)))
  · rw [← he3 z hz hend]
    funext x
    exact hfix r z x fun i => Or.inl (hψ0 i z hz (Or.inr (Or.inr hend)))

end FloerAnalysis
