/-
A smooth family of structures over a parameter space, read through maps of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.PunctureRetraction

/-!
# Smooth families over a parameter space as families for compactness

A family of structures that depends smoothly on a parameter in a subset of a normed space, read
through maps of the strip into a compact part of it with uniformly bounded derivatives, is a
family for compactness.  For rectangles the parameter is the height and the point of the disc.

## Main results

* `FloerAnalysis.exists_parametersBounds_piece`: the bounds on a piece of a chart.
* `FloerAnalysis.isStructureFamily_comp_parameters`: the hypotheses of compactness for a compact
  family of families; `FloerAnalysis.isStructureFamily_comp_parameter` for one family.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {Ω L U : Set P}
  {ι : Type*}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- In a preferred chart the coefficients are those of the family at the parameter. -/
theorem chartCoeff_chartAt_parameter (J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace 𝓘(ℝ, E) x) (par : ℝ × ℝ → P) (x₀ : X) (z : ℝ × ℝ) (y : E) :
    chartCoeff (chartAt E x₀) (fun w => J (par w)) (z, y) =
      PathCoefficients.coefficients (fun _ => J (par z)) x₀ (0, y) :=
  (chartCoeff_chartAt (fun _ : Unit => fun _ => J (par z)) () x₀ (0, 0) y).trans
    (congrFun (pathInChart_eq_coefficients (fun _ => J (par z)) x₀) (0, y))

variable {κ : Type*} [TopologicalSpace κ] {G : κ → P → ∀ x : X,
  TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ P] in
/-- Families with jointly continuous coefficients in the preferred charts have jointly continuous
coefficients in every chart. -/
theorem continuousOn_chartCoeff_parameters
    (hcont : ∀ x₀ : X, ContinuousOn (fun a : κ × (P × E) =>
      PathCoefficients.coefficients (fun _ => G a.1 a.2.1) x₀ (0, a.2.2))
      (univ ×ˢ (Ω ×ˢ (chartAt E x₀).target)))
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContinuousOn (fun a : κ × (P × E) => chartCoeff φ (fun _ => G a.1 a.2.1) ((0, 0), a.2.2))
      (univ ×ˢ (Ω ×ˢ φ.target)) := by
  rintro ⟨i₀, q₀, y₀⟩ ⟨-, hq₀, hy₀⟩
  set x₀ := φ.symm y₀
  set ψ := chartAt E x₀
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hy₀' : y₀ ∈ chartOverlap φ ψ := ⟨hy₀, mem_chart_source E x₀⟩
  have hc : Continuous fun a : κ × (P × E) => a.2.2 := continuous_snd.comp continuous_snd
  have hN : (fun a : κ × (P × E) => a.2.2) ⁻¹' chartOverlap φ ψ ∈ 𝓝 (i₀, (q₀, y₀)) :=
    hc.continuousAt.preimage_mem_nhds ((isOpen_chartOverlap φ ψ).mem_nhds hy₀')
  refine (continuousWithinAt_inter hN).1 ?_
  have h1 : ContinuousOn (fun a : κ × (P × E) => chartConjugation φ ψ a.2.2)
      ((fun a => a.2.2) ⁻¹' chartOverlap φ ψ) :=
    (contDiffOn_chartConjugation hφ hψa).continuousOn.comp hc.continuousOn fun _ ha => ha
  have h2 : ContinuousOn
      (fun a : κ × (P × E) =>
        PathCoefficients.coefficients (fun _ => G a.1 a.2.1) x₀ (0, ψ (φ.symm a.2.2)))
      (univ ×ˢ (Ω ×ˢ φ.target) ∩ (fun a => a.2.2) ⁻¹' chartOverlap φ ψ) :=
    (hcont x₀).comp (f := fun a : κ × (P × E) => (a.1, (a.2.1, ψ (φ.symm a.2.2))))
      (continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((contDiffOn_chartChange hφ hψa).continuousOn.comp hc.continuousOn fun _ ha => ha.2)))
      fun a ha => ⟨mem_univ _, ha.1.2.1, ψ.map_source ha.2.2⟩
  refine (((h1.mono inter_subset_right).clm_apply h2).congr fun a ha => ?_) _
    ⟨⟨mem_univ _, hq₀, hy₀⟩, hy₀'⟩
  rw [chartCoeff_change hφ hψa _ _ ha.2, chartCoeff_chartAt_parameter (G a.1) (fun _ => a.2.1)]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ P] [TopologicalSpace κ] in
/-- The coefficients of a smooth family in any chart are jointly continuous. -/
theorem continuousOn_chartCoeff_parameter [NormedSpace ℝ P]
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : P × E =>
      PathCoefficients.coefficients (fun _ => J a.1) x₀ (0, a.2)) (Ω ×ˢ (chartAt E x₀).target))
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContinuousOn (fun a : P × E => chartCoeff φ (fun _ => J a.1) ((0, 0), a.2))
      (Ω ×ˢ φ.target) :=
  (continuousOn_chartCoeff_parameters (G := fun _ : Unit => J)
    (fun x₀ => (hsm x₀).continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2) hφ).comp
    (f := fun a => ((), a)) (by fun_prop) fun _ ha => ⟨mem_univ _, ha⟩

section Compact

variable [CompactSpace κ] (mem : ι → κ)
  (hsm : ∀ i (x₀ : X), ContDiffOn ℝ ∞ (fun a : P × E =>
    PathCoefficients.coefficients (fun _ => G i a.1) x₀ (0, a.2)) (Ω ×ˢ (chartAt E x₀).target))
  (hjet : ∀ (x₀ : X) (n : ℕ), ContinuousOn (fun a : κ × (P × E) =>
    iteratedFDerivWithin ℝ n (fun b : P × E =>
      PathCoefficients.coefficients (fun _ => G a.1 b.1) x₀ (0, b.2))
      (Ω ×ˢ (chartAt E x₀).target) a.2) (univ ×ˢ (Ω ×ˢ (chartAt E x₀).target)))
  (hΩu : UniqueDiffOn ℝ Ω) (hL : IsCompact L) (hLΩ : L ⊆ Ω) (hUL : U ⊆ L) (hUu : UniqueDiffOn ℝ U)
  {par : ι → ℝ × ℝ → P}
  (hpar : HasUniformDerivBounds ⊤ par (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
  (hmaps : ∀ i, MapsTo (par i) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) U)

include hsm hjet hΩu hL hLΩ hUL hUu hpar hmaps in
/-- On a small piece of a chart the coefficients of a compact family of families, read through
maps of the strip into a compact set of parameters with bounded derivatives, have bounded
derivatives. -/
theorem exists_parametersBounds_piece {φ : OpenPartialHomeomorph X E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y p : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall y r ⊆ φ.target) (hp : p ∈ closedBall y r) :
    ∃ ρ > 0, HasUniformDerivBounds ⊤ (fun i => chartCoeff φ fun w => G (mem i) (par i w))
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (closedBall y r ∩ closedBall p ρ)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set x₀ := φ.symm p
  set ψ := chartAt E x₀
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hp' : p ∈ chartOverlap φ ψ := ⟨hsub hp, mem_chart_source E x₀⟩
  set g : E → E := ψ ∘ φ.symm
  obtain ⟨σ, hσ, hσs⟩ :=
    nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds (ψ.map_source hp'.2 : g p ∈ ψ.target))
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem ((isOpen_chartOverlap φ ψ).mem_nhds hp')
      (((contDiffOn_chartChange hφ hψa).continuousOn.continuousAt
        ((isOpen_chartOverlap φ ψ).mem_nhds hp')).preimage_mem_nhds (closedBall_mem_nhds _ hσ)))
  refine ⟨ρ, hρ, ?_⟩
  set B : Set E := closedBall y r ∩ closedBall p ρ
  have hBc : IsCompact B := (isCompact_closedBall y r).inter_right isClosed_closedBall
  have hBu : UniqueDiffOn ℝ B := by
    obtain ⟨q, hq, hqy⟩ : ∃ q, q ∈ ball p ρ ∧ q ∈ ball y r :=
      mem_closure_iff_nhds.1 (by rw [closure_ball y hr.ne']; exact hp) (ball p ρ)
        (ball_mem_nhds p hρ)
    exact uniqueDiffOn_convex ((convex_closedBall y r).inter (convex_closedBall p ρ))
      ⟨q, interior_maximal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
        (isOpen_ball.inter isOpen_ball) ⟨hqy, hq⟩⟩
  have hBs : B ⊆ chartOverlap φ ψ := fun q hq => (hρs hq.2).1
  have hball : UniqueDiffOn ℝ (closedBall (g p) σ) := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨g p, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hσ)⟩
  have hTu : UniqueDiffOn ℝ (U ×ˢ closedBall (g p) σ) := hUu.prod hball
  have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := uniqueDiffOn_closedStrip
  have hQu : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ B) := hSu.prod hBu
  have hfst : UniqueDiffOn ℝ (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    simpa [← prod_univ] using hSu.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E))
  have hsnd : UniqueDiffOn ℝ (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E ⁻¹' B) := by
    rw [show ContinuousLinearMap.snd ℝ (ℝ × ℝ) E ⁻¹' B = (univ : Set (ℝ × ℝ)) ×ˢ B by ext q; simp]
    exact uniqueDiffOn_univ.prod hBu
  have hF : HasUniformDerivBounds ⊤ (fun (i : ι) (a : P × E) =>
      PathCoefficients.coefficients (fun _ => G (mem i) a.1) x₀ (0, a.2))
      (U ×ˢ closedBall (g p) σ) := by
    have hsub' : U ×ˢ closedBall (g p) σ ⊆ Ω ×ˢ ψ.target := prod_mono (hUL.trans hLΩ) hσs
    refine ⟨fun i => (hsm (mem i) x₀).mono hsub', fun k _ => ?_⟩
    obtain ⟨C, hC⟩ := ((isCompact_univ (X := κ)).prod
      (hL.prod (isCompact_closedBall (g p) σ))).exists_bound_of_continuousOn
        ((hjet x₀ k).mono (prod_mono subset_rfl (prod_mono hLΩ hσs)))
    refine ⟨C, fun i q hq => ?_⟩
    rw [iteratedFDerivWithin_subset hsub' hTu (hΩu.prod ψ.open_target.uniqueDiffOn)
      ((hsm (mem i) x₀).of_le (by exact_mod_cast le_top)) hq]
    exact hC (mem i, q) ⟨mem_univ _, hUL hq.1, hq.2⟩
  have hg : HasUniformDerivBounds ⊤ (fun _ : ι => g) B :=
    HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_chartChange hφ hψa)
      (isOpen_chartOverlap φ ψ).uniqueDiffOn hBc hBs subset_rfl hBu
  have hc : HasUniformDerivBounds ⊤ (fun _ : ι => chartConjugation φ ψ) B :=
    HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_chartConjugation hφ hψa)
      (isOpen_chartOverlap φ ψ).uniqueDiffOn hBc hBs subset_rfl hBu
  refine ((hc.comp_clm hBu _ hsnd hQu fun q hq => hq.2).clm_apply
    (hF.comp ((hpar.comp_clm hSu _ hfst hQu fun q hq => hq.1).prodMk
      (hg.comp_clm hBu _ hsnd hQu fun q hq => hq.2) hQu) hTu hQu
      fun i q hq => ⟨hmaps i hq.1, (hρs hq.2.2).2⟩) hQu).congr fun i q hq => ?_
  show chartCoeff φ (fun w => G (mem i) (par i w)) (q.1, q.2) = _
  rw [chartCoeff_change hφ hψa _ _ (hBs hq.2), chartCoeff_chartAt_parameter (G (mem i)) (par i)]
  rfl

include hsm hjet hΩu hL hLΩ hUL hUu hpar hmaps in
/-- **A compact family of smooth families over a parameter space as a family for compactness.** -/
theorem isStructureFamily_comp_parameters
    (hsq : ∀ i, ∀ q ∈ Ω, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), G i q x (G i q x v) = -v)
    {T₀ T₁ : Set X}
    (htr : ∀ T ∈ ({T₀, T₁} : Set (Set X)), ∀ (φ : OpenPartialHomeomorph X E) (S : Submodule ℝ E),
      IsStraightened φ S T → ∀ i, ∀ q ∈ Ω, ∀ y ∈ φ.target, y ∈ S → ∀ v ∈ S,
        chartCoeff φ (fun _ => G i q) ((0, 0), y) v ∈ S → v = 0) :
    IsStructureFamily T₀ T₁ fun i w => G (mem i) (par i w) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hcont : ∀ x₀ : X, ContinuousOn (fun a : κ × (P × E) =>
      PathCoefficients.coefficients (fun _ => G a.1 a.2.1) x₀ (0, a.2.2))
      (univ ×ˢ (Ω ×ˢ (chartAt E x₀).target)) := fun x₀ =>
    ((continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => P × E)
      (E →L[ℝ] E)) 0).comp_continuousOn (hjet x₀ 0)).congr fun a _ =>
        (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := fun b : P × E =>
          PathCoefficients.coefficients (fun _ => G a.1 b.1) x₀ (0, b.2)) _).symm
  have hline : ∀ T ∈ ({T₀, T₁} : Set (Set X)), ∀ (φ : OpenPartialHomeomorph X E)
      (S : Submodule ℝ E), IsStraightened φ S T → ∀ A ⊆ φ.target, IsCompact A →
        ∀ s ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ A, y ∈ S → ∀ v ∈ S, ∀ w ∈ S,
          ‖v‖ ≤ c * ‖chartCoeff φ (fun z => G (mem i) (par i z)) ((s, t), y) v - w‖ := by
    intro T hT φ S hφ A hA hAc s hs
    have hSc : IsClosed (S : Set E) := S.closed_of_finiteDimensional
    set C : Set ((κ × (P × E)) × E) :=
      (univ ×ˢ (L ×ˢ (A ∩ S))) ×ˢ ((S : Set E) ∩ Metric.sphere 0 1)
    have hCc : IsCompact C := (isCompact_univ.prod (hL.prod (hAc.inter_right hSc))).prod
      ((isCompact_sphere 0 1).inter_left hSc)
    set f : (κ × (P × E)) × E → ℝ := fun a =>
      infDist (chartCoeff φ (fun _ => G a.1.1 a.1.2.1) ((0, 0), a.1.2.2) a.2) (S : Set E)
    have hfc : ContinuousOn f C :=
      (continuous_infDist_pt _).comp_continuousOn (((continuousOn_chartCoeff_parameters hcont
        hφ.1).comp continuous_fst.continuousOn fun a ha =>
          ⟨mem_univ _, hLΩ ha.1.2.1, hA ha.1.2.2.1⟩) |>.clm_apply continuous_snd.continuousOn)
    have hpos : ∀ a ∈ C, 0 < f a := fun a ha => by
      refine (hSc.notMem_iff_infDist_pos ⟨0, S.zero_mem⟩).1 fun hmem => ?_
      have hv := htr T hT φ S hφ _ _ (hLΩ ha.1.2.1) _ (hA ha.1.2.2.1) ha.1.2.2.2 _ ha.2.1 hmem
      simpa [hv] using ha.2.2
    obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ a ∈ C, c ≤ f a := by
      rcases C.eq_empty_or_nonempty with hCe | hCn
      · exact ⟨1, one_pos, fun a ha => absurd ha (hCe ▸ notMem_empty a)⟩
      · obtain ⟨a, ha, hmin⟩ := hCc.exists_isMinOn hCn hfc
        exact ⟨f a, hpos a ha, fun b hb => hmin hb⟩
    refine ⟨1 / c, fun i t y hy hyS v hv w hw => ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hm : ((mem i, (par i (s, t), y)), ‖v‖⁻¹ • v) ∈ C :=
      ⟨⟨mem_univ _, hUL (hmaps i ⟨hs, mem_univ _⟩), hy, hyS⟩, S.smul_mem _ hv, by simp [norm_smul, hn.ne']⟩
    have hle : c ≤
        ‖chartCoeff φ (fun z => G (mem i) (par i z)) ((s, t), y) (‖v‖⁻¹ • v) - ‖v‖⁻¹ • w‖ := by
      refine (hcle _ hm).trans ?_
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (S.smul_mem _ hw)
    rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      le_div_iff₀ hn] at hle
    linarith [mul_comm c ‖v‖]
  refine ⟨fun i z hz x v => hsq _ _ (hLΩ (hUL (hmaps i hz))) x v, fun φ hφ y r hr hsub => ?_,
    fun φ S h A hA hAc => hline T₀ (Or.inl rfl) φ S h A hA hAc 0 ⟨le_rfl, zero_le_one⟩,
    fun φ S h A hA hAc => hline T₁ (Or.inr rfl) φ S h A hA hAc 1 ⟨zero_le_one, le_rfl⟩⟩
  choose ρ hρ hb using fun p : E => fun hp : p ∈ closedBall y r =>
    exists_parametersBounds_piece mem hsm hjet hΩu hL hLΩ hUL hUu hpar hmaps hφ hr hsub hp
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hloc : ∀ (p : E) (hp : p ∈ closedBall y r),
      (S ×ˢ closedBall y r) ∩ (univ ×ˢ ball p (ρ p hp)) =
        (S ×ˢ (closedBall y r ∩ closedBall p (ρ p hp))) ∩ (univ ×ˢ ball p (ρ p hp)) :=
      fun p hp => by
    ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2, ball_subset_closedBall h.2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall y r).elim_finite_subcover
    (fun p : closedBall y r => ball (p : E) (ρ p p.2)) (fun _ => isOpen_ball)
    fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hρ _ _)⟩
  refine ⟨fun i => contDiffOn_of_locally_contDiffOn fun q hq =>
    ⟨univ ×ˢ ball q.2 (ρ q.2 hq.2), isOpen_univ.prod isOpen_ball,
      ⟨mem_univ _, mem_ball_self (hρ _ _)⟩, ?_⟩, fun k hk => ?_⟩
  · rw [hloc]
    exact ((hb q.2 hq.2).1 i).mono inter_subset_left
  · choose C hC using fun p : closedBall y r => (hb p p.2).2 k hk
    refine ⟨∑ p ∈ s, |C p|, fun i q hq => ?_⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs hq.2)
    have ho : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2)) :=
      isOpen_univ.prod isOpen_ball
    have hmem : q ∈ (univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2) := ⟨mem_univ _, hqp⟩
    rw [← iteratedFDerivWithin_inter_open ho hmem, hloc p p.2,
      iteratedFDerivWithin_inter_open ho hmem]
    exact (hC p i q ⟨hq.1, hq.2, ball_subset_closedBall hqp⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hp))

end Compact

variable (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : P × E =>
    PathCoefficients.coefficients (fun _ => J a.1) x₀ (0, a.2)) (Ω ×ˢ (chartAt E x₀).target))
  (hΩu : UniqueDiffOn ℝ Ω) (hL : IsCompact L) (hLΩ : L ⊆ Ω) (hUL : U ⊆ L) (hUu : UniqueDiffOn ℝ U)
  {par : ι → ℝ × ℝ → P}
  (hpar : HasUniformDerivBounds ⊤ par (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
  (hmaps : ∀ i, MapsTo (par i) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) U)

include hsm hΩu hL hLΩ hUL hUu hpar hmaps in
/-- **A smooth family over a parameter space as a family for compactness.** -/
theorem isStructureFamily_comp_parameter
    (hsq : ∀ q ∈ Ω, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J q x (J q x v) = -v)
    {T₀ T₁ : Set X}
    (htr : ∀ T ∈ ({T₀, T₁} : Set (Set X)), ∀ (φ : OpenPartialHomeomorph X E) (S : Submodule ℝ E),
      IsStraightened φ S T → ∀ q ∈ Ω, ∀ y ∈ φ.target, y ∈ S → ∀ v ∈ S,
        chartCoeff φ (fun _ => J q) ((0, 0), y) v ∈ S → v = 0) :
    IsStructureFamily T₀ T₁ fun i w => J (par i w) :=
  isStructureFamily_comp_parameters (G := fun _ : Unit => J) (fun _ => ()) (fun _ => hsm)
    (fun x₀ n => ((hsm x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (hΩu.prod (chartAt E x₀).open_target.uniqueDiffOn)).comp continuous_snd.continuousOn
        fun _ ha => ha.2)
    hΩu hL hLΩ hUL hUu hpar hmaps (fun _ => hsq)
    fun T hT φ S h _ => htr T hT φ S h

end FloerAnalysis
