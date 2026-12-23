/-
The tuple of the other points where one point of a disc of a small free pair is inside.
-/
import Canon.Lemmas.FloerAnalysis.CPT.ChartReading
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.OuterPart
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsArea
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter

/-!
# The outer part of a disc of a small free pair

Where one point of a tuple is inside `‖ζ‖ < t ^ 6` and the others are outside the closed disc,
the path of a small free pair is the split path.  So the inner point of a disc is holomorphic
there, the other points solve the equation of the diagram where the cut-off is one, keep to its
tori and have the old generators as limits, and their Dirichlet integral is at most a constant
times a bound on the multiplicities of the class, with a constant that depends on neither the
parameters, nor the path, nor the disc.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.isStripSolution_outer`: the equation.
* `FloerAnalysis.Link.IsFreeNeckModel.mdifferentiableAt_inner`: the inner point.
* `FloerAnalysis.Link.mem_points_outer_iff`: the points are kept.
* `FloerAnalysis.Link.IsFreeNeckModel.tendsto_outer`: the limits.
* `FloerAnalysis.Link.exists_forall_lintegral_outer_le`: the bound.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Link

/-- A Hermitian metric of a diagram has an area bound. -/
theorem exists_hasAreaBound {D : PointedDiagram} (A : AnalyticData D) :
    ∃ K : ℝ≥0, Stab.HasAreaBound A.metric K := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨J₀, ⟨-, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨K, hK⟩ := exists_lintegral_areaDensity_le (g := A.metric) hg
  exact ⟨K, hK⟩

/-- The tuples of an outer piece keep their points when the point inside is removed. -/
theorem mem_points_outer_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [Nonempty X] {c : BoundaryCoordinates X 1} {ρ : ℝ} {d : ℕ}
    {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ (Stab.splitChart (d := d) (coordOuter c ρ) (isOpen_coordDisc c ρ)
      (disjoint_coordOuter_coordDisc c ρ)).target)
    {q : X} (hq : q ∉ closure (coordDisc c ρ)) :
    q ∈ points y ↔ q ∈ points ((Stab.splitChart (d := d) (coordOuter c ρ) (isOpen_coordDisc c ρ)
      (disjoint_coordOuter_coordDisc c ρ)).symm y).1 := by
  set Φ := Stab.splitChart (d := d) (coordOuter c ρ) (isOpen_coordDisc c ρ)
    (disjoint_coordOuter_coordDisc c ρ)
  have hp := Φ.map_target hy
  rw [Stab.splitChart_source] at hp
  conv_lhs => rw [← Φ.right_inv hy]
  exact Stab.mem_points_gluePoint_iff (e := coordOuter c ρ) (disjoint_coordOuter_coordDisc c ρ) hp
    (p := q) hq

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ} {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}
  {t : ℝ} {h : IsFreeScale τ (t ^ 40)} {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x y : (freePairData S.target S.disjoint h).addPair.Generator}
  {φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}

section Model

variable (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')

include hM

/-- The radius of the inner side and the factor. -/
theorem IsFreeNeckModel.pow_bounds : t ^ 6 < 4 ∧ t ^ 40 < t ^ 6 := by
  have h0 := hM.pos
  have h1 := hM.lt_half
  refine ⟨?_, ?_⟩
  · have : t ^ 6 ≤ 1 := pow_le_one₀ h0.le (by linarith)
    linarith
  · exact pow_lt_pow_right_of_lt_one₀ h0 (by linarith) (by norm_num)

/-- A point off the domain of the coordinate is outside the closed disc. -/
theorem IsFreeNeckModel.notMem_closure_of_notMem {a : P.D.Surface}
    (ha : a ∉ (S.coord.coord 0).source) : a ∉ closure (coordDisc S.coord (t ^ 6)) :=
  mem_coordOuter S.target hM.pow_bounds.1 fun h => absurd h ha

/-- A tuple of a torus of the diagram with the pair in the product piece has as its outer part a
tuple of the old torus. -/
theorem IsFreeNeckModel.outer_mem_torus {b : Circle → P.D.Surface}
    {γ : Fin P.D.d → Circle → P.D.Surface} (hγ : ∀ i s, γ i s ∉ (S.coord.coord 0).source)
    {z : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hz : z ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).target)
    (hT : z ∈ torus (range ∘ (Fin.cons b γ : Fin (P.D.d + 1) → Circle → P.D.Surface))) :
    ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm
        z).1 ∈ torus (range ∘ γ) := by
  set Φ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
    (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))
  obtain ⟨p, hp, rfl⟩ := hT
  have htail : ∀ i : Fin P.D.d, p i.succ ∈ range (γ i) := fun i => by
    have := hp i.succ
    simpa using this
  have hoff : ∀ i : Fin P.D.d, p i.succ ∉ (S.coord.coord 0).source := fun i => by
    obtain ⟨s, hs⟩ := htail i
    exact hs ▸ hγ i s
  have hin : p 0 ∈ coordDisc S.coord (t ^ 6) := by
    obtain ⟨hsrc, hW⟩ := (Stab.mem_splitChart_source _ _ _).1 (Φ.map_target hz)
    have hpts : ∀ q, Φ q = SymmetricProductSpace.mk p →
        q.2 ∈ points (SymmetricProductSpace.mk p) := fun q hq => by
      rw [← hq, Stab.coe_splitChart, Stab.points_gluePoint]
      exact Multiset.mem_cons_self _ _
    obtain ⟨i, hi⟩ := mem_points_mk.1 (hpts _ (Φ.right_inv hz))
    rw [← hi] at hW
    induction i using Fin.cases with
    | zero => exact hW
    | succ i => exact absurd hW.1 (hoff i)
  have hsrc : ((SymmetricProductSpace.mk fun i => p i.succ, p 0) :
      SymmetricProductSpace P.D.Surface P.D.d × P.D.Surface) ∈ Φ.source :=
    (Stab.mem_splitChart_source _ _ _).2 ⟨fun a ha => by
      obtain ⟨i, rfl⟩ := mem_points_mk.1 ha
      exact hM.notMem_closure_of_notMem (hoff i), hin⟩
  have heq : Φ (SymmetricProductSpace.mk (fun i => p i.succ), p 0) =
      SymmetricProductSpace.mk p := by
    rw [Stab.splitChart_apply, map_mk, appendPoint_mk]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [← heq, Φ.left_inv hsrc]
  exact ⟨fun i => p i.succ, htail, rfl⟩

/-- A disc of the path of the pair read on the strip is a strip solution. -/
theorem IsFreeNeckModel.isStripSolution_stripForm
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ) :
    IsStripSolution (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower)) (fun z => J' z.1) univ
      (stripForm u) := by
  obtain ⟨-, hW, -, hhol⟩ := hu
  exact FloerAnalysis.isStripSolution_stripForm hM.isPath.1.1 hW hhol
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A' hM.isPath hW hhol).1

/-- **The equation.**  On an open set where one point of a disc is inside and the cut-off at it is
one, the other points are a strip solution of the diagram. -/
theorem IsFreeNeckModel.isStripSolution_outer
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsplit : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z ∈
      (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
        (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).target)
    (hone : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, χ
      ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
        (isOpen_coordDisc S.coord (t ^ 6))
        (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm (stripForm u z)).2 = 1) :
    IsStripSolution (torus (range ∘ P.D.upper)) (torus (range ∘ P.D.lower)) (fun z => J z.1) U
      (fun z => ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
        (isOpen_coordDisc S.coord (t ^ 6))
        (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm (stripForm u z)).1) := by
  have hoff : ∀ a ∈ Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper,
      a ∉ (S.coord.coord 0).source := fun a ha h => disjoint_left.1 S.disjoint h (Or.inl ha)
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact Stab.isStripSolution_split _ _ _ (contMDiffOn_coordOuter S.coord _).1
    (contMDiffOn_coordOuter S.coord _).2
    ((hM.isStripSolution_stripForm hu).mono hU (subset_univ _)) hsplit
    (fun s hs z hz => hM.eq_split s hs z hz)
    (fun s hs x => ⟨ContinuousLinearMap.ext fun v : Fin P.D.d → ℂ => S.good.1.1.1 s hs x v,
      (Stab.isUnit_scaling hdiag hg S.good.1 hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1⟩) hone
    (fun z hT hz => hM.outer_mem_torus
      (fun i s => hoff _ (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩))) hz hT)
    (fun z hT hz => hM.outer_mem_torus
      (fun i s => hoff _ (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩))) hz hT)

/-- **The inner point is holomorphic.** -/
theorem IsFreeNeckModel.mdifferentiableAt_inner
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ)
    {w : ℂ} (hw : Complex.equivRealProdCLM w ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hz : stripForm u (Complex.equivRealProdCLM w) ∈
      (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
        (isOpen_coordDisc S.coord (t ^ 6))
        (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun z => ((Stab.splitChart (d := P.D.d)
      (coordOuter S.coord (t ^ 6)) (isOpen_coordDisc S.coord (t ^ 6))
      (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm (stripForm u z)).2) ∘
        Complex.equivRealProdCLM) w := by
  have hv := hM.isStripSolution_stripForm hu
  exact Stab.mdifferentiableAt_split_inner _ _ _ (contMDiffOn_coordOuter S.coord _).1
    (contMDiffOn_coordOuter S.coord _).2
    (hv.mdifferentiableAt ⟨mem_univ _, hw⟩) hz
    (hM.eq_split _ (Ioo_subset_Icc_self hw.1) _ hz) (hv.equation _ ⟨mem_univ _, hw⟩)

/-- **The limits** of the outer part are the old generators. -/
theorem IsFreeNeckModel.tendsto_outer {α : Type*} {l : Filter α}
    {v : α → SymmetricProductSpace P.D.Surface (P.D.d + 1)} {x₀ : P.D.Generator} {b : Bool}
    (hv : Tendsto v l (𝓝 (freeGenerators S.target S.disjoint h (x₀, b)).1)) :
    Tendsto (fun a => ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6))
      (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm (v a)).1) l (𝓝 x₀.1) := by
  set Φ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
    (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))
  set e : ℂ := if b then -1 else 1 with he
  have hnorm : ‖((t ^ 40 : ℝ) : ℂ) * e‖ < t ^ 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hM.pos 40).le,
      show ‖e‖ = 1 by rw [he]; cases b <;> simp, mul_one]
    exact hM.pow_bounds.2
  have ht : ((t ^ 40 : ℝ) : ℂ) * e ∈ (S.coord.coord 0).target := by
    rw [S.target, mem_ball_zero_iff]
    linarith [hM.pow_bounds.1]
  have hin : freePoint S.coord (t ^ 40) e ∈ coordDisc S.coord (t ^ 6) :=
    ⟨(S.coord.coord 0).map_target ht, by
      rw [mem_preimage, freePoint, (S.coord.coord 0).right_inv ht, mem_ball_zero_iff]
      exact hnorm⟩
  have hp : ((x₀.1, freePoint S.coord (t ^ 40) e) :
      SymmetricProductSpace P.D.Surface P.D.d × P.D.Surface) ∈ Φ.source := by
    refine (Stab.mem_splitChart_source _ _ _).2 ⟨fun a ha => ?_, hin⟩
    obtain ⟨p, hp, hpx⟩ := x₀.2.1
    rw [← hpx] at ha
    obtain ⟨i, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨s, hs⟩ := hp i
    exact hM.notMem_closure_of_notMem fun h =>
      disjoint_left.1 S.disjoint h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, hs⟩)))
  have hgen : Φ (x₀.1, freePoint S.coord (t ^ 40) e) =
      (freeGenerators S.target S.disjoint h (x₀, b)).1 := by
    rw [Stab.splitChart_apply, coe_freeGenerators]
    congr 1
    exact Prod.ext (SymmetricProductSpace.map_id' _) rfl
  rw [← hgen] at hv
  have h' := ((Φ.continuousAt_symm (Φ.map_source hp)).tendsto.comp hv).fst_nhds
  rwa [Φ.left_inv hp] at h'

end Model

/-- **The bound.**  The Dirichlet integral of the outer part in a normed space, where it is
defined, is at most a constant times a bound on the multiplicities of the class; the constant
depends on neither the parameters, nor the path, nor the disc. -/
theorem exists_forall_lintegral_outer_le (S : FreeSetup P A J j₀) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace P.D.Surface P.D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin P.D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ (τ η : ℝ) (O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)) (t : ℝ)
      (h : IsFreeScale τ (t ^ 40)) (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
      (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
      (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
        (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
      IsFreeNeckModel S τ η O O' t h χ β A' J' →
      ∀ (x y : (freePairData S.target S.disjoint h).addPair.Generator)
        (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ,
      ∀ M : ℕ, (∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (M : ℤ)) →
      ∀ U : Set (ℝ × ℝ), IsOpen U →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, stripForm u z ∈
        (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
          (isOpen_coordDisc S.coord (t ^ 6))
          (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).target) →
      ∫⁻ z in U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (‖fderiv ℝ (e ∘ fun z =>
          ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
            (isOpen_coordDisc S.coord (t ^ 6))
            (disjoint_coordOuter_coordDisc S.coord (t ^ 6))).symm (stripForm u z)).1) z‖ ^ 2) ≤
        C * M := by
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace P.D.Surface P.D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin P.D.d → ℂ)
    (M := SymmetricProductSpace P.D.Surface P.D.d)
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC0, hC⟩ := Stab.exists_forall_sq_norm_fderiv_le G hV hdiag hg S.good.1 he
  obtain ⟨K, hK⟩ := exists_hasAreaBound A
  refine ⟨C.toNNReal * K, ?_⟩
  intro τ η O O' t h χ β A' J' hM x y φ u hu M hmult U hU hsplit
  set Φ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
    (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord (t ^ 6))
  obtain ⟨hf, hf'⟩ := contMDiffOn_coordOuter S.coord (t ^ 6)
  set v : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1) := stripForm u
  have hv := hM.isStripSolution_stripForm hu
  set R := Complex.equivRealProdCLM ⁻¹' (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
  have hR : MeasurableSet R :=
    ((hU.inter (isOpen_Ioo.prod isOpen_univ)).preimage
      Complex.equivRealProdCLM.continuous).measurableSet
  have hvol : MeasurePreserving Complex.equivRealProdCLM :=
    Complex.volume_preserving_equiv_real_prod
  have hemb : MeasurableEmbedding Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding
  rw [← hvol.setLIntegral_comp_preimage_emb hemb]
  have hK' : Stab.HasAreaBound A'.metric K := hM.metric_eq ▸ hK
  have harea : ∫⁻ w in R,
      ENNReal.ofReal (areaDensity A'.metric (v ∘ Complex.equivRealProdCLM) w) ≤ K * M :=
    (lintegral_mono_set (preimage_mono inter_subset_right)).trans
      (Stab.lintegral_areaDensity_strip_le A' hM.isPath hK' hu hmult)
  push_cast
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl harea)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono_ae' hR ?_
  filter_upwards [(Stab.countable_setOf_not_nodup_stripForm A' hM.isPath hu).ae_notMem volume]
    with w hwn hw
  have hn : (points (v (Complex.equivRealProdCLM w))).Nodup :=
    not_not.1 fun h => hwn ⟨hw.2, h⟩
  set z := Complex.equivRealProdCLM w
  have hz := hsplit z hw
  have hre : z.1 = w.re := by simp [z]
  have hwre : w.re ∈ Icc (0 : ℝ) 1 := hre ▸ Ioo_subset_Icc_self hw.2.1
  have hd := hv.mdifferentiableAt (z := z) ⟨mem_univ _, hw.2⟩
  have hdC : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
      (v ∘ Complex.equivRealProdCLM) w :=
    hd.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have heqC : (show Fin (P.D.d + 1) → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
        (v ∘ Complex.equivRealProdCLM) w (1 : ℂ)) +
      (show Fin (P.D.d + 1) → ℂ from J' z.1 (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
        (v ∘ Complex.equivRealProdCLM) w Complex.I)) = 0 := by
    rw [mfderiv_comp_equivRealProd_apply hd, mfderiv_comp_equivRealProd_apply hd,
      show Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp,
      show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp]
    exact hv.equation z ⟨mem_univ _, hw.2⟩
  obtain ⟨hout, hinn⟩ := Stab.split_equation _ _ _ hf hf' hdC hz
    (hM.eq_split z.1 (hre ▸ hwre) _ hz) heqC
  have hle := Stab.areaDensity_split_le _ _ _ hf hf' (g := A.metric) (g' := A'.metric)
    (fun a _ ξ ζ => by
      show A'.metric.inner a (Stab.planeDeriv (coordOuter S.coord (t ^ 6)) a ξ)
        (Stab.planeDeriv (coordOuter S.coord (t ^ 6)) a ζ) = _
      rw [planeDeriv_coordOuter, planeDeriv_coordOuter, hM.metric_eq]) hdC hz hinn
  obtain ⟨h0, hbound⟩ := hC (fun z => (Φ.symm (v z)).1) w (χ (Φ.symm (v z)).2)
    (hM.cutoff_mem _) hwre (Stab.mfderiv_eq_splitDeriv _ _ _ hf hf' hd hz).1
    ((Stab.nodup_split_iff _ _ _ hz).1 hn) (hre ▸ hout)
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC0, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_left hle hC0))

end FloerAnalysis.Link

end
