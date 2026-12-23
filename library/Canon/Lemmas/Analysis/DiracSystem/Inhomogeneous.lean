/-
Solving the equation of a system of Dirac type orthogonally to its kernel.
-/
import Canon.Lemmas.Analysis.DiracSystem.RegularReadings
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The range of an operator of Dirac type

A symmetric operator `T` that is a system of Dirac type in every reading has as range the
orthogonal complement of its kernel, which has finite dimension.  On this complement `T` is
bounded below, so the infimum of `‖T z‖ ^ 2 / 2 - ⟪f, z⟫` is finite, and the images of a
minimising sequence are Cauchy and carried weakly to `f`.  Their readings tend to weak solutions
of the inhomogeneous systems, which are smooth: next to a constant vector `e` they solve the
homogeneous system in twice as many unknowns in which `f` is the image of `e`.

## Main results

* `DiracSystem.exists_contDiffOn_ae_eq_of_weak_eq`: smoothness of inhomogeneous weak solutions.
* `DiracSystem.Readings.IsDirac.exists_apply_eq`: the range is the complement of the kernel.
* `DiracSystem.Readings.IsDirac.exists_mem_ker_add_apply`: the kernel and the range add up.
* `DiracSystem.Readings.IsDirac.finiteDimensional_ker`: the kernel has finite dimension.
* `DiracSystem.Readings.IsDirac.exists_pos_le_norm_apply`: the bound on the complement.
-/

open MeasureTheory Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- The map of pairs given by a two-by-two triangular block. -/
def pairMap (A B C : F →L[ℝ] F) : WithLp 2 (F × F) →L[ℝ] WithLp 2 (F × F) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ F F) ∘L
      (A ∘L WithLp.fstL 2 ℝ F F + B ∘L WithLp.sndL 2 ℝ F F) +
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ F F) ∘L (C ∘L WithLp.sndL 2 ℝ F F)

omit [FiniteDimensional ℝ F] in
/-- The values of a block map. -/
theorem pairMap_apply (A B C : F →L[ℝ] F) (p : WithLp 2 (F × F)) :
    pairMap A B C p = WithLp.toLp 2 (A p.fst + B p.snd, C p.snd) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [pairMap]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Block maps with smooth entries are smooth. -/
theorem contDiffOn_pairMap {U : Set E} {A B C : E → F →L[ℝ] F}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (fun x => pairMap (A x) (B x) (C x)) U := by
  unfold pairMap
  exact (contDiffOn_const.clm_comp ((hA.clm_comp contDiffOn_const).add
    (hB.clm_comp contDiffOn_const))).add
      (contDiffOn_const.clm_comp (hC.clm_comp contDiffOn_const))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The derivative of a block map with equal diagonal entries. -/
theorem fderiv_pairMap_apply {U : Set E} {x : E} (hx : U ∈ 𝓝 x) {A : E → F →L[ℝ] F}
    (hA : ContDiffOn ℝ ∞ A U) (y : E) (p : WithLp 2 (F × F)) :
    fderiv ℝ (fun z => pairMap (A z) 0 (A z)) x y p =
      WithLp.toLp 2 (fderiv ℝ A x y p.fst, fderiv ℝ A x y p.snd) := by
  have hd : DifferentiableAt ℝ (fun z => pairMap (A z) 0 (A z)) x :=
    ((contDiffOn_pairMap hA contDiffOn_const hA).contDiffAt hx).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ A x := (hA.contDiffAt hx).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun z => pairMap (A z) 0 (A z) p) x y =
      fderiv ℝ (fun z => pairMap (A z) 0 (A z)) x y p := by
    rw [fderiv_clm_apply hd (differentiableAt_const p)]
    simp
  have hq : ∀ q : F, HasFDerivAt (fun z => A z q) ((fderiv ℝ A x).flip q) x := fun q => by
    simpa using hdA.hasFDerivAt.clm_apply (hasFDerivAt_const q x)
  have h2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.hasFDerivAt.comp x
    ((hq p.fst).prodMk (hq p.snd))).fderiv
  rw [← h1]
  refine (congrArg (fun L => L y) (Eq.trans ?_ h2)).trans ?_
  · refine congrArg (fun g => fderiv ℝ g x) (funext fun z => ?_)
    simp [pairMap_apply]
  · rfl

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A function continuous on an open set that vanishes off a compact subset of it is
continuous. -/
theorem continuous_of_continuousOn_of_eq_zero {G : Type*} [TopologicalSpace G] [Zero G]
    {U K : Set E} {g : E → G} (hU : IsOpen U) (hg : ContinuousOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (h0 : ∀ x ∉ K, g x = 0) : Continuous g :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hg.continuousAt (hU.mem_nhds hx)
    · refine (continuousAt_const (y := (0 : G))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKU h)] with y hy
      exact (h0 y hy).symm

/-- A square integrable weak solution of `∑ i, a i ∂ᵢ w + b w = f` with smooth right hand side on
an open set with compact closure is almost everywhere equal there to a smooth function. -/
theorem exists_contDiffOn_ae_eq_of_weak_eq (v : Basis ι ℝ E) {U : Set E} (hU : IsOpen U)
    (hUc : IsCompact (closure U))
    {a : ι → E → F →L[ℝ] F} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {G : ι → ι → E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {w : E → F} (hw : MemLp w 2 μ)
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      -(∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ +
          ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) ∂μ) +
        ∫ x, ⟪ψ x, b x (w x)⟫ ∂μ = ∫ x, ⟪ψ x, f x⟫ ∂μ) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧ w =ᵐ[μ.restrict U] u := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact ⟨fun _ => 0, contDiffOn_const, Eventually.of_forall fun x => Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set a' : ι → E → WithLp 2 (F × F) →L[ℝ] WithLp 2 (F × F) :=
    fun i x => pairMap (a i x) 0 (a i x) with ha'
  set b' : E → WithLp 2 (F × F) →L[ℝ] WithLp 2 (F × F) :=
    fun x => pairMap (b x) (-(innerSL ℝ e).smulRight (f x)) 0 with hb'
  set w' : E → WithLp 2 (F × F) :=
    fun x => WithLp.toLp 2 (w x, (closure U).indicator (fun _ => e) x) with hw'def
  have hev : ∀ (A B C : F →L[ℝ] F) p, pairMap A B C p = WithLp.toLp 2 (A p.fst + B p.snd, C p.snd) :=
    pairMap_apply
  have hinner : ∀ p q : WithLp 2 (F × F), ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ :=
    fun p q => WithLp.prod_inner_apply p q
  have ha's : ∀ i, ContDiffOn ℝ ∞ (a' i) U := fun i =>
    contDiffOn_pairMap (ha i) contDiffOn_const (ha i)
  have hb's : ContDiffOn ℝ ∞ b' U := by
    refine contDiffOn_pairMap hb ?_ contDiffOn_const
    exact ((ContinuousLinearMap.smulRightL ℝ F F (innerSL ℝ e)).contDiff.comp_contDiffOn hf).neg
  have hsym' : ∀ i j, ∀ x ∈ U, ∀ p q : WithLp 2 (F × F),
      ⟪a' i x p, a' j x q⟫ + ⟪a' j x p, a' i x q⟫ = 2 * G i j x * ⟪p, q⟫ := by
    intro i j x hx p q
    simp only [ha', hev, hinner, zero_apply, add_zero, WithLp.toLp_fst,
      WithLp.toLp_snd]
    linarith [hsym i j x hx p.fst q.fst, hsym i j x hx p.snd q.snd]
  have hpos' : ∀ x ∈ U, ∀ p : ι → WithLp 2 (F × F), p ≠ 0 →
      0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫ := by
    intro x hx p hp
    have hnn : ∀ r : ι → F, 0 ≤ ∑ i, ∑ j, G i j x * ⟪r i, r j⟫ := fun r => by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · exact (hpos x hx r hr).le
    simp only [hinner, mul_add, Finset.sum_add_distrib]
    rcases eq_or_ne (fun i => (p i).fst) 0 with h1 | h1
    · refine lt_add_of_nonneg_of_lt (hnn fun i => (p i).fst) (hpos x hx (fun i => (p i).snd) ?_)
      intro h2
      exact hp (funext fun i => WithLp.ofLp_injective 2 (Prod.ext (congrFun h1 i) (congrFun h2 i)))
    · exact add_pos_of_pos_of_nonneg (hpos x hx _ h1) (hnn fun i => (p i).snd)
  have hw' : MemLp w' 2 μ := by
    have hc : MemLp ((closure U).indicator fun _ => e) 2 μ :=
      memLp_indicator_const 2 hUc.measurableSet e (Or.inr hUc.measure_lt_top.ne)
    have hm : AEStronglyMeasurable w' μ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.continuous.comp_aestronglyMeasurable
        (hw.1.prodMk hc.1)
    refine MemLp.mono (hw.norm.add hc.norm) hm (Eventually.of_forall fun x => ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hw'def,
      WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (w x), norm_nonneg ((closure U).indicator (fun _ => e) x)]
  obtain ⟨u, hu, hue⟩ := exists_contDiffOn_ae_eq_of_weak (μ := μ) v hU ha's hG hsym' hpos' hb's 0
    hw' fun ψ hψ hψs hψU => by
      set P : WithLp 2 (F × F) →L[ℝ] F := WithLp.fstL 2 ℝ F F
      set Q : WithLp 2 (F × F) →L[ℝ] F := WithLp.sndL 2 ℝ F F
      have hψ1 : ContDiff ℝ ∞ fun x => P (ψ x) := P.contDiff.comp hψ
      have hψ2 : ContDiff ℝ ∞ fun x => Q (ψ x) := Q.contDiff.comp hψ
      have hd : ∀ x y, fderiv ℝ (fun x => P (ψ x)) x y = P (fderiv ℝ ψ x y) ∧
          fderiv ℝ (fun x => Q (ψ x)) x y = Q (fderiv ℝ ψ x y) := fun x y =>
        ⟨congrArg (fun L => L y) ((P.hasFDerivAt.comp x
            ((hψ.differentiable (by simp)) x).hasFDerivAt).fderiv),
          congrArg (fun L => L y) ((Q.hasFDerivAt.comp x
            ((hψ.differentiable (by simp)) x).hasFDerivAt).fderiv)⟩
      have hsupp1 : HasCompactSupport fun x => P (ψ x) := hψs.comp_left (map_zero P)
      have hts : tsupport (fun x => P (ψ x)) ⊆ U :=
        (tsupport_comp_subset (map_zero P) ψ).trans hψU
      set K := tsupport ψ with hK
      have hw1 : ∀ x ∈ K, (closure U).indicator (fun _ => e) x = e := fun x hx =>
        Set.indicator_of_mem (subset_closure (hψU hx)) _
      have hint : ∀ {g : E → ℝ}, ContinuousOn g U → (∀ x ∉ K, g x = 0) → Integrable g μ :=
        fun {g} hg hg0 => by
          refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hψs hg0))
          exact continuous_of_continuousOn_of_eq_zero hU hg (K := K) hψs hψU hg0
      have hintL : ∀ {A : E → F →L[ℝ] F} {p : E → F}, ContinuousOn A U → Continuous p →
          (∀ x ∉ K, p x = 0) → Integrable (fun x => ⟪p x, A x (w x)⟫) μ := fun {A p} hA hp hp0 => by
        obtain ⟨η, hη, hηs, hηU, -, W, -, hW, hW1⟩ := exists_cutoff hψs.isCompact hU hψU
        have hA' : Continuous fun x => η x • A x :=
          continuous_of_continuousOn_of_eq_zero hU (hη.continuous.continuousOn.smul hA)
            (K := tsupport η) hηs hηU
            fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
        refine (integrable_inner_test hp (HasCompactSupport.intro hψs hp0)
          (memLp_clm_apply hψs hA' (hw.indicator (isClosed_tsupport ψ).measurableSet)
            fun x hx => Set.indicator_of_notMem hx w)).congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · beta_reduce
          rw [Set.indicator_of_mem hx, hW1 x (hW hx), one_smul]
        · simp [hp0 x hx]
      -- the constant component is killed
      have hz : ∀ i, ∫ x, (⟪Q (fderiv ℝ ψ x (v i)), a i x e⟫ +
          ⟪Q (ψ x), fderiv ℝ (a i) x (v i) e⟫) ∂μ = 0 := fun i => by
        obtain ⟨χ, hχ, -, hχU, -, W, hWo, hW, hW1⟩ := exists_cutoff hψs.isCompact hU hψU
        set A : E → F →L[ℝ] F := fun x => χ x • a i x
        have hA : ContDiff ℝ ∞ A := contDiff_smul_of_contDiffOn hU hχ hχU (ha i)
        have hg : ∀ x, ⟪Q (fderiv ℝ ψ x (v i)), A x e⟫ + ⟪Q (ψ x), fderiv ℝ A x (v i) e⟫ =
            fderiv ℝ (fun y => ⟪Q (ψ y), A y e⟫) x (v i) := fun x => by
          rw [fderiv_inner_apply ℝ ((hψ2.differentiable (by simp)) x)
            (((hA.clm_apply contDiff_const).differentiable (by simp)) x), (hd x (v i)).2,
            fderiv_clm_apply ((hA.differentiable (by simp)) x) (differentiableAt_const e)]
          simp [add_comm]
        have hz0 := integral_fderiv_apply_eq_zero (μ := μ)
          ((hψ2.inner ℝ (hA.clm_apply contDiff_const (g := fun _ => e))).of_le (by simp))
          (hψs.mono fun x hx => by
            contrapose! hx
            simp [Function.notMem_support.1 hx]) (v i)
        rw [← hz0]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [← hg]
        by_cases hx : x ∈ K
        · have hAx : A =ᶠ[𝓝 x] a i := by
            filter_upwards [hWo.mem_nhds (hW hx)] with y hy
            simp [A, hW1 y hy]
          rw [hAx.fderiv_eq, hAx.self_of_nhds]
        · have hx' : x ∉ tsupport ψ := hx
          simp [fderiv_of_notMem_tsupport ℝ hx', image_eq_zero_of_notMem_tsupport hx']
      have h0 := h _ hψ1 hsupp1 hts
      simp only [(hd _ _).1] at h0
      have hsplit : ∀ i x, ⟪fderiv ℝ ψ x (v i), a' i x (w' x)⟫ +
          ⟪ψ x, fderiv ℝ (a' i) x (v i) (w' x)⟫ =
          (⟪P (fderiv ℝ ψ x (v i)), a i x (w x)⟫ + ⟪P (ψ x), fderiv ℝ (a i) x (v i) (w x)⟫) +
            (⟪Q (fderiv ℝ ψ x (v i)), a i x e⟫ + ⟪Q (ψ x), fderiv ℝ (a i) x (v i) e⟫) := by
        intro i x
        by_cases hx : x ∈ K
        · have hxU := hψU hx
          have hda : fderiv ℝ (a' i) x (v i) (w' x) =
              WithLp.toLp 2 (fderiv ℝ (a i) x (v i) (w x), fderiv ℝ (a i) x (v i) e) := by
            have h1 := fderiv_pairMap_apply (hU.mem_nhds hxU) (ha i) (v i) (w' x)
            rw [h1]
            simp [hw'def, hw1 x hx]
          rw [hda, hinner, hinner]
          simp only [ha', hev, zero_apply, add_zero, hw'def, WithLp.toLp_fst, WithLp.toLp_snd,
            hw1 x hx]
          simp only [P, Q, WithLp.fstL_apply, WithLp.sndL_apply]
          ring
        · have hx' : x ∉ tsupport ψ := hx
          simp [fderiv_of_notMem_tsupport ℝ hx', image_eq_zero_of_notMem_tsupport hx']
      have hb0 : ∀ x, ⟪ψ x, b' x (w' x) - (0 : ℝ) • w' x⟫ =
          ⟪P (ψ x), b x (w x)⟫ - ⟪P (ψ x), f x⟫ := by
        intro x
        rw [zero_smul, sub_zero]
        by_cases hx : x ∈ K
        · rw [hinner]
          simp only [hb', hev, hw'def, WithLp.toLp_fst, WithLp.toLp_snd, hw1 x hx,
            neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
            hee, one_smul, zero_apply, inner_zero_right, add_zero,
            ← sub_eq_add_neg]
          rw [inner_sub_right]
          rfl
        · simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)]
      simp only [hsplit, hb0]
      have hda : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (a i) x (v i)) U := fun i =>
        ((ha i).fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
      have iP : ∀ (i : ι), Integrable (fun x => ⟪P (fderiv ℝ ψ x (v i)), a i x (w x)⟫ +
          ⟪P (ψ x), fderiv ℝ (a i) x (v i) (w x)⟫) μ := fun i =>
        (hintL (ha i).continuousOn (P.continuous.comp
            ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)) fun x hx => by
          simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from hx)]).add
        (hintL (hda i).continuousOn
          (P.continuous.comp hψ.continuous) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)])
      have iQ : ∀ (i : ι), Integrable (fun x => ⟪Q (fderiv ℝ ψ x (v i)), a i x e⟫ +
          ⟪Q (ψ x), fderiv ℝ (a i) x (v i) e⟫) μ := fun i =>
        hint (((Q.continuous.comp ((hψ.continuous_fderiv (by simp)).clm_apply
            continuous_const)).continuousOn.inner ((ha i).continuousOn.clm_apply continuousOn_const)).add
          ((Q.continuous.comp hψ.continuous).continuousOn.inner
            ((hda i).continuousOn.clm_apply continuousOn_const))) fun x hx => by
          simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from hx),
            image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)]
      have ib : Integrable (fun x => ⟪P (ψ x), b x (w x)⟫) μ :=
        hintL hb.continuousOn (P.continuous.comp hψ.continuous) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)]
      have if' : Integrable (fun x => ⟪P (ψ x), f x⟫) μ :=
        hint ((P.continuous.comp hψ.continuous).continuousOn.inner hf.continuousOn) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)]
      simp only [integral_add (iP _) (iQ _), hz, add_zero, integral_sub ib if']
      linarith
  refine ⟨fun x => (u x).fst, (WithLp.fstL 2 ℝ F F).contDiff.comp_contDiffOn hu, ?_⟩
  filter_upwards [hue] with x hx
  rw [← hx, hw'def]
  rfl

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {X : Readings F S κ μ} {T : End ℝ S} {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F}
  {bas : Basis ι ℝ E}

namespace Readings.IsDirac

/-- The kernel of an operator of Dirac type has finite dimension. -/
theorem finiteDimensional_ker (h : X.IsDirac bas T a b) :
    FiniteDimensional ℝ (LinearMap.ker T) := by
  have := h.regularOperator.finiteDimensional_spectralSubspace 0 0
  refine Submodule.finiteDimensional_of_le (S₂ := SpectralFlow.spectralSubspace (T.toPMap ⊤)
    (Set.Icc (0 : ℝ) 0)) fun p hp => ?_
  exact SpectralFlow.eigenspace_le_spectralSubspace _ (Set.left_mem_Icc.2 le_rfl)
    (SpectralFlow.mem_eigenspace_toPMap_iff.2 (by rw [LinearMap.mem_ker.1 hp, zero_smul]))

/-- On the orthogonal complement of its kernel an operator of Dirac type is bounded below. -/
theorem exists_pos_le_norm_apply (h : X.IsDirac bas T a b) :
    ∃ m, 0 < m ∧ ∀ p ∈ (LinearMap.ker T)ᗮ, m * ‖p‖ ≤ ‖T p‖ := by
  obtain ⟨m, hm, -, hb⟩ := h.regularOperator.exists_lt_norm_sub_of_orthogonal 0 0
  refine ⟨m, hm, fun p hp => ?_⟩
  have hle : SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc ((0 : ℝ) - 0) (0 + 0)) ≤
      LinearMap.ker T := by
    refine iSup₂_le fun ν hν q hq => ?_
    obtain rfl : ν = 0 := by simpa using hν
    rw [LinearMap.mem_ker, SpectralFlow.mem_eigenspace_toPMap_iff.1 hq, zero_smul]
  simpa using hb p (Submodule.orthogonal_le hle hp)

/-- **The range of an operator of Dirac type is the orthogonal complement of its kernel.** -/
theorem exists_apply_eq (h : X.IsDirac bas T a b) {f : S}
    (hf : f ∈ (LinearMap.ker T)ᗮ) : ∃ u : S, T u = f := by
  have hfd := h.finiteDimensional_ker
  obtain ⟨m, hm, hb⟩ := h.exists_pos_le_norm_apply
  set J : S → ℝ := fun z => ‖T z‖ ^ 2 / 2 - ⟪f, z⟫ with hJ
  have hbdd : BddBelow (Set.range J) := by
    refine ⟨-(‖f‖ ^ 2 / (2 * m ^ 2)), ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := (LinearMap.ker T).exists_add_mem_mem_orthogonal z
    simp only [hJ, map_add, LinearMap.mem_ker.1 hp, zero_add, inner_add_right,
      Submodule.inner_left_of_mem_orthogonal hp hf]
    have h1 := real_inner_le_norm f q
    have h2 := hb q hq
    rw [show -(‖f‖ ^ 2 / (2 * m ^ 2)) = -((‖f‖ / m) ^ 2) / 2 by ring]
    have h3 : ‖f‖ * ‖q‖ = ‖f‖ / m * (m * ‖q‖) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (div_nonneg (norm_nonneg f) hm.le),
      sq_nonneg (‖f‖ / m - ‖T q‖)]
  set J₀ := sInf (Set.range J) with hJ₀
  have hlow : ∀ z, J₀ ≤ J z := fun z => csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨g, -, hg, hgJ⟩ := exists_seq_tendsto_sInf (Set.range_nonempty J) hbdd
  choose z hz using hgJ
  set e : ℕ → ℝ := fun n => J (z n) - J₀ with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [he, hz, hJ₀] using hg.sub_const J₀
  have hcau : CauchySeq fun n => T (z n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 : Tendsto (fun p : ℕ × ℕ => √(4 * (e p.1 + e p.2))) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (((he0.comp tendsto_fst).add (he0.comp tendsto_snd)).const_mul 4).sqrt
    refine squeeze_zero (fun p => dist_nonneg) (fun p => Real.le_sqrt_of_sq_le ?_) h1
    have hmid := hlow ((2⁻¹ : ℝ) • (z p.1 + z p.2))
    have hpar := parallelogram_law_with_norm ℝ (T (z p.1)) (T (z p.2))
    simp only [hJ, map_smul, map_add, norm_smul, mul_pow, real_inner_smul_right,
      inner_add_right, Real.norm_eq_abs, sq_abs] at hmid
    simp only [he, hJ, dist_eq_norm]
    nlinarith [hpar, hmid]
  have hgrad : ∀ p, Tendsto (fun n => ⟪T (z n), T p⟫) atTop (𝓝 ⟪f, p⟫) := by
    intro p
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => √(2 * e n * ‖T p‖ ^ 2)) (fun n => norm_nonneg _)
      (fun n => Real.le_sqrt_of_sq_le ?_) (by
        have := ((he0.const_mul 2).mul_const (‖T p‖ ^ 2)).sqrt
        rwa [mul_zero, zero_mul, Real.sqrt_zero] at this)
    rw [Real.norm_eq_abs, sq_abs]
    have hd := discrim_le_zero (a := ‖T p‖ ^ 2 / 2) (b := ⟪T (z n), T p⟫ - ⟪f, p⟫) (c := e n)
      fun s => by
        have h1 := hlow (z n + s • p)
        simp only [hJ, map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, inner_add_right, real_inner_smul_right] at h1
        simp only [he, hJ]
        nlinarith [h1]
    rw [discrim] at hd
    nlinarith [hd]
  obtain ⟨u, hu⟩ : ∃ u, Tendsto (fun n => T (z n)) atTop (𝓝 u) := by
    refine X.exists_tendsto_of_local _ hcau fun c => ?_
    obtain ⟨W, w, hW, hcW, hWU, hw, hint, hlim, hweak⟩ :=
      exists_weak_solution_of_image h 0 hcau (f₀ := f) (fun p => by
        simpa using hgrad p) c
    obtain ⟨χ, -, hχs, hχU, -, V, hV, hcV, hV1⟩ :=
      exists_cutoff (X.isCompact_core c) hW hcW
    have hVW : V ⊆ W := fun x hx => hχU (subset_tsupport χ (by simp [hV1 x hx]))
    have hVc : IsCompact (closure V) := hχs.isCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => subset_tsupport χ (by simp [hV1 x hx])) (isClosed_tsupport χ))
    have hVU := hVW.trans hWU
    obtain ⟨G, hG, hsym, hpos⟩ := h.exists_gram c
    obtain ⟨g', hg', hwg⟩ := exists_contDiffOn_ae_eq_of_weak_eq bas hV hVc
      (fun i => (h.contDiffOn_symbol c i).mono hVU) (fun i j => (hG i j).mono hVU)
      (fun i j x hx => hsym i j x (hVU hx)) (fun x hx => hpos x (hVU hx))
      ((h.contDiffOn_zeroOrder c).mono hVU) ((X.contDiffOn_read c f).mono hVU) hw
      fun ψ hψ hψs hψV => by simpa using hweak ψ hψ hψs (hψV.trans hVW)
    refine ⟨V, g', hV, hcV, hVU, hg', fun n => ((hint n).mono_set hVW).congr_fun_ae ?_, ?_⟩
    · filter_upwards [hwg] with x hx
      rw [hx]
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hlim
    refine le_of_eq_of_le (integral_congr_ae ?_)
      (setIntegral_mono_set (hint n) (ae_of_all _ fun x => sq_nonneg _) hVW.eventuallyLE)
    filter_upwards [hwg] with x hx
    rw [hx]
  refine ⟨u, ext_inner_right ℝ fun p => ?_⟩
  rw [h.isSymmetric u p]
  exact tendsto_nhds_unique (hu.inner tendsto_const_nhds) (hgrad p)

/-- Every vector is the sum of a vector of the kernel and an image. -/
theorem exists_mem_ker_add_apply (h : X.IsDirac bas T a b) (f : S) :
    ∃ p ∈ LinearMap.ker T, ∃ u : S, f = p + T u := by
  have := h.finiteDimensional_ker
  obtain ⟨p, hp, q, hq, rfl⟩ := (LinearMap.ker T).exists_add_mem_mem_orthogonal f
  obtain ⟨u, rfl⟩ := h.exists_apply_eq hq
  exact ⟨p, hp, u, rfl⟩

end Readings.IsDirac

end DiracSystem
