/-
The Laurent tails of global functions at finitely many points of a compact Riemann surface.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts

/-!
# Laurent tails of global functions

For distinct points with local coordinates on a compact Riemann surface, the expansions of the
functions holomorphic off the points, together with the tuples of power series, span a subspace of
finite codimension of all tuples of Laurent series: the obstruction to prescribed principal parts
is the pairing with the holomorphic forms, of which there are finitely many.

This is the geometric half of the finite-dimensionality of conformal blocks.

## Main definitions

* `CFT.InsertionData.expansions`, `CFT.InsertionData.powerTuples`,
  `CFT.InsertionData.monomialTuples`.

## Main results

* `CFT.InsertionData.monomialTuples_sup_powerTuples`.
* `CFT.InsertionData.finite_quotient_expansions_sup_powerTuples`.
* `CFT.InsertionData.exists_fg_le_monomialTuples`.
-/

open Set Filter Topology HahnSeries
open scoped Manifold ContDiff

noncomputable section

namespace LaurentSeries

/-- Expansions add. -/
theorem IsExpansionAtZero.add_series {c d : LaurentSeries ℂ} {F G : ℂ → ℂ} (h : c.IsExpansionAtZero F)
    (h' : d.IsExpansionAtZero G) : (c + d).IsExpansionAtZero (F + G) := by
  filter_upwards [h, h'] with s hs hs'
  simpa only [HahnSeries.coeff_add, add_mul, Pi.add_apply] using hs.add hs'

/-- An expansion times a scalar is the expansion of the multiple. -/
theorem IsExpansionAtZero.smul_series {c : LaurentSeries ℂ} {F : ℂ → ℂ} (h : c.IsExpansionAtZero F)
    (a : ℂ) : (a • c).IsExpansionAtZero (a • F) := by
  filter_upwards [h] with s hs
  simpa only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, Pi.smul_apply] using hs.mul_left a

/-- Expansions only see the function next to `0`. -/
theorem IsExpansionAtZero.of_eventuallyEq {c : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (hFG : F =ᶠ[𝓝[≠] 0] G) : c.IsExpansionAtZero G := by
  filter_upwards [h, hFG] with s hs hs'
  rwa [← hs']

/-- An analytic function has an expansion without negative powers. -/
theorem exists_isExpansionAtZero_of_analyticAt {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero F ∧ ∀ n < 0, c.coeff n = 0 := by
  obtain ⟨p, hp⟩ := hF
  rw [hasFPowerSeriesAt_iff] at hp
  let c : LaurentSeries ℂ :=
    HahnSeries.ofSuppBddBelow (fun n => if 0 ≤ n then p.coeff n.toNat else 0)
      ⟨0, fun n hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩
  have hc : ∀ n, c.coeff n = if 0 ≤ n then p.coeff n.toNat else 0 := fun n => rfl
  refine ⟨c, ?_, fun n hn => by rw [hc, if_neg (not_le.2 hn)]⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp] with s hs
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun n : ℤ => c.coeff n * s ^ n)
    fun n hn => ?_).mp ?_
  · rw [hc, if_neg (fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h⟩), zero_mul]
  · have h0 : HasSum (fun n => s ^ n • p.coeff n) (F s) := by
      simpa only [zero_add] using (hs : HasSum (fun n => s ^ n • p.coeff n) (F (0 + s)))
    refine h0.congr_fun fun m => ?_
    simp [hc, mul_comm]

end LaurentSeries

namespace CFT.InsertionData

/-- The circle integrals of a meromorphic function round its pole are eventually constant. -/
theorem exists_eventually_circleIntegral_eq {G : ℂ → ℂ} {c : ℂ} (hG : MeromorphicAt G c) :
    ∃ L : ℂ, ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(c, r), G z) = L ∧ CircleIntegrable G c r := by
  obtain ⟨δ, hδ, han⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_nhdsWithin_iff.1 hG.eventually_analyticAt)
  refine ⟨∮ z in C(c, δ), G z, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with r (hr : 0 < r) (hrδ : r < δ)
  have hana : ∀ z ∈ Metric.closedBall c δ \ Metric.ball c r, AnalyticAt ℂ G z := fun z hz =>
    han hz.1 fun h => hz.2 (by rw [h]; exact Metric.mem_ball_self hr)
  refine ⟨(Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrδ.le
    countable_empty (fun z hz => (hana z hz).continuousAt.continuousWithinAt) fun z hz =>
      (hana z ⟨Metric.ball_subset_closedBall hz.1.1, fun h => hz.1.2
        (Metric.ball_subset_closedBall h)⟩).differentiableAt).symm,
    ContinuousOn.circleIntegrable hr.le fun z hz => ?_⟩
  refine (han (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrδ.le)
    hz) fun h => ?_).continuousAt.continuousWithinAt
  rw [h, Metric.mem_sphere, dist_self] at hz
  exact hr.ne hz

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (P : InsertionData X ι)

/-- The tuples of Laurent expansions of the functions holomorphic off the points. -/
def expansions : Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {c | ∃ f : X → ℂ, (∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
    ∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm)}
  zero_mem' := ⟨0, fun _ _ => mdifferentiableAt_const, fun i => .of_forall fun s => by simp⟩
  add_mem' {c d} := fun ⟨f, hf, hc⟩ ⟨g, hg, hd⟩ =>
    ⟨f + g, fun p hp => (hf p hp).add (hg p hp), fun i => (hc i).add_series (hd i)⟩
  smul_mem' a c := fun ⟨f, hf, hc⟩ =>
    ⟨a • f, fun p hp => (hf p hp).const_smul a, fun i => (hc i).smul_series a⟩

variable (ι) in
/-- The tuples of power series. -/
def powerTuples : Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {c | ∀ i, ∀ n < 0, (c i).coeff n = 0}
  zero_mem' := by simp
  add_mem' {c d} hc hd i n hn := by simp [hc i n hn, hd i n hn]
  smul_mem' a c hc i n hn := by simp [hc i n hn]

/-- The chart at a point, read in the coordinate there. -/
theorem analyticAt_chart_coord_symm (i : ι) :
    AnalyticAt ℂ (chartAt ℂ (P.point i) ∘ (P.coord i).symm) 0 := by
  set e := chartAt ℂ (P.point i)
  set φ := P.coord i
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
  have h0 : (0 : ℂ) ∈ φ.target := hzero ▸ φ.map_source hsrc
  have hsymm0 : φ.symm 0 = P.point i := by rw [← hzero]; exact φ.left_inv hsrc
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 (eventually_of_mem
    ((φ.isOpen_inter_preimage_symm e.open_source).mem_nhds
      ⟨h0, by simp [hsymm0, e, mem_chart_source]⟩) fun z hz => ?_)
  exact mdifferentiableAt_iff_differentiableAt.1 <|
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) (P.point i))
      ).mdifferentiableOn (by simp) _ hz.2).mdifferentiableAt (e.open_source.mem_nhds hz.2)).comp z
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp) _ hz.1
      ).mdifferentiableAt (φ.open_target.mem_nhds hz.1))

variable [DecidableEq ι]

/-- The monomial `s⁻ᵐ⁻¹` at one point. -/
def polarMonomial (p : ι × ℕ) : ι → LaurentSeries ℂ :=
  Pi.single p.1 (single (-(p.2 + 1 : ℤ)) (1 : ℂ))

variable (ι) in
/-- The tuples of polar parts. -/
def monomialTuples : Submodule ℂ (ι → LaurentSeries ℂ) :=
  Submodule.span ℂ (range (polarMonomial (ι := ι)))

/-- Every tuple is a polar part plus a tuple of power series. -/
theorem monomialTuples_sup_powerTuples [Fintype ι] :
    monomialTuples ι ⊔ powerTuples ι = ⊤ := by
  refine top_unique fun c _ => ?_
  set m : ι → LaurentSeries ℂ := ∑ i, ∑ n ∈ Finset.range (-(c i).order).toNat,
    (c i).coeff (-(n + 1 : ℤ)) • polarMonomial (i, n) with hm
  rw [← sub_add_cancel c m, add_comm]
  refine Submodule.add_mem_sup
    (sum_mem fun i _ => sum_mem fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    fun i k hk => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  simp only [hm, Pi.sub_apply, Finset.sum_apply, HahnSeries.coeff_sub, HahnSeries.coeff_sum,
    Pi.smul_apply, HahnSeries.coeff_smul, polarMonomial]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)]) (by simp)]
  by_cases hn : n < (-(c i).order).toNat
  · rw [Finset.sum_eq_single n (fun m _ hm => by
      rw [Pi.single_eq_same, HahnSeries.coeff_single_of_ne (by omega), smul_zero])
      (fun h => absurd (Finset.mem_range.2 hn) h)]
    simp
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), Finset.sum_eq_zero fun m hm => by
      rw [Pi.single_eq_same, HahnSeries.coeff_single_of_ne
        (by have := Finset.mem_range.1 hm; omega), smul_zero]]
    simp

/-- A combination of powers of a coordinate, read in the chart at the point. -/
def polarFunction (i : ι) : (ι × ℕ →₀ ℂ) →ₗ[ℂ] ℂ → ℂ :=
  Finsupp.linearCombination ℂ fun p w => if p.1 = i then
    (P.coord i ((chartAt ℂ (P.point i)).symm w)) ^ (-(p.2 + 1 : ℤ)) else 0

omit [DecidableEq ι] in
theorem analyticAt_coord_chart_symm (i : ι) :
    AnalyticAt ℂ (P.coord i ∘ (chartAt ℂ (P.point i)).symm)
      (chartAt ℂ (P.point i) (P.point i)) :=
  StableMappingClass.Moduli.analyticAt_comp_symm ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_target ℂ _) <|
    by
      rw [(chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]
      filter_upwards [(P.coord i).open_source.mem_nhds (P.2 i).2.1] with x hx
      exact ((contMDiffOn_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) x hx
        ).mdifferentiableAt ((P.coord i).open_source.mem_nhds hx)

theorem meromorphicAt_polarFunction (i : ι) (q : ι × ℕ →₀ ℂ) :
    MeromorphicAt (P.polarFunction i q) (chartAt ℂ (P.point i) (P.point i)) := by
  rw [polarFunction, Finsupp.linearCombination_apply, Finsupp.sum]
  refine MeromorphicAt.sum fun p _ => (MeromorphicAt.const (q p) _).smul ?_
  by_cases h : p.1 = i
  · simp only [h, if_true]
    exact (P.analyticAt_coord_chart_symm i).meromorphicAt.zpow _
  · simp only [h, if_false]
    exact MeromorphicAt.const (0 : ℂ) _

variable [Fintype ι] [CompactSpace X]

omit [CompactSpace X] in
/-- The pairing of polar parts with the holomorphic forms: the sum of the small circle
integrals. -/
theorem exists_residuePairing :
    ∃ Φ : (ι × ℕ →₀ ℂ) →ₗ[ℂ] RiemannSurface.holomorphicOneForms X →ₗ[ℂ] ℂ,
      ∀ q (θ : RiemannSurface.holomorphicOneForms X), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∑ i, (∮ w in C(chartAt ℂ (P.point i) (P.point i), r), P.polarFunction i q w *
        (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (P.point i), chart_mem_atlas ℂ _⟩ w) = Φ q θ := by
  let g : ι → (ι × ℕ →₀ ℂ) → RiemannSurface.holomorphicOneForms X → ℂ → ℂ := fun i q θ w =>
    P.polarFunction i q w * (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (P.point i), chart_mem_atlas ℂ _⟩ w
  choose L hL using fun i q θ => exists_eventually_circleIntegral_eq
    (show MeromorphicAt (g i q θ) (chartAt ℂ (P.point i) (P.point i)) from
      (P.meromorphicAt_polarFunction i q).mul (((θ.2 ⟨_, chart_mem_atlas ℂ (P.point i)⟩
        ⟨_, chart_mem_atlas ℂ (P.point i)⟩).1.analyticAt
          ((chartAt ℂ (P.point i)).open_target.mem_nhds (mem_chart_target ℂ _))).meromorphicAt))
  refine ⟨LinearMap.mk₂ ℂ (fun q θ => ∑ i, L i q θ) ?_ ?_ ?_ ?_, fun q θ => ?_⟩
  · intro q q' θ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, ⟨h1, -⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ :=
      ((hL i (q + q') θ).and ((hL i q θ).and (hL i q' θ))).exists
    rw [← h1, ← h2, ← h3, ← circleIntegral.integral_add h2' h3']
    exact congrArg (fun G : ℂ → ℂ => ∮ w in C(_, r), G w) (funext fun w => by
      simp only [g, map_add, Pi.add_apply, add_mul])
  · intro a q θ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, ⟨h1, -⟩, ⟨h2, -⟩⟩ := ((hL i (a • q) θ).and (hL i q θ)).exists
    rw [← h1, ← h2, ← circleIntegral.integral_smul]
    exact congrArg (fun G : ℂ → ℂ => ∮ w in C(_, r), G w) (funext fun w => by
      simp only [g, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
  · intro q θ θ'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, ⟨h1, -⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ :=
      ((hL i q (θ + θ')).and ((hL i q θ).and (hL i q θ'))).exists
    rw [← h1, ← h2, ← h3, ← circleIntegral.integral_add h2' h3']
    exact congrArg (fun G : ℂ → ℂ => ∮ w in C(_, r), G w) (funext fun w => by
      simp only [g, Submodule.coe_add, Pi.add_apply, mul_add])
  · intro a q θ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, ⟨h1, -⟩, ⟨h2, -⟩⟩ := ((hL i q (a • θ)).and (hL i q θ)).exists
    rw [← h1, ← h2, ← circleIntegral.integral_smul]
    exact congrArg (fun G : ℂ → ℂ => ∮ w in C(_, r), G w) (funext fun w => by
      simp only [g, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm])
  · filter_upwards [eventually_all.2 fun i => hL i q θ] with r hr
    exact Finset.sum_congr rfl fun i _ => (hr i).1

omit [Fintype ι] [CompactSpace X] in
/-- The polar part of a combination of monomials. -/
theorem exists_expansion_of_principalPart {q : ι × ℕ →₀ ℂ} {f : X → ℂ} (i : ι) {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h (chartAt ℂ (P.point i) (P.point i)))
    (hf : f ∘ (chartAt ℂ (P.point i)).symm =ᶠ[𝓝[≠] chartAt ℂ (P.point i) (P.point i)]
      fun w => P.polarFunction i q w + h w) :
    ∃ d : LaurentSeries ℂ, (∀ n < 0, d.coeff n = 0) ∧
      (Finsupp.linearCombination ℂ polarMonomial q i + d).IsExpansionAtZero
        (f ∘ (P.coord i).symm) := by
  set e := chartAt ℂ (P.point i)
  set φ := P.coord i
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
  have h0 : (0 : ℂ) ∈ φ.target := hzero ▸ φ.map_source hsrc
  have hsymm0 : φ.symm 0 = P.point i := by rw [← hzero]; exact φ.left_inv hsrc
  set ψ : ℂ → ℂ := e ∘ φ.symm
  have hψ0 : ψ 0 = e (P.point i) := by simp [ψ, hsymm0]
  have hU : φ.target ∩ φ.symm ⁻¹' e.source ∈ 𝓝 (0 : ℂ) :=
    (φ.isOpen_inter_preimage_symm e.open_source).mem_nhds
      ⟨h0, by simp [hsymm0, e, mem_chart_source]⟩
  have hψ : AnalyticAt ℂ ψ 0 := P.analyticAt_chart_coord_symm i
  have hψne : Tendsto ψ (𝓝[≠] 0) (𝓝[≠] (e (P.point i))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hψ0 ▸ hψ.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with z hz hz0 hzeq
    apply hz0
    have := e.injOn hz.2 (mem_chart_source ℂ _) hzeq
    rw [mem_singleton_iff, ← φ.right_inv hz.1, this, hzero]
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (F := h ∘ ψ) (hh.comp_of_eq hψ hψ0)
  refine ⟨d, hd0, LaurentSeries.IsExpansionAtZero.of_eventuallyEq
    (F := (fun s => Finsupp.linearCombination ℂ (fun p : ι × ℕ => fun s : ℂ =>
      if p.1 = i then s ^ (-(p.2 + 1 : ℤ)) else 0) q s) + h ∘ ψ) (.add_series ?_ hd) ?_⟩
  · clear hf
    induction q using Finsupp.induction_linear with
    | zero => simp [LaurentSeries.IsExpansionAtZero, hasSum_zero]
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply]
      exact ha.add_series hb
    | single p a =>
      simp only [Finsupp.linearCombination_single, Pi.smul_apply, polarMonomial]
      by_cases hp : p.1 = i
      · subst hp
        simp only [Pi.single_eq_same, if_true]
        refine LaurentSeries.IsExpansionAtZero.smul_series (F := fun s => s ^ (-(p.2 + 1 : ℤ))) ?_ a
        refine .of_forall fun s => ?_
        have := hasSum_single (f := fun m : ℤ =>
          (single (-(p.2 + 1 : ℤ)) (1 : ℂ) : LaurentSeries ℂ).coeff m * s ^ m) (-(p.2 + 1 : ℤ))
          fun m hm => by rw [HahnSeries.coeff_single_of_ne hm, zero_mul]
        simpa only [HahnSeries.coeff_single_same, one_mul] using this
      · simp [hp, LaurentSeries.IsExpansionAtZero, hasSum_zero]
  · filter_upwards [hψne.eventually hf, mem_nhdsWithin_of_mem_nhds hU] with z hz hzU
    simp only [ψ, Function.comp_apply, e.left_inv hzU.2] at hz
    rw [Pi.add_apply, Function.comp_apply, Function.comp_apply, hz]
    congr 1
    have hz' : P.coord i ((chartAt ℂ (P.point i)).symm (e (φ.symm z))) = z :=
      (congrArg (P.coord i) (e.left_inv hzU.2)).trans (φ.right_inv hzU.1)
    simp only [polarFunction, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, hz']

/-- **Laurent tails of global functions have finite codimension.** -/
theorem finite_quotient_expansions_sup_powerTuples :
    Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸ (P.expansions ⊔ powerTuples ι)) := by
  obtain ⟨Φ, hΦ⟩ := P.exists_residuePairing
  set W := P.expansions ⊔ powerTuples ι
  set S : (ι × ℕ →₀ ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) := Finsupp.linearCombination ℂ polarMonomial
  have hker : LinearMap.ker Φ ≤ LinearMap.ker (W.mkQ.comp S) := by
    intro q hq
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨f, -, hf, hfp⟩ := (StableMappingClass.Moduli.exists_principalParts_iff
      P.point_injective (p := fun i => P.polarFunction i q)
      fun i => P.meromorphicAt_polarFunction i q).2 fun θ hθ => by
        filter_upwards [hΦ q ⟨θ, hθ⟩] with r hr
        rw [hr, LinearMap.mem_ker.1 hq, LinearMap.zero_apply]
    choose h hh hfe using hfp
    choose d hd hexp using fun i => P.exists_expansion_of_principalPart i (hh i) (hfe i)
    rw [show S q = (fun i => S q i + d i) - d by funext i; simp]
    exact sub_mem (Submodule.mem_sup_left ⟨f, hf, hexp⟩) (Submodule.mem_sup_right hd)
  have : Module.Finite ℂ ((ι × ℕ →₀ ℂ) ⧸ LinearMap.ker Φ) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  refine Module.Finite.of_surjective ((LinearMap.ker Φ).liftQ _ hker) ?_
  rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_comp,
    Finsupp.range_linearCombination]
  have := congrArg (Submodule.map W.mkQ) (monomialTuples_sup_powerTuples (ι := ι))
  have h0 : (powerTuples ι).map W.mkQ = ⊥ :=
    LinearMap.le_ker_iff_map.1 (by rw [Submodule.ker_mkQ]; exact le_sup_right)
  rwa [Submodule.map_sup, h0, sup_bot_eq, Submodule.map_top, Submodule.range_mkQ,
    monomialTuples] at this

/-- Finitely many polar monomials complete the expansions of global functions in any subspace of
finite codimension, together with the power series, to all tuples. -/
theorem exists_fg_le_monomialTuples {G : Submodule ℂ (ι → LaurentSeries ℂ)}
    (hG : powerTuples ι ≤ G) [Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸ G)] :
    ∃ F : Submodule ℂ (ι → LaurentSeries ℂ), F.FG ∧ F ≤ monomialTuples ι ∧ G ⊔ F = ⊤ := by
  have hsur : (monomialTuples ι).map G.mkQ = ⊤ := by
    have := congrArg (Submodule.map G.mkQ) (monomialTuples_sup_powerTuples (ι := ι))
    have h0 : (powerTuples ι).map G.mkQ = ⊥ :=
      LinearMap.le_ker_iff_map.1 (by rwa [Submodule.ker_mkQ])
    rwa [Submodule.map_sup, h0, sup_bot_eq, Submodule.map_top, Submodule.range_mkQ] at this
  obtain ⟨t, ht⟩ := (Module.finite_def.1 inferInstance : (⊤ : Submodule ℂ (_ ⧸ G)).FG)
  choose v hv hvq using fun y : (_ ⧸ G) => (hsur ▸ Submodule.mem_top :
    y ∈ (monomialTuples ι).map G.mkQ)
  classical
  refine ⟨Submodule.span ℂ (t.image v), ⟨_, rfl⟩, Submodule.span_le.2 ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact hv y
  · have hmap : (Submodule.span ℂ (t.image v : Set (ι → LaurentSeries ℂ))).map G.mkQ = ⊤ := by
      rw [Submodule.map_span, ← ht, Finset.coe_image, ← Set.image_comp]
      congr 1
      exact (Set.image_congr fun y _ => hvq y).trans (Set.image_id _)
    rw [← Submodule.comap_map_mkQ, hmap, Submodule.comap_top]

end CFT.InsertionData
