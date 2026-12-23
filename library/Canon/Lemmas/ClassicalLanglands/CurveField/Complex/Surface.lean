/-
The Riemann surface of a complex curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Chart
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Mathlib.Geometry.Manifold.Complex

/-!
# The Riemann surface of a complex curve field

The coordinates given by uniformisers make the places a compact Riemann surface on which the
elements of the field are meromorphic functions with their orders.  The surface is connected: an
element with a single pole would be locally constant on a further component.

## Main definitions

* The instances `ChartedSpace ℂ (Surface K)`, `RiemannSurface (Surface K)` and
  `ConnectedSpace (Surface K)`.

## Main results

* `meromorphicAt_value`, `order_value`, `mdifferentiableAt_value`.
-/

open Filter Set AlgebraicSet StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

noncomputable section

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- A chosen uniformiser. -/
def uniformiser (x : Surface K) : K :=
  (exists_ord_eq_one x.place).choose

omit [IsCurveField ℂ K] in
/-- The chosen uniformiser has order one. -/
theorem ord_uniformiser (x : Surface K) : ord x.place (uniformiser x) = 1 :=
  (exists_ord_eq_one x.place).choose_spec.2

/-- The coordinate about a place given by the chosen uniformiser. -/
def surfaceChart (x : Surface K) : OpenPartialHomeomorph (Surface K) ℂ :=
  (exists_chart x (ord_uniformiser x)).choose

/-- The properties of the coordinate. -/
theorem surfaceChart_spec (x : Surface K) :
    x ∈ (surfaceChart x).source ∧ surfaceChart x x = 0 ∧
      (∀ y ∈ (surfaceChart x).source,
        uniformiser x ∈ y.place.ring ∧ surfaceChart x y = value y (uniformiser x)) ∧
      ∀ y ∈ (surfaceChart x).source, ∀ g : K, g ∈ y.place.ring →
        AnalyticAt ℂ (fun c => value ((surfaceChart x).symm c) g) (surfaceChart x y) :=
  (exists_chart x (ord_uniformiser x)).choose_spec

instance : ChartedSpace ℂ (Surface K) where
  atlas := range surfaceChart
  chartAt := surfaceChart
  mem_chart_source x := (surfaceChart_spec x).1
  chart_mem_atlas x := ⟨x, rfl⟩

instance : IsManifold 𝓘(ℂ) ω (Surface K) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
    range_id, inter_univ, Function.id_comp, Function.comp_id]
  refine AnalyticOnNhd.contDiffOn (fun c hc => ?_)
    (((surfaceChart x).symm.trans (surfaceChart x')).open_source.uniqueDiffOn)
  set e := surfaceChart x
  set e' := surfaceChart x'
  have hy : e.symm c ∈ e.source := e.map_target hc.1
  have h := (surfaceChart_spec x).2.2.2 _ hy _ ((surfaceChart_spec x').2.2.1 _ hc.2).1
  rw [e.right_inv hc.1] at h
  refine h.congr ?_
  filter_upwards [(e.symm.trans e').open_source.mem_nhds hc] with d hd
  exact ((surfaceChart_spec x').2.2.1 _ hd.2).2.symm

instance : RiemannSurface (Surface K) where

/-- The centre of the coordinate at a place is the origin. -/
theorem chartAt_self (x : Surface K) : chartAt ℂ x x = 0 :=
  (surfaceChart_spec x).2.1

/-- The punctured neighbourhoods of a place are not empty. -/
instance neBot_punctured (x : Surface K) : (𝓝[≠] x).NeBot :=
  (tendsto_chartAt_symm_punctured x).neBot

instance : Nonempty (Surface K) :=
  have ⟨_, ht⟩ := exists_transcendental (k := ℂ) (K := K)
  ⟨(exists_notMem_ring ht).choose⟩

instance : Infinite (Surface K) :=
  infinite_univ_iff.1 (infinite_of_mem_nhds (Classical.arbitrary _) univ_mem)

/-- An element is regular next to every place. -/
theorem eventually_mem_ring (f : K) (x : Surface K) : ∀ᶠ y in 𝓝[≠] x, f ∈ y.place.ring := by
  have hfin : {y : Surface K | f ∉ y.place.ring}.Finite := finite_setOf_notMem (k := ℂ) f
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((hfin.sdiff (t := {x})).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl)] with y hy hy'
  exact not_not.1 fun h => hy' ⟨h, hy⟩

/-- A non-zero element has no zero or pole next to a place. -/
theorem eventually_ord_eq_zero (f : K) (x : Surface K) :
    ∀ᶠ y in 𝓝[≠] x, ord y.place f = 0 := by
  have hfin : {y : Surface K | ord y.place f ≠ 0}.Finite := finite_setOf_ord_ne_zero (k := ℂ) f
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((hfin.sdiff (t := {x})).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl)] with y hy hy'
  exact not_not.1 fun h => hy' ⟨h, hy⟩

/-- An element without zero or pole has a value other than zero. -/
theorem value_ne_zero {y : Surface K} {f : K} (hf : f ≠ 0) (h : ord y.place f = 0) :
    value y f ≠ 0 := fun h0 => by
  rcases (value_eq_zero_iff (mem_ring_of_ord_nonneg y.place h.ge)).1 h0 with h1 | h1
  · exact hf h1
  · exact h1.ne' h

/-- The value of one. -/
theorem value_one (y : Surface K) : value y (1 : K) = 1 := by
  rw [← map_one (algebraMap ℂ K), value_algebraMap]

/-- The value of a power. -/
theorem value_zpow {y : Surface K} {f : K} (hf : f ≠ 0) (h : ord y.place f = 0) (n : ℤ) :
    value y (f ^ n) = value y f ^ n := by
  have hmem : ∀ n : ℤ, f ^ n ∈ y.place.ring := fun n =>
    mem_ring_of_ord_nonneg y.place (by rw [ord_zpow, h, mul_zero])
  have hf' : f ∈ y.place.ring := mem_ring_of_ord_nonneg y.place h.ge
  induction n with
  | zero => rw [zpow_zero, zpow_zero, value_one]
  | succ i ih =>
    rw [zpow_add_one₀ hf, value_mul (hmem _) hf', ih, zpow_add_one₀ (value_ne_zero hf h)]
  | pred i ih =>
    rw [zpow_sub_one₀ (value_ne_zero hf h), eq_mul_inv_iff_mul_eq₀ (value_ne_zero hf h),
      ← value_mul (hmem _) hf', zpow_sub_one₀ hf, inv_mul_cancel_right₀ hf, ih]

/-- A regular element is analytic in every chart. -/
theorem analyticAt_value {x y : Surface K} (hy : y ∈ (chartAt ℂ x).source) {f : K}
    (hf : f ∈ y.place.ring) :
    AnalyticAt ℂ ((fun z => value z f) ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) :=
  (surfaceChart_spec x).2.2.2 y hy f hf

/-- A regular element is holomorphic. -/
theorem mdifferentiableAt_value {y : Surface K} {f : K} (hf : f ∈ y.place.ring) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : Surface K => value z f) y := by
  exact mdifferentiableAt_of_comp_symm
    (analyticAt_value (mem_chart_source ℂ y) hf).differentiableAt

/-- Next to a place the value of an element is a power of the coordinate times an analytic
function that is not zero there. -/
theorem exists_value_eq_zpow_mul {f : K} (hf : f ≠ 0) (x : Surface K) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℂ), value ((chartAt ℂ x).symm c) f = c ^ ord x.place f • g c := by
  set π := uniformiser x
  set m := ord x.place f
  have hπ0 : π ≠ 0 := fun h => by simpa [π, h] using ord_uniformiser x
  set u := f * π ^ (-m)
  have hu0 : u ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hπ0)
  have hu : ord x.place u = 0 := by
    rw [ord_mul _ hf (zpow_ne_zero _ hπ0), ord_zpow, ord_uniformiser]; omega
  have hc0 : chartAt ℂ x x = 0 := chartAt_self x
  have hxs : (chartAt ℂ x).symm 0 = x := by
    rw [← hc0, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  refine ⟨(fun z => value z u) ∘ (chartAt ℂ x).symm, ?_, ?_, ?_⟩
  · rw [← hc0]
    exact analyticAt_value (mem_chart_source ℂ x) (mem_ring_of_ord_nonneg _ hu.ge)
  · rw [Function.comp_apply, hxs]
    exact value_ne_zero hu0 hu
  have hlim : Tendsto (chartAt ℂ x).symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] x) := by
    simpa only [hc0] using tendsto_chartAt_symm_punctured x
  have ht : (chartAt ℂ x).target ∈ 𝓝 (0 : ℂ) :=
    hc0 ▸ (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)
  filter_upwards [hlim.eventually (eventually_ord_eq_zero π x),
    hlim.eventually (eventually_ord_eq_zero u x), mem_nhdsWithin_of_mem_nhds ht] with c hπc huc hct
  set y := (chartAt ℂ x).symm c
  have hy : c = value y π := ((chartAt ℂ x).right_inv hct).symm.trans
    ((surfaceChart_spec x).2.2.1 y ((chartAt ℂ x).map_target hct)).2
  have hfu : f = π ^ m * u := by
    simp only [u]
    rw [mul_left_comm, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, mul_one]
  rw [Function.comp_apply, smul_eq_mul, hfu,
    value_mul (mem_ring_of_ord_nonneg _ (by rw [ord_zpow, hπc, mul_zero]))
      (mem_ring_of_ord_nonneg _ huc.ge), value_zpow hπ0 hπc, ← hy]

/-- The elements are meromorphic. -/
theorem meromorphicAt_value (f : K) (x : Surface K) :
    RiemannSurface.MeromorphicAt (fun z : Surface K => value z f) x := by
  show MeromorphicAt _ _
  rw [chartAt_self]
  rcases eq_or_ne f 0 with rfl | hf
  · refine (MeromorphicAt.const (0 : ℂ) 0).congr (Eventually.of_forall fun c => ?_)
    rw [Function.comp_apply, ← map_zero (algebraMap ℂ K), value_algebraMap]
  obtain ⟨g, hg, -, h⟩ := exists_value_eq_zpow_mul hf x
  exact (((MeromorphicAt.id 0).zpow _).smul hg.meromorphicAt).congr
    (h.mono fun c hc => hc.symm)

/-- **The orders agree.** -/
theorem order_value {f : K} (hf : f ≠ 0) (x : Surface K) :
    RiemannSurface.order (fun z : Surface K => value z f) x = (ord x.place f : ℤ) := by
  have hm := meromorphicAt_value f x
  unfold RiemannSurface.MeromorphicAt at hm
  rw [RiemannSurface.order, chartAt_self]
  rw [chartAt_self] at hm
  obtain ⟨g, hg, hg0, h⟩ := exists_value_eq_zpow_mul hf x
  exact (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, hg0, by simpa using h⟩

/-- **An element with a pole at one given place only.** -/
theorem exists_pole_only_at (x : Surface K) :
    ∃ f : K, f ∉ x.place.ring ∧ ∀ y : Surface K, y ≠ x → f ∈ y.place.ring := by
  set D : Place ℂ K →₀ ℤ := Finsupp.single x.place ((genus ℂ K : ℤ) + 1)
  have hchi := chi_divisorLattice D
  rw [chi, show degree D = (genus ℂ K : ℤ) + 1 from Finsupp.sum_single_index rfl] at hchi
  have hnle : ¬H0 (divisorLattice D) ≤ H0 (regular : Place ℂ K → Submodule ℂ K) := fun hle => by
    have : Module.Finite ℂ (H0 (regular : Place ℂ K → Submodule ℂ K)) :=
      isFiniteFamily_regular.1
    have := Submodule.finrank_mono hle
    rw [finrank_H0_regular] at this
    omega
  obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnle
  have hreg : ∀ y : Surface K, y ≠ x → f ∈ y.place.ring := fun y hy => by
    have := mem_H0.1 hf y.place
    rwa [divisorLattice, show D y.place = 0 from Finsupp.single_eq_of_ne hy, neg_zero,
      ordGE_zero] at this
  refine ⟨f, fun hx => hf' (mem_H0.2 fun y => ?_), hreg⟩
  rcases eq_or_ne y x.place with rfl | hy
  · exact hx
  · exact hreg y hy

/-- **The surface is connected.** -/
instance : ConnectedSpace (Surface K) := by
  refine connectedSpace_iff_clopen.2 ⟨inferInstance, fun U hU => ?_⟩
  by_contra! hne
  obtain ⟨hne0, hne1⟩ := hne
  obtain ⟨x, hx⟩ := nonempty_compl.2 hne1
  obtain ⟨y, hy⟩ := hne0
  obtain ⟨f, hfx, hf⟩ := exists_pole_only_at x
  let W : TopologicalSpace.Opens (Surface K) := ⟨U, hU.isOpen⟩
  have : CompactSpace W := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : W => value (z : Surface K) f := fun z =>
    (mdifferentiableAt_value (hf z fun h => hx (h ▸ z.2))).comp (I' := 𝓘(ℂ)) z
      (contMDiff_subtype_val.mdifferentiable (n := ω) (by simp) z)
  have hconst : ∀ᶠ z in 𝓝 y, value z f = value y f := by
    have h := (hd.isLocallyConstant.eventually_eq ⟨y, hy⟩)
    rw [← map_nhds_subtype_coe_eq_nhds hy (hU.isOpen.mem_nhds hy)]
    exact h
  set g := f - algebraMap ℂ K (value y f)
  have hg0 : g ≠ 0 := fun h => hfx (sub_eq_zero.1 h ▸ x.place.algebraMap_mem _)
  obtain ⟨z, hzc, hzo, hzU⟩ := ((hconst.filter_mono nhdsWithin_le_nhds).and
    ((eventually_ord_eq_zero g y).and
      (mem_nhdsWithin_of_mem_nhds (hU.isOpen.mem_nhds hy)))).exists
  have hzR : f ∈ z.place.ring := hf z fun h => hx (h ▸ hzU)
  refine value_ne_zero hg0 hzo ?_
  rw [value_sub hzR (z.place.algebraMap_mem _), value_algebraMap, hzc, sub_self]

end CurveField.Complex
