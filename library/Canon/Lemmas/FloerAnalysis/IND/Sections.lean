/-
Slopes of changes of charts, products over the points of unordered tuples, and the Jacobian of a
change of coordinates of the symmetric product.
-/
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Slopes of charts and the coordinates of the symmetric product

For two charts `φ`, `ψ` of a Riemann surface and two points `p`, `p'` of both domains the slope
`(ψ p' - ψ p) / (φ p' - φ p)`, completed by the derivative of the change of charts where the
points coincide, is continuous and has no zeros.  So the differences of the coordinates of the
points of two unordered tuples, multiplied together, change by a continuous function without
zeros when the chart changes.  The squared Jacobian of the change of coordinates of the symmetric
product is the product of the slopes over all pairs of points of the tuple times that of the
derivatives at the points; at tuples of distinct points this is a comparison of Vandermonde
determinants, and these tuples are dense.

## Main results

* `FloerAnalysis.IND.sub_eq_chartSlope_mul`, `FloerAnalysis.IND.chartSlope_ne_zero`,
  `FloerAnalysis.IND.continuousOn_chartSlope`, `FloerAnalysis.IND.chartSlope_trans`: slopes.
* `FloerAnalysis.IND.resultant_change`, `FloerAnalysis.IND.discr_change`: the change of the
  products of differences.
* `FloerAnalysis.IND.det_sq_transition`: the squared Jacobian of a change of coordinates.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-! ### Slopes -/

/-- The slope of the chart `ψ` against the chart `φ` between two points: the quotient of the
differences of their coordinates, and the derivative of the change of charts where they
coincide. -/
def chartSlope (φ ψ : OpenPartialHomeomorph S ℂ) (p p' : S) : ℂ :=
  dslope (ψ ∘ φ.symm) (φ p) (φ p')

variable {φ ψ χ : OpenPartialHomeomorph S ℂ} {p p' : S}

omit [ChartedSpace ℂ S] in
/-- The differences of coordinates differ by the slope. -/
theorem sub_eq_chartSlope_mul (hp : p ∈ φ.source) (hp' : p' ∈ φ.source) :
    ψ p' - ψ p = chartSlope φ ψ p p' * (φ p' - φ p) := by
  have h := sub_smul_dslope (ψ ∘ φ.symm) (φ p) (φ p')
  simp only [Function.comp_apply, φ.left_inv hp, φ.left_inv hp', smul_eq_mul] at h
  rw [chartSlope, ← h, mul_comm]

omit [ChartedSpace ℂ S] in
/-- The slope between coinciding points is the derivative of the change of charts. -/
theorem chartSlope_self (φ ψ : OpenPartialHomeomorph S ℂ) (p : S) :
    chartSlope φ ψ p p = deriv (ψ ∘ φ.symm) (φ p) :=
  dslope_same _ _

omit [ChartedSpace ℂ S] in
/-- The slope is symmetric in the two points. -/
theorem chartSlope_comm (φ ψ : OpenPartialHomeomorph S ℂ) (p p' : S) :
    chartSlope φ ψ p p' = chartSlope φ ψ p' p := by
  unfold chartSlope
  rcases eq_or_ne (φ p') (φ p) with h | h
  · rw [h]
  · rw [dslope_of_ne _ h, dslope_of_ne _ h.symm, slope_comm]

/-- The change between two charts of the maximal atlas is holomorphic. -/
theorem contDiffOn_chart_change (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ≫ₕ ψ).source := by
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hφ hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid, Function.comp_def] using h.1

omit [ChartedSpace ℂ S] in
/-- The coordinate of a common point lies in the domain of the change of charts. -/
theorem mem_change_source (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    φ p ∈ (φ.symm ≫ₕ ψ).source :=
  ⟨φ.map_source hp, show φ.symm (φ p) ∈ ψ.source by rwa [φ.left_inv hp]⟩

/-- The slope of two charts of the maximal atlas has no zeros on their common domain. -/
theorem chartSlope_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hp : p ∈ φ.source) (hp₂ : p ∈ ψ.source)
    (hp' : p' ∈ φ.source) (hp₂' : p' ∈ ψ.source) : chartSlope φ ψ p p' ≠ 0 := by
  rcases eq_or_ne p p' with rfl | h
  · rw [chartSlope_self]
    exact (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hψ hp hp₂).2
  · intro h0
    have := sub_eq_chartSlope_mul (ψ := ψ) hp hp'
    rw [h0, zero_mul, sub_eq_zero] at this
    exact h (ψ.injOn hp₂ hp₂' this.symm)

/-- A holomorphic function has a continuous slope in both variables. -/
theorem continuousOn_dslope_pair {f : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hf : ContDiffOn ℂ 1 f W) :
    ContinuousOn (fun a : ℂ × ℂ => dslope f a.1 a.2) (W ×ˢ W) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne b a with rfl | hne
  · have hstrict : HasStrictDerivAt f (deriv f b) b :=
      (hf.contDiffAt (hW.mem_nhds hb)).hasStrictDerivAt one_ne_zero
    have hd : ContinuousAt (deriv f) b :=
      (hf.continuousOn_deriv_of_isOpen hW le_rfl).continuousAt (hW.mem_nhds hb)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hd ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1
      (hstrict.hasStrictFDerivAt.isLittleO.def (half_pos hε))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x} hx => ?_⟩
    simp only [dslope_same]
    rw [Prod.dist_eq, max_lt_iff] at hx
    rcases eq_or_ne x.2 x.1 with h | h
    · rw [h, dslope_same]
      exact h₁ (hx.1.trans_le (min_le_left _ _))
    · have := h₂ (y := (x.2, x.1)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hx.2.trans_le (min_le_right _ _), hx.1.trans_le (min_le_right _ _)⟩)
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
      have h0 : x.2 - x.1 ≠ 0 := sub_ne_zero.2 h
      rw [dslope_of_ne _ h, slope_def_field, dist_eq_norm, div_sub' h0, norm_div,
        div_lt_iff₀ (norm_pos_iff.2 h0)]
      calc _ ≤ ε / 2 * ‖x.2 - x.1‖ := this
        _ < ε * ‖x.2 - x.1‖ := mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 h0)
  · have hev : ∀ᶠ x : ℂ × ℂ in 𝓝 (a, b), (f x.2 - f x.1) / (x.2 - x.1) = dslope f x.1 x.2 := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_fst).mem_nhds
        (show (a, b).2 ≠ (a, b).1 from hne)] with x hx
      rw [dslope_of_ne _ hx, slope_def_field]
    refine ContinuousAt.congr ?_ hev
    have hc : ∀ z ∈ W, ContinuousAt f z := fun z hz => hf.continuousOn.continuousAt (hW.mem_nhds hz)
    exact (((hc b hb).comp' continuousAt_snd).sub ((hc a ha).comp' continuousAt_fst)).div
      (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.2 hne)

/-- The slope of two charts of the maximal atlas is continuous on their common domain. -/
theorem continuousOn_chartSlope (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun a : S × S => chartSlope φ ψ a.1 a.2)
      ((φ.source ∩ ψ.source) ×ˢ (φ.source ∩ ψ.source)) :=
  (continuousOn_dslope_pair (φ.symm ≫ₕ ψ).open_source
    ((contDiffOn_chart_change hφ hψ).of_le le_top)).comp
    (f := fun a : S × S => (φ a.1, φ a.2))
    ((φ.continuousOn.comp continuous_fst.continuousOn fun _ ha => ha.1.1).prodMk
      (φ.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2.1))
    fun _ ha => ⟨mem_change_source ha.1.1 ha.1.2, mem_change_source ha.2.1 ha.2.2⟩

/-- Slopes compose. -/
theorem chartSlope_trans (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) (hpχ : p ∈ χ.source)
    (hpφ' : p' ∈ φ.source) (hpψ' : p' ∈ ψ.source) :
    chartSlope φ χ p p' = chartSlope ψ χ p p' * chartSlope φ ψ p p' := by
  rcases eq_or_ne p p' with rfl | h
  · simp only [chartSlope_self]
    have h1 := (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hψ hχ hpψ hpχ).1.hasDerivAt
    have h2 := (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hψ hpφ hpψ).1.hasDerivAt
    have hv : (ψ ∘ φ.symm) (φ p) = ψ p := by simp [φ.left_inv hpφ]
    have h3 := HasDerivAt.comp_of_eq (φ p) h1 h2 hv.symm
    refine (h3.congr_of_eventuallyEq ?_).deriv
    filter_upwards [(φ.symm ≫ₕ ψ).open_source.mem_nhds (mem_change_source hpφ hpψ)] with z hz
    have hz2 : φ.symm z ∈ ψ.source := hz.2
    simp [ψ.left_inv hz2]
  · have hne : φ p' - φ p ≠ 0 := sub_ne_zero.2 fun e => h (φ.injOn hpφ hpφ' e.symm)
    apply mul_right_cancel₀ hne
    rw [← sub_eq_chartSlope_mul hpφ hpφ', mul_assoc, ← sub_eq_chartSlope_mul hpφ hpφ',
      ← sub_eq_chartSlope_mul hpψ hpψ']

/-! ### Products over the points of unordered tuples -/

variable {d : ℕ}

omit [ChartedSpace ℂ S] in
/-- The product of `h` over the points of an unordered tuple. -/
def pointsProd (h : S → ℂ) (A : SymmetricProductSpace S d) : ℂ :=
  ((points A).map h).prod

omit [ChartedSpace ℂ S] in
/-- The product of `h` over the pairs of a point of `A` and a point of `B`. -/
def pairProd {e : ℕ} (h : S → S → ℂ) (A : SymmetricProductSpace S d)
    (B : SymmetricProductSpace S e) : ℂ :=
  pointsProd (fun a => pointsProd (h a) B) A

omit [ChartedSpace ℂ S] in
open Classical in
/-- The product of `h` over the ordered pairs of points of `A` at different places. -/
def offDiagProd (h : S → S → ℂ) (A : SymmetricProductSpace S d) : ℂ :=
  pointsProd (fun a => (((points A).erase a).map (h a)).prod) A

omit [ChartedSpace ℂ S] in
/-- The product over the points of the class of a tuple. -/
theorem pointsProd_mk (h : S → ℂ) (p : Fin d → S) : pointsProd h (mk p) = ∏ k, h (p k) := by
  rw [pointsProd, points_mk, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

omit [ChartedSpace ℂ S] in
/-- The product over the pairs of points of the classes of two tuples. -/
theorem pairProd_mk {e : ℕ} (h : S → S → ℂ) (p : Fin d → S) (r : Fin e → S) :
    pairProd h (mk p) (mk r) = ∏ i, ∏ j, h (p i) (r j) := by
  simp only [pairProd, pointsProd_mk]

omit [ChartedSpace ℂ S] in
/-- The product over the pairs of different entries of a tuple. -/
theorem offDiagProd_mk (h : S → S → ℂ) (p : Fin d → S) :
    offDiagProd h (mk p) = ∏ i, ∏ j ∈ Finset.univ.erase i, h (p i) (p j) := by
  classical
  rw [offDiagProd, pointsProd_mk]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : points (mk p) = p i ::ₘ (Finset.univ.erase i).val.map p := by
    rw [points_mk, ← Fin.univ_val_map, ← Multiset.map_cons p i]
    congr 1
    exact (Multiset.cons_erase (Finset.mem_univ i : i ∈ (Finset.univ : Finset (Fin d)).val)).symm
  rw [h1, Multiset.erase_cons_head, Multiset.map_map]
  rfl

omit [ChartedSpace ℂ S] in
/-- The product over all pairs of a tuple with itself splits off the diagonal. -/
theorem pairProd_self (h : S → S → ℂ) (A : SymmetricProductSpace S d) :
    pairProd h A A = offDiagProd h A * pointsProd (fun a => h a a) A := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective A
  rw [pairProd_mk, offDiagProd_mk, pointsProd_mk, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

omit [ChartedSpace ℂ S] in
/-- A product over the points is continuous where the factor is. -/
theorem continuousOn_pointsProd {h : S → ℂ} {U : Set S} (hU : IsOpen U)
    (hh : ContinuousOn h U) :
    ContinuousOn (pointsProd (d := d) h) {A | ∀ x ∈ points A, x ∈ U} := by
  rw [continuousOn_iff_comp_mk (isOpen_setOf_forall_mem hU), preimage_mk_setOf_forall_mem]
  refine ContinuousOn.congr (f := fun p : Fin d → S => ∏ k, h (p k)) ?_ fun p _ => pointsProd_mk h p
  exact continuousOn_finsetProd _ fun k _ =>
    hh.comp (continuous_apply k).continuousOn fun p hp => hp k

omit [ChartedSpace ℂ S] in
/-- A product over pairs of points of two tuples is continuous where the factor is. -/
theorem continuousOn_pairProd {e : ℕ} {h : S → S → ℂ} {U V : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hh : ContinuousOn (fun a : S × S => h a.1 a.2) (U ×ˢ V)) :
    ContinuousOn (fun a : SymmetricProductSpace S d × SymmetricProductSpace S e =>
      pairProd h a.1 a.2) ({A | ∀ x ∈ points A, x ∈ U} ×ˢ {B | ∀ x ∈ points B, x ∈ V}) := by
  have hopen : IsOpen ({A : SymmetricProductSpace S d | ∀ x ∈ points A, x ∈ U} ×ˢ
      {B : SymmetricProductSpace S e | ∀ x ∈ points B, x ∈ V}) :=
    (isOpen_setOf_forall_mem hU).prod (isOpen_setOf_forall_mem hV)
  rw [((isOpenQuotientMap_mk.prodMap
    isOpenQuotientMap_mk).isQuotientMap).continuousOn_isOpen_iff hopen]
  have heq : ((fun a : SymmetricProductSpace S d × SymmetricProductSpace S e =>
      pairProd h a.1 a.2) ∘ Prod.map mk mk) =
      fun a : (Fin d → S) × (Fin e → S) => ∏ i, ∏ j, h (a.1 i) (a.2 j) :=
    funext fun a => pairProd_mk h a.1 a.2
  rw [heq]
  exact continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ =>
    hh.comp (f := fun a : (Fin d → S) × (Fin e → S) => (a.1 i, a.2 j))
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply j).comp continuous_snd)).continuousOn
      fun a ha => ⟨ha.1 _ (mem_points_mk.2 ⟨i, rfl⟩), ha.2 _ (mem_points_mk.2 ⟨j, rfl⟩)⟩

omit [ChartedSpace ℂ S] in
/-- A product over pairs at different places is continuous where the factor is. -/
theorem continuousOn_offDiagProd {h : S → S → ℂ} {U : Set S} (hU : IsOpen U)
    (hh : ContinuousOn (fun a : S × S => h a.1 a.2) (U ×ˢ U)) :
    ContinuousOn (offDiagProd (d := d) h) {A | ∀ x ∈ points A, x ∈ U} := by
  rw [continuousOn_iff_comp_mk (isOpen_setOf_forall_mem hU), preimage_mk_setOf_forall_mem]
  refine ContinuousOn.congr
    (f := fun p : Fin d → S => ∏ i, ∏ j ∈ Finset.univ.erase i, h (p i) (p j)) ?_
    fun p _ => offDiagProd_mk h p
  exact continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ =>
    hh.comp (f := fun p : Fin d → S => (p i, p j))
      ((continuous_apply i).prodMk (continuous_apply j)).continuousOn fun p hp => ⟨hp i, hp j⟩

/-! ### Differences of coordinates -/

omit [ChartedSpace ℂ S] in
/-- The product of the differences of the coordinates in `φ` of a point of `B` and one of `A`:
it vanishes exactly when the tuples have a common point. -/
def resultant {e : ℕ} (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d)
    (B : SymmetricProductSpace S e) : ℂ :=
  pairProd (fun a b => φ b - φ a) A B

omit [ChartedSpace ℂ S] in
/-- The product of the differences of the coordinates in `φ` over the ordered pairs of different
places of `A`. -/
def discr (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d) : ℂ :=
  offDiagProd (fun a b => φ b - φ a) A

omit [ChartedSpace ℂ S] in
/-- The resultant vanishes exactly when the tuples share a point. -/
theorem resultant_eq_zero_iff {e : ℕ} {A : SymmetricProductSpace S d}
    {B : SymmetricProductSpace S e} (hA : ∀ x ∈ points A, x ∈ φ.source)
    (hB : ∀ x ∈ points B, x ∈ φ.source) :
    resultant φ A B = 0 ↔ ∃ x ∈ points A, x ∈ points B := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  obtain ⟨r, rfl⟩ := mk_surjective B
  simp only [resultant, pairProd_mk, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    mem_points_mk, sub_eq_zero]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨p i, ⟨i, rfl⟩, j, φ.injOn (hB _ (mem_points_mk.2 ⟨j, rfl⟩))
      (hA _ (mem_points_mk.2 ⟨i, rfl⟩)) h⟩
  · rintro ⟨x, ⟨i, rfl⟩, j, hj⟩
    exact ⟨i, j, by rw [hj]⟩

omit [ChartedSpace ℂ S] in
/-- The change of the resultant under a change of chart. -/
theorem resultant_change {e : ℕ} {A : SymmetricProductSpace S d}
    {B : SymmetricProductSpace S e} (hA : ∀ x ∈ points A, x ∈ φ.source)
    (hB : ∀ x ∈ points B, x ∈ φ.source) :
    resultant ψ A B = pairProd (chartSlope φ ψ) A B * resultant φ A B := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  obtain ⟨r, rfl⟩ := mk_surjective B
  simp only [resultant, pairProd_mk, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
    sub_eq_chartSlope_mul (hA _ (mem_points_mk.2 ⟨i, rfl⟩)) (hB _ (mem_points_mk.2 ⟨j, rfl⟩))

omit [ChartedSpace ℂ S] in
/-- The change of the discriminant under a change of chart. -/
theorem discr_change {A : SymmetricProductSpace S d} (hA : ∀ x ∈ points A, x ∈ φ.source) :
    discr ψ A = offDiagProd (chartSlope φ ψ) A * discr φ A := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  simp only [discr, offDiagProd_mk, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
    sub_eq_chartSlope_mul (hA _ (mem_points_mk.2 ⟨i, rfl⟩)) (hA _ (mem_points_mk.2 ⟨j, rfl⟩))

/-- The products of slopes have no zeros. -/
theorem pairProd_chartSlope_ne_zero {e : ℕ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {A : SymmetricProductSpace S d}
    {B : SymmetricProductSpace S e} (hA : ∀ x ∈ points A, x ∈ φ.source ∩ ψ.source)
    (hB : ∀ x ∈ points B, x ∈ φ.source ∩ ψ.source) : pairProd (chartSlope φ ψ) A B ≠ 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  obtain ⟨r, rfl⟩ := mk_surjective B
  simp only [pairProd_mk, Finset.prod_ne_zero_iff]
  intro i _ j _
  have h1 := hA _ (mem_points_mk.2 ⟨i, rfl⟩)
  have h2 := hB _ (mem_points_mk.2 ⟨j, rfl⟩)
  exact chartSlope_ne_zero hφ hψ h1.1 h1.2 h2.1 h2.2

/-! ### The Jacobian of the coordinates -/

/-- The product of the differences over the ordered pairs of different places, and the square of
the Vandermonde determinant, differ by a fixed sign. -/
theorem prod_sub_eq_sign_mul_vandermonde_sq (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j) =
      (∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card) * (Matrix.vandermonde w).det ^ 2 := by
  classical
  have hsplit : ∀ i : Fin d, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i => by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact lt_or_lt_iff_ne.symm
  have hdisj : ∀ i : Fin d, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i =>
    Finset.disjoint_left.2 fun j h1 h2 =>
      lt_asymm (Finset.mem_Iio.1 h1) (Finset.mem_Ioi.1 h2)
  rw [Matrix.det_vandermonde, pow_two, ← mul_assoc,
    Finset.prod_congr rfl fun i _ => by rw [hsplit i, Finset.prod_union (hdisj i)],
    Finset.prod_mul_distrib, mul_comm]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  · exact Finset.prod_comm' (fun i j => by simp)

/-- The Jacobian of the coefficient map of the monic polynomial with given roots, times the
Vandermonde determinant of the roots. -/
theorem det_fderiv_mul_vandermonde (w : Fin d → ℂ) :
    (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w).det *
        (Matrix.vandermonde w).det =
      (-1) ^ d * ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j) := by
  classical
  set V := fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w) with hV
  set DV := fderiv ℂ V w with hDV
  have hVd : HasFDerivAt V DV w :=
    (differentiableAt_coefficients_id_mk differentiableAt_id).hasFDerivAt
  have hrow : ∀ (j : Fin d) (v : Fin d → ℂ),
      ∑ i : Fin d, w j ^ (i : ℕ) * DV v i =
        -((∏ k ∈ Finset.univ.erase j, (w j - w k)) * v j) := by
    intro j v
    have hE : HasFDerivAt (fun u : Fin d → ℂ => ∏ k, (w j - u k))
        (∑ i, (∏ k ∈ Finset.univ.erase i, (w j - w k)) •
          (0 - ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)) w :=
      HasFDerivAt.finsetProd fun i _ => (hasFDerivAt_const (w j) w).sub (hasFDerivAt_apply i w)
    set ℓ : (Fin d → ℂ) →L[ℂ] ℂ :=
      ∑ i : Fin d, (w j ^ (i : ℕ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i
      with hℓ
    have hE' : HasFDerivAt (fun u : Fin d → ℂ => ∏ k, (w j - u k)) (ℓ.comp DV) w := by
      have h1 : (fun u : Fin d → ℂ => ∏ k, (w j - u k)) = fun u => w j ^ d + ℓ (V u) := by
        funext u
        rw [prod_sub_eq]
        simp [hℓ, hV, mul_comm]
      rw [h1]
      exact ((ℓ.hasFDerivAt).comp w hVd).const_add (w j ^ d)
    have key := congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L v) (hE.unique hE')
    simp only [ContinuousLinearMap.comp_apply, hℓ, sum_apply, smul_apply, zero_sub, smul_eq_mul,
      neg_apply, ContinuousLinearMap.proj_apply, mul_neg] at key
    rw [← key, Finset.sum_eq_single j]
    · intro i _ hij
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩) (sub_self _),
        zero_mul, neg_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  set M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' (DV : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    with hM
  have hmat : Matrix.vandermonde w * M =
      Matrix.diagonal fun j => -∏ k ∈ Finset.univ.erase j, (w j - w k) := by
    ext j l
    rw [Matrix.mul_apply]
    simp only [hM, LinearMap.toMatrix'_apply, Matrix.vandermonde_apply, ContinuousLinearMap.coe_coe]
    refine (hrow j _).trans ?_
    by_cases h : j = l
    · subst h
      simp
    · rw [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h, mul_zero, neg_zero]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, hM, LinearMap.det_toMatrix', Matrix.det_diagonal, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin] at hdet
  rw [ContinuousLinearMap.det, mul_comm]
  exact hdet

/-- At a tuple of distinct numbers the squared Jacobian of the coefficient map is the squared
Vandermonde determinant. -/
theorem det_sq_fderiv_coefficients {w : Fin d → ℂ} (hw : Function.Injective w) :
    (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w).det ^ 2 =
      (Matrix.vandermonde w).det ^ 2 := by
  have hV : (Matrix.vandermonde w).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hw
  have h := det_fderiv_mul_vandermonde w
  rw [prod_sub_eq_sign_mul_vandermonde_sq, ← mul_assoc, pow_two (Matrix.vandermonde w).det,
    ← mul_assoc] at h
  have h' := mul_right_cancel₀ hV h
  rw [h', mul_pow, mul_pow, ← pow_mul, mul_comm d, pow_mul, neg_one_sq, one_pow, one_mul,
    ← Finset.prod_pow, Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul,
      neg_one_sq, one_pow], one_mul]

section Transition

variable [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- The tuples of distinct points are dense in the tuples. -/
theorem dense_injective : Dense {p : Fin d → S | Function.Injective p} := by
  classical
  have hne : ∀ x : S, NeBot (𝓝[≠] x) := by
    intro x
    rw [neBot_iff, Ne, ← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    rintro ⟨U, hU, hsub⟩
    have hU' : (chartAt ℂ x).symm ⁻¹' U ∈ 𝓝 (chartAt ℂ x x) :=
      ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
        (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := Filter.Eventually.exists (f := 𝓝[≠] (chartAt ℂ x x))
      (((eventually_nhdsWithin_of_eventually_nhds hU').and (eventually_nhdsWithin_of_eventually_nhds
        ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)))).and self_mem_nhdsWithin)
    refine hsub ⟨hz1, fun h => hz3 ?_⟩
    rw [Set.mem_singleton_iff] at h ⊢
    rw [← (chartAt ℂ x).right_inv hz2, h]
  have h2 : ∀ ij : Fin d × Fin d, ij.1 ≠ ij.2 → Dense {p : Fin d → S | p ij.1 ≠ p ij.2} := by
    rintro ⟨i, j⟩ (hij : i ≠ j)
    rw [dense_iff_inter_open]
    rintro U hU ⟨p, hp⟩
    have hc : Continuous fun x : S => Function.update p i x :=
      continuous_const.update i continuous_id
    have hev : ∀ᶠ x in 𝓝 (p i), Function.update p i x ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hp))
    have := hne (p i)
    by_cases h : p i = p j
    · obtain ⟨x, hx, hxne⟩ :=
        ((eventually_nhdsWithin_of_eventually_nhds hev).and
          (self_mem_nhdsWithin (a := p i) (s := {p i}ᶜ))).exists
      refine ⟨_, hx, ?_⟩
      show Function.update p i x i ≠ Function.update p i x j
      rw [Function.update_self, Function.update_of_ne hij.symm, ← h]
      exact hxne
    · exact ⟨p, hp, h⟩
  have key : {p : Fin d → S | Function.Injective p} =
      ⋂ ij ∈ (Finset.univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2),
        {p : Fin d → S | p ij.1 ≠ p ij.2} := by
    ext p
    simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h ij hij e => hij (h e),
      fun h i j e => by_contra fun hij => h (i, j) hij e⟩
  rw [key]
  generalize hs : (Finset.univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2) = s
  have hsub : ∀ ij ∈ s, ij.1 ≠ ij.2 := fun ij h => by
    rw [← hs] at h
    simpa using h
  clear key hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h2 a (hsub a (Finset.mem_insert_self _ _))).inter_of_isOpen_left
      (ih fun ij h => hsub ij (Finset.mem_insert_of_mem h))
      (isOpen_ne_fun (continuous_apply _) (continuous_apply _))

/-- The Jacobian of the change of coordinates of the symmetric product from the chart of `φ` to
that of `ψ`, at the unordered tuple `A`. -/
def transitionDet (φ ψ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d) : ℂ :=
  (fderiv ℂ (fun e : Fin d → ℂ => coefficients ψ (ofCoefficients φ.symm e))
    (coefficients φ A)).det

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The roots of the coordinates of a tuple of points of the common domain lie in the domain of
the change of charts. -/
theorem roots_coefficients_mem {A : SymmetricProductSpace S d}
    (hA : ∀ x ∈ points A, x ∈ φ.source ∩ ψ.source) :
    ∀ z ∈ (monicPolynomial (coefficients φ A)).roots, z ∈ (φ.symm ≫ₕ ψ).source := by
  intro z hz
  rw [roots_monicPolynomial_coefficients] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact mem_change_source (hA x hx).1 (hA x hx).2

omit [RiemannSurface S] [Nonempty S] in
/-- At the class of a tuple of distinct points the squared Jacobian of a change of coordinates is
the product of the slopes over all pairs times that of the derivatives. -/
theorem det_sq_transition_mk (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : Fin d → S} (hp : Function.Injective p)
    (hps : ∀ k, p k ∈ φ.source ∩ ψ.source) :
    transitionDet φ ψ (mk p) ^ 2 =
      pairProd (chartSlope φ ψ) (mk p) (mk p) *
        pointsProd (fun a => chartSlope φ ψ a a) (mk p) := by
  classical
  set V := fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w) with hV
  set T := fun e : Fin d → ℂ => coefficients ψ (ofCoefficients φ.symm e) with hT
  set w : Fin d → ℂ := fun k => φ (p k) with hw
  set w' : Fin d → ℂ := fun k => ψ (p k) with hw'
  set G : (Fin d → ℂ) → Fin d → ℂ := fun z k => (ψ ∘ φ.symm) (z k) with hG
  set g : Fin d → ℂ := fun k => deriv (ψ ∘ φ.symm) (w k) with hg
  have hwi : Function.Injective w := fun i j h => hp (φ.injOn (hps i).1 (hps j).1 h)
  have hwi' : Function.Injective w' := fun i j h => hp (ψ.injOn (hps i).2 (hps j).2 h)
  have hVw : V w = coefficients φ (mk p) := by
    funext i
    simp only [hV, hw, coefficients_mk]
  have hroots : ∀ z ∈ (monicPolynomial (coefficients φ (mk p))).roots,
      z ∈ (φ.symm ≫ₕ ψ).source := roots_coefficients_mem fun x hx => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact hps k
  have hTd : HasFDerivAt T (fderiv ℂ T (coefficients φ (mk p))) (V w) := by
    rw [hVw]
    exact (((contDiffOn_coefficients_ofCoefficients hφ hψ).contDiffAt
      ((isOpen_setOf_roots_subset (φ.symm ≫ₕ ψ).open_source).mem_nhds hroots)).differentiableAt
      (by simp)).hasFDerivAt
  have hVd : ∀ w, HasFDerivAt V (fderiv ℂ V w) w := fun w =>
    (differentiableAt_coefficients_id_mk differentiableAt_id).hasFDerivAt
  have hTV : ∀ z, T (V z) = V (G z) := fun z => by
    simp only [hT, hV]
    rw [ofCoefficients_eq_map, coefficients_map, ofCoefficients_coefficients,
      show SymmetricProductSpace.map ((fun z : ℂ => z) ∘ fun z : ℂ => z) (mk z) = mk z from map_id' _]
    funext i
    simp only [coefficients_mk, hG]
  set DG : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => g k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k
    with hDG
  have hGd : HasFDerivAt G DG w := by
    refine hasFDerivAt_pi.2 fun k => ?_
    have hd : HasDerivAt (ψ ∘ φ.symm) (g k) (w k) :=
      (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hψ (hps k).1
        (hps k).2).1.hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun z : Fin d → ℂ => z k)
      (f' := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k) w hd
      (hasFDerivAt_apply k w)
  have hGw : G w = w' := funext fun k => by simp [hG, hw, hw', φ.left_inv (hps k).1]
  have h1 : HasFDerivAt (fun z => V (G z))
      ((fderiv ℂ T (coefficients φ (mk p))).comp (fderiv ℂ V w)) w := by
    simp only [← hTV]
    exact hTd.comp w (hVd w)
  have h2 : HasFDerivAt (fun z => V (G z)) ((fderiv ℂ V w').comp DG) w := by
    have := (hVd (G w)).comp w hGd
    rwa [hGw] at this
  have hdetDG : DG.det = ∏ k, g k := by
    have : (DG : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = Matrix.toLin' (Matrix.diagonal g) := by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp [hDG, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rw [ContinuousLinearMap.det, this, LinearMap.det_toLin', Matrix.det_diagonal]
  have key := congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => L.det ^ 2) (h1.unique h2)
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    mul_pow] at key
  change transitionDet φ ψ (mk p) ^ 2 * (fderiv ℂ V w).det ^ 2 =
    (fderiv ℂ V w').det ^ 2 * DG.det ^ 2 at key
  rw [det_sq_fderiv_coefficients hwi, det_sq_fderiv_coefficients hwi', hdetDG] at key
  have hP := prod_sub_eq_sign_mul_vandermonde_sq w
  have hP' := prod_sub_eq_sign_mul_vandermonde_sq w'
  have hslope : ∏ i, ∏ j ∈ Finset.univ.erase i, (w' i - w' j) =
      offDiagProd (chartSlope φ ψ) (mk p) * ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j) := by
    rw [offDiagProd_mk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [chartSlope_comm]
    exact sub_eq_chartSlope_mul (hps j).1 (hps i).1
  rw [hP, hP', mul_left_comm] at hslope
  have hσ : (∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by norm_num)
  rw [mul_left_cancel₀ hσ hslope] at key
  apply mul_right_cancel₀ (pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.2 hwi))
  rw [key, pairProd_self, pointsProd_mk]
  simp only [chartSlope_self]
  rw [← hg]
  ring

omit [Nonempty S] in
/-- The squared Jacobian of the change of coordinates of the symmetric product at an unordered
tuple of points of both charts is the product of the slopes over all pairs of its points times
that of the derivatives at its points. -/
theorem det_sq_transition (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {A : SymmetricProductSpace S d}
    (hA : ∀ x ∈ points A, x ∈ φ.source ∩ ψ.source) :
    transitionDet φ ψ A ^ 2 =
      pairProd (chartSlope φ ψ) A A * pointsProd (fun a => chartSlope φ ψ a a) A := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  set U := φ.source ∩ ψ.source with hUdef
  have hU : IsOpen U := φ.open_source.inter ψ.open_source
  have hopen : IsOpen {q : Fin d → S | ∀ k, q k ∈ U} := by
    rw [← preimage_mk_setOf_forall_mem]
    exact (isOpen_setOf_forall_mem hU).preimage mk.continuous
  have hmaps : MapsTo (mk : (Fin d → S) → SymmetricProductSpace S d) {q | ∀ k, q k ∈ U}
      {A | ∀ x ∈ points A, x ∈ U} := fun q hq x hx => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact hq k
  have hc1 : ContinuousOn (fun q : Fin d → S => transitionDet φ ψ (mk q) ^ 2)
      {q | ∀ k, q k ∈ U} := by
    refine (ContinuousOn.pow ?_ 2)
    have hset := isOpen_setOf_roots_subset (d := d) (φ.symm ≫ₕ ψ).open_source
    have h1 := (contDiffOn_coefficients_ofCoefficients hφ hψ (d := d)).continuousOn_fderiv_of_isOpen
      hset (by simp)
    have h2 : ContinuousOn (fun A : SymmetricProductSpace S d => coefficients φ A)
        {A | ∀ x ∈ points A, x ∈ U} :=
      (continuousOn_coefficients φ.open_source φ.continuousOn).mono fun A hA x hx => (hA x hx).1
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (h1.comp (h2.comp mk.continuous.continuousOn hmaps)
        fun q hq => roots_coefficients_mem (hmaps hq))
  have hs := continuousOn_chartSlope hφ hψ
  have hc2 : ContinuousOn (fun q : Fin d → S => pairProd (chartSlope φ ψ) (mk q) (mk q) *
      pointsProd (fun a => chartSlope φ ψ a a) (mk q)) {q | ∀ k, q k ∈ U} :=
    ((continuousOn_pairProd hU hU hs).comp
      (mk.continuous.prodMk mk.continuous).continuousOn fun q hq => ⟨hmaps hq, hmaps hq⟩).mul
    ((continuousOn_pointsProd hU (hs.comp (continuous_id.prodMk continuous_id).continuousOn
      fun a ha => ⟨ha, ha⟩)).comp mk.continuous.continuousOn hmaps)
  have heq : EqOn (fun q : Fin d → S => transitionDet φ ψ (mk q) ^ 2)
      (fun q => pairProd (chartSlope φ ψ) (mk q) (mk q) *
        pointsProd (fun a => chartSlope φ ψ a a) (mk q))
      ({q | ∀ k, q k ∈ U} ∩ {q | Function.Injective q}) :=
    fun q hq => det_sq_transition_mk hφ hψ hq.2 hq.1
  exact heq.of_subset_closure hc1 hc2 Set.inter_subset_left
    (dense_injective.open_subset_closure_inter hopen) fun k => hA _ (mem_points_mk.2 ⟨k, rfl⟩)

/-- The points of two unordered tuples lie in the domain of one chart. -/
theorem exists_chart_two {e : ℕ} (A : SymmetricProductSpace S d)
    (B : SymmetricProductSpace S e) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      (∀ x ∈ points A, x ∈ φ.source) ∧ ∀ x ∈ points B, x ∈ φ.source := by
  obtain ⟨φ, hφ, h⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := S) (F := {x | x ∈ points A + points B}) (Multiset.finite_toSet _)
  exact ⟨φ, hφ, fun x hx => h (Multiset.mem_add.2 (Or.inl hx)),
    fun x hx => h (Multiset.mem_add.2 (Or.inr hx))⟩

end Transition

end IND

end FloerAnalysis
