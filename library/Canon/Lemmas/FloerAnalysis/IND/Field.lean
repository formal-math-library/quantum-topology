/-
A vector field on a surface that crosses two families of closed curves to prescribed sides.
-/
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Topology.PartitionOfUnity

/-!
# Vector fields transverse to two families of curves

A vector field on a Riemann surface is given by its component in the preferred chart at every
point.  For two families of embedded closed curves that cross wherever they meet, and for a
choice of a side of every curve, there is a continuous field that points to the chosen side along
every curve: near every point a constant field in a chart does it, and the conditions are kept by
positive combinations.

## Main results

* `FloerAnalysis.TransverseField.component`: the component of a field in a chart.
* `FloerAnalysis.TransverseField.im_component`: the side to which a field points does not depend
  on the chart.
* `FloerAnalysis.TransverseField.exists_transverse`: existence of a field with prescribed sides.
-/

noncomputable section

namespace FloerAnalysis

namespace TransverseField

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The component in the chart `φ` of the field with component `V p` in the chart at `p`. -/
def component (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (p : S) : ℂ :=
  deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) * V p

/-- The components of the field in all charts are continuous. -/
def IsContinuousField (V : S → ℂ) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (component V φ) φ.source

/-- Along every curve `c k` the field points to the side given by the sign of `s k`, to the left
for a positive sign. -/
def PointsTo (c : Fin d → Circle → S) (s : Fin d → ℝ) (V : S → ℂ) : Prop :=
  ∀ k t, 0 < s k * (conj (velocity (c k) t) * V (c k t)).im

variable {V V' : S → ℂ}

/-- In the chart at its point the component of a field is its value. -/
theorem component_chartAt (V : S → ℂ) (p : S) : component V (chartAt ℂ p) p = V p := by
  rw [component, ChartChange.deriv_self (mem_chart_source ℂ p), one_mul]

/-- Components add. -/
theorem component_add (V V' : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (p : S) :
    component (V + V') φ p = component V φ p + component V' φ p := by
  simp [component, mul_add]

/-- The component of the opposite field is opposite. -/
theorem component_neg (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (p : S) :
    component (-V) φ p = -component V φ p := by
  simp [component]

/-- The opposite field is continuous. -/
theorem IsContinuousField.neg (hV : IsContinuousField V) : IsContinuousField (-V) :=
  fun φ hφ => ((hV φ hφ).neg).congr fun p _ => component_neg V φ p

/-- The opposite field points to the opposite sides. -/
theorem PointsTo.neg {c : Fin d → Circle → S} {s : Fin d → ℝ} (h : PointsTo c s V) :
    PointsTo c (-s) (-V) := fun k t => by
  have := h k t
  simp only [Pi.neg_apply, mul_neg, Complex.neg_im, neg_mul, neg_neg]
  exact this

/-- A field that points to a side of every curve does not vanish on the curves. -/
theorem PointsTo.ne_zero {c : Fin d → Circle → S} {s : Fin d → ℝ} (h : PointsTo c s V) (k : Fin d)
    (t : Circle) : V (c k t) ≠ 0 := fun e => by
  have := h k t
  simp [e] at this

variable [RiemannSurface S]

/-- Components in two charts differ by the derivative of the change of charts. -/
theorem component_change {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (V : S → ℂ) {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    component V ψ p = deriv (ψ ∘ φ.symm) (φ p) * component V φ p := by
  rw [component, component, ← mul_assoc,
    ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p) hφ hψ (mem_chart_source ℂ p)
      hpφ hpψ]

/-- The velocity of a curve in another chart is its velocity times the derivative of the change
of charts. -/
theorem coordVelocity_eq {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {x : S} {t : Circle}
    (hx : c t ∈ (chartAt ℂ x).source) :
    coordVelocity c x t = component (fun _ => velocity c t) (chartAt ℂ x) (c t) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have h1 := hasDerivAt_coordVelocity hc hx
  have h2 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (c (Circle.exp θ)))
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ _) hx).hasDerivAt.comp θ
    (hasDerivAt_velocity hc θ)
  refine (h1.congr_of_eventuallyEq ?_).unique h2
  filter_upwards [(hc.continuous.continuousAt).preimage_mem_nhds
    ((chartAt ℂ (c (Circle.exp θ))).open_source.mem_nhds (mem_chart_source ℂ _))] with s hs
  simp [(chartAt ℂ (c (Circle.exp θ))).left_inv hs]

/-- The side to which a field points may be read in any chart. -/
theorem im_component {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {x : S} {t : Circle}
    (hx : c t ∈ (chartAt ℂ x).source) (V : S → ℂ) :
    (conj (coordVelocity c x t) * component V (chartAt ℂ x) (c t)).im =
      Complex.normSq (deriv (chartAt ℂ x ∘ (chartAt ℂ (c t)).symm) (chartAt ℂ (c t) (c t))) *
        (conj (velocity c t) * V (c t)).im := by
  rw [coordVelocity_eq hc hx, component, component, map_mul, mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]

omit [RiemannSurface S] in
/-- A constant complex number points to prescribed sides at one point. -/
theorem exists_constant {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {sa sb : Fin d → ℝ} (hsa : ∀ k, sa k ≠ 0) (hsb : ∀ k, sb k ≠ 0) (p : S) :
    ∃ C : ℂ, (∀ k t, a k t = p → 0 < sa k * (conj (velocity (a k) t) * C).im) ∧
      ∀ k t, b k t = p → 0 < sb k * (conj (velocity (b k) t) * C).im := by
  have uniq : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {k l : Fin d} {t u : Circle},
      c k t = p → c l u = p → k = l ∧ t = u := by
    intro c hc k l t u h h'
    have hkl : k = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hc.disjoint hne) ⟨t, h⟩ ⟨u, h'⟩
    subst hkl
    exact ⟨rfl, hc.injective k (h.trans h'.symm)⟩
  have hsq : ∀ {x : ℝ}, x ≠ 0 → 0 < x * x := fun hx => mul_self_pos.2 hx
  by_cases hA : ∃ k t, a k t = p
  · obtain ⟨k, t, hkt⟩ := hA
    by_cases hB : ∃ l u, b l u = p
    · obtain ⟨l, u, hlu⟩ := hB
      set va := velocity (a k) t
      set vb := velocity (b l) u
      set K := (conj va * vb).im with hK
      have hK0 : K ≠ 0 := hab k l t u (hkt.trans hlu.symm)
      refine ⟨((-sb l * K : ℝ) : ℂ) * va + ((sa k * K : ℝ) : ℂ) * vb, fun k' t' h => ?_,
        fun l' u' h => ?_⟩
      · obtain ⟨rfl, rfl⟩ := uniq ha h hkt
        have : (conj va * (((-sb l * K : ℝ) : ℂ) * va + ((sa k' * K : ℝ) : ℂ) * vb)).im =
            sa k' * K * K := by
          simp [hK, Complex.mul_im, Complex.mul_re]
          ring
        rw [this]
        have := mul_pos (hsq (hsa k')) (hsq hK0)
        linarith
      · obtain ⟨rfl, rfl⟩ := uniq hb h hlu
        have : (conj vb * (((-sb l' * K : ℝ) : ℂ) * va + ((sa k * K : ℝ) : ℂ) * vb)).im =
            sb l' * K * K := by
          simp [hK, Complex.mul_im, Complex.mul_re]
          ring
        rw [this]
        have := mul_pos (hsq (hsb l')) (hsq hK0)
        linarith
    · refine ⟨(sa k : ℂ) * (Complex.I * velocity (a k) t), fun k' t' h => ?_,
        fun l u h => (hB ⟨l, u, h⟩).elim⟩
      obtain ⟨rfl, rfl⟩ := uniq ha h hkt
      rw [mul_left_comm, Complex.im_ofReal_mul, mul_left_comm (conj _) Complex.I,
        ← Complex.normSq_eq_conj_mul_self]
      have := mul_pos (hsq (hsa k')) (Complex.normSq_pos.2 (ha.velocity_ne_zero k' t'))
      simp only [Complex.I_mul_im, Complex.ofReal_re]
      linarith
  · by_cases hB : ∃ l u, b l u = p
    · obtain ⟨l, u, hlu⟩ := hB
      refine ⟨(sb l : ℂ) * (Complex.I * velocity (b l) u), fun k t h => (hA ⟨k, t, h⟩).elim,
        fun l' u' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := uniq hb h hlu
      rw [mul_left_comm, Complex.im_ofReal_mul, mul_left_comm (conj _) Complex.I,
        ← Complex.normSq_eq_conj_mul_self]
      have := mul_pos (hsq (hsb l')) (Complex.normSq_pos.2 (hb.velocity_ne_zero l' u'))
      simp only [Complex.I_mul_im, Complex.ofReal_re]
      linarith
    · exact ⟨0, fun k t h => (hA ⟨k, t, h⟩).elim, fun l u h => (hB ⟨l, u, h⟩).elim⟩

/-- Near every point a constant field of the chart there points to prescribed sides. -/
theorem exists_local {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {sa sb : Fin d → ℝ} (hsa : ∀ k, sa k ≠ 0)
    (hsb : ∀ k, sb k ≠ 0) (x : S) :
    ∃ (C : ℂ) (U : Set S), IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt ℂ x).source ∧
      (∀ k t, a k t ∈ U → 0 < sa k * (conj (coordVelocity (a k) x t) * C).im) ∧
      ∀ k t, b k t ∈ U → 0 < sb k * (conj (coordVelocity (b k) x t) * C).im := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨C, hCa, hCb⟩ := exists_constant ha hb hab hsa hsb x
  obtain ⟨K, hK, hxK, hKs⟩ :=
    exists_compact_subset (chartAt ℂ x).open_source (mem_chart_source ℂ x)
  -- the parameters where the condition fails form a compact set whose image misses the point
  have bad : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {s : Fin d → ℝ},
      (∀ k t, c k t = x → 0 < s k * (conj (velocity (c k) t) * C).im) →
      ∃ B : Set S, IsClosed B ∧ x ∉ B ∧
        ∀ k t, c k t ∈ K → c k t ∉ B → 0 < s k * (conj (coordVelocity (c k) x t) * C).im := by
    intro c hc s hs
    set f : Fin d → Circle → ℝ := fun k t => s k * (conj (coordVelocity (c k) x t) * C).im
      with hf
    set T : Fin d → Set Circle := fun k => (c k ⁻¹' K) ∩ (f k ⁻¹' Iic 0) with hT
    have hTc : ∀ k, IsClosed (T k) := fun k => by
      refine ContinuousOn.preimage_isClosed_of_isClosed (fun t ht => ?_)
        (hK.isClosed.preimage (hc.continuous k)) isClosed_Iic
      exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
        ((Complex.continuous_conj.continuousAt.comp
          (continuousAt_coordVelocity (hc.contMDiff k) (hKs ht))).mul continuousAt_const))
        ).continuousWithinAt
    refine ⟨⋃ k, c k '' T k, isClosed_iUnion_of_finite fun k =>
      ((hTc k).isCompact.image (hc.continuous k)).isClosed, ?_, fun k t htK htB => ?_⟩
    · simp only [mem_iUnion, mem_image, not_exists, not_and]
      intro k t ht h
      have h0 : f k t ≤ 0 := ht.2
      have h1 : coordVelocity (c k) x t = velocity (c k) t := by
        rw [coordVelocity_eq (hc.contMDiff k) (h ▸ mem_chart_source ℂ x)]
        subst h
        exact component_chartAt (fun _ => velocity (c k) t) _
      rw [hf] at h0
      simp only [h1] at h0
      exact absurd h0 (not_le.2 (hs k t h))
    · by_contra hle
      exact htB (mem_iUnion.2 ⟨k, t, ⟨htK, not_lt.1 hle⟩, rfl⟩)
  obtain ⟨A, hA, hxA, hAc⟩ := bad ha hCa
  obtain ⟨B, hB, hxB, hBc⟩ := bad hb hCb
  refine ⟨C, interior K ∩ (Aᶜ ∩ Bᶜ), isOpen_interior.inter (hA.isOpen_compl.inter hB.isOpen_compl),
    ⟨hxK, hxA, hxB⟩, (inter_subset_left.trans interior_subset).trans hKs,
    fun k t ht => hAc k t (interior_subset ht.1) ht.2.1,
    fun k t ht => hBc k t (interior_subset ht.1) ht.2.2⟩

open Classical in
/-- The field that has the component `g` in the chart `φ` and vanishes off its domain. -/
def localField (φ : OpenPartialHomeomorph S ℂ) (g : S → ℂ) (p : S) : ℂ :=
  if p ∈ φ.source then deriv (chartAt ℂ p ∘ φ.symm) (φ p) * g p else 0

/-- The field of a component with support in the domain of its chart is continuous. -/
theorem isContinuousField_localField {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {g : S → ℂ} (hg : ContinuousOn g φ.source)
    (hsupp : tsupport g ⊆ φ.source) : IsContinuousField (localField φ g) := by
  intro ψ hψ p hp
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hpφ : p ∈ φ.source
  · have hW := (φ.open_source.inter ψ.open_source).mem_nhds ⟨hpφ, hp⟩
    refine ((((ChartChange.continuousOn_deriv hφ hψ).continuousAt hW).mul
      (hg.continuousAt (φ.open_source.mem_nhds hpφ)))).congr ?_
    filter_upwards [hW] with q hq
    rw [component, localField, if_pos hq.1, ← mul_assoc,
      ChartChange.deriv_mul_deriv hφ (IsManifold.chart_mem_maximalAtlas q) hψ hq.1
        (mem_chart_source ℂ q) hq.2]
    rfl
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℂ))) ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h => hpφ (hsupp h)] with q hq
    have hq0 : g q = 0 := image_eq_zero_of_notMem_tsupport hq
    simp [component, localField, hq0]

omit [RiemannSurface S] in
/-- A sum of continuous fields is continuous. -/
theorem IsContinuousField.sum {ι : Type*} (s : Finset ι) {W : ι → S → ℂ}
    (h : ∀ i ∈ s, IsContinuousField (W i)) : IsContinuousField fun p => ∑ i ∈ s, W i p := by
  intro φ hφ
  refine (continuousOn_finsetSum s fun i hi => h i hi φ hφ).congr fun p _ => ?_
  simp [component, Finset.mul_sum]

/-- If near every point a constant field of the chart there points to the chosen sides of finitely
many families, a continuous field with compact support does so everywhere. -/
theorem exists_transverse_of_local {ι : Type*} [Finite ι] {e : ι → Fin d → Circle → S}
    (he : ∀ i, IsCurveFamily (e i)) {s : ι → Fin d → ℝ}
    (h : ∀ x : S, ∃ (C : ℂ) (U : Set S), IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt ℂ x).source ∧
      ∀ i k t, e i k t ∈ U → 0 < s i k * (conj (coordVelocity (e i k) x t) * C).im) :
    ∃ V : S → ℂ, IsContinuousField V ∧ HasCompactSupport V ∧ ∀ i, PointsTo (e i) (s i) V := by
  choose C U hU hxU hUs hUe using h
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set K : Set S := ⋃ i, ⋃ k, range (e i k) with hK
  have hKc : IsCompact K :=
    isCompact_iUnion fun i => isCompact_iUnion fun k => isCompact_range ((he i).continuous k)
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨ρ, hρ, hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hKc
    (fun i : t => U i) (fun i => hU i) (locallyFinite_of_finite _) fun x hx => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  set W : t → S → ℂ := fun i => localField (chartAt ℂ (i : S)) fun p => (ρ i p : ℂ) * C i
    with hW
  refine ⟨fun p => ∑ i, W i p, IsContinuousField.sum _ fun i _ => ?_, ?_, fun i₀ => ?_⟩
  · refine isContinuousField_localField (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (ρ i).continuous).mul continuous_const).continuousOn
    · refine (closure_mono fun p hp => ?_).trans ((hρ i).trans (hUs i))
      simp only [Function.mem_support] at hp ⊢
      exact fun h => hp (by simp [h])
  · refine HasCompactSupport.intro (isCompact_iUnion fun i : t => hρc i) fun p hp => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : ρ i p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (mem_iUnion.2 ⟨i, h⟩)
    simp [hW, localField, hi]
  -- at a point of a curve every piece points to the chosen side, and one of them is not zero
  suffices key : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {s : Fin d → ℝ},
      (∀ x k t, c k t ∈ U x → 0 < s k * (conj (coordVelocity (c k) x t) * C x).im) →
      (∀ k t, c k t ∈ K) → PointsTo c s fun p => ∑ i, W i p from
    key (he i₀) (fun x => hUe x i₀) fun k t =>
      mem_iUnion.2 ⟨i₀, mem_iUnion.2 ⟨k, t, rfl⟩⟩
  intro c hc s hs hmem k t'
  set p := c k t'
  rw [Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  have hpos : ∀ i : t, ρ i p ≠ 0 → 0 < s k * (conj (velocity (c k) t') * W i p).im := by
    intro i hi
    have hpU : p ∈ U i := hρ i (subset_tsupport _ hi)
    have hps := hUs i hpU
    have hval : component (W i) (chartAt ℂ (i : S)) p = (ρ i p : ℂ) * C i := by
      rw [component, hW]
      simp only [localField, if_pos hps]
      rw [← mul_assoc, ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas _) hps
        (mem_chart_source ℂ p) hps, ChartChange.deriv_self hps, one_mul]
    have h := im_component (hc.contMDiff k) hps (W i)
    rw [hval, mul_left_comm (conj _) (ρ i p : ℂ), Complex.im_ofReal_mul] at h
    have hn : 0 < Complex.normSq (deriv (chartAt ℂ (i : S) ∘ (chartAt ℂ p).symm)
        (chartAt ℂ p p)) :=
      Complex.normSq_pos.2 (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p)
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ p) hps)
    have h' : s k * (conj (velocity (c k) t') * W i p).im =
        ρ i p * (s k * (conj (coordVelocity (c k) (i : S) t') * C i).im) /
          Complex.normSq (deriv (chartAt ℂ (i : S) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) := by
      rw [eq_div_iff hn.ne', mul_left_comm (ρ i p), h]
      ring
    rw [h']
    exact div_pos (mul_pos (lt_of_le_of_ne (ρ.nonneg i p) (Ne.symm hi))
      (hs _ k t' hpU)) hn
  have hzero : ∀ i : t, ρ i p = 0 → W i p = 0 := fun i hi => by simp [hW, localField, hi]
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · by_cases hi : ρ i p = 0
    · simp [hzero i hi]
    · exact (hpos i hi).le
  · obtain ⟨i, hi⟩ := ρ.exists_pos (hmem k t')
    exact ⟨i, Finset.mem_univ i, hpos i hi.ne'⟩

/-- For crossing families and any choice of sides there is a continuous field with compact
support that points to these sides along all the curves. -/
theorem exists_transverse_hasCompactSupport {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {sa sb : Fin d → ℝ} (hsa : ∀ k, sa k ≠ 0)
    (hsb : ∀ k, sb k ≠ 0) :
    ∃ V : S → ℂ, IsContinuousField V ∧ HasCompactSupport V ∧ PointsTo a sa V ∧ PointsTo b sb V := by
  obtain ⟨V, hV, hVc, hP⟩ := exists_transverse_of_local (e := ![a, b]) (s := ![sa, sb])
    (Fin.forall_fin_two.2 ⟨ha, hb⟩) fun x => by
      obtain ⟨C, U, hU, hx, hs, hA, hB⟩ := exists_local ha hb hab hsa hsb x
      exact ⟨C, U, hU, hx, hs, Fin.forall_fin_two.2 ⟨hA, hB⟩⟩
  exact ⟨V, hV, hVc, hP 0, hP 1⟩

/-- For crossing families and any choice of sides there is a continuous field that points to
these sides along all the curves. -/
theorem exists_transverse {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {sa sb : Fin d → ℝ} (hsa : ∀ k, sa k ≠ 0)
    (hsb : ∀ k, sb k ≠ 0) :
    ∃ V : S → ℂ, IsContinuousField V ∧ PointsTo a sa V ∧ PointsTo b sb V :=
  (exists_transverse_hasCompactSupport ha hb hab hsa hsb).imp fun _ h => ⟨h.1, h.2.2⟩

end TransverseField

end FloerAnalysis
