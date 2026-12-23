import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Torus

/-!
# Further circles on the torus

With the loops of the diagram of the solid torus three other circles are drawn: a small one, which
bounds a disc; a parallel of the core, which bounds no disc in the solid torus; and one that
touches a loop without crossing it.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- The middle of the square. -/
def middle : ℂ := ⟨1 / 2, 1 / 2⟩

/-- A small circle in the square of the torus. -/
def smallCircle (_ : Fin (0 + 1)) (u : Circle) : Space :=
  torusMap (middle + (1 / 4 : ℝ) * (u : ℂ))

/-- A parallel of the core of the solid torus. -/
def longitude (_ : Fin (0 + 1)) (u : Circle) : Space :=
  polar ⟨1, zero_le_one, one_le_two⟩ (-1) u

/-- The height of the tangent circle. -/
def wave (x : ℝ) : ℝ := (1 + Real.cos (2 * Real.pi * x)) / 4

theorem continuous_wave : Continuous wave := by
  unfold wave
  fun_prop

/-- A parallel of the second loop, bent until it touches this loop at one point. -/
def tangentCircle (_ : Fin (0 + 1)) (u : Circle) : Space :=
  polar ⟨1, zero_le_one, one_le_two⟩ u
    (Circle.exp (2 * Real.pi * ((1 + (u : ℂ).re) / 4)) * u⁻¹)

/-- A compact simple closed curve off the chart: how the circles are drawn. -/
theorem isEmbedding_of_injective {f : Circle → Space} (hf : Continuous f)
    (hi : Function.Injective f) : IsEmbedding f :=
  (hf.isClosedEmbedding hi).isEmbedding

/-! ### The small circle -/

/-- The coordinates of the points in the small disc. -/
theorem small_coord {z : ℂ} (hz : z ∈ Metric.closedBall middle (1 / 4)) :
    (1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4) ∧ 1 / 4 ≤ z.im ∧ z.im ≤ 3 / 4 := by
  have hz' : ‖z - middle‖ ≤ 1 / 4 := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz')
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz')
  simp only [Complex.sub_re, Complex.sub_im, middle] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem small_mem (u : Circle) :
    middle + (1 / 4 : ℝ) * (u : ℂ) ∈ Metric.closedBall middle (1 / 4) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe]
  norm_num

/-- The small circle is embedded in the surface, off the chart at the crossing of the loops, and
misses the loops. -/
theorem smallCircle_spec (j : Fin (0 + 1)) : (IsEmbedding (smallCircle j) ∧
    range (smallCircle j) ⊆ surface \ (↑) '' (chart 0).source) ∧
    Disjoint solidA (range (smallCircle j)) := by
  refine ⟨⟨isEmbedding_of_injective (continuous_torusMap.comp (by fun_prop)) fun u v h => ?_, ?_⟩,
    disjoint_right.2 ?_⟩
  · have hu := small_coord (small_mem u)
    have hv := small_coord (small_mem v)
    have h' := eq_of_torusMap (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (Subtype.ext h)
    exact Circle.ext (by simpa using h')
  · rintro _ ⟨u, rfl⟩
    refine ⟨(torusMap _).2, ?_⟩
    rintro ⟨x, hx, e⟩
    obtain rfl : x = torusMap (middle + (1 / 4 : ℝ) * (u : ℂ)) := Subtype.ext e
    obtain ⟨i, k, h1, -⟩ := exists_int_of_mem_source hx
    obtain ⟨hu, -⟩ := small_coord (small_mem u)
    rw [abs_lt] at h1
    have a : (0 : ℝ) < i ∧ (i : ℝ) < 1 := ⟨by linarith, by linarith⟩
    norm_cast at a
    omega
  · rintro _ ⟨u, rfl⟩ h
    obtain ⟨hx, hy⟩ := small_coord (small_mem u)
    rcases (mem_solidA _).1 h with h | h <;>
      exact not_int_of_between 0 (by rw [Int.cast_zero]; linarith)
        (by rw [Int.cast_zero]; linarith) h

theorem middle_mem :
    (torusMap middle : Space) ∈ surface \ (solidA ∪ ⋃ j, range (smallCircle j)) := by
  refine ⟨(torusMap middle).2, ?_⟩
  rintro (h | h)
  · rcases (mem_solidA middle).1 h with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
      exact not_int_of_between 0 (by norm_num [middle]) (by norm_num [middle]) ⟨n, hn⟩
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    have h1 := small_coord (small_mem u)
    have h2 := eq_of_torusMap (v := middle + (1 / 4 : ℝ) * (u : ℂ)) (w := middle)
      (abs_lt.2 ⟨by simp only [middle] at h1 ⊢; linarith, by simp only [middle] at h1 ⊢; linarith⟩)
      (abs_lt.2 ⟨by simp only [middle] at h1 ⊢; linarith, by simp only [middle] at h1 ⊢; linarith⟩)
      (Subtype.ext hu)
    simp at h2

/-- A connected set off the small circle that contains the middle stays inside the circle. -/
theorem subset_of_middle_mem {T : Set Space} (hT : IsPreconnected T)
    (h : T ⊆ surface \ ⋃ j, range (smallCircle j)) (hm : (torusMap middle : Space) ∈ T) :
    T ⊆ (fun z => (torusMap z : Space)) '' Metric.ball middle (1 / 4) := by
  let I : Set Space := (fun z => (torusMap z : Space)) '' Metric.ball middle (1 / 4)
  let K : Set Space := (fun z => (torusMap z : Space)) '' Metric.closedBall middle (1 / 4)
  have hK : IsClosed K := ((isCompact_closedBall middle _).image continuous_torusMap).isClosed
  have hcirc : ∀ z, z ∈ Metric.closedBall middle (1 / 4) → z ∉ Metric.ball middle (1 / 4) →
      (torusMap z : Space) ∈ ⋃ j, range (smallCircle j) := fun z hz hz' => by
    have hd : ‖z - middle‖ = 1 / 4 := by
      rw [← dist_eq_norm]
      exact le_antisymm (Metric.mem_closedBall.1 hz) (not_lt.1 hz')
    refine mem_iUnion.2 ⟨0, ⟨4 * (z - middle), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_mul, hd]; norm_num
    · simp only [smallCircle]
      congr 2
      simp
  have hO : IsOpen (Subtype.val ⁻¹' I : Set surface) := by
    have : (Subtype.val ⁻¹' I : Set surface) = torusMap '' Metric.ball middle (1 / 4) := by
      ext p; simp [I, Subtype.ext_iff]
    rw [this]
    exact isOpenMap_torusMap _ Metric.isOpen_ball
  obtain ⟨V, hV, hVI⟩ := isOpen_induced_iff.1 hO
  have hmemV : ∀ p ∈ surface, p ∈ V ↔ p ∈ I := fun p hp => Set.ext_iff.1 hVI ⟨p, hp⟩
  have hcov : T ⊆ V ∪ Kᶜ := fun p hp => by
    by_cases hpK : p ∈ K
    · obtain ⟨z, hz, rfl⟩ := hpK
      refine Or.inl ((hmemV _ (torusMap z).2).2 ⟨z, ?_, rfl⟩)
      by_contra hz'
      exact (h hp).2 (hcirc z hz hz')
    · exact Or.inr hpK
  intro y hy
  by_contra hyI
  obtain ⟨p, hp, hpV, hpK⟩ := hT V Kᶜ hV hK.isOpen_compl hcov
    ⟨torusMap middle, hm,
      (hmemV _ (torusMap middle).2).2 ⟨middle, Metric.mem_ball_self (by norm_num), rfl⟩⟩
    ⟨y, hy, (hcov hy).resolve_left fun hv => hyI ((hmemV y (h hy).1).1 hv)⟩
  exact hpK (image_mono Metric.ball_subset_closedBall ((hmemV p (h hp).1).1 hpV))

/-! ### Circles that do not separate -/

/-- The complement of a circle over the lines of integral height is connected. -/
theorem isConnected_sdiff_of_height {T : Set Space} (k : ℝ × ℝ → ℂ) (hk : Continuous k)
    (hT : ∀ q, (torusMap (k q) : Space) ∈ T ↔ ∃ n : ℤ, q.2 = n)
    (hs : ∀ w, ∃ q, torusMap (k q) = torusMap w)
    (hp : ∀ x s (n : ℤ), torusMap (k (x, s + n)) = torusMap (k (x, s))) :
    IsConnected (surface \ T) := by
  have e : surface \ T = (fun q => (torusMap (k q) : Space)) '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨hpS, hpT⟩
      obtain ⟨w, hw, -⟩ := exists_torusMap ⟨p, hpS⟩
      obtain ⟨⟨x, s⟩, hq⟩ := hs w
      have e1 : torusMap (k (x, Int.fract s)) = ⟨p, hpS⟩ := by
        rw [← hw, ← hq, Int.fract, sub_eq_add_neg]
        exact_mod_cast hp x s (-⌊s⌋)
      refine ⟨(x, Int.fract s), ⟨trivial, (Int.fract_nonneg s).lt_of_ne fun h => hpT ?_,
        Int.fract_lt_one s⟩, congrArg Subtype.val e1⟩
      rw [show p = (torusMap (k (x, Int.fract s)) : Space) from (congrArg Subtype.val e1).symm, hT]
      exact ⟨0, by simp [← h]⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      refine ⟨(torusMap _).2, fun h => not_int_of_between 0 ?_ ?_ ((hT q).1 h)⟩
      · simpa using hq.1
      · simpa using hq.2
  rw [e]
  have h : IsConnected ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    isConnected_univ.prod (isConnected_Ioo one_pos)
  exact h.image _ (continuous_torusMap.comp hk).continuousOn

theorem mem_longitude (w : ℂ) :
    (torusMap w : Space) ∈ ⋃ j, range (longitude j) ↔ ∃ n : ℤ, w.re - 1 / 2 = n := by
  have hpi : (-1 : Circle) = Circle.exp Real.pi :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  simp only [mem_iUnion, mem_range, longitude, torusMap,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and, hpi]
  constructor
  · rintro ⟨-, u, h, -⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨n, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨n, hn⟩
    refine ⟨0, _, (Circle.exp_eq_exp.2 ⟨n, ?_⟩).symm, rfl⟩
    linear_combination (2 * Real.pi) * hn

theorem mem_tangentCircle (w : ℂ) :
    (torusMap w : Space) ∈ ⋃ j, range (tangentCircle j) ↔ ∃ n : ℤ, w.im - wave w.re = n := by
  have h1 : ((Circle.exp (2 * Real.pi * w.re) : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * w.re) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  simp only [mem_iUnion, mem_range, tangentCircle, torusMap,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
  constructor
  · rintro ⟨-, u, rfl, h⟩
    rw [h1, ← Circle.exp_neg, ← Circle.exp_add] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨n, by unfold wave; nlinarith [Real.pi_pos]⟩
  · rintro ⟨n, hn⟩
    refine ⟨0, _, rfl, ?_⟩
    rw [h1, ← Circle.exp_neg, ← Circle.exp_add]
    refine (Circle.exp_eq_exp.2 ⟨n, ?_⟩).symm
    unfold wave at hn
    linear_combination (2 * Real.pi) * hn

/-- A circle off the chart at the crossing of the loops that does not separate the surface does
not separate it without the disc. -/
theorem isConnected_sdiff_circle {b : Fin (0 + 1) → Circle → Space} (hb : ∀ j, IsEmbedding (b j) ∧
    range (b j) ⊆ surface \ (↑) '' (chart 0).source)
    (h : IsConnected (surface \ ⋃ j, range (b j))) :
    IsConnected ((surface \ halfDisc) \ ⋃ j, range (b j)) := by
  refine isConnected_sdiff_halfDisc rfl h (Or.inl ⟨isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hb j).1.continuous).isClosed, fun x hx hxb => ?_⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hxb
  exact ((hb j).2 hj).2 ⟨x, hx, rfl⟩

/-- The parallel of the core is embedded in the surface off the chart at the crossing of the
loops, and does not separate. -/
theorem longitude_spec : (∀ j, IsEmbedding (longitude j) ∧
    range (longitude j) ⊆ surface \ (↑) '' (chart 0).source) ∧
    IsConnected ((surface \ halfDisc) \ ⋃ j, range (longitude j)) := by
  have h1 : ∀ j, IsEmbedding (longitude j) ∧
      range (longitude j) ⊆ surface \ (↑) '' (chart 0).source := fun j => by
    refine ⟨isEmbedding_of_injective
      (continuous_polar continuous_const continuous_const continuous_id) fun u v h =>
        ((polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos).1 h).2.2, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hm : longitude j u ∈ surface := by simp [longitude, surface, collar, core, norm_polar]
    refine ⟨hm, ?_⟩
    rintro ⟨x, hx, e⟩
    obtain ⟨w, rfl, -⟩ := exists_torusMap x
    obtain ⟨n, hn⟩ := (mem_longitude w).1 (e.symm ▸ mem_iUnion.2 ⟨j, u, rfl⟩)
    obtain ⟨i, k, h1, -⟩ := exists_int_of_mem_source hx
    rw [abs_lt] at h1
    refine not_int_of_between (x := w.re - 1 / 2 - i) (-1) ?_ ?_ ⟨n - i, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · rw [hn]; push_cast; ring
  refine ⟨h1, isConnected_sdiff_circle h1 (isConnected_sdiff_of_height
    (fun q => ⟨1 / 2 + q.2, q.1⟩) ?_ (fun q => ?_) (fun w => ⟨(w.im, w.re - 1 / 2), ?_⟩)
      fun x s n => ?_)⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add continuous_snd).prodMk continuous_fst)
  · rw [mem_longitude]
    simp
  · simp
  · exact torusMap_eq_iff.2 ⟨n, 0, by simp; ring, by simp⟩

/-- The tangent circle is embedded in the surface off the chart at the crossing of the loops, and
does not separate. -/
theorem tangentCircle_spec : (∀ j, IsEmbedding (tangentCircle j) ∧
    range (tangentCircle j) ⊆ surface \ (↑) '' (chart 0).source) ∧
    IsConnected ((surface \ halfDisc) \ ⋃ j, range (tangentCircle j)) := by
  have h1 : ∀ j, IsEmbedding (tangentCircle j) ∧
      range (tangentCircle j) ⊆ surface \ (↑) '' (chart 0).source := fun j => by
    refine ⟨isEmbedding_of_injective
      (continuous_polar continuous_const continuous_id (by fun_prop)) fun u v h =>
        ((polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos).1 h).2.1, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hm : tangentCircle j u ∈ surface := by
      simp [tangentCircle, surface, collar, core, norm_polar]
    refine ⟨hm, ?_⟩
    rintro ⟨x, hx, e⟩
    obtain ⟨w, rfl, -⟩ := exists_torusMap x
    obtain ⟨n, hn⟩ := (mem_tangentCircle w).1 (e.symm ▸ mem_iUnion.2 ⟨j, u, rfl⟩)
    obtain ⟨i, k, h1, h2⟩ := exists_int_of_mem_source hx
    have hcos : 1 - (2 * Real.pi * (w.re - i)) ^ 2 / 2 ≤ Real.cos (2 * Real.pi * w.re) := by
      refine (Real.one_sub_sq_div_two_le_cos).trans_eq ?_
      rw [← Real.cos_sub_int_mul_two_pi (2 * Real.pi * w.re) i]
      congr 1
      ring
    have hsq : (2 * Real.pi * (w.re - i)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg (w.re - i)]
    have hc1 := Real.cos_le_one (2 * Real.pi * w.re)
    rw [abs_lt] at h2
    refine not_int_of_between (x := w.im - wave w.re - k) (-1) ?_ ?_ ⟨n - k, ?_⟩
    · unfold wave; push_cast; linarith
    · unfold wave; push_cast; linarith
    · rw [hn]; push_cast; ring
  refine ⟨h1, isConnected_sdiff_circle h1 (isConnected_sdiff_of_height
    (fun q => ⟨q.1, wave q.1 + q.2⟩) ?_ (fun q => ?_) (fun w => ⟨(w.re, w.im - wave w.re), ?_⟩)
      fun x s n => ?_)⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_wave.comp continuous_fst).add continuous_snd))
  · rw [mem_tangentCircle]
    simp
  · simp
  · exact torusMap_eq_iff.2 ⟨0, n, by simp, by simp; ring⟩

/-! ### How the circles meet the loops -/

/-- The parallel of the core crosses the loops transversely. -/
theorem longitude_transverse : ∀ y ∈ solidA ∩ ⋃ j, range (longitude j),
    ∃ c, Manifold3.IsCrossingChart surface solidA (⋃ j, range (longitude j)) y c := by
  rintro y ⟨hyA, hyB⟩
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at h'
  have hA : ∀ x : surface, (x : Space) ∈ solidA ↔
      (innerTorus x).1 = 1 ∨ (innerTorus x).1 * (innerTorus x).2 = 1 := fun x => by
    have h0 := innerPoint_mem_range_annulus (innerTorus x) 0
    have h1 := innerPoint_mem_range_annulus (innerTorus x) 1
    rw [innerPoint_innerTorus] at h0 h1
    simp only [if_true, one_ne_zero, if_false] at h0 h1
    rw [← h0, ← h1]
    simp [solidA, Fin.exists_fin_two, solidLoop]
  have hB : ∀ x : surface, (x : Space) ∈ ⋃ j, range (longitude j) ↔ (innerTorus x).1 = -1 :=
    fun x => by
      rw [← innerPoint_innerTorus x]
      simp only [mem_iUnion, mem_range, longitude, innerPoint,
        polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
      rw [show innerTorus x = innerTorus x from rfl]
      exact ⟨fun ⟨_, _, h, _⟩ => h.symm, fun h => ⟨0, _, h.symm, rfl⟩⟩
  have hy : y ∈ surface := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyB
    exact ((longitude_spec.1 j).2 hj).1
  have h1 := (hB ⟨y, hy⟩).1 hyB
  have h2 : (innerTorus ⟨y, hy⟩).1 * (innerTorus ⟨y, hy⟩).2 = 1 :=
    ((hA ⟨y, hy⟩).1 hyA).resolve_left (h1 ▸ hne)
  refine exists_chart (J := id) IsEmbedding.id (loopCoords.trans (Homeomorph.prodComm _ _))
    {q | q.1 ≠ 1} (isOpen_compl_singleton.preimage continuous_fst) (image_id _).symm
    (p := ⟨y, hy⟩) (a := -1) (b := 1) (Prod.ext h1 h2) hne (fun x hx => (hA x).trans ?_)
    fun x _ => hB x
  exact or_iff_right hx

/-- There is no crossing chart at the point where the tangent circle touches a loop. -/
theorem tangentCircle_touches : (torusMap ⟨1 / 2, 0⟩ : Space) ∈
    solidA ∩ ⋃ j, range (tangentCircle j) ∧
    ¬ ∃ c, Manifold3.IsCrossingChart surface solidA (⋃ j, range (tangentCircle j))
      (torusMap ⟨1 / 2, 0⟩) c := by
  refine ⟨⟨(mem_solidA _).2 (Or.inr ⟨0, by simp⟩), (mem_tangentCircle _).2 ⟨0, ?_⟩⟩, ?_⟩
  · simp [wave, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
  rintro ⟨c, ht, h0, hc⟩
  let U : Set ℂ := {w | |w.re - 1 / 2| < 1 / 4 ∧ |w.im| < 1 / 4}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun w : ℂ => |w.re - 1 / 2|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun w : ℂ => |w.im|) (by fun_prop) continuous_const)
  have hinj : ∀ v ∈ U, ∀ w ∈ U, torusMap v = torusMap w → v = w := fun v hv w hw h => by
    have a := abs_lt.1 hv.1
    have b := abs_lt.1 hv.2
    have c := abs_lt.1 hw.1
    have d := abs_lt.1 hw.2
    exact eq_of_torusMap (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) h
  have hUA : ∀ w ∈ U, (torusMap w : Space) ∈ solidA ↔ w.im = 0 := fun w hw => by
    have a := abs_lt.1 hw.1
    rw [mem_solidA, eq_zero_of_small (hw.2.trans (by norm_num)), or_iff_right]
    exact not_int_of_between 0 (by rw [Int.cast_zero]; linarith) (by rw [Int.cast_zero]; linarith)
  have hUB : ∀ w ∈ U, (torusMap w : Space) ∈ ⋃ j, range (tangentCircle j) → 0 ≤ w.im :=
    fun w hw h => by
      obtain ⟨n, hn⟩ := (mem_tangentCircle w).1 h
      have a := abs_lt.1 hw.2
      have h1 := Real.cos_le_one (2 * Real.pi * w.re)
      have h2 := Real.neg_one_le_cos (2 * Real.pi * w.re)
      unfold wave at hn
      have hn0 : n = 0 := by
        have b : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
        norm_cast at b
        omega
      rw [hn0, Int.cast_zero] at hn
      linarith
  let above : Set surface := torusMap '' (U ∩ {w | 0 < w.im})
  let below : Set surface := torusMap '' (U ∩ {w | w.im < 0})
  have habove : IsOpen above :=
    isOpenMap_torusMap _ (hU.inter (isOpen_lt continuous_const (by fun_prop)))
  have hbelow : IsOpen below :=
    isOpenMap_torusMap _ (hU.inter (isOpen_lt (by fun_prop) continuous_const))
  have hdisj : Disjoint above below := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩ ⟨w, ⟨hw, hw'⟩, h⟩
    rw [hinj w hw v hv h] at hw'
    exact lt_asymm (show 0 < v.im from hv') hw'
  have hcont : ContinuousOn c.symm (Metric.ball 0 1) := ht ▸ c.continuousOn_symm
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c.symm z ∈ torusMap '' U :=
    (hcont.continuousAt (Metric.ball_mem_nhds _ one_pos)).eventually_mem
      ((isOpenMap_torusMap _ hU).mem_nhds ⟨⟨1 / 2, 0⟩, by simp [U], Subtype.ext h0.symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hnear.and (Metric.ball_mem_nhds 0 one_pos))
  have hside : ∀ σ : ℝ, σ * σ = 1 →
      c.symm '' (Metric.ball 0 ε ∩ {z | 0 < σ * z.im}) ⊆ above := fun σ hσ => by
    have hconv : Convex ℝ (Metric.ball (0 : ℂ) ε ∩ {z | 0 < σ * z.im}) :=
      (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (σ • Complex.imLm))
    refine IsPreconnected.subset_left_of_subset_union habove hbelow hdisj ?_ ?_
      (hconv.isPreconnected.image _ (hcont.mono fun z hz => (hball z hz.1).2))
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      obtain ⟨⟨w, hw, hwz⟩, hz1⟩ := hball z hz
      have hw0 : w.im ≠ 0 := fun h => by
        have h' := (hc z hz1).1.1 (hwz ▸ (hUA w hw).2 h)
        simp [h'] at hz'
      rw [← hwz]
      exact (lt_or_gt_of_ne hw0).symm.imp (fun h => ⟨w, ⟨hw, h⟩, rfl⟩) fun h => ⟨w, ⟨hw, h⟩, rfl⟩
    · have hσ1 : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, hσ, one_pow]
      have hz : ((σ * (ε / 2) : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, hσ1, one_mul, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have hz' : 0 < σ * (((σ * (ε / 2) : ℝ) : ℂ) * Complex.I).im := by
        rw [Complex.mul_I_im, Complex.ofReal_re, ← mul_assoc, hσ, one_mul]
        exact half_pos hε
      refine ⟨_, ⟨_, ⟨hz, hz'⟩, rfl⟩, ?_⟩
      obtain ⟨⟨w, hw, hwz⟩, hz1⟩ := hball _ hz
      have hw0 : w.im ≠ 0 := fun h => by
        have h' := (hc _ hz1).1.1 (hwz ▸ (hUA w hw).2 h)
        rw [h', mul_zero] at hz'
        exact lt_irrefl _ hz'
      have hB := (hc _ hz1).2.2 (by rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero])
      rw [← hwz] at hB ⊢
      exact ⟨w, ⟨hw, (hUB w hw hB).lt_of_ne hw0.symm⟩, rfl⟩
  have hV : IsOpen (c.symm '' Metric.ball 0 ε) :=
    c.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun z hz => by
      rw [c.symm_source, ht]
      exact (hball z hz).2
  have hg : Continuous fun t : ℝ => torusMap ⟨1 / 2, -t⟩ :=
    (continuous_torusMap.subtype_mk fun w => (torusMap w).2).comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_neg))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), torusMap ⟨1 / 2, -t⟩ ∈ c.symm '' Metric.ball 0 ε :=
    (hg.continuousAt.eventually_mem (hV.mem_nhds ⟨0, Metric.mem_ball_self hε, Subtype.ext
      (h0.trans (by simp))⟩)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨z, hz, hzt⟩, t0, t1⟩ :=
    (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  have htU : (⟨1 / 2, -t⟩ : ℂ) ∈ U := by
    simp [U, abs_of_pos t0]
    linarith
  rcases eq_or_ne z.im 0 with h | h
  · have := (hUA _ htU).1 (hzt ▸ (hc z (hball z hz).2).1.2 h)
    simp at this
    exact t0.ne' this
  · obtain ⟨w, ⟨hw, hw'⟩, e⟩ : c.symm z ∈ above := by
      rcases lt_or_gt_of_ne h with h | h
      · exact hside (-1) (by norm_num) ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
      · exact hside 1 (by norm_num) ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
    rw [hinj w hw _ htU (e.trans hzt)] at hw'
    simp at hw'
    linarith

end

end BorderedFloer.BorderedDiagramTest
