import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Topology.PiecewiseLinear.Smoothing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The differential of a smooth triangulation on the star of a point

Munkres asks of a smooth triangulation `f : |K| → M` that it be smooth on each closed simplex and
that at each point `x` the differentials of these restrictions together be injective on the star
of `x`.  `SpaceTriangulation.IsSmooth` asks for injective differentials on single simplices only.
The two conditions agree, for manifolds with boundary and infinite complexes too: the inverse of
a smooth triangulation is locally Lipschitz in charts, so two points of the star whose
differentials agree have distance zero.

## Main definitions

* `Checks.WhiteheadTriangulation.IsImmersion`: the condition of Munkres.

## Main results

* `Checks.WhiteheadTriangulation.exists_norm_sub_le`: the inverse of a smooth triangulation is
  locally Lipschitz in charts.
* `Checks.WhiteheadTriangulation.isSmooth_iff_isImmersion`: the two conditions agree.
-/

open Set Filter Topology Geometry.SimplicialComplex
open scoped Manifold ContDiff

namespace Checks.WhiteheadTriangulation

/-- A curve in a normed space that is Lipschitz, with one constant, on each of finitely many closed
sets of parameters which cover `[0, 1]` is Lipschitz with this constant between its ends. -/
theorem norm_sub_le_of_cover {E ι : Type*} [NormedAddCommGroup E] [Finite ι] {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 1)) {A : ι → Set ℝ} (hA : ∀ i, IsClosed (A i))
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, A i) {L : ℝ}
    (hL : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, ‖h a - h b‖ ≤ L * |a - b|) : ‖h 0 - h 1‖ ≤ L := by
  have key : Icc (0 : ℝ) 1 ⊆ {a | ‖h 0 - h a‖ ≤ L * a} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp) ?_
    · have hc : ContinuousOn (fun a => ‖h 0 - h a‖ - L * a) (Icc 0 1) := by fun_prop
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert this using 1
      ext a
      simp [and_comm]
    · rintro x ⟨hx, hx0, hx1⟩ y hy
      obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ b in 𝓝[>] x, b ∈ A i := by
        by_contra! hne
        obtain ⟨b, hb, hb'⟩ := ((eventually_all.2 hne).and
          (Ioc_mem_nhdsGT hx1 : ∀ᶠ b in 𝓝[>] x, b ∈ Ioc x 1)).exists
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hx0.trans hb'.1.le, hb'.2⟩)
        exact hb i hi
      have hxA : x ∈ A i :=
        (hA i).mem_of_frequently_of_tendsto hi (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      obtain ⟨b, hbA, hb⟩ := (hi.and_eventually (Ioc_mem_nhdsGT hy)).exists
      refine ⟨b, ?_, hb⟩
      calc ‖h 0 - h b‖ ≤ ‖h 0 - h x‖ + ‖h x - h b‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ L * x + L * |x - b| := add_le_add hx (hL i x hxA b hbA)
        _ = L * b := by rw [abs_of_neg (sub_neg.2 hb.1)]; ring
  simpa using key (right_mem_Icc.2 zero_le_one)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Complex

variable {K : Geometry.SimplicialComplex ℝ E}

/-- Near a point of a polyhedron there are only simplices through this point. -/
theorem eventually_forall_mem (x : K.Polyhedron) :
    ∀ᶠ y : K.Polyhedron in 𝓝 x, ∀ t ∈ K.faces, y.1 ∈ convexHull ℝ (t : Set E) →
      x.1 ∈ convexHull ℝ (t : Set E) := by
  classical
  refine IsOpen.mem_nhds (isOpen_iSup_iff.2 fun u => isOpen_coinduced.2
    (isClosed_compl_iff.1 ?_)) fun t _ ht => ht
  have hcl : IsClosed (⋃ r ∈ u.1.powerset.filter fun r : Finset E => x.1 ∉ convexHull ℝ (r : Set E),
      (Subtype.val : convexHull ℝ (u.1 : Set E) → E) ⁻¹' convexHull ℝ (r : Set E)) :=
    isClosed_biUnion_finset fun r _ =>
      (r.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  convert hcl using 1
  ext z
  change ¬ (∀ t ∈ K.faces, (z : E) ∈ convexHull ℝ (t : Set E) → x.1 ∈ convexHull ℝ (t : Set E)) ↔ _
  simp only [mem_iUnion, mem_preimage, Finset.mem_filter, Finset.mem_powerset, not_forall,
    exists_prop]
  constructor
  · rintro ⟨t, ht, hzt, hxt⟩
    refine ⟨t ∩ u.1, ⟨Finset.inter_subset_right, fun h => hxt ?_⟩, ?_⟩
    · exact convexHull_mono (by simp) h
    · rw [Finset.coe_inter]
      exact K.inter_subset_convexHull ht u.2 ⟨hzt, z.2⟩
  · rintro ⟨r, ⟨hru, hxr⟩, hzr⟩
    refine ⟨r, (K.isRelLowerSet_faces u.2).2 hru ?_, hzr, hxr⟩
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hzr

/-- In a locally finite complex only finitely many simplices pass through a point. -/
theorem finite_faces_through (hK : K.IsStarFinite) (x : K.Polyhedron) :
    {t ∈ K.faces | x.1 ∈ convexHull ℝ (t : Set E)}.Finite := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 x.2
  refine (s.finite_toSet.biUnion fun v hv => hK v (mem_vertices.2
    ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)))).subset ?_
  rintro t ⟨ht, hxt⟩
  have hz := K.inter_subset_convexHull ht hs ⟨hxt, hxs⟩
  rw [← Finset.coe_inter] at hz
  obtain ⟨v, hv⟩ : (t ∩ s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    simp [he] at hz
  exact mem_biUnion (Finset.mem_inter.1 hv).2 ⟨ht, (Finset.mem_inter.1 hv).1⟩

/-- A point of a simplex, as a point of the polyhedron. -/
def simplexPoint {s : Finset E} (hs : s ∈ K.faces) (v : convexHull ℝ (s : Set E)) : K.Polyhedron :=
  ⟨v.1, K.convexHull_subset_space hs v.2⟩

/-- A neighbourhood of a point in the polyhedron contains the nearby points of each simplex. -/
theorem eventually_simplexPoint_mem {s : Finset E} (hs : s ∈ K.faces) {x : K.Polyhedron}
    (hx : x.1 ∈ convexHull ℝ (s : Set E)) {N : Set K.Polyhedron} (hN : N ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 x.1, ∀ hv : v ∈ convexHull ℝ (s : Set E), simplexPoint hs ⟨v, hv⟩ ∈ N := by
  have hc : Continuous (simplexPoint hs) :=
    continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng
  have := (hc.tendsto ⟨x.1, hx⟩).eventually hN
  rw [nhds_subtype_eq_comap, eventually_comap] at this
  exact this.mono fun v hv h => hv ⟨v, h⟩ rfl

/-- The inclusion of a polyhedron in the ambient space is continuous. -/
theorem continuous_val : Continuous fun x : K.Polyhedron => (x.1 : E) :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- The directions of a convex set are the multiples of the differences of its points. -/
theorem exists_smul_sub_eq {C : Set E} (hC : Convex ℝ C) {p v : E} (hp : p ∈ C)
    (hv : v ∈ vectorSpan ℝ C) : ∃ c : ℝ, 0 ≤ c ∧ ∃ y ∈ C, ∃ z ∈ C, v = c • (y - z) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hv
    exact ⟨1, zero_le_one, y, hy, z, hz, by simp⟩
  | zero => exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨c, hc, y, hy, z, hz, rfl⟩ := hv
    obtain ⟨d, hd, y', hy', z', hz', rfl⟩ := hw
    rcases (add_nonneg hc hd).eq_or_lt with h | h
    · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hc hd).1 h.symm
      exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
    · refine ⟨c + d, h.le, _, hC hy hy' (div_nonneg hc h.le) (div_nonneg hd h.le)
        (by field_simp), _, hC hz hz' (div_nonneg hc h.le) (div_nonneg hd h.le)
        (by field_simp), ?_⟩
      simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h.ne']
      abel
  | smul a v _ hv =>
    obtain ⟨c, hc, y, hy, z, hz, rfl⟩ := hv
    rcases le_total 0 a with h | h
    · exact ⟨a * c, mul_nonneg h hc, y, hy, z, hz, by rw [smul_smul]⟩
    · exact ⟨-a * c, mul_nonneg (neg_nonneg.2 h) hc, z, hz, y, hy, by
        rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub]⟩

end Complex

variable {G H M : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ G H} {T : SpaceTriangulation M E}

open scoped Classical in
variable (I T) in
/-- The triangulation read in the chart at the image of the point `x` of the polyhedron, as a
function on the ambient space; it is `0` off the polyhedron. -/
noncomputable def reading (x : T.complex.Polyhedron) (v : E) : G :=
  if h : v ∈ T.complex.space then extChartAt I (T.homeo x) (T.homeo ⟨v, h⟩) else 0

/-- The reading at a point of the polyhedron. -/
theorem reading_val (x y : T.complex.Polyhedron) :
    reading I T x y.1 = extChartAt I (T.homeo x) (T.homeo y) :=
  dif_pos y.2

variable (I T) in
/-- **The condition of Munkres** on a smooth triangulation `f : |K| → M`.  Near each of its points
a closed simplex is mapped by the restriction of a smooth map.  And at each point `x` the
differential of `f` is injective on the star of `x`: it sends a point `y` of a simplex through `x`
to the velocity at `x` of the image of the segment from `x` to `y`, and different points `y` and
`z` of the star have different images. -/
def IsImmersion : Prop :=
  (∀ s ∈ T.complex.faces, ∀ x : T.complex.Polyhedron, x.1 ∈ convexHull ℝ (s : Set E) →
    ∃ g : E → G, ∃ U ∈ 𝓝 x.1, ContDiffOn ℝ ∞ g U ∧
      EqOn (reading I T x) g (U ∩ convexHull ℝ (s : Set E))) ∧
  ∀ x : T.complex.Polyhedron, ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces,
    x.1 ∈ convexHull ℝ (s : Set E) → x.1 ∈ convexHull ℝ (t : Set E) →
    ∀ y ∈ convexHull ℝ (s : Set E), ∀ z ∈ convexHull ℝ (t : Set E), ∀ w : G,
      HasDerivWithinAt (fun r : ℝ => reading I T x (x.1 + r • (y - x.1))) w (Icc 0 1) 0 →
      HasDerivWithinAt (fun r : ℝ => reading I T x (x.1 + r • (z - x.1))) w (Icc 0 1) 0 → y = z

/-- On one simplex of a smooth triangulation the inverse is Lipschitz near each point. -/
theorem exists_norm_sub_le_simplex (hT : T.IsSmooth I) {s : Finset E} (hs : s ∈ T.complex.faces)
    {x : T.complex.Polyhedron} (hx : x.1 ∈ convexHull ℝ (s : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ W ∈ 𝓝 x.1, ∀ y ∈ W ∩ convexHull ℝ (s : Set E),
      ∀ z ∈ W ∩ convexHull ℝ (s : Set E),
        ‖y - z‖ ≤ C * ‖reading I T x y - reading I T x z‖ := by
  obtain ⟨g, U, hU, hg, heq, hinj⟩ := hT s hs x hx
  have : FiniteDimensional ℝ (vectorSpan ℝ (s : Set E)) :=
    finiteDimensional_vectorSpan_of_finite ℝ s.finite_toSet
  obtain ⟨c, hc, hanti⟩ := LinearMap.exists_antilipschitzWith
    ((fderiv ℝ g x.1).toLinearMap.domRestrict (vectorSpan ℝ (s : Set E)))
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hinj v v.2 hv))
  obtain ⟨W, hW, hap⟩ := HasStrictFDerivAt.approximates_deriv_on_nhds
    ((hg.contDiffAt hU).hasStrictFDerivAt (by simp)) (c := (2 * c)⁻¹) (Or.inr (by positivity))
  refine ⟨2 * c, by positivity, U ∩ W, inter_mem hU hW, fun y hy z hz => ?_⟩
  have hread : ∀ v ∈ U ∩ W ∩ convexHull ℝ (s : Set E), reading I T x v = g v := fun v hv => by
    have hmem := T.complex.convexHull_subset_space hs hv.2
    exact (reading_val x ⟨v, hmem⟩).trans (heq ⟨v, hmem⟩ ⟨hv.1.1, hv.2⟩).2.symm
  have hyz : y - z ∈ vectorSpan ℝ (s : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy.2)
      (convexHull_subset_affineSpan _ hz.2)
  have h1 : ‖y - z‖ ≤ c * ‖fderiv ℝ g x.1 (y - z)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist ⟨y - z, hyz⟩ 0
  have h2 := hap y hy.1.2 z hz.1.2
  have h3 := norm_le_norm_sub_add (fderiv ℝ g x.1 (y - z)) (g y - g z)
  rw [norm_sub_rev] at h3
  rw [hread y hy, hread z hz]
  have hc0 : (0 : ℝ) < c := hc
  have h4 : (c : ℝ) * (((2 * c)⁻¹ : NNReal) * ‖y - z‖) = ‖y - z‖ / 2 := by
    push_cast
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h3 hc0.le, mul_le_mul_of_nonneg_left h2 hc0.le]

/-- **The inverse of a smooth triangulation is locally Lipschitz in charts.** -/
theorem exists_norm_sub_le [WeaklyLocallyCompactSpace M] (hT : T.IsSmooth I)
    (x : T.complex.Polyhedron) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      ‖y.1 - z.1‖ ≤ C * ‖reading I T x y.1 - reading I T x z.1‖ := by
  classical
  have hF := finite_faces_through T.isStarFinite x
  set F := {t ∈ T.complex.faces | x.1 ∈ convexHull ℝ (t : Set E)} with hFdef
  have := hF.to_subtype
  have := hF.fintype
  choose C hC0 W hW hCW using fun t : F => exists_norm_sub_le_simplex hT t.2.1 t.2.2
  let φ := extChartAt I (T.homeo x)
  -- near `x` all points lie in the simplices through `x` and in the sets `W`
  let N₁ : Set T.complex.Polyhedron := {y | (∀ t ∈ T.complex.faces,
    y.1 ∈ convexHull ℝ (t : Set E) → x.1 ∈ convexHull ℝ (t : Set E)) ∧ ∀ t : F, y.1 ∈ W t}
  have hN₁ : N₁ ∈ 𝓝 x := (eventually_forall_mem x).and
    (eventually_all.2 fun t => (continuous_val.tendsto x).eventually (hW t))
  have hball : ∀ᶠ p in 𝓝[range I] (φ (T.homeo x)), p ∈ φ.target ∧ T.homeo.symm (φ.symm p) ∈ N₁ := by
    refine Eventually.and (extChartAt_target_mem_nhdsWithin (I := I) (T.homeo x))
      (eventually_nhdsWithin_of_eventually_nhds ?_)
    have h1 : Tendsto φ.symm (𝓝 (φ (T.homeo x))) (𝓝 (T.homeo x)) := by
      have := continuousAt_extChartAt_symm (I := I) (T.homeo x)
      rwa [ContinuousAt, extChartAt_to_inv] at this
    have h2 : Tendsto T.homeo.symm (𝓝 (T.homeo x)) (𝓝 x) := by
      have := T.homeo.symm.continuous.tendsto (T.homeo x)
      rwa [T.homeo.symm_apply_apply] at this
    exact (h2.comp h1).eventually hN₁
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.1 hball
  refine ⟨∑ t, C t, Finset.sum_nonneg fun t _ => hC0 t,
    {y | T.homeo y ∈ φ.source ∧ φ (T.homeo y) ∈ Metric.ball (φ (T.homeo x)) r}, ?_,
    fun y hy z hz => ?_⟩
  · exact (T.homeo.continuous.tendsto x).eventually (Eventually.and
      (extChartAt_source_mem_nhds (I := I) (T.homeo x))
      ((continuousAt_extChartAt (I := I) (T.homeo x)).eventually (Metric.ball_mem_nhds _ hr)))
  · rw [reading_val, reading_val]
    change _ ≤ _ * ‖φ (T.homeo y) - φ (T.homeo z)‖
    let c : ℝ → G := fun a => AffineMap.lineMap (φ (T.homeo y)) (φ (T.homeo z)) a
    have hrange : ∀ m : M, φ m ∈ range I := fun m => mem_range_self _
    have hc : ∀ a ∈ Icc (0 : ℝ) 1, c a ∈ φ.target ∧ T.homeo.symm (φ.symm (c a)) ∈ N₁ :=
      fun a ha => hrN (((convex_ball _ _).inter I.convex_range).lineMap_mem
        ⟨hy.2, hrange _⟩ ⟨hz.2, hrange _⟩ ha)
    let h : ℝ → E := fun a => (T.homeo.symm (φ.symm (c a))).1
    have hread : ∀ a ∈ Icc (0 : ℝ) 1, reading I T x (h a) = c a := fun a ha => by
      change reading I T x (T.homeo.symm (φ.symm (c a))).1 = c a
      rw [reading_val, T.homeo.apply_symm_apply]
      exact φ.right_inv (hc a ha).1
    have hcont : ContinuousOn h (Icc 0 1) := by
      refine (continuous_val.comp T.homeo.symm.continuous).comp_continuousOn
        ((continuousOn_extChartAt_symm (I := I) (T.homeo x)).comp ?_ fun a ha => (hc a ha).1)
      exact AffineMap.lineMap_continuous.continuousOn
    have hy0 : h 0 = y.1 := by
      simp only [h, c, AffineMap.lineMap_apply_zero, φ.left_inv hy.1, T.homeo.symm_apply_apply]
    have hz1 : h 1 = z.1 := by
      simp only [h, c, AffineMap.lineMap_apply_one, φ.left_inv hz.1, T.homeo.symm_apply_apply]
    rw [← hy0, ← hz1]
    refine norm_sub_le_of_cover hcont (A := fun t : F => Icc 0 1 ∩ h ⁻¹' convexHull ℝ (t.1 : Set E))
      (fun t => hcont.preimage_isClosed_of_isClosed isClosed_Icc
        (t.1.finite_toSet.isClosed_convexHull ℝ)) (fun a ha => ?_) fun t a ha b hb => ?_
    · obtain ⟨t, ht, hat⟩ := mem_space_iff.1 (T.homeo.symm (φ.symm (c a))).2
      exact mem_iUnion.2 ⟨⟨t, ht, (hc a ha).2.1 t ht hat⟩, ha, hat⟩
    · have h1 := hCW t (h a) ⟨(hc a ha.1).2.2 t, ha.2⟩ (h b) ⟨(hc b hb.1).2.2 t, hb.2⟩
      rw [hread a ha.1, hread b hb.1] at h1
      have h2 : ‖c a - c b‖ = ‖φ (T.homeo y) - φ (T.homeo z)‖ * |a - b| := by
        have := dist_lineMap_lineMap (φ (T.homeo y)) (φ (T.homeo z)) a b
        simp only [dist_eq_norm, Real.norm_eq_abs] at this
        rw [this, mul_comm]
      rw [h2, ← mul_assoc] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (abs_nonneg _))
      exact Finset.single_le_sum (fun t _ => hC0 t) (Finset.mem_univ t)

/-- The segment from a point of a simplex to another one runs into each neighbourhood. -/
theorem eventually_exists_mem {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {x : K.Polyhedron} (hx : x.1 ∈ convexHull ℝ (s : Set E)) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) {N : Set K.Polyhedron} (hN : N ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[Icc 0 1] (0 : ℝ), ∃ p ∈ N, p.1 = x.1 + r • (y - x.1) := by
  have h1 : Tendsto (fun r : ℝ => x.1 + r • (y - x.1)) (𝓝[Icc 0 1] 0) (𝓝 x.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Continuous fun r : ℝ => x.1 + r • (y - x.1) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [h1.eventually (eventually_simplexPoint_mem hs hx hN), self_mem_nhdsWithin]
    with r hr hr'
  exact ⟨_, hr ((convex_convexHull ℝ _).add_smul_sub_mem hx hy hr'), rfl⟩

/-- **A triangulation is smooth exactly when it satisfies the condition of Munkres.** -/
theorem isSmooth_iff_isImmersion [WeaklyLocallyCompactSpace M] :
    T.IsSmooth I ↔ IsImmersion I T := by
  constructor
  · intro hT
    refine ⟨fun s hs x hx => ?_, fun x s hs t ht hxs hxt y hy z hz w hyw hzw => ?_⟩
    · obtain ⟨g, U, hU, hg, heq, -⟩ := hT s hs x hx
      exact ⟨g, U, hU, hg, fun v hv => (reading_val x
        ⟨v, T.complex.convexHull_subset_space hs hv.2⟩).trans
          (heq ⟨v, T.complex.convexHull_subset_space hs hv.2⟩ hv).2.symm⟩
    · obtain ⟨C, hC, N, hN, hCN⟩ := exists_norm_sub_le hT x
      by_contra hne
      have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hlit := hasDerivWithinAt_iff_isLittleO.1 (hyw.sub hzw)
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)
      obtain ⟨r, ⟨⟨⟨p, hp, hpr⟩, q, hq, hqr⟩, hr'⟩, hr⟩ := ((((eventually_exists_mem hs hxs hy
        hN).and (eventually_exists_mem ht hxt hz hN)).and (hlit.def (c := ‖y - z‖ / (C + 1))
          (by positivity))).filter_mono hle |>.and self_mem_nhdsWithin).exists
      have hr0 : 0 < r := hr
      have h1 := hCN p hp q hq
      rw [hpr, hqr, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg hr0.le] at h1
      simp only [Pi.sub_apply, zero_smul, add_zero, sub_self, sub_zero, smul_zero,
        Real.norm_of_nonneg hr0.le] at hr'
      have h2 : r * ‖y - z‖ ≤ C * (‖y - z‖ / (C + 1) * r) :=
        h1.trans (mul_le_mul_of_nonneg_left hr' hC)
      have h3 : C * (‖y - z‖ / (C + 1) * r) = r * ‖y - z‖ * (C / (C + 1)) := by ring
      have h4 : C / (C + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one C)
      have h5 : 0 < r * ‖y - z‖ := mul_pos hr0 hpos
      nlinarith
  · refine fun ⟨hsm, hinj⟩ s hs (x : T.complex.Polyhedron) hx => ?_
    obtain ⟨g, U, hU, hg, heq⟩ := hsm s hs x hx
    have hsource : T.homeo ⁻¹' (extChartAt I (T.homeo x)).source ∈ 𝓝 x :=
      T.homeo.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (T.homeo x))
    obtain ⟨V, hV, hVs⟩ := (eventually_simplexPoint_mem hs hx hsource).exists_mem
    refine ⟨g, U ∩ V, inter_mem hU hV, hg.mono inter_subset_left,
      fun y hy => ⟨hVs y hy.1.2 hy.2, ?_⟩, fun v hv hv0 => ?_⟩
    · exact (heq ⟨hy.1.1, hy.2⟩).symm.trans (reading_val x y)
    · obtain ⟨c, -, y, hy, z, hz, rfl⟩ := exists_smul_sub_eq (convex_convexHull ℝ (s : Set E)) hx
        (vectorSpan_mono ℝ (subset_convexHull ℝ _) hv)
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      have hD : HasFDerivAt g (fderiv ℝ g x.1) x.1 :=
        ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      have hcurve : ∀ y ∈ convexHull ℝ (s : Set E),
          HasDerivWithinAt (fun r : ℝ => reading I T x (x.1 + r • (y - x.1)))
            (fderiv ℝ g x.1 (y - x.1)) (Icc 0 1) 0 := fun y hy => by
        have h1 : HasDerivAt (fun r : ℝ => x.1 + r • (y - x.1)) (y - x.1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x.1)).const_add x.1
        have h2 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD h1 (by simp)).hasDerivWithinAt
          (s := Icc 0 1)
        have hU' : ∀ᶠ r in 𝓝[Icc 0 1] (0 : ℝ), x.1 + r • (y - x.1) ∈ U := by
          refine eventually_nhdsWithin_of_eventually_nhds (h1.continuousAt.eventually ?_)
          simpa using hU
        refine h2.congr_of_eventuallyEq ?_
          (heq ⟨by simpa using mem_of_mem_nhds hU, by simpa using hx⟩)
        filter_upwards [hU', self_mem_nhdsWithin] with r hr hr'
        exact heq ⟨hr, (convex_convexHull ℝ _).add_smul_sub_mem hx hy hr'⟩
      have h0 : fderiv ℝ g x.1 (y - z) = 0 := by
        rw [map_smul] at hv0
        exact (smul_eq_zero.1 hv0).resolve_left hc
      have h1 : fderiv ℝ g x.1 (y - x.1) = fderiv ℝ g x.1 (z - x.1) := by
        rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right, h0]
      rw [hinj x s hs s hs hx hx y hy z hz _ (hcurve y hy) (h1 ▸ hcurve z hz), sub_self, smul_zero]

end Checks.WhiteheadTriangulation
