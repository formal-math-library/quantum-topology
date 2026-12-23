/-
A flat surface between a strand with a circle beside it and a strand that runs around the circle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DiscGluing
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.BarNatan.DiskCob3.SmoothCurve
import Canon.Lemmas.BarNatan.DiskCob3.WindowSurface
import Canon.Lemmas.TopManifold.InwardFrontier

/-!
# A flat ring beside a strand

The boundary of a disc `D` above the real diameter is added to this diameter.  A second strand runs
around `D`.  Between these two smoothings there is a surface that is vertical but for one level, at
which it is the part of the plane between the two strands, without `D`.  All homeomorphisms of the
plane that keep the diameter and `D` and fix the points far from the centre keep this surface.

## Main definitions

* `BarNatan.DiskCob3.diameter`: the real diameter as a smoothing.
* `BarNatan.DiskCob3.ringSurface`: the surface.

## Main results

* `BarNatan.DiskCob3.isCobordism_ringSurface`: the surface is a cobordism.
* `BarNatan.DiskCob3.image_ringSurface`: homeomorphisms keep the surface.
* `BarNatan.DiskCob3.nonempty_homeomorph_stack_ringSurface`: the birth of the circle and the surface
  together are a disc.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt IsInwardAt isInwardAt_of_notMem)
open Jordan (IsArc)

noncomputable section

namespace TopManifold

/-- The direction to an interior point of a convex set points into this set. -/
theorem IsInwardAt.of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) {p q : E} (hq : q ∈ interior K) : IsInwardAt K p (q - p) := by
  have h1 : ∀ᶠ x in 𝓝 p, x + (q - p) ∈ interior K := by
    refine (by fun_prop : Continuous fun x : E => x + (q - p)).continuousAt
      (isOpen_interior.mem_nhds ?_)
    rwa [add_sub_cancel]
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ h => h
  filter_upwards [h1.prod_inl _, h2.prod_inr _] with x hx hs hxK
  have := hK.combo_interior_self_mem_interior hx hxK hs.1 (sub_nonneg.2 hs.2) (by ring)
  convert this using 1
  module

end TopManifold

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack mem_solidCylinder)

/-! ### The real diameter -/

/-- The real diameter of the unit disc. -/
def diameter : DiskCob3 {-1, 1} := by
  refine ⟨{z | ‖z‖ ≤ 1 ∧ z.im = 0}, isSmoothing_of_radial ((finite_singleton 1).insert _)
    (by simp [insert_subset_iff]) ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq Complex.continuous_im continuous_const))
    (fun _ hz => mem_closedBall_zero_iff.2 hz.1) ⟨0, one_pos, fun z hz hz' => ?_⟩
    fun z hz hz' => ?_⟩
  · rw [mem_ofPred_eq, and_iff_right hz', ← Complex.abs_re_eq_norm]
    constructor
    · intro h
      rcases abs_choice z.re with h1 | h1
      · exact ⟨1, .inr rfl, Complex.ext (by simp [← h, h1]) (by simp [Complex.abs_re_eq_norm.1 h])⟩
      · exact ⟨-1, .inl rfl, Complex.ext (by simp [← h, h1]) (by simp [Complex.abs_re_eq_norm.1 h])⟩
    · rintro ⟨b, rfl | rfl, h⟩ <;> rw [h] <;> simp
  · have h1 : frontier {z : ℂ | z.im ≤ 0} = {z | z.im = 0} := Complex.frontier_setOfPred_im_le 0
    have h2 := (IsInwardAt.of_convex (convex_halfSpace_im_le 0) (p := z) (q := -Complex.I)
      (lt_subset_interior_le Complex.continuous_im continuous_const (by simp)))
    replace h2 := h2.hasFlatChartAt_frontier (k := 1) (by simp)
      (isClosed_le Complex.continuous_im continuous_const) (h1 ▸ hz.2)
    rw [h1] at h2
    refine h2.of_inter_eq isOpen_ball (mem_ball_zero_iff.2 hz') ?_
    ext w
    exact and_congr_left fun hw => (and_iff_right (mem_ball_zero_iff.1 hw).le).symm

theorem mem_diameter {z : ℂ} : z ∈ diameter.curve ↔ ‖z‖ ≤ 1 ∧ z.im = 0 := Iff.rfl

theorem isArc_diameter : IsArc diameter.curve (-1) 1 := by
  have h1 : diameter.curve = (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 := by
    ext z
    constructor
    · exact fun h => ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h.1),
        Complex.ext rfl h.2.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa using abs_le.2 hx, Complex.ofReal_im x⟩
  rw [h1]
  exact_mod_cast IsArc.of_Icc (show (-1 : ℝ) < 1 by norm_num) Complex.continuous_ofReal.continuousOn
    Complex.ofReal_injective.injOn

/-! ### The strand that runs around the disc -/

/-- The height of the strand that runs around the disc. -/
def tent (x : ℝ) : ℝ := max 0 (3 / 4 - |x|)

/-- A homeomorphism of the disc carries the diameter to the strand that runs around the disc. -/
theorem exists_homeomorph_tent :
    ∃ k : ℂ ≃ₜ ℂ, IsInner k ∧ ∀ z, cmp (k z).im (tent (k z).re) = cmp z.im 0 := by
  let φ : ℝ → ℝ → ℝ := fun x y => y + max 0 (3 / 4 - |x| - 9 / 10 * |y|)
  let f : ℂ → ℂ := fun z => ⟨z.re, φ z.re z.im⟩
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (z.re, φ z.re z.im)) (by fun_prop)
  have hφ : ∀ x, StrictMono (φ x) := fun x y y' h => by
    have h1 := abs_sub_abs_le_abs_sub y' y
    rw [abs_of_pos (sub_pos.2 h)] at h1
    simp only [φ]
    rcases max_cases 0 (3 / 4 - |x| - 9 / 10 * |y|) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
    · linarith [le_max_left 0 (3 / 4 - |x| - 9 / 10 * |y'|)]
    · linarith [le_max_right 0 (3 / 4 - |x| - 9 / 10 * |y'|)]
  have hb : Function.Bijective f := by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · have h1 : z.re = w.re := (congrArg Complex.re h :)
      have h2 : φ z.re z.im = φ w.re w.im := (congrArg Complex.im h :)
      rw [h1] at h2
      exact Complex.ext h1 ((hφ _).injective h2)
    · obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge (c := w.im) (f := φ w.re) (by fun_prop)
        ⟨w.im - max 0 (3 / 4 - |w.re|), by
          have := max_le_max_left 0 (show 3 / 4 - |w.re| - 9 / 10 *
            |w.im - max 0 (3 / 4 - |w.re|)| ≤ 3 / 4 - |w.re| by
              linarith [abs_nonneg (w.im - max 0 (3 / 4 - |w.re|))])
          simp only [φ]
          linarith⟩
        ⟨w.im, le_add_of_nonneg_right (le_max_left _ _)⟩
      exact ⟨⟨w.re, y⟩, Complex.ext rfl hy⟩
  have hfix : ∀ z ∉ ball (0 : ℂ) (9 / 10), f z = z := fun z hz => by
    rw [mem_ball_zero_iff, not_lt] at hz
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : 3 / 4 - |z.re| - 9 / 10 * |z.im| ≤ 0 := by linarith [abs_nonneg z.re]
    exact Complex.ext rfl (by simp only [f, φ, max_eq_left h2, add_zero])
  let k := (IsHomeomorph.of_eq_off_isCompact hf hb (isCompact_closedBall (0 : ℂ) (9 / 10))
    fun z hz => hfix z fun h => hz (ball_subset_closedBall h)).homeomorph f
  have hk : ∀ z, k z = f z := fun _ => rfl
  refine ⟨k, ⟨9 / 10, by norm_num, fun z hz => ?_⟩, fun z => ?_⟩
  · rw [hk, hfix z fun h => by linarith [mem_ball_zero_iff.1 h]]
  · have h1 : tent z.re = φ z.re 0 := by simp [φ, tent]
    rw [hk]
    change cmp (φ z.re z.im) (tent z.re) = _
    rw [h1, (hφ z.re).cmp_map_eq]

theorem frontier_tent : frontier {z : ℂ | z.im ≤ tent z.re} = {z | z.im = tent z.re} := by
  obtain ⟨k, -, hk⟩ := exists_homeomorph_tent
  have h1 : k '' {z | z.im ≤ 0} = {z : ℂ | z.im ≤ tent z.re} := by
    rw [k.image_eq_preimage_symm]
    ext z
    have := hk (k.symm z)
    rw [k.apply_symm_apply] at this
    exact (le_iff_le_of_cmp_eq_cmp this).symm
  rw [← h1, ← k.image_frontier, Complex.frontier_setOfPred_im_le, k.image_eq_preimage_symm]
  ext z
  have := hk (k.symm z)
  rw [k.apply_symm_apply] at this
  exact (eq_iff_eq_of_cmp_eq_cmp this).symm

theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- The smoothing that is a part of the graph of the function `tent` is an arc. -/
theorem isArc_of_forall_mem_iff {J : DiskCob3 {-1, 1}}
    (hJ : ∀ z, z ∈ J.curve ↔ ‖z‖ ≤ 1 ∧ z.im = tent z.re) : IsArc J.curve (-1) 1 := by
  have h1 : J.curve = (fun x : ℝ => (⟨x, tent x⟩ : ℂ)) '' Icc (-1) 1 := by
    ext z
    rw [hJ]
    constructor
    · exact fun h => ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h.1),
        Complex.ext rfl h.2.symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, rfl⟩
      simp only [tent, abs_of_nonneg (le_max_left (0 : ℝ) _)]
      have := abs_le.2 hx
      rcases max_cases 0 (3 / 4 - |x|) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have h2 := IsArc.of_Icc (γ := fun x : ℝ => (⟨x, tent x⟩ : ℂ)) (show (-1 : ℝ) < 1 by norm_num)
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_tent)).continuousOn fun x _ y _ h => congrArg Complex.re h
  rw [h1]
  convert h2 using 1 <;> exact Complex.ext (by simp) (by norm_num [tent])

/-- The strand that runs around the disc, as a smoothing. -/
theorem exists_detour : ∃ (J : DiskCob3 {-1, 1}) (k : ℂ ≃ₜ ℂ), Carries k diameter J ∧
    ∀ z, z ∈ J.curve ↔ ‖z‖ ≤ 1 ∧ z.im = tent z.re := by
  obtain ⟨k, hki, hk⟩ := exists_homeomorph_tent
  obtain ⟨J, hJ⟩ := hki.exists_carries diameter
  refine ⟨J, k, hJ, fun z => ?_⟩
  have h1 := hk (k.symm z)
  rw [k.apply_symm_apply] at h1
  rw [hJ.mem_iff, mem_diameter, eq_iff_eq_of_cmp_eq_cmp h1]
  refine and_congr_left fun _ => ⟨fun h => ?_, hki.symm.norm_le_one⟩
  have := hki.norm_le_one h
  rwa [k.apply_symm_apply] at this

/-- The frontier of a set with a step at the height `a`. -/
theorem mem_frontier_step {M : Type*} [TopologicalSpace M] {P Q : Set M} (hP : IsClosed P)
    (hQ : IsClosed Q) {a t : ℝ} {z : M} : (z, t) ∈ frontier (P ×ˢ univ ∪ Q ×ˢ Iic a) ↔
      a ≤ t ∧ z ∈ frontier P ∨ t ≤ a ∧ z ∈ frontier (P ∪ Q) ∨ t = a ∧ z ∈ Q \ P := by
  rcases lt_trichotomy t a with h | rfl | h
  · rw [mem_frontier_congr (W := (P ∪ Q) ×ˢ univ) (O := {p | p.2 < a})
      (isOpen_lt continuous_snd continuous_const) (fun p hp => ?_) h, frontier_prod_univ_eq]
    · simp [h.not_ge, h.le, h.ne]
    · simp [(show p.2 < a from hp).le]
  · have hV : IsClosed (P ×ˢ univ ∪ Q ×ˢ Iic t) := (hP.prod isClosed_univ).union
      (hQ.prod isClosed_Iic)
    have h1 : (z, t) ∈ interior (P ×ˢ univ ∪ Q ×ˢ Iic t) ↔ z ∈ interior P := by
      constructor
      · intro h
        obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 (mem_interior_iff_mem_nhds.1 h)
        obtain ⟨s, hs, hst⟩ := Filter.nonempty_of_mem
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hV) (self_mem_nhdsWithin (s := Ioi t)))
        refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hU fun w hw => ?_)
        exact (h (mk_mem_prod hw hs)).elim (fun h => h.1) fun h =>
          absurd (mem_Iic.1 h.2) (not_le.2 hst)
      · intro h
        refine interior_mono subset_union_left ?_
        rw [interior_prod_eq, interior_univ]
        exact ⟨h, trivial⟩
    rw [hV.frontier_eq, hP.frontier_eq, (hP.union hQ).frontier_eq, mem_sdiff, h1]
    have h2 : z ∈ interior P → z ∈ interior (P ∪ Q) := fun h => interior_mono subset_union_left h
    have h3 : z ∈ interior P → z ∈ P := fun h => interior_subset h
    simp only [mem_union, mem_prod, mem_univ, mem_Iic, le_refl, and_true, true_and, mem_sdiff]
    tauto
  · rw [mem_frontier_congr (W := P ×ˢ univ) (O := {p | a < p.2})
      (isOpen_lt continuous_const continuous_snd) (fun p hp => ?_) h, frontier_prod_univ_eq]
    · simp [h.not_ge, h.le, h.ne']
    · simp [(show a < p.2 from hp)]

/-! ### The flat surface -/

/-- A disc above the real diameter. -/
def smallDisc : Set ℂ := closedBall (Complex.I / 4) (1 / 8)

theorem isClosed_smallDisc : IsClosed smallDisc := isClosed_closedBall

theorem bounds_of_mem_smallDisc {z : ℂ} (hz : z ∈ smallDisc) :
    0 < z.im ∧ z.im ≤ 3 / 8 ∧ |z.re| ≤ 1 / 8 := by
  have h1 := (Complex.abs_im_le_norm (z - Complex.I / 4)).trans (mem_closedBall_iff_norm.1 hz)
  have h2 := (Complex.abs_re_le_norm (z - Complex.I / 4)).trans (mem_closedBall_iff_norm.1 hz)
  have h3 : (z - Complex.I / 4).im = z.im - 1 / 4 ∧ (z - Complex.I / 4).re = z.re := by simp
  rw [h3.1, abs_le] at h1
  rw [h3.2] at h2
  exact ⟨by linarith [h1.1], by linarith [h1.2], h2⟩

/-- The part of space below the flat surface. -/
def ringSolid : Set (ℂ × ℝ) :=
  ({z | z.im ≤ 0} ∪ smallDisc) ×ˢ univ ∪ {z | z.im + |z.re| ≤ 3 / 4} ×ˢ Iic (1 / 2)

/-- The flat surface. -/
def ringSurface : Set (ℂ × ℝ) := frontier ringSolid ∩ solidCylinder

theorem isClosed_half : IsClosed {z : ℂ | z.im ≤ 0} :=
  isClosed_le Complex.continuous_im continuous_const

theorem isClosed_roof : IsClosed {z : ℂ | z.im + |z.re| ≤ 3 / 4} :=
  isClosed_le (by fun_prop) continuous_const

theorem convex_roof : Convex ℝ {z : ℂ | z.im + |z.re| ≤ 3 / 4} := by
  have h1 : {z : ℂ | z.im + |z.re| ≤ 3 / 4} =
      {z | z.im - z.re ≤ 3 / 4} ∩ {z | z.im + z.re ≤ 3 / 4} := by
    ext z
    rw [mem_ofPred_eq, ← le_sub_iff_add_le', abs_le, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
    exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h1]
  exact (convex_halfSpace_le (Complex.imLm - Complex.reLm).isLinear _).inter
    (convex_halfSpace_le (Complex.imLm + Complex.reLm).isLinear _)

theorem isClosed_ringSolid : IsClosed ringSolid :=
  ((isClosed_half.union isClosed_closedBall).prod isClosed_univ).union
    (isClosed_roof.prod isClosed_Iic)

/-- The flat surface is locally flat. -/
theorem hasFlatChartAt_ringSolid {p : ℂ × ℝ} (hp : p ∈ frontier ringSolid) :
    HasFlatChartAt 3 2 (frontier ringSolid) p := by
  have key : ∀ w : ℂ, w.im + |w.re| < 3 / 4 →
      IsInwardAt ({z : ℂ | z.im + |z.re| ≤ 3 / 4} ×ˢ Iic (1 / 2 : ℝ)) p ((w, 0) - p) :=
      fun w hw => by
    refine .of_convex (convex_roof.prod (convex_Iic _)) ?_
    rw [interior_prod_eq, interior_Iic]
    exact ⟨lt_subset_interior_le (by fun_prop) continuous_const hw, by norm_num⟩
  have h1 : ∃ u, IsInwardAt ringSolid p u := by
    rw [ringSolid, union_prod]
    by_cases h : p.1 ∈ smallDisc
    · refine ⟨_, .union (.union (isInwardAt_of_notMem (isClosed_half.prod isClosed_univ)
        (fun h' => not_lt.2 h'.1 (bounds_of_mem_smallDisc h).1) _) (.of_convex
          ((convex_closedBall _ _).prod convex_univ) ?_)) (key (Complex.I / 4) (by norm_num))⟩
      rw [interior_prod_eq, interior_univ, smallDisc, interior_closedBall _ (by norm_num)]
      exact ⟨mem_ball_self (by norm_num), trivial⟩
    · refine ⟨_, .union (.union (.of_convex ((convex_halfSpace_im_le 0).prod convex_univ) ?_)
        (isInwardAt_of_notMem (isClosed_closedBall.prod isClosed_univ) (fun h' => h h'.1) _))
          (key (-Complex.I) (by norm_num))⟩
      rw [interior_prod_eq, interior_univ]
      exact ⟨lt_subset_interior_le Complex.continuous_im continuous_const (by simp), trivial⟩
  obtain ⟨u, hu⟩ := h1
  exact hu.hasFlatChartAt_frontier (by simp) isClosed_ringSolid hp

/-- The levels of the flat surface. -/
theorem mem_ringSurface {z : ℂ} {t : ℝ} : (z, t) ∈ ringSurface ↔ (‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) ∧
    (1 / 2 ≤ t ∧ (z.im = 0 ∨ z ∈ frontier smallDisc) ∨ t ≤ 1 / 2 ∧ z.im = tent z.re ∨
      t = 1 / 2 ∧ 0 < z.im ∧ z.im + |z.re| ≤ 3 / 4 ∧ z ∉ smallDisc) := by
  have h1 : frontier ({z : ℂ | z.im ≤ 0} ∪ smallDisc) = {z | z.im = 0} ∪ frontier smallDisc := by
    rw [frontier_union_of_disjoint isClosed_half isClosed_smallDisc (disjoint_left.2 fun z hz hz' =>
      not_lt.2 hz (bounds_of_mem_smallDisc hz').1), Complex.frontier_setOfPred_im_le]
  have h2 : {z : ℂ | z.im ≤ 0} ∪ smallDisc ∪ {z : ℂ | z.im + |z.re| ≤ 3 / 4} =
      {z | z.im ≤ tent z.re} := by
    ext z
    simp only [mem_union, mem_ofPred_eq, tent, le_max_iff, le_sub_iff_add_le]
    refine ⟨?_, fun h => h.imp_left .inl⟩
    rintro ((h | h) | h)
    exacts [.inl h, .inr (by linarith [bounds_of_mem_smallDisc h]), .inr h]
  rw [ringSurface, mem_inter_iff, mem_solidCylinder, and_comm, ringSolid,
    mem_frontier_step (isClosed_half.union isClosed_smallDisc) isClosed_roof, h1, h2, frontier_tent]
  refine and_congr_right fun _ => or_congr_right (or_congr_right (and_congr_right fun _ => ?_))
  simp only [mem_sdiff, mem_union, mem_ofPred_eq, not_or, not_le]
  tauto

variable {T J : DiskCob3 {-1, 1}} (hT : AddsDisc diameter T smallDisc)
  (hJ : ∀ z, z ∈ J.curve ↔ ‖z‖ ≤ 1 ∧ z.im = tent z.re)

include hT hJ in
/-- The flat surface is a cobordism from the real diameter with the boundary of the small disc to
the strand that runs around this disc. -/
theorem isCobordism_ringSurface : IsCobordism T J ringSurface := by
  have hT' : ∀ z, ‖z‖ ≤ 1 → (z ∈ T.curve ↔ z.im = 0 ∨ z ∈ frontier smallDisc) := fun z hz => by
    rw [hT.curve_eq, mem_union, mem_diameter, and_iff_right hz]
  refine .of_radial (isClosed_frontier.inter (isClosed_closedBall.prod isClosed_Icc))
    inter_subset_right ⟨1 / 2, by norm_num, fun z t ht ht' => ?_⟩
    ⟨1 / 2, by norm_num, fun z t ht ht' => ?_⟩ ?_ fun p hp hp' => ?_
  · rw [mem_ringSurface, hT.curve_eq, mem_union, mem_diameter]
    have h1 : z ∈ frontier smallDisc → ‖z‖ ≤ 1 := fun h =>
      (mem_ball_zero_iff.1 (hT.subset (hT.frontier_subset h))).le
    have h2 : ¬t ≤ 1 / 2 ∧ t ≠ 1 / 2 ∧ 1 / 2 ≤ t ∧ 0 ≤ t :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    tauto
  · rw [mem_ringSurface, hJ]
    have h2 : ¬1 / 2 ≤ t ∧ t ≠ 1 / 2 ∧ t ≤ 1 / 2 ∧ t ≤ 1 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    tauto
  · obtain ⟨r, hr, h1⟩ := exists_radial T
    obtain ⟨r', hr', h2⟩ := exists_radial J
    refine ⟨max (3 / 4) (max r r'), max_lt (by norm_num) (max_lt hr hr'),
      fun z t hz hz' ht ht' => ?_⟩
    rw [max_lt_iff, max_lt_iff] at hz
    rw [mem_ringSurface]
    have h3 : 0 < z.im → ¬z.im + |z.re| ≤ 3 / 4 := fun h h' => by
      linarith [Complex.norm_le_abs_re_add_abs_im z, abs_of_pos h]
    have h4 := h1 z hz.2.1 hz'
    have h5 := h2 z hz.2.2 hz'
    rw [hT' z hz'] at h4
    rw [hJ, and_iff_right hz'] at h5
    have h6 := le_total t (1 / 2)
    tauto
  · refine (hasFlatChartAt_ringSolid hp.1).of_inter_eq isOpen_openCylinder hp' ?_
    ext q
    exact and_congr_left fun hq => (and_iff_left (openCylinder_subset hq)).symm

/-- The plane, lifted over a disc: the disc is stretched over the wall over its boundary and the lid
of this wall. -/
theorem exists_lift (c : ℂ) {r s t : ℝ} (hr : 0 < r) (hst : s < t) : ∃ f : ℂ → ℂ × ℝ,
    Continuous f ∧ Function.Injective f ∧ (∀ z, r ≤ ‖z - c‖ → f z = (z, s)) ∧
      f '' closedBall c r = sphere c r ×ˢ Icc s t ∪ closedBall c r ×ˢ {t} := by
  let m : ℂ → ℝ := fun z => min 2 (max 1 (2 * (‖z - c‖ / r)))
  have hm1 : ∀ z, 1 ≤ m z := fun z => le_min one_le_two (le_max_left _ _)
  have hm : ∀ z, m z ≠ 0 := fun z => (one_pos.trans_le (hm1 z)).ne'
  have hmc : Continuous m := by fun_prop
  let f : ℂ → ℂ × ℝ := fun z => (c + (2 / m z) • (z - c), t - (t - s) * (m z - 1))
  have hts : t - s ≠ 0 := (sub_pos.2 hst).ne'
  have hout : ∀ z, r ≤ ‖z - c‖ → f z = (z, s) := fun z hz => by
    have h1 : m z = 2 := min_eq_left (le_max_of_le_right (by linarith [(one_le_div hr).2 hz]))
    refine Prod.ext ?_ ?_
    · simp [f, h1]
    · simp only [f, h1]
      ring
  have hlid : ∀ z, ‖z - c‖ ≤ r / 2 → f z = (c + (2 : ℝ) • (z - c), t) := fun z hz => by
    have h1 : m z = 1 := by
      have h2 : 2 * (‖z - c‖ / r) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hr]
        linarith
      simp only [m, max_eq_left h2]
      norm_num
    simp [f, h1]
  have hwall : ∀ z, r / 2 ≤ ‖z - c‖ → ‖z - c‖ ≤ r → m z = 2 * (‖z - c‖ / r) := fun z hz hz' => by
    have h2 : 1 ≤ 2 * (‖z - c‖ / r) := by
      rw [mul_div_assoc', one_le_div hr]
      linarith
    simp only [m, max_eq_right h2]
    exact min_eq_right (by linarith [(div_le_one hr).2 hz'])
  have hinj : Function.Injective f := fun z w h => by
    have h1 : m z = m w := by
      have := congrArg Prod.snd h
      simp only [f] at this
      exact sub_left_injective (mul_left_cancel₀ hts (sub_right_injective this))
    have h2 := add_right_injective c (congrArg Prod.fst h)
    rw [h1] at h2
    exact sub_left_injective (smul_right_injective ℂ (div_ne_zero two_ne_zero (hm w)) h2)
  refine ⟨f, by fun_prop (disch := exact hm _), hinj, hout, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_iff_norm] at hz
    rcases le_total ‖z - c‖ (r / 2) with h1 | h1
    · rw [hlid z h1]
      refine .inr ⟨?_, rfl⟩
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg two_pos.le]
      linarith
    · have h2 := hwall z h1 hz
      have h3 : 0 < ‖z - c‖ := (half_pos hr).trans_le h1
      refine .inl ⟨?_, ?_⟩
      · rw [mem_sphere_iff_norm]
        simp only [f, h2]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      · have h4 : m z - 1 ≤ 1 := by linarith [min_le_left 2 (max 1 (2 * (‖z - c‖ / r)))]
        have h5 := hm1 z
        simp only [f]
        constructor <;> nlinarith
  · rintro ⟨w, u⟩ (⟨hw, hu⟩ | ⟨hw, rfl⟩)
    · rw [mem_sphere_iff_norm] at hw
      set a := (1 + (t - u) / (t - s)) / 2 with ha
      have h1 : 0 ≤ (t - u) / (t - s) := div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hst).le
      have h2 : (t - u) / (t - s) ≤ 1 := (div_le_one (sub_pos.2 hst)).2 (by linarith [hu.1])
      have h3 : ‖a • (w - c)‖ = a * r := by
        rw [norm_smul, hw, Real.norm_of_nonneg (by linarith)]
      have h4 : c + a • (w - c) - c = a • (w - c) := add_sub_cancel_left _ _
      have h5 : m (c + a • (w - c)) = 2 * a := by
        rw [hwall, h4, h3, mul_div_cancel_right₀ _ hr.ne'] <;> rw [h4, h3] <;> nlinarith
      refine ⟨c + a • (w - c), ?_, Prod.ext ?_ ?_⟩
      · rw [mem_closedBall_iff_norm, h4, h3]
        nlinarith
      · have h6 : 2 / (2 * a) * a = 1 := by
          have : a ≠ 0 := by linarith
          field_simp
        simp only [f, h5, h4, smul_smul]
        rw [h6, one_smul, add_sub_cancel]
      · simp only [f, h5]
        rw [ha]
        field_simp
        ring
    · rw [mem_closedBall_iff_norm] at hw
      have h4 : c + (2⁻¹ : ℝ) • (w - c) - c = (2⁻¹ : ℝ) • (w - c) := add_sub_cancel_left _ _
      have h3 : ‖(2⁻¹ : ℝ) • (w - c)‖ = ‖w - c‖ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      refine ⟨c + (2⁻¹ : ℝ) • (w - c), ?_, ?_⟩
      · rw [mem_closedBall_iff_norm, h4, h3]
        linarith
      · rw [hlid _ (by rw [h4, h3]; linarith), h4, smul_inv_smul₀ two_ne_zero, add_sub_cancel]

theorem add_abs_lt_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 2) : z.im + |z.re| < 3 / 4 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h1
  have h2 := norm_nonneg z
  nlinarith [sq_abs z.re, abs_nonneg z.re, sq_nonneg (|z.re| - z.im)]

section Invariance

variable {g : ℂ ≃ₜ ℂ} (hg : ∀ z, 1 / 2 ≤ ‖z‖ → g z = z) (hg' : ∀ z, (g z).im = 0 ↔ z.im = 0)
include hg hg'

/-- A homeomorphism that keeps the real axis and fixes all points far away keeps the upper half of
the plane. -/
theorem im_pos_iff (z : ℂ) : 0 < (g z).im ↔ 0 < z.im := by
  have hc : Continuous fun z => (g z).im := Complex.continuous_im.comp g.continuous
  have h1 : ∀ z, 0 < z.im → 0 < (g z).im := fun z hz => by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := (convex_halfSpace_im_gt 0).isPreconnected.intermediate_value hz
      (show Complex.I ∈ {z : ℂ | 0 < z.im} by simp) hc.continuousOn
      (⟨h, by rw [hg _ (by norm_num)]; simp⟩ : (0 : ℝ) ∈ Icc (g z).im (g Complex.I).im)
    exact (ne_of_gt hw) ((hg' w).1 hw')
  have h2 : ∀ z, z.im < 0 → (g z).im < 0 := fun z hz => by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := (convex_halfSpace_im_lt 0).isPreconnected.intermediate_value
      (show -Complex.I ∈ {z : ℂ | z.im < 0} by simp) hz hc.continuousOn
      (⟨by rw [hg _ (by norm_num)]; simp, h⟩ : (0 : ℝ) ∈ Icc (g (-Complex.I)).im (g z).im)
    exact (ne_of_lt hw) ((hg' w).1 hw')
  refine ⟨fun h => ?_, h1 z⟩
  rcases lt_trichotomy z.im 0 with h3 | h3 | h3
  · exact absurd h (h2 z h3).not_gt
  · exact absurd ((hg' z).2 h3) h.ne'
  · exact h3

/-- The flat surface is kept by homeomorphisms that keep the real axis and the small disc. -/
theorem image_ringSurface (hgD : g '' smallDisc = smallDisc) :
    g.prodCongr (Homeomorph.refl ℝ) '' ringSurface = ringSurface := by
  have h1 : ∀ z, g z ∈ smallDisc ↔ z ∈ smallDisc := fun z => by
    conv_lhs => rw [← hgD, g.injective.mem_set_image]
  have h2 : ∀ z, g z ∈ frontier smallDisc ↔ z ∈ frontier smallDisc := fun z => by
    conv_lhs => rw [← hgD, ← g.image_frontier, g.injective.mem_set_image]
  have h3 : ∀ z, ‖z‖ < 1 / 2 → ‖g z‖ < 1 / 2 := fun z hz => by
    by_contra! h
    exact not_lt.2 h (by rwa [g.injective (hg _ h)])
  have h4 : ∀ z : ℂ, ‖z‖ < 1 / 2 → z.im ≠ tent z.re := fun z hz h => by
    have h5 := add_abs_lt_of_norm_lt hz
    have h6 := le_max_right 0 (3 / 4 - |z.re|)
    rw [tent] at h
    linarith
  ext ⟨w, t⟩
  obtain ⟨z, rfl⟩ := g.surjective w
  have h5 : (g z, t) = g.prodCongr (Homeomorph.refl ℝ) (z, t) := rfl
  conv_lhs => rw [h5, (Homeomorph.injective _).mem_set_image]
  rw [mem_ringSurface, mem_ringSurface, h1, h2, hg', im_pos_iff hg hg']
  rcases le_or_gt (1 / 2) ‖z‖ with h6 | h6
  · rw [hg z h6]
  · have h7 := h3 z h6
    rw [iff_false_intro (h4 z h6), iff_false_intro (h4 _ h7),
      iff_true_intro (add_abs_lt_of_norm_lt h6).le, iff_true_intro (add_abs_lt_of_norm_lt h7).le,
      iff_true_intro (show ‖z‖ ≤ 1 by linarith), iff_true_intro (show ‖g z‖ ≤ 1 by linarith)]

end Invariance

include hT hJ in
/-- **The birth of the circle followed by the flat surface is a disc.** -/
theorem nonempty_homeomorph_stack_ringSurface :
    Nonempty (stack (birthSurface diameter.curve smallDisc) ringSurface ≃ₜ
      closedBall (0 : ℂ) 1) := by
  obtain ⟨f, hf, hfi, hfo, hfd⟩ := exists_lift (Complex.I / 4) (r := 1 / 8) (s := 1 / 4)
    (t := 3 / 4) (by norm_num) (by norm_num)
  have hfo' : ∀ z ∉ smallDisc, f z = (z, 1 / 4) := fun z hz =>
    hfo z (not_le.1 fun h => hz (mem_closedBall_iff_norm.2 h)).le
  have aS := isArc_diameter
  have aJ := isArc_of_forall_mem_iff hJ
  have aL : IsArc ((fun x : ℝ => (⟨x, 0⟩ : ℂ)) '' Icc (-(3 / 4)) (3 / 4)) ⟨-(3 / 4), 0⟩
      ⟨3 / 4, 0⟩ :=
    .of_Icc (by norm_num) (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn fun x _ y _ h => congrArg Complex.re h
  -- the roof, lifted over the small disc
  set W : Set ℂ := {z | z.re ∈ Icc (-(3 / 4)) (3 / 4) ∧ z.im ∈ Icc 0 (3 / 4 - |z.re|)} with hW
  have dW := BordismPresentation.Model.Fill.isBallPair_between (a := -(3 / 4)) (b := 3 / 4)
    (u := fun _ => 0) (v := fun x => 3 / 4 - |x|) (by norm_num) continuousOn_const (by fun_prop)
    (fun x hx => by linarith [abs_le.2 hx]) fun x hx => by linarith [abs_lt.2 hx]
  have hDW : smallDisc ⊆ W := fun z hz => by
    have h1 := bounds_of_mem_smallDisc hz
    exact ⟨abs_le.1 (by linarith), by linarith, by linarith⟩
  have hfd' : ∀ p, p ∈ f '' smallDisc ↔
      p.1 ∈ frontier smallDisc ∧ p.2 ∈ Icc (1 / 4) (3 / 4) ∨ p.1 ∈ smallDisc ∧ p.2 = 3 / 4 := by
    intro p
    rw [smallDisc, frontier_closedBall _ (by norm_num), hfd]
    rfl
  have hfW : ∀ p, p ∈ f '' W ↔ p.1 ∈ W ∧ p.1 ∉ smallDisc ∧ p.2 = 1 / 4 ∨ p ∈ f '' smallDisc := by
    intro p
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h : z ∈ smallDisc
      · exact .inr (mem_image_of_mem f h)
      · rw [hfo' z h]
        exact .inl ⟨hz, h, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact ⟨p.1, h1, (hfo' _ h2).trans (Prod.ext rfl h3.symm)⟩
      · exact image_mono hDW h
  have dB : IsDiscAlong (f '' W) ({z | z ∈ W ∧ (z.im = 0 ∨ z.im = 3 / 4 - |z.re|)} ×ˢ {1 / 4}) := by
    have h1 : IsDiscAlong W {z | z ∈ W ∧ (z.im = 0 ∨ z.im = 3 / 4 - |z.re|)} :=
      ⟨_, dW, fun z hz => ⟨hz.1, .inr (.inr hz.2)⟩⟩
    refine (h1.image hf.continuousOn hfi.injOn).mono ?_
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    refine ⟨z, hz, hfo' z fun h => ?_⟩
    have h2 := bounds_of_mem_smallDisc h
    rcases hz.2 with h3 | h3 <;> linarith
  have hB2 : ∀ p ∈ f '' W, 1 / 4 ≤ p.2 := fun p hp => by
    rcases (hfW p).1 hp with h | h
    · exact h.2.2.ge
    · rcases (hfd' p).1 h with h | h
      · exact h.2.1
      · rw [h.2]
        norm_num
  have hlift : ∀ {A : Set ℂ} {x y : ℂ}, IsArc A x y →
      IsArc (A ×ˢ {1 / 4}) (x, 1 / 4) (y, (1 / 4 : ℝ)) := fun {A x y} h => by
    rw [prod_singleton]
    exact h.image (f := fun z => (z, (1 / 4 : ℝ))) (by fun_prop) fun z _ w _ h =>
      congrArg Prod.fst h
  have d1 := (isDiscAlong_strip aS (show (1 / 4 : ℝ) < 1 by norm_num)).union dB (hlift aL) (by
    rintro ⟨_, t⟩ ⟨⟨x, hx, rfl⟩, rfl⟩
    refine .inl ⟨⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, rfl⟩, .inl rfl⟩
    rw [abs_zero, add_zero]
    linarith [abs_le.2 hx]) (by
    rintro ⟨_, t⟩ ⟨⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨⟨hx, le_rfl, by linarith [abs_le.2 hx]⟩, .inl rfl⟩, rfl⟩) (by
    rintro p ⟨hp, hp'⟩
    have h1 := hp.1.2
    rcases (hfW p).1 hp' with h | h
    · exact ⟨⟨p.1.re, h.1.1, Complex.ext rfl h1.symm⟩, h.2.2⟩
    · have h2 : p.1 ∈ smallDisc :=
        ((hfd' p).1 h).elim (fun h => isClosed_smallDisc.frontier_subset h.1) fun h => h.1
      exact absurd h1 (bounds_of_mem_smallDisc h2).1.ne')
  have d2 := d1.union (isDiscAlong_strip aJ (show (0 : ℝ) < 1 / 4 by norm_num)) (hlift aJ) (by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    obtain ⟨hz, hz'⟩ := (hJ z).1 hz
    rcases max_cases 0 (3 / 4 - |z.re|) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [tent, h] at hz'
    · refine ⟨.inl (.inl ⟨⟨hz, hz'⟩, .inl rfl⟩), fun h1 => h1.2 ?_⟩
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := h1.1
      have h2 : |y| = 3 / 4 := (abs_le.2 hy).antisymm (sub_nonpos.1 h')
      rcases (abs_eq (by norm_num)).1 h2 with rfl | rfl
      exacts [.inr rfl, .inl rfl]
    · refine ⟨.inr ⟨⟨⟨abs_le.1 (by linarith), by linarith, hz'.le⟩, .inr hz'⟩, rfl⟩, fun h1 => ?_⟩
      obtain ⟨⟨y, -, rfl⟩, -⟩ := h1.1
      exact h'.ne hz') (fun p hp => .inl ⟨hp.1, .inr hp.2⟩) (by
    rintro p ⟨hp | hp, hp'⟩
    · exact ⟨hp'.1, hp'.2.2.antisymm hp.2.1⟩
    · exact ⟨hp'.1, hp'.2.2.antisymm (hB2 p hp)⟩)
  have key : stack (birthSurface diameter.curve smallDisc) ringSurface =
      diameter.curve ×ˢ Icc (1 / 4) 1 ∪ f '' W ∪ J.curve ×ˢ Icc 0 (1 / 4) := by
    ext ⟨z, t⟩
    have hJr : ‖z‖ ≤ 1 → (z ∈ J.curve ↔ z.im = tent z.re) := fun h => by rw [hJ, and_iff_right h]
    have hfr : z ∈ frontier smallDisc → z ∈ smallDisc := fun h =>
      isClosed_smallDisc.frontier_subset h
    have hD1 : z ∈ smallDisc → ‖z‖ ≤ 1 := fun h => (mem_ball_zero_iff.1 (hT.subset h)).le
    rw [EmbeddedCob3.mem_stack, mem_ringSurface, mem_union, mem_union, hfW, hfd']
    constructor
    · rintro (⟨⟨h0, h1, h2⟩, ⟨h3, h4 | h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact .inl (.inl ⟨⟨h0, h4⟩, by linarith, by linarith⟩)
      · exact .inl (.inr (.inr (.inl ⟨h4, by linarith, by linarith⟩)))
      · exact .inr ⟨(hJr h0).2 h4, by linarith, by linarith⟩
      · refine .inl (.inr (.inl ⟨⟨abs_le.1 (by linarith), h4.le, by linarith⟩, h6, by linarith⟩))
      · exact .inl (.inl ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩)
      · exact .inl (.inr (.inr (.inl ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩)))
      · exact .inl (.inr (.inr (.inr ⟨h1, by linarith [mem_singleton_iff.1 h2]⟩)))
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · have h3 : ‖z‖ ≤ 1 ∧ z.im = 0 := h1
        rcases le_total t (1 / 2) with h4 | h4
        · exact .inl ⟨⟨h3.1, by linarith [h2.1], by linarith⟩, .inl ⟨by linarith [h2.1], .inl h3.2⟩⟩
        · exact .inr (.inl ⟨h1, by linarith, by linarith [h2.2]⟩)
      · have h4 : z.im + |z.re| ≤ 3 / 4 := by linarith [h1.2.2]
        have h5 : t = 1 / 4 := h3
        refine .inl ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
        · linarith [Complex.norm_le_abs_re_add_abs_im z, abs_of_nonneg h1.2.1]
        · rcases h1.2.1.eq_or_lt with h6 | h6
          exacts [.inl ⟨by linarith, .inl h6.symm⟩, .inr (.inr ⟨by linarith, h6, h4, h2⟩)]
      · rcases le_total t (1 / 2) with h4 | h4
        · exact .inl ⟨⟨hD1 (hfr h1), by linarith [h2.1], by linarith⟩,
            .inl ⟨by linarith [h2.1], .inr h1⟩⟩
        · exact .inr (.inr (.inl ⟨h1, by linarith, by linarith [h2.2]⟩))
      · exact .inr (.inr (.inr ⟨h1, by
          rw [mem_singleton_iff]
          linarith⟩))
      · have h3 := (hJ z).1 h1
        exact .inl ⟨⟨h3.1, by linarith [h2.1], by linarith [h2.2]⟩,
          .inr (.inl ⟨by linarith [h2.2], h3.2⟩)⟩
  rw [key]
  exact d2.nonempty_homeomorph

end BarNatan.DiskCob3

end
