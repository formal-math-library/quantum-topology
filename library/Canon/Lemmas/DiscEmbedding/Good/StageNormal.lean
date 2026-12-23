/-
Normal coordinates of a stage.
-/
import Canon.Lemmas.DiscEmbedding.Good.StageNormal.Push
import Canon.Lemmas.DiscEmbedding.Grope.StageChart

/-!
# Normal coordinates of a stage

A stage whose tubes have radius `r₀` less than the tube radius `τ` of the tubed discs has normal
coordinates: at height `v` over a kept point of a disc lies the point of the thickened disc over
the point pushed out by `v.re` near the tubes; the parallel at height `v` of a tube joins its two
ends straight; over the punctured torus the real part of the height changes sign.

## Main definitions

* `DiscEmbedding.TubedDiscs.narrow`: tubed discs with thinner tubes.
* `DiscEmbedding.TubedDiscs.stageNormal`: the coordinates of a stage with thinner tubes.

## Main results

* `DiscEmbedding.TubedDiscs.continuous_stageNormal`, `stageNormal_zero`.
* `DiscEmbedding.TubedDiscs.stageNormal_kept`, `stageNormal_torus`: the coordinates off the tubes.
* `DiscEmbedding.TubedDiscs.exists_injOn_stageNormal`: thin enough they are injective.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- Clamps the two coordinates to `[-b, b]`. -/
def clampSquare (b : ℝ) (v : ℂ) : ℂ :=
  (max (-b) (min v.re b) : ℝ) + (max (-b) (min v.im b) : ℝ) * I

theorem clampSquare_of_le {b : ℝ} {v : ℂ} (hv : squareNorm v ≤ b) : clampSquare b v = v := by
  obtain ⟨h1, h2⟩ := max_le_iff.1 hv
  rw [abs_le] at h1 h2
  rw [clampSquare, min_eq_left h1.2, min_eq_left h2.2, max_eq_right h1.1, max_eq_right h2.1,
    re_add_im]

theorem abs_clampSquare {b : ℝ} (hb : 0 ≤ b) (v : ℂ) :
    |(clampSquare b v).re| ≤ b ∧ |(clampSquare b v).im| ≤ b := by
  constructor <;>
    · simp only [clampSquare, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem norm_clampSquare_le {b : ℝ} (hb : 0 ≤ b) (v : ℂ) : ‖clampSquare b v‖ ≤ 2 * b :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith [(abs_clampSquare hb v).1, (abs_clampSquare hb v).2])

theorem continuous_clampSquare (b : ℝ) : Continuous (clampSquare b) := by
  unfold clampSquare
  fun_prop

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι)

/-- The same tubed discs with thinner tubes. -/
@[simps toPlumbedDiscs torus height tubeRadius]
def narrow {r₀ : ℝ} (h : r₀ ∈ Ioo 0 T.tubeRadius) : TubedDiscs J M ι where
  __ := T
  tubeRadius := r₀
  tubeRadius_pos := ⟨h.1, h.2.trans T.tubeRadius_pos.2.1, h.2.trans T.tubeRadius_pos.2.2⟩
  torus_eq pq hpq a b ha hb := T.torus_eq pq hpq a b (ha.trans h.2.le) (hb.trans h.2.le)
  torus_mem_tube pq hpq pq' hpq' z a t ht ha :=
    T.torus_mem_tube pq hpq pq' hpq' z a t ht (ha.trans h.2.le)

/-- The room for the coordinates of a stage with tubes of radius `r₀`. -/
def normalBound (r₀ : ℝ) : ℝ :=
  min (min (T.tubeRadius - r₀) r₀) (min T.height (T.radius - T.height)) / 8

variable {r₀ : ℝ} (hr : r₀ ∈ Ioo 0 T.tubeRadius)

include hr in
theorem normalBound_pos : 0 < T.normalBound r₀ :=
  div_pos (lt_min (lt_min (sub_pos.2 hr.2) hr.1)
    (lt_min T.height_pos.1 (sub_pos.2 T.height_pos.2))) (by norm_num)

theorem normalBound_le : 8 * T.normalBound r₀ ≤ T.tubeRadius - r₀ ∧ 8 * T.normalBound r₀ ≤ r₀ ∧
    8 * T.normalBound r₀ ≤ T.height ∧ 8 * T.normalBound r₀ ≤ T.radius - T.height := by
  have h : 8 * T.normalBound r₀ =
      min (min (T.tubeRadius - r₀) r₀) (min T.height (T.radius - T.height)) := by
    unfold normalBound
    ring
  rw [h]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

open Classical in
/-- The shift of the points of the disc `i` near its tubes at height `s`. -/
def keptPush (r₀ : ℝ) (i : ι) (s : ℝ) (x : ℂ) : ℂ :=
  x + ∑ pq ∈ T.pairs.filter fun pq => pq.1.1 = i,
    (radialPush r₀ T.tubeRadius s (x - pq.1.2) - (x - pq.1.2))

include hr in
/-- Off the tubes nothing moves. -/
theorem keptPush_of_far {i : ι} {x : ℂ} (s : ℝ)
    (hx : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖) :
    T.keptPush r₀ i s x = x := by
  classical
  rw [keptPush, Finset.sum_eq_zero, add_zero]
  intro pq h
  rw [Finset.mem_filter] at h
  rw [radialPush_of_ge hr.2 (hx pq h.1 h.2), sub_self]

include hr in
/-- Next to a tube a point moves radially. -/
theorem keptPush_of_near {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {x : ℂ} (s : ℝ)
    (hx : ‖x - pq.1.2‖ ≤ T.tubeRadius) :
    T.keptPush r₀ pq.1.1 s x = pq.1.2 + radialPush r₀ T.tubeRadius s (x - pq.1.2) := by
  classical
  rw [keptPush, Finset.sum_eq_single pq]
  · ring
  · intro pq' h' hne
    rw [Finset.mem_filter] at h'
    have hsep := (T.separated pq' h'.1 pq h).1 h'.2 hne
    rw [radialPush_of_ge hr.2, sub_self]
    linarith [T.tubeRadius_lt_radius, norm_sub_le_norm_sub_add_norm_sub pq'.1.2 x pq.1.2,
      norm_sub_rev x pq'.1.2]
  · exact fun h' => absurd (Finset.mem_filter.2
      (show pq ∈ T.pairs ∧ pq.1.1 = pq.1.1 from ⟨h, rfl⟩)) h'

include hr in
/-- A point of the kept disc either stays off the tubes or moves within the ball of one tube. -/
theorem keptPush_cases {i : ι} {x : ℂ} {s : ℝ} (hx : x ∈ (T.narrow hr).kept i)
    (hs : |s| ≤ T.normalBound r₀) :
    ((∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖) ∧ T.keptPush r₀ i s x = x) ∨
      ∃ pq ∈ T.pairs, pq.1.1 = i ∧ ‖x - pq.1.2‖ < T.tubeRadius ∧ r₀ ≤ ‖x - pq.1.2‖ ∧
        T.keptPush r₀ i s x = pq.1.2 + radialPush r₀ T.tubeRadius s (x - pq.1.2) ∧
        r₀ / 2 ≤ ‖T.keptPush r₀ i s x - pq.1.2‖ ∧
        ‖T.keptPush r₀ i s x - pq.1.2‖ < T.tubeRadius := by
  by_cases hf : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖
  · exact Or.inl ⟨hf, T.keptPush_of_far hr s hf⟩
  push Not at hf
  obtain ⟨pq, h, rfl, hlt⟩ := hf
  have hge : r₀ ≤ ‖x - pq.1.2‖ := hx.2 pq h rfl
  have he := T.keptPush_of_near hr h s hlt.le
  obtain ⟨hb1, hb2, -, -⟩ := T.normalBound_le (r₀ := r₀)
  have hb := T.normalBound_pos hr
  have hn := norm_radialPush (r₀ := r₀) (τ := T.tubeRadius) (s := s)
    (norm_pos_iff.1 (hr.1.trans_le hge)) (by linarith)
  obtain ⟨hc0, hc1⟩ := radialCut_mem (r₀ := r₀) (τ := T.tubeRadius) ‖x - pq.1.2‖
  have hsc : |s * radialCut r₀ T.tubeRadius ‖x - pq.1.2‖| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_of_le_one_right (abs_nonneg s) hc1
  refine Or.inr ⟨pq, h, rfl, hlt, hge, he, ?_, ?_⟩ <;> rw [he, add_sub_cancel_left, hn]
  · linarith [(abs_le.1 hsc).1]
  · have hd : 0 < T.tubeRadius - r₀ := sub_pos.2 hr.2
    have hcut : radialCut r₀ T.tubeRadius ‖x - pq.1.2‖ ≤
        (T.tubeRadius - ‖x - pq.1.2‖) / (T.tubeRadius - r₀) :=
      max_le (div_nonneg (by linarith) hd.le) (min_le_right _ _)
    calc ‖x - pq.1.2‖ + s * radialCut r₀ T.tubeRadius ‖x - pq.1.2‖
        ≤ ‖x - pq.1.2‖ + |s| * ((T.tubeRadius - ‖x - pq.1.2‖) / (T.tubeRadius - r₀)) :=
          add_le_add_right ((mul_le_mul_of_nonneg_right (le_abs_self s) hc0).trans
            (mul_le_mul_of_nonneg_left hcut (abs_nonneg s))) _
      _ < T.tubeRadius := by
          rw [mul_div_assoc', ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
          nlinarith

/-- Over the tube at height `v` the parallel at `t`. -/
def tubeHeight (t : ℝ) (v : ℂ) : ℂ :=
  (v.re + t / T.height * (T.height - 2 * v.re) : ℝ) + (v.im : ℝ) * I

/-- The parameters of a stage with tubes of radius `r₀`. -/
abbrev NormalParam (i : ι) : Type _ :=
  ↥((T.narrow hr).kept i) ⊕
    (Σ _ : {pq // pq ∈ T.pairs ∧ pq.1.1 = i},
      ↥(T.narrow hr).tubeDomain ⊕ ↥((T.narrow hr).squareAbout 0))

/-- The point of a parameter. -/
def paramPoint (i : ι) : T.NormalParam hr i → M
  | .inl x => T.toFun i (x, 0)
  | .inr ⟨q, .inl k⟩ => (T.narrow hr).tubePoint q.1 k
  | .inr ⟨q, .inr z⟩ => T.torus q.1 (z, 0)

/-- The point at height `v` over a parameter. -/
def paramNormal (i : ι) : T.NormalParam hr i × ℂ → M
  | (.inl x, v) => T.toFun i (T.keptPush r₀ i (clampSquare (T.normalBound r₀) v).re x,
      clampSquare (T.normalBound r₀) v)
  | (.inr ⟨q, .inl k⟩, v) => T.toFun q.1.1.1
      (q.1.1.2 + radialPush r₀ T.tubeRadius (clampSquare (T.normalBound r₀) v).re (k : ℂ × ℝ).1,
        T.tubeHeight (k : ℂ × ℝ).2 (clampSquare (T.normalBound r₀) v))
  | (.inr ⟨q, .inr z⟩, v) => T.torus q.1
      (radialPush r₀ T.tubeRadius (clampSquare (T.normalBound r₀) v).re (z : ℂ),
        negRe (clampSquare (T.normalBound r₀) v))

theorem finite_tubeIndex (i : ι) : Finite {pq // pq ∈ T.pairs ∧ pq.1.1 = i} :=
  (T.pairs.finite_toSet.subset fun _ h => h.1).to_subtype

theorem compactSpace_param (i : ι) : CompactSpace (T.NormalParam hr i) := by
  have := isCompact_iff_compactSpace.1 ((T.narrow hr).isCompact_kept i)
  have := isCompact_iff_compactSpace.1 ((isCompact_sphere (0 : ℂ) r₀).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T.height)))
  have : CompactSpace ↥(T.narrow hr).tubeDomain := this
  have := isCompact_iff_compactSpace.1 ((T.narrow hr).isCompact_squareAbout 0)
  have := T.finite_tubeIndex i
  infer_instance

theorem range_paramPoint (i : ι) : range (T.paramPoint hr i) = (T.narrow hr).stage i := by
  ext y
  rw [(T.narrow hr).mem_stage_iff]
  constructor
  · rintro ⟨x | ⟨q, k | z⟩, rfl⟩
    · exact Or.inl ⟨x, x.2, rfl⟩
    · exact Or.inr ⟨q.1, q.2.1, q.2.2, Or.inl ⟨k, k.2, rfl⟩⟩
    · exact Or.inr ⟨q.1, q.2.1, q.2.2, Or.inr ⟨z, z.2.1, rfl⟩⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨pq, h, hi, ⟨k, hk, rfl⟩ | hy⟩)
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨⟨pq, h, hi⟩, .inl ⟨k, hk⟩⟩, rfl⟩
    · rw [(T.narrow hr).punctured_eq (pq := pq) h 0] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨.inr ⟨⟨pq, h, hi⟩, .inr ⟨z, hz⟩⟩, rfl⟩

/-- The parameters map onto the stage. -/
def paramStage (i : ι) (q : T.NormalParam hr i) : ↥((T.narrow hr).stage i) :=
  ⟨T.paramPoint hr i q, T.range_paramPoint hr i ▸ mem_range_self q⟩

theorem surjective_paramStage (i : ι) : Surjective (T.paramStage hr i) := fun y => by
  obtain ⟨q, hq⟩ : (y : M) ∈ range (T.paramPoint hr i) := by
    rw [T.range_paramPoint hr i]
    exact y.2
  exact ⟨q, Subtype.ext hq⟩

/-- **Normal coordinates of a stage** with tubes of radius `r₀`. -/
def stageNormal (i : ι) (u : ↥((T.narrow hr).stage i) × ℂ) : M :=
  T.paramNormal hr i (surjInv (T.surjective_paramStage hr i) u.1, u.2)

theorem norm_tubeHeight_lt {t : ℝ} (ht : t ∈ Icc 0 T.height) {v : ℂ}
    (hv : |v.re| ≤ T.normalBound r₀) (hv' : |v.im| ≤ T.normalBound r₀) (hb : 0 < T.normalBound r₀) :
    ‖T.tubeHeight t v‖ < T.radius := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  obtain ⟨-, -, h3, h4⟩ := T.normalBound_le (r₀ := r₀)
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have h0 : 0 ≤ t / T.height ∧ t / T.height ≤ 1 :=
    ⟨div_nonneg ht.1 T.height_pos.1.le, (div_le_one T.height_pos.1).2 ht.2⟩
  have h1 : |v.re + t / T.height * (T.height - 2 * v.re)| ≤
      T.height + T.normalBound r₀ := by
    rw [abs_le]
    constructor <;> nlinarith
  simp only [tubeHeight, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  linarith

include hr in
/-- The point pushed on a tube stays in its box. -/
theorem norm_push_tube {a : ℂ} (ha : ‖a‖ = r₀) {s : ℝ} (hs : |s| ≤ T.normalBound r₀) :
    ‖radialPush r₀ T.tubeRadius s a‖ = r₀ + s ∧ r₀ + s ≤ T.tubeRadius := by
  obtain ⟨h1, h2, -, -⟩ := T.normalBound_le (r₀ := r₀)
  have hb := T.normalBound_pos hr
  rw [norm_radialPush (norm_pos_iff.1 (ha ▸ hr.1)) (by rw [ha]; linarith), ha,
    radialCut_self hr.2, mul_one]
  exact ⟨rfl, by linarith [(abs_le.1 hs).2]⟩

include hr in
/-- A kept point moves inside the disc. -/
theorem keptPush_mem {i : ι} {x : ℂ} {s : ℝ} (hx : x ∈ (T.narrow hr).kept i)
    (hs : |s| ≤ T.normalBound r₀) : T.keptPush r₀ i s x ∈ closedBall (0 : ℂ) 1 := by
  rcases T.keptPush_cases hr hx hs with ⟨-, he⟩ | ⟨pq, h, rfl, -, -, -, -, hlt⟩
  · rw [he]
    exact mem_closedBall_zero_iff.2 hx.1
  · refine mem_closedBall_zero_iff.2 ?_
    linarith [norm_le_norm_add_norm_sub' (T.keptPush r₀ pq.1.1 s x) pq.1.2, (T.norm_pairs pq h).1,
      T.tubeRadius_lt_radius]

theorem continuous_paramNormal (i : ι) : Continuous (T.paramNormal hr i) := by
  have hb := T.normalBound_pos hr
  obtain ⟨hb1, hb2, hb3, hb4⟩ := T.normalBound_le (r₀ := r₀)
  set b := T.normalBound r₀
  have hc : Continuous fun v : ℂ => clampSquare b v := continuous_clampSquare b
  have hkept : Continuous fun u : ↥((T.narrow hr).kept i) × ℂ =>
      T.paramNormal hr i (Sum.inl u.1, u.2) := by
    refine (T.continuousOn_toFun i).comp_continuous ?_ fun u => T.mk_mem_domain
      (T.keptPush_mem hr u.1.2 (abs_clampSquare hb.le u.2).1) ?_
    · refine Continuous.prodMk ?_ (hc.comp continuous_snd)
      unfold keptPush
      refine (continuous_subtype_val.comp continuous_fst).add (continuous_finsetSum _ fun pq hpq => ?_)
      refine Continuous.sub ?_ (by fun_prop)
      refine continuousOn_radialPush.comp_continuous
        (f := fun u : ↥((T.narrow hr).kept i) × ℂ => ((clampSquare b u.2).re, (u.1 : ℂ) - pq.1.2))
        (by fun_prop) fun u => ?_
      classical
      rw [Finset.mem_filter] at hpq
      exact norm_pos_iff.1 (hr.1.trans_le (u.1.2.2 pq hpq.1 hpq.2))
    · linarith [norm_clampSquare_le hb.le u.2, T.height_pos.1]
  have htube : ∀ q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}, Continuous fun u : ↥(T.narrow hr).tubeDomain × ℂ =>
      T.paramNormal hr i (Sum.inr ⟨q, Sum.inl u.1⟩, u.2) := by
    intro q
    refine (T.continuousOn_toFun _).comp_continuous ?_ fun u => T.mk_mem_domain
      (PlumbedDiscs.add_mem_closedBall_fst q.2.1 ?_)
      (T.norm_tubeHeight_lt u.1.2.2 (abs_clampSquare hb.le u.2).1 (abs_clampSquare hb.le u.2).2 hb)
    · refine Continuous.prodMk (continuous_const.add ?_) ?_
      · refine continuousOn_radialPush.comp_continuous
          (f := fun u : ↥(T.narrow hr).tubeDomain × ℂ => ((clampSquare b u.2).re, (u.1 : ℂ × ℝ).1))
          (by fun_prop) fun u => ?_
        exact norm_pos_iff.1 (hr.1.trans_eq (mem_sphere_zero_iff_norm.1 u.1.2.1).symm)
      · unfold tubeHeight
        fun_prop
    · obtain ⟨h1, h2⟩ := T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 u.1.2.1)
        (abs_clampSquare hb.le u.2).1
      rw [h1]
      exact h2.trans_lt T.tubeRadius_lt_radius
  have htorus : ∀ q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}, Continuous fun u : ↥((T.narrow hr).squareAbout 0) × ℂ =>
      T.paramNormal hr i (Sum.inr ⟨q, Sum.inr u.1⟩, u.2) := by
    intro q
    refine (T.isTube_torus _ q.2.1).contMDiff.continuous.comp (Continuous.prodMk ?_
      (negRe.continuous.comp (hc.comp continuous_snd)))
    refine continuousOn_radialPush.comp_continuous
      (f := fun u : ↥((T.narrow hr).squareAbout 0) × ℂ => ((clampSquare b u.2).re, (u.1 : ℂ)))
      (by fun_prop) fun u => ?_
    have h := u.1.2.1 0 (zero_mem _)
    simp only [sub_zero, narrow_tubeRadius] at h
    exact norm_pos_iff.1 (hr.1.trans_le h)
  have : T.paramNormal hr i = Sum.elim (fun u => T.paramNormal hr i (Sum.inl u.1, u.2))
      (fun u => T.paramNormal hr i (Sum.inr u.1, u.2)) ∘ Homeomorph.sumProdDistrib := by
    funext u
    rcases u with ⟨x | y, v⟩ <;> rfl
  rw [this]
  refine (Continuous.sumElim hkept ?_).comp Homeomorph.sumProdDistrib.continuous
  have hfibre : ∀ q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}, Continuous
      fun w : (↥(T.narrow hr).tubeDomain ⊕ ↥((T.narrow hr).squareAbout 0)) × ℂ =>
        T.paramNormal hr i (Sum.inr ⟨q, w.1⟩, w.2) := by
    intro q
    refine Continuous.congr (((htube q).sumElim (htorus q)).comp
      (Homeomorph.sumProdDistrib (X := ↥(T.narrow hr).tubeDomain)
        (Y := ↥((T.narrow hr).squareAbout 0)) (Z := ℂ)).continuous) fun u => ?_
    rcases u with ⟨x | y, v⟩ <;> rfl
  refine Continuous.congr ((continuous_sigma (f := fun w : Σ _ : {pq // pq ∈ T.pairs ∧ pq.1.1 = i},
    (↥(T.narrow hr).tubeDomain ⊕ ↥((T.narrow hr).squareAbout 0)) × ℂ =>
      T.paramNormal hr i (Sum.inr ⟨w.1, w.2.1⟩, w.2.2)) hfibre).comp (Homeomorph.sigmaProdDistrib
    (Y := ℂ) (X := fun _ : {pq // pq ∈ T.pairs ∧ pq.1.1 = i} =>
      ↥(T.narrow hr).tubeDomain ⊕ ↥((T.narrow hr).squareAbout 0))).continuous) fun u => ?_
  rcases u with ⟨⟨q, w⟩, v⟩
  rfl

include hr in
/-- The pushes of two heights at distances `r ≥ r₀` and `r₀` agree only at `r₀`, the first height
being at least the second. -/
theorem eq_of_norm_push {r s s' : ℝ} (hrr : r₀ ≤ r) (hs : |s| ≤ T.normalBound r₀)
    (he : r + s * radialCut r₀ T.tubeRadius r = r₀ + s') (hle : s' ≤ s) : r = r₀ ∧ s' = s := by
  obtain ⟨h1, -, -, -⟩ := T.normalBound_le (r₀ := r₀)
  have hb := T.normalBound_pos hr
  have hd : 0 < T.tubeRadius - r₀ := sub_pos.2 hr.2
  have hl := abs_radialCut_sub_le hr.2 r r₀
  rw [radialCut_self hr.2, abs_of_nonneg (sub_nonneg.2 hrr), le_div_iff₀ hd] at hl
  obtain ⟨hl1, hl2⟩ := abs_le.1 (le_refl |radialCut r₀ T.tubeRadius r - 1|)
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hr' : r = r₀ := by
    by_contra hne
    have : 0 < r - r₀ := sub_pos.2 (lt_of_le_of_ne hrr (Ne.symm hne))
    nlinarith [abs_nonneg (radialCut r₀ T.tubeRadius r - 1)]
  refine ⟨hr', ?_⟩
  rw [hr', radialCut_self hr.2] at he
  linarith

/-- A point on one tube or torus and one on another are different. -/
theorem tubeIndex_eq {i : ι} {q q' : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}} {y : M}
    (hy : y ∈ (T.narrow hr).tube q.1 ∨ y ∈ (T.narrow hr).punctured q.1)
    (hy' : y ∈ (T.narrow hr).tube q'.1 ∨ y ∈ (T.narrow hr).punctured q'.1) : q = q' :=
  Subtype.ext ((T.narrow hr).eq_of_mem_tube_or_punctured q.2.1 q'.2.1 hy hy')

/-- A tube meets its torus at its top. -/
theorem eq_of_tube_torus {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {k : ℂ × ℝ} {z : ℂ}
    (hk : k ∈ (T.narrow hr).tubeDomain) (hz : z ∈ (T.narrow hr).squareAbout 0)
    (he : (T.narrow hr).tubePoint pq k = T.torus pq (z, 0)) : k.2 = T.height ∧ z = k.1 := by
  have hk1 : ‖k.1‖ = r₀ := mem_sphere_zero_iff_norm.1 hk.1
  obtain ⟨-, ht, l, hl, hzl⟩ := (T.narrow hr).torus_mem_tube pq h pq h z k.1 k.2 hk.2 hk1.le he.symm
  refine ⟨ht, ?_⟩
  have h14 : ‖k.1‖ < 1 / 4 := hk1.trans_lt (hr.2.trans T.tubeRadius_pos.2.2)
  have hre := abs_re_le_norm k.1
  have him := abs_im_le_norm k.1
  have hl' : l = z - k.1 := by rw [← hzl]; ring
  obtain ⟨-, hz1, hz2⟩ := hz
  rw [sub_zero] at hz1 hz2
  have h0 : l = 0 := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    have hbnd : |l.re| < 1 ∧ |l.im| < 1 := by
      rw [hl', sub_re, sub_im]
      exact ⟨(abs_sub _ _).trans_lt (by linarith), (abs_sub _ _).trans_lt (by linarith)⟩
    have hz0 : ∀ j : ℤ, |(j : ℝ)| < 1 → j = 0 := fun j hj => by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hj
      exact Int.abs_lt_one_iff.1 hj
    exact Complex.ext (by rw [hm, hz0 m (hm ▸ hbnd.1)]; simp)
      (by rw [hn, hz0 n (hn ▸ hbnd.2)]; simp)
  rw [h0] at hl'
  exact sub_eq_zero.1 hl'.symm

theorem tubeHeight_zero (v : ℂ) : T.tubeHeight 0 v = v := by
  simp [tubeHeight, re_add_im]

theorem tubeHeight_height (v : ℂ) : T.tubeHeight T.height v = T.height + negRe v := by
  refine Complex.ext ?_ ?_
  · simp [tubeHeight, negRe_re, div_self T.height_pos.1.ne']
    ring
  · simp [tubeHeight, negRe_im]

/-- A kept point meets only the foot of a tube. -/
theorem eq_of_kept_tubePoint {i : ι} {q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}} {x : ℂ} {k : ℂ × ℝ}
    (hx : x ∈ (T.narrow hr).kept i) (hk : k ∈ (T.narrow hr).tubeDomain)
    (he : T.toFun i (x, 0) = (T.narrow hr).tubePoint q.1 k) : x = q.1.1.2 + k.1 ∧ k.2 = 0 :=
  ((T.narrow hr).eq_of_kept_tube q.2.1 hx (mem_sphere_zero_iff_norm.1 hk.1) hk.2 he).2

/-- The coordinates respect the identifications of the parameters. -/
theorem paramNormal_eq_of_paramPoint_eq (i : ι) {p p' : T.NormalParam hr i} (v : ℂ)
    (he : T.paramPoint hr i p = T.paramPoint hr i p') :
    T.paramNormal hr i (p, v) = T.paramNormal hr i (p', v) := by
  obtain ⟨hb1, hb2, -, -⟩ := T.normalBound_le (r₀ := r₀)
  have hb := T.normalBound_pos hr
  set w := clampSquare (T.normalBound r₀) v with hw
  have foot : ∀ (x : ↥((T.narrow hr).kept i)) (q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i})
      (k : ↥(T.narrow hr).tubeDomain), T.toFun i (x, 0) = (T.narrow hr).tubePoint q.1 k →
      T.paramNormal hr i (.inl x, v) = T.paramNormal hr i (.inr ⟨q, .inl k⟩, v) := by
    rintro x ⟨pq, hpq, rfl⟩ k he
    obtain ⟨hx, ht⟩ := T.eq_of_kept_tubePoint hr (q := ⟨pq, hpq, rfl⟩) x.2 k.2 he
    have hk : ‖(k : ℂ × ℝ).1‖ = r₀ := mem_sphere_zero_iff_norm.1 k.2.1
    show T.toFun pq.1.1 (T.keptPush r₀ pq.1.1 w.re x, w) = T.toFun pq.1.1
      (pq.1.2 + radialPush r₀ T.tubeRadius w.re (k : ℂ × ℝ).1, T.tubeHeight (k : ℂ × ℝ).2 w)
    rw [T.keptPush_of_near hr hpq w.re (by rw [hx, add_sub_cancel_left, hk]; exact hr.2.le), hx,
      add_sub_cancel_left, ht, T.tubeHeight_zero]
  have top : ∀ (q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}) (k : ↥(T.narrow hr).tubeDomain)
      (z : ↥((T.narrow hr).squareAbout 0)),
      (T.narrow hr).tubePoint q.1 k = T.torus q.1 (z, 0) →
      T.paramNormal hr i (.inr ⟨q, .inl k⟩, v) = T.paramNormal hr i (.inr ⟨q, .inr z⟩, v) := by
    intro q k z he
    obtain ⟨ht, hz⟩ := T.eq_of_tube_torus hr q.2.1 k.2 z.2 he
    have hk : ‖(k : ℂ × ℝ).1‖ = r₀ := mem_sphere_zero_iff_norm.1 k.2.1
    obtain ⟨hn, hnle⟩ := T.norm_push_tube hr hk (s := w.re) (abs_clampSquare hb.le v).1
    show T.toFun q.1.1.1 (q.1.1.2 + radialPush r₀ T.tubeRadius w.re (k : ℂ × ℝ).1,
        T.tubeHeight (k : ℂ × ℝ).2 w) =
      T.torus q.1 (radialPush r₀ T.tubeRadius w.re (z : ℂ), negRe w)
    rw [hz, ht, T.tubeHeight_height, T.torus_eq q.1 q.2.1 _ _ (hn.trans_le hnle) ?_]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [negRe_re, negRe_im, abs_neg]
    linarith [(abs_clampSquare hb.le v).1, (abs_clampSquare hb.le v).2, hr.1]
  rcases p with x | ⟨q, k | z⟩ <;> rcases p' with x' | ⟨q', k' | z'⟩ <;>
    simp only [paramPoint] at he
  · rw [Subtype.ext ((T.narrow hr).eq_of_kept x.2 x'.2 he).2]
  · exact foot x q' k' he
  · exact absurd he ((T.narrow hr).kept_ne_punctured q'.2.1 x.2 z'.2.1)
  · exact (foot x' q k he.symm).symm
  · obtain rfl := T.tubeIndex_eq hr (Or.inl ⟨k, k.2, rfl⟩) (Or.inl ⟨k', k'.2, he.symm⟩)
    rw [Subtype.ext ((T.narrow hr).injOn_tubePoint q.2.1 k.2 k'.2 he)]
  · obtain rfl := T.tubeIndex_eq hr (Or.inl ⟨k, k.2, rfl⟩) (Or.inr ⟨z', z'.2.1, he.symm⟩)
    exact top q k z' he
  · exact absurd he.symm ((T.narrow hr).kept_ne_punctured q.2.1 x'.2 z.2.1)
  · obtain rfl := T.tubeIndex_eq hr (Or.inr ⟨z, z.2.1, rfl⟩) (Or.inl ⟨k', k'.2, he.symm⟩)
    exact (top q k' z he.symm).symm
  · obtain rfl := T.tubeIndex_eq hr (Or.inr ⟨z, z.2.1, rfl⟩) (Or.inr ⟨z', z'.2.1, he.symm⟩)
    obtain ⟨-, hl⟩ := ((T.isTube_torus _ q.2.1).eq_iff _ _).1 he
    rcases eq_or_ne ((z' : ℂ) - z) 0 with h0 | h0
    · rw [Subtype.ext (sub_eq_zero.1 h0).symm]
    have h1 := one_le_norm_of_mem_gaussLattice hl h0
    have hfar : ∀ z : ↥((T.narrow hr).squareAbout 0), ∀ z' : ↥((T.narrow hr).squareAbout 0),
        (z' : ℂ) - z ∈ gaussLattice → (z' : ℂ) - z ≠ 0 → T.tubeRadius ≤ ‖(z : ℂ)‖ := by
      intro z z' hl hne
      have hz := z.2.2
      have hz' := z'.2.2
      simp only [sub_zero] at hz hz'
      by_contra hlt
      rw [not_le] at hlt
      refine hne (eq_zero_of_mem_gaussLattice_of_abs_le hl ?_ ?_)
      all_goals
        obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
        have hz0 : ∀ j : ℤ, |(j : ℝ)| < 1 → (j : ℝ) = 0 := fun j hj => by
          rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hj
          simp [Int.abs_lt_one_iff.1 hj]
        have hbre : |((z' : ℂ) - z).re| < 1 := by
          rw [sub_re]
          exact (abs_sub _ _).trans_lt (by
            linarith [abs_re_le_norm (z : ℂ), hz'.1, T.tubeRadius_pos.2.2])
        have hbim : |((z' : ℂ) - z).im| < 1 := by
          rw [sub_im]
          exact (abs_sub _ _).trans_lt (by
            linarith [abs_im_le_norm (z : ℂ), hz'.2, T.tubeRadius_pos.2.2])
      · rw [hm, hz0 m (hm ▸ hbre)]; norm_num
      · rw [hn, hz0 n (hn ▸ hbim)]; norm_num
    have hz := hfar z z' hl h0
    have hz' := hfar z' z (by simpa using neg_mem hl) (fun h => h0 (by linear_combination -h))
    show T.torus q.1 (radialPush r₀ T.tubeRadius w.re (z : ℂ), negRe w) =
      T.torus q.1 (radialPush r₀ T.tubeRadius w.re (z' : ℂ), negRe w)
    rw [radialPush_of_ge hr.2 hz, radialPush_of_ge hr.2 hz']
    exact ((T.isTube_torus _ q.2.1).eq_iff _ _).2 ⟨rfl, hl⟩

/-- The coordinates over a parameter. -/
theorem stageNormal_paramStage (i : ι) (q : T.NormalParam hr i) (v : ℂ) :
    T.stageNormal hr i (T.paramStage hr i q, v) = T.paramNormal hr i (q, v) :=
  T.paramNormal_eq_of_paramPoint_eq hr i v
    (congrArg Subtype.val (surjInv_eq (T.surjective_paramStage hr i) (T.paramStage hr i q)))

/-- At height zero lies the parameter's point. -/
theorem paramNormal_zero (i : ι) (q : T.NormalParam hr i) :
    T.paramNormal hr i (q, 0) = T.paramPoint hr i q := by
  have h0 : clampSquare (T.normalBound r₀) (0 : ℂ) = 0 :=
    clampSquare_of_le (by simp [squareNorm, (T.normalBound_pos hr).le])
  rcases q with x | ⟨q, k | z⟩
  · simp [paramNormal, paramPoint, keptPush, radialPush_zero, h0]
  · show T.toFun q.1.1.1 (q.1.1.2 + radialPush r₀ T.tubeRadius
        (clampSquare (T.normalBound r₀) 0).re (k : ℂ × ℝ).1,
        T.tubeHeight (k : ℂ × ℝ).2 (clampSquare (T.normalBound r₀) 0)) =
      T.toFun q.1.1.1 (q.1.1.2 + (k : ℂ × ℝ).1, ((k : ℂ × ℝ).2 : ℂ))
    rw [h0, zero_re, radialPush_zero]
    congr 2
    refine Complex.ext ?_ ?_ <;> simp [tubeHeight]
    field_simp [T.height_pos.1.ne']
  · simp [paramNormal, paramPoint, radialPush_zero, h0, show negRe 0 = 0 by simp [negRe]]

/-- **The coordinates are continuous.** -/
theorem continuous_stageNormal [T2Space M] (i : ι) : Continuous (T.stageNormal hr i) := by
  have := T.compactSpace_param hr i
  refine continuous_descend ?_ (T.surjective_paramStage hr i) (T.continuous_paramNormal hr i)
    fun q v => T.stageNormal_paramStage hr i q v
  refine Continuous.subtype_mk ?_ _
  have h := (T.continuous_paramNormal hr i).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  exact h.congr fun q => T.paramNormal_zero hr i q

/-- Over the stage itself the coordinates are the inclusion. -/
theorem stageNormal_zero (i : ι) (y : ↥((T.narrow hr).stage i)) :
    T.stageNormal hr i (y, 0) = y := by
  obtain ⟨q, rfl⟩ := T.surjective_paramStage hr i y
  rw [T.stageNormal_paramStage hr i q 0, T.paramNormal_zero hr i q]
  rfl

/-- Over a kept point off the tubes the coordinates are those of the thickened disc. -/
theorem stageNormal_kept {i : ι} {x : ℂ} (hx : x ∈ (T.narrow hr).kept i)
    (hfar : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖) {v : ℂ}
    (hv : squareNorm v ≤ T.normalBound r₀) (hy : T.toFun i (x, 0) ∈ (T.narrow hr).stage i) :
    T.stageNormal hr i (⟨_, hy⟩, v) = T.toFun i (x, v) := by
  rw [show (⟨T.toFun i (x, 0), hy⟩ : ↥((T.narrow hr).stage i)) =
      T.paramStage hr i (.inl ⟨x, hx⟩) from rfl, T.stageNormal_paramStage hr i _ v]
  show T.toFun i (T.keptPush r₀ i (clampSquare (T.normalBound r₀) v).re x,
    clampSquare (T.normalBound r₀) v) = _
  rw [clampSquare_of_le hv, T.keptPush_of_far hr _ hfar]

/-- Near the boundary circle of a disc no point lies near a tube. -/
theorem tubeRadius_le_of_collar {i : ι} {x : ℂ} (hx : 1 - (T.radius - T.tubeRadius) ≤ ‖x‖) :
    ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius ≤ ‖x - pq.1.2‖ := fun pq h _ => by
  linarith [norm_sub_norm_le x pq.1.2, (T.norm_pairs pq h).1]

/-- Over a point of a torus away from its puncture the coordinates are those of the torus with the
real part of the height reversed. -/
theorem stageNormal_torus {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {i : ι} (hi : pq.1.1 = i)
    {z : ℂ} (hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) {v : ℂ}
    (hv : squareNorm v ≤ T.normalBound r₀) (hy : T.torus pq (z, 0) ∈ (T.narrow hr).stage i) :
    T.stageNormal hr i (⟨_, hy⟩, v) = T.torus pq (z, negRe v) := by
  set l : ℂ := (round z.re : ℂ) + (round z.im : ℂ) * I
  have hl : l ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨round z.re, by simp [l]⟩, round z.im, by simp [l]⟩
  have hsq : z - l ∈ (T.narrow hr).squareAbout 0 := by
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · rw [sub_sub]
      exact (hr.2.le.trans (hz (l + m) (add_mem hl hm)))
    · rw [sub_zero, show (z - l).re = z.re - round z.re by simp [l]]
      exact abs_sub_round _
    · rw [sub_zero, show (z - l).im = z.im - round z.im by simp [l]]
      exact abs_sub_round _
  have hper : ∀ w : ℂ, T.torus pq (z - l, w) = T.torus pq (z, w) := fun w =>
    ((T.isTube_torus pq h).eq_iff _ _).2 ⟨rfl, by simpa using hl⟩
  rw [show (⟨T.torus pq (z, 0), hy⟩ : ↥((T.narrow hr).stage i)) =
      T.paramStage hr i (.inr ⟨⟨pq, h, hi⟩, .inr ⟨z - l, hsq⟩⟩) from Subtype.ext (hper 0).symm,
    T.stageNormal_paramStage hr i _ v]
  show T.torus pq (radialPush r₀ T.tubeRadius (clampSquare (T.normalBound r₀) v).re (z - l),
    negRe (clampSquare (T.normalBound r₀) v)) = _
  rw [clampSquare_of_le hv, radialPush_of_ge hr.2 (hz l hl), hper]

/-- Two kept points have one point over them only when they and the heights are equal. -/
theorem eq_of_paramNormal_kept {i : ι} {x x' : ℂ} (hx : x ∈ (T.narrow hr).kept i)
    (hx' : x' ∈ (T.narrow hr).kept i) {v v' : ℂ} (hv : squareNorm v < T.normalBound r₀)
    (hv' : squareNorm v' < T.normalBound r₀)
    (he : T.toFun i (T.keptPush r₀ i v.re x, v) = T.toFun i (T.keptPush r₀ i v'.re x', v')) :
    x = x' ∧ v = v' := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := T.normalBound_le (r₀ := r₀)
  have hs : |v.re| ≤ T.normalBound r₀ := ((le_max_left _ _).trans_lt hv).le
  have hs' : |v'.re| ≤ T.normalBound r₀ := ((le_max_left _ _).trans_lt hv').le
  have hn : ∀ {u : ℂ}, squareNorm u < T.normalBound r₀ → ‖u‖ < r₀ / 2 ∧ ‖u‖ < T.radius :=
    fun {u} hu => by
      have h2 : ‖u‖ < 2 * T.normalBound r₀ := (Complex.norm_le_abs_re_add_abs_im u).trans_lt
        (by linarith [(le_max_left |u.re| |u.im|).trans_lt hu,
          (le_max_right |u.re| |u.im|).trans_lt hu])
      exact ⟨by linarith [hr.1], by linarith [T.height_pos.1, T.normalBound_pos hr]⟩
  -- a pushed point is far from the centre of each tube
  have hfar : ∀ {x : ℂ} {s : ℝ}, x ∈ (T.narrow hr).kept i → |s| ≤ T.normalBound r₀ →
      ∀ pq ∈ T.pairs, pq.1.1 = i → r₀ / 2 ≤ ‖T.keptPush r₀ i s x - pq.1.2‖ := by
    intro x s hx hs pq h hi
    rcases T.keptPush_cases hr hx hs with ⟨hf, he⟩ | ⟨pq', h', hi', -, -, -, hge, hlt⟩
    · rw [he]
      linarith [hf pq h hi, hr.1, hr.2]
    · rcases eq_or_ne pq pq' with rfl | hne
      · exact hge
      · linarith [(T.separated pq' h' pq h).1 (hi'.trans hi.symm) (Ne.symm hne), hr.1, hr.2,
          T.tubeRadius_lt_radius, norm_sub_le_norm_sub_add_norm_sub pq'.1.2
            (T.keptPush r₀ i s x) pq.1.2, norm_sub_rev pq'.1.2 (T.keptPush r₀ i s x)]
  obtain ⟨-, hxx, hvv⟩ | ⟨pq, h, ⟨hi, -, hp, -⟩ | ⟨-, hj, hp, -⟩⟩ :=
    PlumbedDiscs.eq_cases (T.keptPush_mem hr hx hs) (T.keptPush_mem hr hx' hs') (hn hv).2
      (hn hv').2 he
  · subst hvv
    refine ⟨?_, rfl⟩
    have hinj : ∀ {x x' : ℂ}, x ∈ (T.narrow hr).kept i → x' ∈ (T.narrow hr).kept i →
        T.keptPush r₀ i v.re x = T.keptPush r₀ i v.re x' → ∀ pq ∈ T.pairs, pq.1.1 = i →
          ‖x - pq.1.2‖ < T.tubeRadius → x = x' := by
      intro x x' hx hx' hxx pq h hi hlt
      subst hi
      have hge : r₀ ≤ ‖x - pq.1.2‖ := hx.2 pq h rfl
      rcases T.keptPush_cases hr hx' hs with ⟨hf, he'⟩ | ⟨pq', h', hi', -, hge', he', -, hlt'⟩
      · exfalso
        rcases T.keptPush_cases hr hx hs with ⟨hf', -⟩ | ⟨pq'', h'', hi'', -, -, -, -, hlt''⟩
        · exact absurd (hf' pq h rfl) (not_le.2 hlt)
        · rw [hxx, he'] at hlt''
          exact absurd (hf pq'' h'' hi'') (not_le.2 hlt'')
      · have hex := T.keptPush_of_near hr h v.re hlt.le
        obtain rfl : pq' = pq := by
          by_contra hne
          have h1 : ‖T.keptPush r₀ pq.1.1 v.re x - pq.1.2‖ < T.tubeRadius := by
            rcases T.keptPush_cases hr hx hs with ⟨hf', -⟩ | ⟨q, hq, hqi, hqlt, -, -, -, hlt''⟩
            · exact absurd (hf' pq h rfl) (not_le.2 hlt)
            · rcases eq_or_ne q pq with rfl | hq'
              · exact hlt''
              · linarith [(T.separated q hq pq h).1 hqi hq', T.tubeRadius_lt_radius,
                  norm_sub_le_norm_sub_add_norm_sub q.1.2 x pq.1.2, norm_sub_rev q.1.2 x]
          rw [hxx] at h1
          linarith [(T.separated pq' h' pq h).1 hi' hne, T.tubeRadius_lt_radius,
            norm_sub_le_norm_sub_add_norm_sub pq'.1.2 (T.keptPush r₀ pq.1.1 v.re x') pq.1.2,
            norm_sub_rev pq'.1.2 (T.keptPush r₀ pq.1.1 v.re x')]
        rw [hxx, he'] at hex
        exact (sub_left_inj.1 (injOn_radialPush hr.1 hr.2 (by linarith [T.normalBound_pos hr])
          (by linarith [T.normalBound_pos hr]) hge hge' (add_left_cancel hex).symm))
    rcases T.keptPush_cases hr hx hs with ⟨-, hex⟩ | ⟨pq, h, hi, hlt, -⟩
    · rcases T.keptPush_cases hr hx' hs with ⟨-, hex'⟩ | ⟨pq, h, hi, hlt, -⟩
      · rwa [hex, hex'] at hxx
      · exact (hinj hx' hx hxx.symm pq h hi hlt).symm
    · exact hinj hx hx' hxx pq h hi hlt
  · have h1 := hfar hx hs pq h hi
    rw [hp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip] at h1
    linarith [(hn hv').1]
  · have h1 := hfar hx' hs' pq h hj
    rw [hp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip] at h1
    linarith [(hn hv).1]

/-- The points over two parameters of one point of the stage are different unless the heights
are equal and the parameters name one point, next to that point. -/
theorem eventually_eq_of_paramNormal {i : ι} {p p' : T.NormalParam hr i}
    (he : T.paramPoint hr i p = T.paramPoint hr i p') :
    ∀ᶠ q : (T.NormalParam hr i × T.NormalParam hr i) × ℂ × ℂ in 𝓝 ((p, p'), 0, 0),
      T.paramNormal hr i (q.1.1, q.2.1) = T.paramNormal hr i (q.1.2, q.2.2) →
        T.paramPoint hr i q.1.1 = T.paramPoint hr i q.1.2 ∧ q.2.1 = q.2.2 := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := T.normalBound_le (r₀ := r₀)
  have hb := T.normalBound_pos hr
  set b := T.normalBound r₀ with hbdef
  have hτR := T.tubeRadius_lt_radius
  have hh := T.height_pos
  have hsmall : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, 0), squareNorm w.1 < b ∧ squareNorm w.2 < b := by
    have hc : Continuous squareNorm :=
      (continuous_abs.comp Complex.continuous_re).max (continuous_abs.comp Complex.continuous_im)
    exact ((hc.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simpa [squareNorm] using hb)).and ((hc.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simpa [squareNorm] using hb))
  -- two parameters of small heights in given neighbourhoods
  have red : ∀ {A B : Set (T.NormalParam hr i)}, A ∈ 𝓝 p → B ∈ 𝓝 p' →
      (∀ a ∈ A, ∀ c ∈ B, ∀ v v', squareNorm v < b → squareNorm v' < b →
        T.paramNormal hr i (a, v) = T.paramNormal hr i (c, v') →
          T.paramPoint hr i a = T.paramPoint hr i c ∧ v = v') →
      ∀ᶠ q : (T.NormalParam hr i × T.NormalParam hr i) × ℂ × ℂ in 𝓝 ((p, p'), 0, 0),
        T.paramNormal hr i (q.1.1, q.2.1) = T.paramNormal hr i (q.1.2, q.2.2) →
          T.paramPoint hr i q.1.1 = T.paramPoint hr i q.1.2 ∧ q.2.1 = q.2.2 := by
    intro A B hA hB h
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (prod_mem_nhds hA hB),
      continuous_snd.continuousAt.eventually hsmall] with q hq hw
    exact h _ hq.1 _ hq.2 _ _ hw.1 hw.2
  -- a radial push stays inside the ball of the tube
  have pushLt : ∀ {a : ℂ} {s : ℝ}, r₀ ≤ ‖a‖ → ‖a‖ < T.tubeRadius → |s| ≤ b →
      ‖radialPush r₀ T.tubeRadius s a‖ = ‖a‖ + s * radialCut r₀ T.tubeRadius ‖a‖ ∧
        ‖radialPush r₀ T.tubeRadius s a‖ < T.tubeRadius := by
    intro a s ha ha' hs
    have hn := norm_radialPush (r₀ := r₀) (τ := T.tubeRadius) (s := s)
      (norm_pos_iff.1 (hr.1.trans_le ha)) (by linarith)
    refine ⟨hn, ?_⟩
    obtain ⟨hc0, -⟩ := radialCut_mem (r₀ := r₀) (τ := T.tubeRadius) ‖a‖
    have hd : 0 < T.tubeRadius - r₀ := sub_pos.2 hr.2
    have hcut : radialCut r₀ T.tubeRadius ‖a‖ ≤
        (T.tubeRadius - ‖a‖) / (T.tubeRadius - r₀) :=
      max_le (div_nonneg (by linarith) hd.le) (min_le_right _ _)
    rw [hn]
    calc ‖a‖ + s * radialCut r₀ T.tubeRadius ‖a‖
        ≤ ‖a‖ + |s| * ((T.tubeRadius - ‖a‖) / (T.tubeRadius - r₀)) :=
          add_le_add_right ((mul_le_mul_of_nonneg_right (le_abs_self s) hc0).trans
            (mul_le_mul_of_nonneg_left hcut (abs_nonneg s))) _
      _ < T.tubeRadius := by
          rw [mul_div_assoc', ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
          nlinarith
  have hinj : ∀ {s : ℝ}, |s| ≤ b → InjOn (radialPush r₀ T.tubeRadius s) {a | r₀ ≤ ‖a‖} :=
    fun hs => injOn_radialPush hr.1 hr.2 (by linarith) (by linarith)
  have hw : ∀ {v : ℂ}, squareNorm v < b → clampSquare b v = v ∧ |v.re| ≤ b ∧ |v.im| ≤ b ∧
      ‖v‖ < T.radius := fun {v} hv => by
    have h1 := (le_max_left |v.re| |v.im|).trans_lt hv
    have h2 := (le_max_right |v.re| |v.im|).trans_lt hv
    exact ⟨clampSquare_of_le hv.le, h1.le, h2.le,
      (Complex.norm_le_abs_re_add_abs_im v).trans_lt (by linarith [T.tubeRadius_pos.1])⟩
  have htube : ∀ {k : ↥(T.narrow hr).tubeDomain} {v : ℂ} {c : ℂ}, squareNorm v < b →
      c + radialPush r₀ T.tubeRadius v.re (k : ℂ × ℝ).1 ∈ ball c T.radius ∧
        T.tubeHeight (k : ℂ × ℝ).2 v ∈ ball (0 : ℂ) T.radius := by
    intro k v c hv
    obtain ⟨-, h1, h2, -⟩ := hw hv
    refine ⟨?_, mem_ball_zero_iff.2 (T.norm_tubeHeight_lt k.2.2 h1 h2 hb)⟩
    obtain ⟨hn, hn'⟩ := T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 k.2.1) h1
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
    exact hn'.trans_lt hτR
  -- the foot of a tube
  have foot : ∀ (x : ↥((T.narrow hr).kept i)) (q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i})
      (k : ↥(T.narrow hr).tubeDomain), ‖(x : ℂ) - q.1.1.2‖ < T.tubeRadius → ∀ v v',
      squareNorm v < b → squareNorm v' < b →
      T.paramNormal hr i (.inl x, v) = T.paramNormal hr i (.inr ⟨q, .inl k⟩, v') →
      T.paramPoint hr i (.inl x) = T.paramPoint hr i (.inr ⟨q, .inl k⟩) ∧ v = v' := by
    rintro x ⟨pq, hpq, rfl⟩ k hx v v' hv hv' he
    obtain ⟨hcv, hre, -, hvR⟩ := hw hv
    obtain ⟨hcv', hre', -, -⟩ := hw hv'
    have hxr : r₀ ≤ ‖(x : ℂ) - pq.1.2‖ := x.2.2 pq hpq rfl
    obtain ⟨hn, hnlt⟩ := pushLt hxr hx hre
    simp only [paramNormal, ← hbdef, hcv, hcv', T.keptPush_of_near hr hpq v.re hx.le] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (PlumbedDiscs.injOn_box hpq
      (mk_mem_prod (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnlt.trans hτR)
        (mem_ball_zero_iff.2 hvR)) (mk_mem_prod (htube hv').1 (htube (c := 0) hv').2) he)
    dsimp only at h1 h2
    have h1' := add_left_cancel h1
    obtain ⟨hn', -⟩ := T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 k.2.1) hre'
    have hnorm := congrArg norm h1'
    rw [hn, hn'] at hnorm
    have hsre : v.re = v'.re + (k : ℂ × ℝ).2 / T.height * (T.height - 2 * v'.re) := by
      rw [h2]; simp [tubeHeight]
    have hfac : 0 < T.height - 2 * v'.re := by linarith [(abs_le.1 hre').2]
    have ht0 : 0 ≤ (k : ℂ × ℝ).2 / T.height := div_nonneg k.2.2.1 hh.1.le
    obtain ⟨hr0, hss⟩ := T.eq_of_norm_push hr hxr hre hnorm (by
      rw [hsre]; exact le_add_of_nonneg_right (mul_nonneg ht0 hfac.le))
    have ht : (k : ℂ × ℝ).2 = 0 := by
      have h0 : (k : ℂ × ℝ).2 / T.height * (T.height - 2 * v'.re) = 0 := by linarith
      simpa [hh.1.ne'] using (mul_eq_zero.1 h0).resolve_right hfac.ne'
    have hvv : v = v' := by rw [h2, ht, T.tubeHeight_zero]
    subst hvv
    have hxk : (x : ℂ) - pq.1.2 = (k : ℂ × ℝ).1 :=
      hinj hre hxr (mem_sphere_zero_iff_norm.1 k.2.1).ge h1'
    refine ⟨?_, rfl⟩
    show T.toFun pq.1.1 (x, 0) =
      T.toFun pq.1.1 (pq.1.2 + (k : ℂ × ℝ).1, ((k : ℂ × ℝ).2 : ℂ))
    rw [ht, ofReal_zero, ← hxk, add_sub_cancel]
  -- the top of a tube
  have top : ∀ (q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i}) (k : ↥(T.narrow hr).tubeDomain)
      (z : ↥((T.narrow hr).squareAbout 0)), ‖(z : ℂ)‖ < T.tubeRadius → ∀ v v',
      squareNorm v < b → squareNorm v' < b →
      T.paramNormal hr i (.inr ⟨q, .inl k⟩, v) = T.paramNormal hr i (.inr ⟨q, .inr z⟩, v') →
      T.paramPoint hr i (.inr ⟨q, .inl k⟩) = T.paramPoint hr i (.inr ⟨q, .inr z⟩) ∧ v = v' := by
    rintro ⟨pq, hpq, rfl⟩ k z hz v v' hv hv' he
    obtain ⟨hcv, hre, him, -⟩ := hw hv
    obtain ⟨hcv', hre', him', -⟩ := hw hv'
    have hzr : r₀ ≤ ‖(z : ℂ)‖ := by simpa using z.2.1 0 (zero_mem _)
    obtain ⟨hn', hnlt'⟩ := pushLt hzr hz hre'
    have hsmall' : ‖negRe v'‖ ≤ T.tubeRadius := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [negRe_re, negRe_im, abs_neg]
      linarith [hr.1]
    simp only [paramNormal, ← hbdef, hcv, hcv',
      T.torus_eq pq hpq _ _ hnlt'.le hsmall'] at he
    have hhv : ‖(T.height : ℂ) + negRe v'‖ < T.radius := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hh.1]
      refine lt_of_le_of_lt (add_le_add_right (Complex.norm_le_abs_re_add_abs_im _) _) ?_
      rw [negRe_re, negRe_im, abs_neg]
      linarith
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (PlumbedDiscs.injOn_box hpq
      (mk_mem_prod (htube hv).1 (htube (c := 0) hv).2) (mk_mem_prod (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnlt'.trans hτR)
        (mem_ball_zero_iff.2 hhv)) he)
    dsimp only at h1 h2
    have h1' := add_left_cancel h1
    obtain ⟨hn, -⟩ := T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 k.2.1) hre
    have hnorm := congrArg norm h1'
    rw [hn, hn'] at hnorm
    have hsre : v.re + (k : ℂ × ℝ).2 / T.height * (T.height - 2 * v.re) = T.height - v'.re := by
      have h := congrArg Complex.re h2
      simp [tubeHeight, negRe_re] at h
      linarith
    have hfac : 0 < T.height - 2 * v.re := by linarith [(abs_le.1 hre).2]
    have ht1 : (k : ℂ × ℝ).2 / T.height ≤ 1 := (div_le_one hh.1).2 k.2.2.2
    obtain ⟨hr0, hss⟩ := T.eq_of_norm_push hr hzr hre' hnorm.symm (by nlinarith)
    have ht : (k : ℂ × ℝ).2 = T.height := by
      have h0 : (1 - (k : ℂ × ℝ).2 / T.height) * (T.height - 2 * v.re) = 0 := by linarith
      have := (mul_eq_zero.1 h0).resolve_right hfac.ne'
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hh.1.ne'] at this
      exact this
    have hvv : v = v' := by
      refine Complex.ext hss ?_
      have h := congrArg Complex.im h2
      simp [tubeHeight, negRe_im] at h
      exact h
    subst hvv
    have hzk : (k : ℂ × ℝ).1 = (z : ℂ) :=
      hinj hre (mem_sphere_zero_iff_norm.1 k.2.1).ge hzr h1'
    refine ⟨?_, rfl⟩
    show T.toFun pq.1.1 (pq.1.2 + (k : ℂ × ℝ).1, ((k : ℂ × ℝ).2 : ℂ)) = T.torus pq (z, 0)
    rw [ht, hzk, T.torus_eq pq hpq z 0 hz.le (by simpa using T.tubeRadius_pos.1.le), add_zero]
  rcases p with x | ⟨q, k | z⟩ <;> rcases p' with x' | ⟨q', k' | z'⟩
  · refine red (A := range Sum.inl) (B := range Sum.inl) (isOpen_range_inl.mem_nhds ⟨x, rfl⟩)
      (isOpen_range_inl.mem_nhds ⟨x', rfl⟩) ?_
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ v v' hv hv' h
    simp only [paramNormal, ← hbdef, (hw hv).1, (hw hv').1] at h
    obtain ⟨h1, h2⟩ := T.eq_of_paramNormal_kept hr a.2 c.2 hv hv' h
    exact ⟨congrArg (fun x => T.toFun i (x, 0)) h1, h2⟩
  · obtain ⟨hx, -⟩ := T.eq_of_kept_tubePoint hr x.2 k'.2 he
    have hk := mem_sphere_zero_iff_norm.1 k'.2.1
    refine red (A := Sum.inl '' {a : ↥((T.narrow hr).kept i) | ‖(a : ℂ) - q'.1.1.2‖ < T.tubeRadius})
      (B := range fun k => Sum.inr ⟨q', Sum.inl k⟩) ?_ ?_ ?_
    · refine (isOpenMap_inl _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨x, ?_, rfl⟩
      show ‖(x : ℂ) - q'.1.1.2‖ < T.tubeRadius
      rw [hx, add_sub_cancel_left, hk]
      exact hr.2
    · exact (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k', rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, rfl⟩ v v' hv hv' h
      exact foot a q' c ha v v' hv hv' h
  · exact absurd he ((T.narrow hr).kept_ne_punctured q'.2.1 x.2 z'.2.1)
  · obtain ⟨hx, -⟩ := T.eq_of_kept_tubePoint hr x'.2 k.2 he.symm
    have hk := mem_sphere_zero_iff_norm.1 k.2.1
    refine red (A := range fun k => Sum.inr ⟨q, Sum.inl k⟩)
      (B := Sum.inl '' {a : ↥((T.narrow hr).kept i) | ‖(a : ℂ) - q.1.1.2‖ < T.tubeRadius}) ?_ ?_ ?_
    · exact (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k, rfl⟩
    · refine (isOpenMap_inl _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨x', ?_, rfl⟩
      show ‖(x' : ℂ) - q.1.1.2‖ < T.tubeRadius
      rw [hx, add_sub_cancel_left, hk]
      exact hr.2
    · rintro _ ⟨c, rfl⟩ _ ⟨a, ha, rfl⟩ v v' hv hv' h
      exact (foot a q c ha v' v hv' hv h.symm).imp Eq.symm Eq.symm
  · obtain rfl := T.tubeIndex_eq hr (Or.inl ⟨k, k.2, rfl⟩) (Or.inl ⟨k', k'.2, he.symm⟩)
    refine red (A := range fun k => Sum.inr ⟨q, Sum.inl k⟩)
      (B := range fun k => Sum.inr ⟨q, Sum.inl k⟩)
      ((((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k, rfl⟩)
      ((((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k', rfl⟩) ?_
    obtain ⟨pq, hpq, rfl⟩ := q
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ v v' hv hv' h
    obtain ⟨hcv, hre, -, -⟩ := hw hv
    obtain ⟨hcv', hre', -, -⟩ := hw hv'
    simp only [paramNormal, ← hbdef, hcv, hcv'] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (PlumbedDiscs.injOn_box hpq
      (mk_mem_prod (htube hv).1 (htube (c := 0) hv).2) (mk_mem_prod (htube hv').1 (htube (c := 0) hv').2) h)
    dsimp only at h1 h2
    have h1' := add_left_cancel h1
    have hnorm := congrArg norm h1'
    rw [(T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 a.2.1) hre).1,
      (T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 c.2.1) hre').1] at hnorm
    have hs : v.re = v'.re := by linarith
    have hre2 := congrArg Complex.re h2
    have him2 := congrArg Complex.im h2
    simp [tubeHeight, hs] at hre2 him2
    have hvv : v = v' := Complex.ext hs him2
    subst hvv
    have hfac : 0 < T.height - 2 * v.re := by linarith [(abs_le.1 hre).2]
    have hta : (a : ℂ × ℝ).2 = (c : ℂ × ℝ).2 := by
      rcases hre2 with h | h
      · exact (div_left_inj' hh.1.ne').1 h
      · linarith
    refine ⟨?_, rfl⟩
    rw [show a = c from Subtype.ext (Prod.ext (hinj hre (mem_sphere_zero_iff_norm.1 a.2.1).ge
      (mem_sphere_zero_iff_norm.1 c.2.1).ge h1') hta)]
  · obtain rfl := T.tubeIndex_eq hr (Or.inl ⟨k, k.2, rfl⟩) (Or.inr ⟨z', z'.2.1, he.symm⟩)
    obtain ⟨-, hz⟩ := T.eq_of_tube_torus hr q.2.1 k.2 z'.2 he
    refine red (A := range fun k => Sum.inr ⟨q, Sum.inl k⟩)
      (B := (fun z => Sum.inr ⟨q, Sum.inr z⟩) '' {c : ↥((T.narrow hr).squareAbout 0) |
        ‖(c : ℂ)‖ < T.tubeRadius}) ?_ ?_ ?_
    · exact (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k, rfl⟩
    · refine (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inr).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
          ⟨z', ?_, rfl⟩
      show ‖(z' : ℂ)‖ < T.tubeRadius
      rw [hz, mem_sphere_zero_iff_norm.1 k.2.1]
      exact hr.2
    · rintro _ ⟨a, rfl⟩ _ ⟨c, hc, rfl⟩ v v' hv hv' h
      exact top q a c hc v v' hv hv' h
  · exact absurd he.symm ((T.narrow hr).kept_ne_punctured q.2.1 x'.2 z.2.1)
  · obtain rfl := T.tubeIndex_eq hr (Or.inr ⟨z, z.2.1, rfl⟩) (Or.inl ⟨k', k'.2, he.symm⟩)
    obtain ⟨-, hz⟩ := T.eq_of_tube_torus hr q.2.1 k'.2 z.2 he.symm
    refine red (A := (fun z => Sum.inr ⟨q, Sum.inr z⟩) '' {c : ↥((T.narrow hr).squareAbout 0) |
        ‖(c : ℂ)‖ < T.tubeRadius}) (B := range fun k => Sum.inr ⟨q, Sum.inl k⟩) ?_ ?_ ?_
    · refine (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inr).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
          ⟨z, ?_, rfl⟩
      show ‖(z : ℂ)‖ < T.tubeRadius
      rw [hz, mem_sphere_zero_iff_norm.1 k'.2.1]
      exact hr.2
    · exact (((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inl).isOpen_range).mem_nhds ⟨k', rfl⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨a, rfl⟩ v v' hv hv' h
      exact (top q a c hc v' v hv' hv h.symm).imp Eq.symm Eq.symm
  · obtain rfl := T.tubeIndex_eq hr (Or.inr ⟨z, z.2.1, rfl⟩) (Or.inr ⟨z', z'.2.1, he.symm⟩)
    refine red (A := range fun z => Sum.inr ⟨q, Sum.inr z⟩)
      (B := range fun z => Sum.inr ⟨q, Sum.inr z⟩)
      ((((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inr).isOpen_range).mem_nhds ⟨z, rfl⟩)
      ((((IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk).comp
        IsOpenEmbedding.inr).isOpen_range).mem_nhds ⟨z', rfl⟩) ?_
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ v v' hv hv' h
    obtain ⟨hcv, hre, -, -⟩ := hw hv
    obtain ⟨hcv', hre', -, -⟩ := hw hv'
    simp only [paramNormal, ← hbdef, hcv, hcv'] at h
    obtain ⟨h2, h1⟩ := ((T.isTube_torus _ q.2.1).eq_iff _ _).1 h
    have hvv : v = v' := negRe.injective h2
    subst hvv
    refine ⟨((T.isTube_torus _ q.2.1).eq_iff _ _).2 ⟨rfl, ?_⟩, rfl⟩
    have hsq : ∀ d : ↥((T.narrow hr).squareAbout 0), r₀ ≤ ‖(d : ℂ)‖ ∧ |(d : ℂ).re| ≤ 1 / 2 ∧
        |(d : ℂ).im| ≤ 1 / 2 := fun d => ⟨by simpa using d.2.1 0 (zero_mem _),
      by simpa using d.2.2.1, by simpa using d.2.2.2⟩
    have near : ∀ {d e : ℂ}, ‖d‖ < T.tubeRadius → |e.re| ≤ 1 / 2 → |e.im| ≤ 1 / 2 →
        e - d ∈ gaussLattice → e = d := by
      intro d e hd he he' hl
      obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
      have hz0 : ∀ j : ℤ, |(j : ℝ)| < 1 → j = 0 := fun j hj => by
        rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hj
        exact Int.abs_lt_one_iff.1 hj
      have hb1' : |(e - d).re| < 1 := by
        rw [sub_re]
        exact (abs_sub _ _).trans_lt (by linarith [abs_re_le_norm d, T.tubeRadius_pos.2.2])
      have hb2' : |(e - d).im| < 1 := by
        rw [sub_im]
        exact (abs_sub _ _).trans_lt (by linarith [abs_im_le_norm d, T.tubeRadius_pos.2.2])
      exact sub_eq_zero.1 (Complex.ext (by rw [hm, hz0 m (hm ▸ hb1')]; simp)
        (by rw [hn, hz0 n (hn ▸ hb2')]; simp))
    have main : ∀ a c : ↥((T.narrow hr).squareAbout 0), ‖(a : ℂ)‖ < T.tubeRadius →
        radialPush r₀ T.tubeRadius v.re (c : ℂ) - radialPush r₀ T.tubeRadius v.re (a : ℂ) ∈
          gaussLattice → (a : ℂ) = c := by
      intro a c ha hl
      obtain ⟨-, hlt⟩ := pushLt (hsq a).1 ha hre
      rcases lt_or_ge ‖(c : ℂ)‖ T.tubeRadius with hc | hc
      · obtain ⟨-, hlt'⟩ := pushLt (hsq c).1 hc hre
        refine hinj hre (hsq a).1 (hsq c).1 (near hlt ?_ ?_ hl).symm
        · linarith [abs_re_le_norm (radialPush r₀ T.tubeRadius v.re (c : ℂ)), T.tubeRadius_pos.2.2]
        · linarith [abs_im_le_norm (radialPush r₀ T.tubeRadius v.re (c : ℂ)), T.tubeRadius_pos.2.2]
      · rw [radialPush_of_ge hr.2 hc] at hl
        rw [← near hlt (hsq c).2.1 (hsq c).2.2 hl] at hlt
        exact absurd hlt (not_lt.2 hc)
    rcases lt_or_ge ‖(a : ℂ)‖ T.tubeRadius with ha | ha
    · simp [main a c ha h1]
    rcases lt_or_ge ‖(c : ℂ)‖ T.tubeRadius with hc | hc
    · simp [main c a hc (by simpa using neg_mem h1)]
    rwa [radialPush_of_ge hr.2 ha, radialPush_of_ge hr.2 hc] at h1

/-- **Thin enough the coordinates are injective.** -/
theorem exists_injOn_stageNormal [T2Space M] (i : ι) :
    ∃ δ ∈ Ioc 0 (T.normalBound r₀),
      InjOn (T.stageNormal hr i) {u | squareNorm u.2 < δ} := by
  have := T.compactSpace_param hr i
  have hb := T.normalBound_pos hr
  have hc := T.continuous_paramNormal hr i
  obtain ⟨δ, hδ, hP⟩ := exists_forall_squareNorm_lt (X := T.NormalParam hr i)
    (Y := T.NormalParam hr i)
    (P := fun u v => T.paramNormal hr i u = T.paramNormal hr i v →
      T.paramPoint hr i u.1 = T.paramPoint hr i v.1 ∧ u.2 = v.2) fun p p' => by
    by_cases he : T.paramPoint hr i p = T.paramPoint hr i p'
    · exact T.eventually_eq_of_paramNormal hr he
    · have hne : T.paramNormal hr i (p, 0) ≠ T.paramNormal hr i (p', 0) := by
        rwa [T.paramNormal_zero hr i p, T.paramNormal_zero hr i p']
      filter_upwards [((hc.comp (by fun_prop : Continuous fun q :
          (T.NormalParam hr i × T.NormalParam hr i) × ℂ × ℂ => (q.1.1, q.2.1))).prodMk
        (hc.comp (by fun_prop : Continuous fun q :
          (T.NormalParam hr i × T.NormalParam hr i) × ℂ × ℂ => (q.1.2, q.2.2)))).continuousAt
        |>.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
          (show (T.paramNormal hr i (p, 0), T.paramNormal hr i (p', 0)) ∈ (diagonal M)ᶜ from hne))]
        with q hq he'
      exact absurd he' hq
  refine ⟨min δ (T.normalBound r₀), ⟨lt_min hδ hb, min_le_right _ _⟩, ?_⟩
  rintro ⟨y, v⟩ hv ⟨y', v'⟩ hv' he
  obtain ⟨q, rfl⟩ := T.surjective_paramStage hr i y
  obtain ⟨q', rfl⟩ := T.surjective_paramStage hr i y'
  rw [T.stageNormal_paramStage hr i q v, T.stageNormal_paramStage hr i q' v'] at he
  obtain ⟨h1, h2⟩ := hP (q, v) (q', v') ((show squareNorm v < _ from hv).trans_le (min_le_left _ _))
    ((show squareNorm v' < _ from hv').trans_le (min_le_left _ _)) he
  exact Prod.ext (Subtype.ext h1) h2

end TubedDiscs

end DiscEmbedding
