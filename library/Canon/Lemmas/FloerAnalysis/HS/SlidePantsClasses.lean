/-
The null domains on the pants of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses

/-!
# The pair of the first two model families: the pants

On the pants the two kept circles interlace, and the slid circle holds them and crosses the old
one.  The inside of the first kept circle less that of the second is two crescents of opposite
sign.  The inside of the slid circle less those of the old and the first kept one is an annulus
and a crescent of value one and a crescent of value minus one: its values weighted by the Euler
characteristics cancel, and the mean one half at the two crossings of the kept circles makes
the index zero.

## Main results

* `FloerAnalysis.HS.SlideModel.exists_isNullDomain_kept`,
  `FloerAnalysis.HS.SlideModel.exists_isNullDomain_slid`: the two domains.
-/

noncomputable section

open Set Filter Topology Metric Manifold3 HeegaardFloer Function
open FloerAnalysis.Isotopy AlgebraicTopology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

namespace SlideModel

variable {M : MultiDiagram 4} (h : SlideModel M)

/-- The form of a circle of the pants. -/
def form (a : Fin 4) (c : Fin M.d) : ℂ → ℝ :=
  roundForm (h.leftEnd a c) (h.rightEnd a c)

/-- Where the domains of the pants may be non-zero: inside the slid or the old circle, outside
one of them and outside one of the kept circles. -/
def fill : Set ℂ :=
  {z | (h.form 2 h.slid z ≤ 0 ∨ h.form 1 h.slid z ≤ 0) ∧
    (0 ≤ h.form 1 h.slid z ∨ 0 ≤ h.form 2 h.slid z) ∧
    (0 ≤ h.form 1 h.kept z ∨ 0 ≤ h.form 2 h.kept z)}

/-- The indicator of the inside of a circle of the pants. -/
def inside (a : Fin 4) (c : Fin M.d) : M.Surface → ℤ :=
  insideIndicator h.chart h.window (h.leftEnd a c) (h.rightEnd a c)

/-- The domain between the two kept circles. -/
def keptDomain : M.Surface → ℤ :=
  h.inside 1 h.kept - h.inside 2 h.kept

/-- The domain between the slid, the old and the first kept circle. -/
def slidDomain : M.Surface → ℤ :=
  h.inside 2 h.slid - h.inside 1 h.slid - h.inside 1 h.kept

/-- The forms are continuous. -/
theorem continuous_form (a : Fin 4) (c : Fin M.d) : Continuous (h.form a c) := by
  unfold form roundForm
  fun_prop

/-- The indicator of an inside at a point of the window. -/
theorem inside_apply (a : Fin 4) (c : Fin M.d) {z : ℂ} (hz : z ∈ h.window) :
    h.inside a c (h.chart z) = if h.form a c z < 0 then 1 else 0 :=
  insideIndicator_apply (h.isDisc.injOn.mono h.window_subset) hz

/-- Off the window the indicators vanish. -/
theorem inside_eq_zero (a : Fin 4) (c : Fin M.d) {p : M.Surface}
    (hp : p ∉ h.chart '' h.window) : h.inside a c p = 0 :=
  indicator_of_notMem (fun hm => hp (image_mono (fun _ hz => hz.1) hm)) _

/-- A point of the window is off the two families when no form vanishes there. -/
theorem chart_mem_offCurves_iff {z : ℂ} (hz : z ∈ h.window) :
    h.chart z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) ↔
      h.form 1 h.kept z ≠ 0 ∧ h.form 2 h.kept z ≠ 0 ∧
        h.form 1 h.slid z ≠ 0 ∧ h.form 2 h.slid z ≠ 0 := by
  have hmem : ∀ {a : Fin 4}, a = 1 ∨ a = 2 → ∀ c,
      h.chart z ∈ range (M.curve a c) ↔ (c = h.kept ∨ c = h.slid) ∧ h.form a c z = 0 := by
    intro a ha c
    constructor
    · intro hm
      by_cases hc : c = h.kept ∨ c = h.slid
      · obtain ⟨he, hsub, -⟩ := h.circle_spec ha hc
        obtain ⟨w, hw, e⟩ := he ▸ hm
        obtain rfl := h.isDisc.injOn (h.window_subset (hsub hw)) (h.window_subset hz) e
        exact ⟨hc, hw⟩
      · exact absurd (mem_image_of_mem _ hz)
          (h.notMem_window ha (not_or.1 hc).1 (not_or.1 hc).2 hm)
    · rintro ⟨hc, h0⟩
      rw [(h.circle_spec ha hc).1]
      exact mem_image_of_mem _ h0
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, comp_apply, not_or,
    not_exists, hmem (Or.inl rfl), hmem (Or.inr rfl), not_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1 _ (Or.inl rfl), h2 _ (Or.inl rfl), h1 _ (Or.inr rfl),
    h2 _ (Or.inr rfl)⟩, fun ⟨a, b, c, d⟩ => ⟨fun i hi => hi.elim (fun e => e ▸ a) (fun e => e ▸ c),
      fun i hi => hi.elim (fun e => e ▸ b) (fun e => e ▸ d)⟩⟩

/-- The part where the domains may be non-zero is compact. -/
theorem isCompact_fill : IsCompact h.fill := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [fill, ofPred_and, ofPred_or]
    exact ((isClosed_le (h.continuous_form _ _) continuous_const).union
      (isClosed_le (h.continuous_form _ _) continuous_const)).inter
      (((isClosed_le continuous_const (h.continuous_form _ _)).union
        (isClosed_le continuous_const (h.continuous_form _ _))).inter
        ((isClosed_le continuous_const (h.continuous_form _ _)).union
          (isClosed_le continuous_const (h.continuous_form _ _))))
  · have hball : ∀ a b : ℝ, {z : ℂ | roundForm a b z ≤ 0} ⊆
        closedBall (((a + b) / 2 : ℝ) : ℂ) |(b - a) / 2| := fun a b z hz => by
      rw [mem_closedBall_iff_norm]
      have h0 : roundForm a b z ≤ 0 := hz
      rw [roundForm_eq_norm, sub_nonpos, ← sq_abs ((b - a) / 2)] at h0
      exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h0
    refine ((isBounded_closedBall.subset (hball (h.leftEnd 2 h.slid) (h.rightEnd 2 h.slid))).union
      (isBounded_closedBall.subset (hball (h.leftEnd 1 h.slid) (h.rightEnd 1 h.slid)))).subset
      fun z hz => ?_
    exact hz.1

/-- A function of the insides is locally constant off the curves when it is zero outside the
part where it may be non-zero. -/
theorem eventually_eq_pants (hfill : h.fill ⊆ h.window) {k : Fin 4 → Fin M.d → ℤ}
    {f : M.Surface → ℤ}
    (hf : ∀ p, f p = k 1 h.kept * h.inside 1 h.kept p + k 2 h.kept * h.inside 2 h.kept p +
      (k 1 h.slid * h.inside 1 h.slid p + k 2 h.slid * h.inside 2 h.slid p))
    (hzero : ∀ z ∈ h.window, h.chart z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) →
      z ∉ h.fill → f (h.chart z) = 0) {z : M.Surface}
    (hz : z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2)) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  have hC : IsClosed (curveUnion (range ∘ M.curve 1) ∪ curveUnion (range ∘ M.curve 2)) :=
    ((isClosed_iUnion_of_finite fun k => (M.isCurveFamily_curve 1).isClosed_range k).union
      (isClosed_iUnion_of_finite fun k => (M.isCurveFamily_curve 2).isClosed_range k))
  refine eventually_eq_of_support hC (h.isDisc.isOpen_image h.isOpen_window h.window_subset)
    (h.isCompact_fill.image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono (hfill.trans h.window_subset))).isClosed
    (image_mono hfill) ?_ (fun x hx hxC => ?_) hz
  · have hin : ∀ {a : Fin 4}, a = 1 ∨ a = 2 → ∀ {c : Fin M.d}, c = h.kept ∨ c = h.slid →
        ContinuousOn (h.inside a c) (h.chart '' h.window \
          (curveUnion (range ∘ M.curve 1) ∪ curveUnion (range ∘ M.curve 2))) := fun {a} ha {c} hc =>
      (h.isSideIndicator_window ha hc h.isOpen_window subset_rfl).continuousOn.mono fun x hx =>
        ⟨hx.1, fun e => hx.2 (by
          rcases ha with rfl | rfl
          · exact Or.inl (mem_iUnion.2 ⟨c, e⟩)
          · exact Or.inr (mem_iUnion.2 ⟨c, e⟩))⟩
    exact (((continuousOn_const.mul (hin (Or.inl rfl) (Or.inl rfl))).add
      (continuousOn_const.mul (hin (Or.inr rfl) (Or.inl rfl)))).add
      ((continuousOn_const.mul (hin (Or.inl rfl) (Or.inr rfl))).add
        (continuousOn_const.mul (hin (Or.inr rfl) (Or.inr rfl))))).congr fun x _ => hf x
  · by_cases hxw : x ∈ h.chart '' h.window
    · obtain ⟨q, hq, rfl⟩ := hxw
      exact hzero q hq hxC fun e => hx ⟨q, e, rfl⟩
    · rw [hf]
      simp [h.inside_eq_zero _ _ hxw]

/-- A region of the pants. -/
theorem mem_regions_pants (hfill : h.fill ⊆ h.window) {R : Set ℂ} (hR : IsOpen R)
    (hne : R.Nonempty) (hconn : IsPreconnected R) {K : Set ℂ} (hK : IsClosed K) (hRK : R ⊆ K)
    (hKfill : K ⊆ h.fill)
    (hoff : ∀ z ∈ R, h.form 1 h.kept z ≠ 0 ∧ h.form 2 h.kept z ≠ 0 ∧
      h.form 1 h.slid z ≠ 0 ∧ h.form 2 h.slid z ≠ 0)
    (hbd : ∀ z ∈ K, h.form 1 h.kept z ≠ 0 → h.form 2 h.kept z ≠ 0 → h.form 1 h.slid z ≠ 0 →
      h.form 2 h.slid z ≠ 0 → z ∈ R) :
    h.chart '' R ∈ regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧
      eulerCharacteristic ↥(h.chart '' R) = eulerCharacteristic ↥R := by
  have hd := h.isDisc.mono h.isOpen_window h.window_subset
  refine mem_regions_image hd.contMDiffOn.continuousOn hd.injOn
    (fun U hU hUw => hd.isOpen_image hU hUw) hR hne hconn
    (h.isCompact_fill.of_isClosed_subset hK hKfill) hRK (hKfill.trans hfill)
    (fun z hz => (h.chart_mem_offCurves_iff (hfill (hKfill (hRK hz)))).2 (hoff z hz))
    fun z hz hzR hzo => ?_
  obtain ⟨a, b, c, d⟩ := (h.chart_mem_offCurves_iff (hfill (hKfill hz))).1 hzo
  exact hzR (hbd z hz a b c d)

/-- The part inside one kept circle and outside the other is a disc region. -/
theorem kept_region (hfill : h.fill ⊆ h.window) {a b : Fin 4}
    (hab : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) :
    h.chart '' {z | h.form a h.kept z < 0 ∧ 0 < h.form b h.kept z} ∈
        regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧
      eulerCharacteristic ↥(h.chart '' {z | h.form a h.kept z < 0 ∧ 0 < h.form b h.kept z}) = 1 ∧
      {z | h.form a h.kept z < 0 ∧ 0 < h.form b h.kept z}.Nonempty := by
  have ha : a = 1 ∨ a = 2 := hab.imp And.left And.left
  have hb : b = 1 ∨ b = 2 := (hab.imp And.right And.right).symm
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> decide
  obtain ⟨ka, hka⟩ := Fin.exists_succ_eq.2 ha0
  obtain ⟨kb, hkb⟩ := Fin.exists_succ_eq.2 hb0
  obtain ⟨-, -, -, m45, -⟩ := h.mark_lt
  have hla := h.left_kept a ha0
  have hlb := h.left_kept b hb0
  have hra := h.right_kept a ha0
  have hrb := h.right_kept b hb0
  have hne : h.leftEnd a h.kept ≠ h.leftEnd b h.kept := by
    intro e
    have := h.injective_kept (show (fun k : Fin 3 => h.leftEnd k.succ h.kept) ka =
      (fun k : Fin 3 => h.leftEnd k.succ h.kept) kb by simp only [hka, hkb, e])
    rw [this, hkb] at hka
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hka (by decide)
  obtain ⟨c, x₀, hc, hc', hx⟩ : ∃ c x₀ : ℝ,
      0 < (h.leftEnd a h.kept - c) * (h.rightEnd a h.kept - c) ∧
      (h.leftEnd b h.kept - c) * (h.rightEnd b h.kept - c) < 0 ∧
      roundForm (h.leftEnd a h.kept) (h.rightEnd a h.kept) x₀ < 0 ∧
        0 < roundForm (h.leftEnd b h.kept) (h.rightEnd b h.kept) x₀ := by
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    rcases hne.lt_or_gt with e | e
    · have hr := h.order_kept ka kb (by rw [hka, hkb]; exact e)
      rw [hka, hkb] at hr
      refine ⟨(h.rightEnd a h.kept + h.rightEnd b h.kept) / 2,
        (h.leftEnd a h.kept + h.leftEnd b h.kept) / 2, mul_pos_of_neg_of_neg (by linarith)
          (by linarith), mul_neg_of_neg_of_pos (by linarith) (by linarith), ?_, ?_⟩ <;> nlinarith
    · have hr := h.order_kept kb ka (by rw [hka, hkb]; exact e)
      rw [hka, hkb] at hr
      refine ⟨(h.leftEnd a h.kept + h.leftEnd b h.kept) / 2,
        (h.rightEnd a h.kept + h.rightEnd b h.kept) / 2, mul_pos (by linarith) (by linarith),
        mul_neg_of_neg_of_pos (by linarith) (by linarith), ?_, ?_⟩ <;> nlinarith
  obtain ⟨hconn, hχ⟩ := euler_crescent hc hc' hx
  have hsub : {z | h.form a h.kept z ≤ 0 ∧ 0 ≤ h.form b h.kept z} ⊆ h.fill := by
    rintro z ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := h.kept_nested ha h1
    refine ⟨Or.inl e1.le, Or.inl e2.le, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr h2, Or.inl h2]
  obtain ⟨hreg, hχ'⟩ := h.mem_regions_pants hfill
    ((isOpen_lt (h.continuous_form a h.kept) continuous_const).inter
      (isOpen_lt continuous_const (h.continuous_form b h.kept))) ⟨x₀, hx⟩ hconn
    (K := {z | h.form a h.kept z ≤ 0 ∧ 0 ≤ h.form b h.kept z})
    ((isClosed_le (h.continuous_form a h.kept) continuous_const).inter
      (isClosed_le continuous_const (h.continuous_form b h.kept)))
    (fun z hz => ⟨hz.1.le, hz.2.le⟩) hsub
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      obtain ⟨e1, e2⟩ := h.kept_nested ha h1.le
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h1.ne, h2.ne', e2.ne', e1.ne⟩, ⟨h2.ne', h1.ne, e2.ne', e1.ne⟩])
    fun z hz h1 h2 _ _ => by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨lt_of_le_of_ne hz.1 h1, lt_of_le_of_ne hz.2 (Ne.symm h2)⟩,
        ⟨lt_of_le_of_ne hz.1 h2, lt_of_le_of_ne hz.2 (Ne.symm h1)⟩]
  exact ⟨hreg, hχ'.trans hχ, ⟨x₀, hx⟩⟩

/-- The cap of the old circle outside the slid one is a disc region. -/
theorem cap_region (hfill : h.fill ⊆ h.window) :
    h.chart '' {z | h.form 1 h.slid z < 0 ∧ 0 < h.form 2 h.slid z} ∈
        regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧
      eulerCharacteristic ↥(h.chart '' {z | h.form 1 h.slid z < 0 ∧ 0 < h.form 2 h.slid z}) = 1 ∧
      {z | h.form 1 h.slid z < 0 ∧ 0 < h.form 2 h.slid z}.Nonempty := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.mark_lt
  obtain ⟨s0, s1, s2⟩ := h.mark_slid
  have hl := h.left_old 1 (Or.inl rfl)
  have hr := h.right_old 1 (Or.inl rfl)
  have hx : roundForm (h.leftEnd 1 h.slid) (h.rightEnd 1 h.slid)
      (((h.leftEnd 1 h.slid + h.leftEnd 2 h.slid) / 2 : ℝ) : ℂ) < 0 ∧
      0 < roundForm (h.leftEnd 2 h.slid) (h.rightEnd 2 h.slid)
        (((h.leftEnd 1 h.slid + h.leftEnd 2 h.slid) / 2 : ℝ) : ℂ) := by
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> nlinarith
  obtain ⟨hconn, hχ⟩ := euler_crescent (c := (h.rightEnd 1 h.slid + h.rightEnd 2 h.slid) / 2)
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hx
  have hkept : ∀ {a : Fin 4}, a = 1 ∨ a = 2 → ∀ {z : ℂ}, h.form 1 h.slid z ≤ 0 →
      0 < h.form a h.kept z := by
    intro a ha z hz
    by_contra e
    exact absurd hz (not_le.2 (h.kept_nested ha (not_lt.1 e)).2)
  obtain ⟨hreg, hχ'⟩ := h.mem_regions_pants hfill
    ((isOpen_lt (h.continuous_form 1 h.slid) continuous_const).inter
      (isOpen_lt continuous_const (h.continuous_form 2 h.slid))) ⟨_, hx⟩ hconn
    (K := {z | h.form 1 h.slid z ≤ 0 ∧ 0 ≤ h.form 2 h.slid z})
    ((isClosed_le (h.continuous_form 1 h.slid) continuous_const).inter
      (isClosed_le continuous_const (h.continuous_form 2 h.slid)))
    (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (fun z hz => ⟨Or.inr hz.1, Or.inr hz.2, Or.inl (hkept (Or.inl rfl) hz.1).le⟩)
    (fun z hz => ⟨(hkept (Or.inl rfl) hz.1.le).ne', (hkept (Or.inr rfl) hz.1.le).ne', hz.1.ne,
      hz.2.ne'⟩)
    fun z hz _ _ h1 h2 => ⟨lt_of_le_of_ne hz.1 h1, lt_of_le_of_ne hz.2 (Ne.symm h2)⟩
  exact ⟨hreg, hχ'.trans hχ, ⟨_, hx⟩⟩

/-- Inside the slid circle and outside the other three is an annulus region. -/
theorem annulus_region (hfill : h.fill ⊆ h.window) :
    h.chart '' {z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
        0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z} ∈
        regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧
      eulerCharacteristic ↥(h.chart '' {z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
        0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z}) = 0 ∧
      {z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
        0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z}.Nonempty := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.mark_lt
  obtain ⟨s0, s1, s2⟩ := h.mark_slid
  have hl := h.left_old 1 (Or.inl rfl)
  have hr := h.right_old 1 (Or.inl rfl)
  have ha := h.left_kept 1 (by decide)
  have ha' := h.right_kept 1 (by decide)
  have hb := h.left_kept 2 (by decide)
  have hb' := h.right_kept 2 (by decide)
  obtain ⟨hconn, hχ⟩ := euler_crescent_sdiff (p := h.leftEnd 1 h.slid) (q := h.rightEnd 1 h.slid)
    (l := h.leftEnd 2 h.slid) (r := h.rightEnd 2 h.slid) (a := h.leftEnd 1 h.kept)
    (a' := h.rightEnd 1 h.kept) (b := h.leftEnd 2 h.kept) (b' := h.rightEnd 2 h.kept)
    (x₀ := (h.mark 4 + h.mark 5) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hne : {z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
      0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z}.Nonempty := by
    refine ⟨((h.mark 3 : ℝ) : ℂ), ?_⟩
    simp only [mem_ofPred_eq, form, roundForm_eq, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  obtain ⟨hreg, hχ'⟩ := h.mem_regions_pants hfill
    ((isOpen_lt (h.continuous_form 2 h.slid) continuous_const).inter
      ((isOpen_lt continuous_const (h.continuous_form 1 h.slid)).inter
        ((isOpen_lt continuous_const (h.continuous_form 1 h.kept)).inter
          (isOpen_lt continuous_const (h.continuous_form 2 h.kept))))) hne hconn
    (K := {z | h.form 2 h.slid z ≤ 0 ∧ 0 ≤ h.form 1 h.slid z ∧ 0 ≤ h.form 1 h.kept z ∧
      0 ≤ h.form 2 h.kept z})
    ((isClosed_le (h.continuous_form 2 h.slid) continuous_const).inter
      ((isClosed_le continuous_const (h.continuous_form 1 h.slid)).inter
        ((isClosed_le continuous_const (h.continuous_form 1 h.kept)).inter
          (isClosed_le continuous_const (h.continuous_form 2 h.kept)))))
    (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
    (fun z hz => ⟨Or.inl hz.1, Or.inl hz.2.1, Or.inl hz.2.2.1⟩)
    (fun z hz => ⟨hz.2.2.1.ne', hz.2.2.2.ne', hz.2.1.ne', hz.1.ne⟩)
    fun z hz h1 h2 h3 h4 => ⟨lt_of_le_of_ne hz.1 h4, lt_of_le_of_ne hz.2.1 (Ne.symm h3),
      lt_of_le_of_ne hz.2.2.1 (Ne.symm h1), lt_of_le_of_ne hz.2.2.2 (Ne.symm h2)⟩
  exact ⟨hreg, hχ'.trans hχ, hne⟩

/-- **Recognition on the pants.**  A combination of the four insides with no value where it may
not be non-zero, a known sum of sides near the crossings on the pants, and regions that give index
zero is a null domain. -/
theorem exists_isNullDomain_pants (θ : M.Generator 1 2) (hfill : h.fill ⊆ h.window)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip)
    {k : Fin 4 → Fin M.d → ℤ} {f : M.Surface → ℤ}
    (hf : ∀ p, f p = k 1 h.kept * h.inside 1 h.kept p + k 2 h.kept * h.inside 2 h.kept p +
      (k 1 h.slid * h.inside 1 h.slid p + k 2 h.slid * h.inside 2 h.slid p))
    (hk : ∀ a c, c ≠ h.kept → c ≠ h.slid → k a c = 0)
    (hzero : ∀ z ∈ h.window, h.chart z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) →
      z ∉ h.fill → f (h.chart z) = 0)
    {κ : Type*} [Fintype κ] {Q : κ → Set ℂ} (hQ : ∀ s, Q s ⊆ h.fill)
    (hQne : ∀ s, (Q s).Nonempty) (hQd : Pairwise fun s s' => Disjoint (Q s) (Q s'))
    (hreg : ∀ s, h.chart '' Q s ∈ regions (range ∘ M.curve 1) (range ∘ M.curve 2))
    {v : κ → ℤ} (hv : ∀ s, ∀ z ∈ Q s, f (h.chart z) = v s)
    (hcover : ∀ z ∈ h.fill, h.chart z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) →
      f (h.chart z) ≠ 0 → ∃ s, z ∈ Q s)
    (hχ : ∑ s, (v s : ℚ) * eulerCharacteristic ↥(h.chart '' Q s) = 0)
    (hbal : k 2 h.slid + k 1 h.slid = 0) :
    ∃ n m : Fin M.d → ℤ, (∀ c, n c = k 1 c ∨ n c = -k 1 c) ∧
      (∀ c, m c = k 2 c ∨ m c = -k 2 c) ∧
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n m := by
  classical
  have hinj := h.isDisc.injOn
  have hloc : ∀ z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2), ∀ᶠ w in 𝓝 z, f w = f z :=
    fun z hz => h.eventually_eq_pants hfill hf hzero hz
  have hout : ∀ p ∉ h.chart '' h.window, f p = 0 := fun p hp => by
    rw [hf]; simp [h.inside_eq_zero _ _ hp]
  -- the crossings
  set e : Fin M.d → ℤ := fun i => if i = h.kept then k 2 h.slid else 0 with he
  have hside : ∀ i j p, p ∈ range (M.curve 1 i) → p ∈ range (M.curve 2 j) →
      IsSideSum (M.curve 1) (M.curve 2) f i j p (e i) (k 1 i) (k 2 j) := by
    intro i j p hi hj
    obtain rfl := h.eq_of_mem_of_mem hi hj
    by_cases hc : i = h.kept ∨ i = h.slid
    swap
    · obtain ⟨h1, h2⟩ := not_or.1 hc
      have hpT : p ∈ h.band ⟨i, h1, h2⟩ '' bandStrip := by
        have hi' : p ∈ range (M.curve (Fin.succ 0) i) := hi
        rw [h.range_graph ⟨i, h1, h2⟩] at hi'
        obtain ⟨t, rfl⟩ := hi'
        exact mem_image_of_mem _ ⟨mem_univ _, h.height_mem _ _ t⟩
      refine ⟨_, _, _, h.isBandSystem.isOpen_image ⟨i, h1, h2⟩ bandStrip
        (isOpen_univ.prod isOpen_Ioo) subset_rfl, hpT, hi, hj,
        h.isSideIndicator_band ⟨i, h1, h2⟩ 0, h.isSideIndicator_band ⟨i, h1, h2⟩ 1,
        fun z hz _ _ => ?_⟩
      rw [hout z fun e' => disjoint_left.1 (h.disjoint _) hz e', hk 1 i h1 h2, hk 2 i h1 h2]
      simp [he, h1]
    obtain ⟨e1, hs1, -⟩ := h.circle_spec (Or.inl rfl) hc
    obtain ⟨z, hz, rfl⟩ := (e1 ▸ hi : p ∈ _)
    obtain ⟨e2, hs2, -⟩ := h.circle_spec (Or.inr rfl) hc
    obtain ⟨z', hz', hzz⟩ := (e2 ▸ hj : h.chart z ∈ _)
    rw [hinj (h.window_subset (hs2 hz')) (h.window_subset (hs1 hz)) hzz] at hz'
    rcases hc with rfl | rfl
    · -- near the kept crossings
      set T := h.window ∩ ({z | h.form 2 h.slid z < 0} ∩ {z | 0 < h.form 1 h.slid z})
      have hTo : IsOpen T := h.isOpen_window.inter
        ((isOpen_lt (h.continuous_form 2 h.slid) continuous_const).inter
          (isOpen_lt continuous_const (h.continuous_form 1 h.slid)))
      obtain ⟨n1, n2⟩ := h.kept_nested (Or.inl rfl) (le_of_eq hz)
      refine ⟨_, _, _, h.isDisc.isOpen_image hTo (inter_subset_left.trans h.window_subset),
        mem_image_of_mem _ (show z ∈ T from ⟨hs1 hz, n1, n2⟩), hi, hj,
        h.isSideIndicator_window (Or.inl rfl) (Or.inl rfl) hTo inter_subset_left,
        h.isSideIndicator_window (Or.inr rfl) (Or.inl rfl) hTo inter_subset_left, ?_⟩
      rintro _ ⟨w, ⟨hwW, hw1, hw2⟩, rfl⟩ - -
      rw [hf]
      simp only [inside, insideIndicator_apply (hinj.mono h.window_subset) hwW, he, if_pos]
      simp only [form, mem_ofPred_eq] at hw1 hw2
      rw [if_neg (lt_asymm hw2), if_pos hw1]
      ring
    · -- near the crossings of the old and the slid circle
      set T := h.window ∩ ({z | 0 < h.form 1 h.kept z} ∩ {z | 0 < h.form 2 h.kept z})
      have hTo : IsOpen T := h.isOpen_window.inter
        ((isOpen_lt continuous_const (h.continuous_form 1 h.kept)).inter
          (isOpen_lt continuous_const (h.continuous_form 2 h.kept)))
      have hpos : ∀ a, a = (1 : Fin 4) ∨ a = 2 → 0 < h.form a h.kept z := fun a ha => by
        by_contra hh
        exact (h.kept_nested ha (not_lt.1 hh)).2.ne' hz
      refine ⟨_, _, _, h.isDisc.isOpen_image hTo (inter_subset_left.trans h.window_subset),
        mem_image_of_mem _ (show z ∈ T from ⟨hs1 hz, hpos 1 (Or.inl rfl), hpos 2 (Or.inr rfl)⟩),
        hi, hj, h.isSideIndicator_window (Or.inl rfl) (Or.inr rfl) hTo inter_subset_left,
        h.isSideIndicator_window (Or.inr rfl) (Or.inr rfl) hTo inter_subset_left, ?_⟩
      rintro _ ⟨w, ⟨hwW, hw1, hw2⟩, rfl⟩ - -
      rw [hf]
      simp only [inside, insideIndicator_apply (hinj.mono h.window_subset) hwW, he,
        if_neg h.kept_ne.symm]
      simp only [form, mem_ofPred_eq] at hw1 hw2
      rw [if_neg (lt_asymm hw1), if_neg (lt_asymm hw2)]
      ring
  -- the mean at a crossing
  have hconst : ∀ z ∉ (⋃ k, range (M.curve 1 k)) ∪ ⋃ k, range (M.curve 2 k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (M.curve 1 k)) ∪ ⋃ k, range (M.curve 2 k))ᶜ z,
        f w = f z := fun z hz w hw' =>
    isPreconnected_connectedComponentIn.constant
      (fun y hy => (continuousWithinAt_const (b := f y)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hloc y (connectedComponentIn_subset _ _ hy))) rfl) hw'
      (mem_connectedComponentIn hz)
  set ν : Fin M.d → ℚ := fun i =>
    if i = h.kept then (k 2 h.slid : ℚ) + ((k 1 h.kept : ℚ) + k 2 h.kept) / 2 else 0 with hν
  have hbal' : (k 1 h.slid : ℚ) + k 2 h.slid = 0 := by exact_mod_cast (add_comm _ _).trans hbal
  have hmean : ∀ i p, p ∈ range (M.curve 1 i) → p ∈ range (M.curve 2 i) →
      pointMeasureAt (range ∘ M.curve 1) (range ∘ M.curve 2) f p = ν i := by
    intro i p hi hj
    rw [(hside i i p hi hj).pointMeasureAt_eq (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
      hconst (mem_crossings.1 ((M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).mem_toFinset.2
        ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨i, hj⟩⟩))]
    by_cases h1 : i = h.kept
    · subst h1; simp [he, hν]
    by_cases h2 : i = h.slid
    · subst h2
      simp only [he, hν, if_neg h1, Int.cast_zero, zero_add, hbal', zero_div]
    · simp [he, hν, h1, hk 1 i h1 h2, hk 2 i h1 h2]
  -- the crossings of the kept circles
  obtain ⟨-, -, -, m45, -⟩ := h.mark_lt
  obtain ⟨P, hPcard, hP⟩ : ∃ P : Finset M.Surface, P.card = 2 ∧
      ∀ p, p ∈ P ↔ p ∈ range (M.curve 1 h.kept) ∧ p ∈ range (M.curve 2 h.kept) := by
    obtain ⟨e1, s1, l1⟩ := h.circle_spec (a := 1) (Or.inl rfl) (Or.inl rfl)
    obtain ⟨e2, s2, l2⟩ := h.circle_spec (a := 2) (Or.inr rfl) (Or.inl rfl)
    have hla := h.left_kept 1 (by decide)
    have hlb := h.left_kept 2 (by decide)
    have hra := h.right_kept 1 (by decide)
    have hrb := h.right_kept 2 (by decide)
    obtain ⟨u, w, hw0, hmeet⟩ : ∃ u w : ℝ, 0 < w ∧ ∀ z : ℂ,
        h.form 1 h.kept z = 0 ∧ h.form 2 h.kept z = 0 ↔ z = ⟨u, w⟩ ∨ z = ⟨u, -w⟩ := by
      rcases lt_trichotomy (h.leftEnd 1 h.kept) (h.leftEnd 2 h.kept) with e | e | e
      · exact exists_roundForm_meet e (by linarith) (h.order_kept 0 1 e)
      · exact absurd (h.injective_kept (a₁ := 0) (a₂ := 1) e) (by decide)
      · obtain ⟨u, w, hw0, hmeet⟩ := exists_roundForm_meet (x := h.leftEnd 2 h.kept)
          (y := h.rightEnd 2 h.kept) e (by linarith) (h.order_kept 1 0 e)
        exact ⟨u, w, hw0, fun z => and_comm.trans (hmeet z)⟩
    have hin : ∀ z : ℂ, z = ⟨u, w⟩ ∨ z = ⟨u, -w⟩ → z ∈ h.window := fun z hz => s1 ((hmeet z).2 hz).1
    refine ⟨{h.chart ⟨u, w⟩, h.chart ⟨u, -w⟩}, Finset.card_pair fun e => ?_, fun p => ?_⟩
    · have := congrArg Complex.im (hinj (h.window_subset (hin _ (Or.inl rfl)))
        (h.window_subset (hin _ (Or.inr rfl))) e)
      simp only at this
      linarith
    · rw [Finset.mem_insert, Finset.mem_singleton, e1, e2]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem _ ((hmeet _).2 (Or.inl rfl)).1,
            mem_image_of_mem _ ((hmeet _).2 (Or.inl rfl)).2⟩
        · exact ⟨mem_image_of_mem _ ((hmeet _).2 (Or.inr rfl)).1,
            mem_image_of_mem _ ((hmeet _).2 (Or.inr rfl)).2⟩
      · rintro ⟨⟨z, hz, rfl⟩, z', hz', hzz⟩
        rw [hinj (h.window_subset (s2 hz')) (h.window_subset (s1 hz)) hzz] at hz'
        exact ((hmeet z).1 ⟨hz, hz'⟩).imp (congrArg h.chart) (congrArg h.chart)
  refine exists_isNullDomain (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
    (crosses_curve (by decide)) (crosses_curve (by decide)) hloc
    (fun y hy => by obtain ⟨m, rfl⟩ := hy; exact hout _ (hw m).1)
    (fun i j p hi hj => ⟨_, hside i j p hi hj⟩) θ.2 (R := fun s => h.chart '' Q s) hreg
    (fun s s' hss => ?_) (v := v) (fun s => forall_mem_image.2 (hv s)) (fun y hy hfy => ?_)
    (X := crossings M) (fun p => mem_crossings) ?_
  · by_contra hne
    obtain ⟨z, hz⟩ := hQne s
    obtain ⟨z', hz', hzz⟩ : h.chart z ∈ h.chart '' Q s' :=
      (show h.chart '' Q s = h.chart '' Q s' from hss) ▸ mem_image_of_mem h.chart hz
    rw [hinj (h.window_subset (hfill (hQ _ hz'))) (h.window_subset (hfill (hQ _ hz))) hzz] at hz'
    exact disjoint_left.1 (hQd hne) hz hz'
  · have hyw : y ∈ h.chart '' h.window := by
      by_contra e'
      exact hfy (hout y e')
    obtain ⟨z, hz, rfl⟩ := hyw
    have hzf : z ∈ h.fill := by
      by_contra e'
      exact hfy (hzero z hz hy e')
    exact (hcover z hzf hy hfy).imp fun s hs => mem_image_of_mem _ hs
  · rw [h.pointMeasure_eq θ hmean, hχ]
    have hsum : ∑ p ∈ crossings M, pointMeasureAt (range ∘ M.curve 1) (range ∘ M.curve 2) f p =
        2 * ν h.kept := by
      rw [← Finset.sum_subset (s₁ := P) (fun p hp => ?_) fun p hp hpP => ?_,
        Finset.sum_congr rfl (g := fun _ => ν h.kept)
          fun p hp => hmean _ p ((hP p).1 hp).1 ((hP p).1 hp).2]
      · simp [hPcard, two_mul]
      · exact (M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).mem_toFinset.2
          ⟨mem_iUnion.2 ⟨_, ((hP p).1 hp).1⟩, mem_iUnion.2 ⟨_, ((hP p).1 hp).2⟩⟩
      · obtain ⟨hp1, hp2⟩ := (M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).mem_toFinset.1 hp
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp1
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp2
        obtain rfl := h.eq_of_mem_of_mem hi hj
        rw [hmean i p hi hj, hν]
        exact if_neg fun (e' : i = h.kept) => hpP ((hP p).2 ⟨e' ▸ hi, e' ▸ hj⟩)
    have hθ : ∑ i, ν i = ν h.kept :=
      Finset.sum_eq_single _ (fun i _ hi => if_neg hi) fun e' => absurd (Finset.mem_univ _) e'
    rw [hsum, hθ]
    ring

include h in
/-- The coefficients of a combination of insides on the pants. -/
theorem apply_single (u v : ℤ) (c : Fin M.d) :
    (Pi.single h.kept u + Pi.single h.slid v : Fin M.d → ℤ) c =
      if c = h.kept then u else if c = h.slid then v else 0 := by
  by_cases h1 : c = h.kept
  · subst h1; simp [h.kept_ne]
  · by_cases h2 : c = h.slid
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **The domain between the kept circles** is periodic of index zero and jumps by one across
each of them. -/
theorem exists_isNullDomain_kept (θ : M.Generator 1 2) (hfill : h.fill ⊆ h.window)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip) :
    ∃ n m : Fin M.d → ℤ, (∀ k, n k = (Pi.single h.kept 1 : Fin M.d → ℤ) k ∨
        n k = -(Pi.single h.kept 1 : Fin M.d → ℤ) k) ∧
      (∀ k, m k = (Pi.single h.kept (-1) : Fin M.d → ℤ) k ∨
        m k = -(Pi.single h.kept (-1) : Fin M.d → ℤ) k) ∧
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 h.keptDomain n m := by
  classical
  obtain ⟨r12, x12, ne12⟩ := h.kept_region hfill (a := 1) (b := 2) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨r21, x21, ne21⟩ := h.kept_region hfill (a := 2) (b := 1) (Or.inr ⟨rfl, rfl⟩)
  have hval : ∀ z ∈ h.window, h.keptDomain (h.chart z) =
      (if h.form 1 h.kept z < 0 then 1 else 0) - if h.form 2 h.kept z < 0 then 1 else 0 :=
    fun z hz => by rw [keptDomain, Pi.sub_apply, h.inside_apply _ _ hz, h.inside_apply _ _ hz]
  obtain ⟨n, m, hn, hm, hnull⟩ := h.exists_isNullDomain_pants θ hfill hw
    (k := fun a c => if c = h.kept then (if a = 1 then 1 else -1) else 0) (f := h.keptDomain)
    (fun p => by simp [keptDomain, h.kept_ne.symm]; ring)
    (fun a c h1 _ => if_neg h1)
    (fun z hz hoff hzf => by
      rw [hval z hz]
      obtain ⟨a, b, -, -⟩ := (h.chart_mem_offCurves_iff hz).1 hoff
      by_cases e1 : h.form 1 h.kept z < 0
      · by_cases e2 : h.form 2 h.kept z < 0
        · rw [if_pos e1, if_pos e2, sub_self]
        · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inl rfl) e1.le
          exact absurd ⟨Or.inl i1.le, Or.inl i2.le, Or.inr (not_lt.1 e2)⟩ hzf
      · by_cases e2 : h.form 2 h.kept z < 0
        · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inr rfl) e2.le
          exact absurd ⟨Or.inl i1.le, Or.inl i2.le, Or.inl (not_lt.1 e1)⟩ hzf
        · rw [if_neg e1, if_neg e2, sub_self])
    (Q := fun s : Bool => bif s then {z | h.form 1 h.kept z < 0 ∧ 0 < h.form 2 h.kept z}
      else {z | h.form 2 h.kept z < 0 ∧ 0 < h.form 1 h.kept z})
    (fun s z hz => by
      cases s
      · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inr rfl) hz.1.le
        exact ⟨Or.inl i1.le, Or.inl i2.le, Or.inl hz.2.le⟩
      · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inl rfl) hz.1.le
        exact ⟨Or.inl i1.le, Or.inl i2.le, Or.inr hz.2.le⟩)
    (fun s => by cases s; exacts [ne21, ne12])
    (fun s s' hss => disjoint_left.2 fun z hz hz' => by
      cases s <;> cases s'
      exacts [hss rfl, lt_asymm hz.1 hz'.2, lt_asymm hz.1 hz'.2, hss rfl])
    (fun s => by cases s; exacts [r21, r12])
    (v := fun s => bif s then 1 else -1)
    (fun s z hz => by
      cases s
      · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inr rfl) hz.1.le
        rw [hval z (hfill ⟨Or.inl i1.le, Or.inl i2.le, Or.inl hz.2.le⟩),
          if_neg (lt_asymm hz.2), if_pos hz.1]
        rfl
      · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inl rfl) hz.1.le
        rw [hval z (hfill ⟨Or.inl i1.le, Or.inl i2.le, Or.inr hz.2.le⟩),
          if_pos hz.1, if_neg (lt_asymm hz.2)]
        rfl)
    (fun z hz hoff hne => by
      obtain ⟨a, b, -, -⟩ := (h.chart_mem_offCurves_iff (hfill hz)).1 hoff
      rw [hval z (hfill hz)] at hne
      rcases a.lt_or_gt with a | a <;> rcases b.lt_or_gt with b | b
      · simp [a, b] at hne
      · exact ⟨true, a, b⟩
      · exact ⟨false, b, a⟩
      · simp [lt_asymm a, lt_asymm b] at hne)
    (by simp [x12, x21]) (by simp [h.kept_ne.symm])
  refine ⟨n, m, fun c => ?_, fun c => ?_, hnull⟩
  · refine (hn c).imp (fun e => e.trans ?_) (fun e => e.trans ?_) <;>
      by_cases hc : c = h.kept <;> simp [hc]
  · refine (hm c).imp (fun e => e.trans ?_) (fun e => e.trans ?_) <;>
      by_cases hc : c = h.kept <;> simp [hc]

/-- **The domain of the slid circle** is periodic of index zero; it jumps by one across the slid
circle, across the old one and across the first kept one, and not elsewhere. -/
theorem exists_isNullDomain_slid (θ : M.Generator 1 2) (hfill : h.fill ⊆ h.window)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip) :
    ∃ n m : Fin M.d → ℤ,
      (∀ k, n k = (Pi.single h.kept (-1) + Pi.single h.slid (-1) : Fin M.d → ℤ) k ∨
        n k = -(Pi.single h.kept (-1) + Pi.single h.slid (-1) : Fin M.d → ℤ) k) ∧
      (∀ k, m k = (Pi.single h.slid 1 : Fin M.d → ℤ) k ∨
        m k = -(Pi.single h.slid 1 : Fin M.d → ℤ) k) ∧
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 h.slidDomain n m := by
  classical
  obtain ⟨rA, xA, neA⟩ := h.kept_region hfill (a := 2) (b := 1) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨rB, xB, neB⟩ := h.cap_region hfill
  obtain ⟨rR, xR, neR⟩ := h.annulus_region hfill
  have hval : ∀ z ∈ h.window, h.slidDomain (h.chart z) =
      (if h.form 2 h.slid z < 0 then 1 else 0) - (if h.form 1 h.slid z < 0 then 1 else 0) -
        if h.form 1 h.kept z < 0 then 1 else 0 :=
    fun z hz => by
      simp only [slidDomain, Pi.sub_apply, h.inside_apply _ _ hz]
  have hkept : ∀ {a : Fin 4}, a = 1 ∨ a = 2 → ∀ {z : ℂ}, h.form 1 h.slid z ≤ 0 →
      0 < h.form a h.kept z := fun {a} ha {z} hz => by
    by_contra e
    exact absurd hz (not_le.2 (h.kept_nested ha (not_lt.1 e)).2)
  have hQfill : ∀ s : Fin 3, (![{z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
        0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z},
      {z | h.form 2 h.kept z < 0 ∧ 0 < h.form 1 h.kept z},
      {z | h.form 1 h.slid z < 0 ∧ 0 < h.form 2 h.slid z}] s : Set ℂ) ⊆ h.fill := by
    intro s z hz
    fin_cases s
    · exact ⟨Or.inl hz.1.le, Or.inl hz.2.1.le, Or.inl hz.2.2.1.le⟩
    · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inr rfl) hz.1.le
      exact ⟨Or.inl i1.le, Or.inl i2.le, Or.inl hz.2.le⟩
    · exact ⟨Or.inr hz.1.le, Or.inr hz.2.le, Or.inl (hkept (Or.inl rfl) hz.1.le).le⟩
  obtain ⟨n, m, hn, hm, hnull⟩ := h.exists_isNullDomain_pants θ hfill hw
    (k := fun a c => if c = h.kept then (if a = 1 then -1 else 0)
      else if c = h.slid then (if a = 1 then -1 else 1) else 0) (f := h.slidDomain)
    (fun p => by simp [slidDomain, h.kept_ne.symm]; ring)
    (fun a c h1 h2 => by simp [h1, h2])
    (fun z hz hoff hzf => by
      rw [hval z hz]
      obtain ⟨a, -, c, d⟩ := (h.chart_mem_offCurves_iff hz).1 hoff
      by_cases e1 : h.form 1 h.slid z < 0
      · have hA := hkept (Or.inl rfl) e1.le
        by_cases e2 : h.form 2 h.slid z < 0
        · rw [if_pos e1, if_pos e2, if_neg (lt_asymm hA)]; norm_num
        · exact absurd ⟨Or.inr e1.le, Or.inr (not_lt.1 e2), Or.inl hA.le⟩ hzf
      · by_cases e2 : h.form 2 h.slid z < 0
        · by_cases e3 : h.form 1 h.kept z < 0
          · rw [if_neg e1, if_pos e2, if_pos e3]; norm_num
          · exact absurd ⟨Or.inl e2.le, Or.inl (not_lt.1 e1), Or.inl (not_lt.1 e3)⟩ hzf
        · have e3 : ¬h.form 1 h.kept z < 0 := fun e3 =>
            e2 (h.kept_nested (Or.inl rfl) e3.le).1
          rw [if_neg e1, if_neg e2, if_neg e3]; norm_num)
    (Q := ![{z | h.form 2 h.slid z < 0 ∧ 0 < h.form 1 h.slid z ∧
        0 < h.form 1 h.kept z ∧ 0 < h.form 2 h.kept z},
      {z | h.form 2 h.kept z < 0 ∧ 0 < h.form 1 h.kept z},
      {z | h.form 1 h.slid z < 0 ∧ 0 < h.form 2 h.slid z}]) hQfill
    (fun s => by fin_cases s; exacts [neR, neA, neB])
    (fun s s' hss => disjoint_left.2 fun z hz hz' => by
      fin_cases s <;> fin_cases s'
      exacts [hss rfl, lt_asymm hz'.1 hz.2.2.2, lt_asymm hz'.1 hz.2.1,
        lt_asymm hz.1 hz'.2.2.2, hss rfl, lt_asymm hz'.1 (h.kept_nested (Or.inr rfl) hz.1.le).2,
        lt_asymm hz.1 hz'.2.1, lt_asymm hz.1 (h.kept_nested (Or.inr rfl) hz'.1.le).2, hss rfl])
    (fun s => by fin_cases s; exacts [rR, rA, rB])
    (v := ![1, 1, -1])
    (fun s z hz => by
      have hzw := hfill (hQfill s hz)
      rw [hval z hzw]
      fin_cases s
      · rw [if_pos hz.1, if_neg (lt_asymm hz.2.1), if_neg (lt_asymm hz.2.2.1)]; norm_num
      · obtain ⟨i1, i2⟩ := h.kept_nested (Or.inr rfl) hz.1.le
        rw [if_neg (lt_asymm hz.2), if_pos (show h.form 2 h.slid z < 0 from i1),
          if_neg (lt_asymm (show 0 < h.form 1 h.slid z from i2))]
        norm_num
      · rw [if_neg (lt_asymm hz.2), if_pos hz.1,
          if_neg (lt_asymm (hkept (Or.inl rfl) hz.1.le))]
        norm_num)
    (fun z hz hoff hne => by
      obtain ⟨a, b, c, d⟩ := (h.chart_mem_offCurves_iff (hfill hz)).1 hoff
      rw [hval z (hfill hz)] at hne
      rcases c.lt_or_gt with c | c
      · rcases d.lt_or_gt with d | d
        · simp [c, d, lt_asymm (hkept (Or.inl rfl) c.le)] at hne
        · exact ⟨2, c, d⟩
      · rcases d.lt_or_gt with d | d
        · rcases a.lt_or_gt with a | a
          · simp [lt_asymm c, d, a] at hne
          · rcases b.lt_or_gt with b | b
            exacts [⟨1, b, a⟩, ⟨0, d, c, a, b⟩]
        · have a' : ¬h.form 1 h.kept z < 0 := fun e =>
            lt_asymm d (h.kept_nested (Or.inl rfl) e.le).1
          simp [lt_asymm c, lt_asymm d, a'] at hne)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      erw [xR, xA, xB]
      norm_num) (by simp [h.kept_ne.symm])
  refine ⟨n, m, fun c => ?_, fun c => ?_, hnull⟩
  · refine (hn c).imp (fun e => e.trans ?_) (fun e => e.trans ?_) <;>
      rw [h.apply_single] <;> simp
  · refine (hm c).imp (fun e => e.trans ?_) (fun e => e.trans ?_) <;>
      by_cases hc : c = h.slid
    · subst hc; simp [h.kept_ne.symm]
    · simp [hc]
    · subst hc; simp [h.kept_ne.symm]
    · simp [hc]

end SlideModel

end FloerAnalysis.HS
