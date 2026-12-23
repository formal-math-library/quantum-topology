/-
The disc with boundary intervals as a strip with intervals on its lower edge.
-/
import Canon.Lemmas.FactorizationHomology.GluedDisc.Strip
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.FurtherNotions.KirbySteps.Respaced
import Mathlib.Topology.UnitInterval

/-!
# The disc with boundary intervals as a strip

The rim of the closed unit disc carries the intervals `0, …, 2 n`, in this order.  The disc without
the interval `0` is mapped to the strip `0 ≤ y < 1` of the plane: the interval `0` becomes the upper
edge, and the interval `k` the part of the lower edge over `k - 3 / 4 ≤ x ≤ k - 1 / 4`.

## Main definitions

* `GluingPattern.RimIntervals n`: disjoint intervals on the rim of the disc.
* `GluingPattern.RimIntervals.toPlane A`: the map to the strip.
* `GluingPattern.RimIntervals.ofPlane A`: its inverse.
-/

open Complex Set Filter Metric
open unitInterval (nonneg' le_one')
open scoped Topology Real ContDiff unitInterval

noncomputable section

namespace GluingPattern

open GluedDisc

/-- Disjoint closed intervals on the rim of the unit disc, labelled `0, …, 2 n` in their
counterclockwise order.  The interval `k` consists of the points at the angles `angle k t`, for `t`
from `0` to `1`. -/
structure RimIntervals (n : ℕ) where
  /-- The angle of the point `t` of the interval `k`. -/
  angle : Fin (2 * n + 1) → I → ℝ
  /-- The angle depends continuously on the point. -/
  continuous_angle : ∀ k, Continuous (angle k)
  /-- Each interval runs counterclockwise. -/
  strictMono_angle : ∀ k, StrictMono (angle k)
  /-- The intervals follow each other counterclockwise. -/
  angle_lt_angle : ∀ k l, k < l → angle k 1 < angle l 0
  /-- The intervals go round the disc at most once. -/
  angle_lt_add : ∀ k, angle k 1 < angle 0 0 + 2 * π

/-- An increasing map of the line with given values in the same order. -/
theorem GluedDisc.exists_increasing {α : Type*} [Finite α] {x y : α → ℝ} (hx : Function.Injective x)
    (h : ∀ i j, x i < x j → y i < y j) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ Function.Surjective θ ∧
      ∀ i, θ (x i) = y i := by
  cases nonempty_fintype α
  let : LinearOrder α := LinearOrder.lift' x hx
  let e := monoEquivOfFin α rfl
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, |x j| < c ∧ |y j| < c := by
    obtain ⟨c, hc⟩ := (Set.finite_range fun j => |x j| + |y j|).bddAbove
    refine ⟨c + 1, fun j => ?_⟩
    have := hc (mem_range_self j)
    constructor <;> linarith [abs_nonneg (x j), abs_nonneg (y j)]
  obtain ⟨θ, K, hθ, hθ', hK, -, hid, he⟩ := FurtherNotions.RelativeHandlebody.exists_increasing_places
    (p := fun i => x (e i)) (p' := fun i => y (e i)) (fun i j hij => e.strictMono hij)
    (fun i j hij => h _ _ (e.strictMono hij)) (fun j => (hc _).1) fun j => (hc _).2
  refine ⟨θ, hθ, hθ', fun y => ?_, fun i => by simpa using he (e.symm i)⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  have hr' : ∀ s, r ≤ |s| → θ s = s := fun s hs => hid s fun h =>
    (mem_ball_zero_iff.1 (hr h)).not_ge hs
  have h0 : r ≤ |(|r| + |y|)| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self r, abs_nonneg y]
  have h1 := hr' (|r| + |y|) h0
  have h2 := hr' (-(|r| + |y|)) (h0.trans_eq (abs_neg _).symm)
  exact mem_range_of_exists_le_of_exists_ge hθ.continuous
    ⟨_, h2.trans_le (by linarith [neg_abs_le y, abs_nonneg r])⟩
    ⟨_, (by linarith [le_abs_self y, abs_nonneg r] : y ≤ _).trans_eq h1.symm⟩

namespace RimIntervals

/-- Intervals with equal spaces between them. -/
instance (n : ℕ) : Inhabited (RimIntervals n) where
  default :=
    { angle := fun k t => ((k : ℕ) + (t : ℝ) / 2) * (2 * π / (2 * n + 1))
      continuous_angle := fun k => by fun_prop
      strictMono_angle := fun k s t h => by
        have h' : (s : ℝ) < t := h
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      angle_lt_angle := fun k l h => by
        have h' : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        simp only [Icc.coe_one, Icc.coe_zero]
        linarith
      angle_lt_add := fun k => by
        have h' : ((k : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast Nat.lt_succ_iff.1 k.2
        have hn : (0 : ℝ) < 2 * n + 1 := by positivity
        simp only [Icc.coe_one, Icc.coe_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
          zero_div, add_zero, zero_mul, zero_add]
        rw [← mul_div_assoc, div_lt_iff₀ hn]
        nlinarith [Real.pi_pos] }

variable {n : ℕ} (A : RimIntervals n)

/-- The interval `0` is not a point. -/
theorem start_lt : A.angle 0 0 < A.angle 0 1 := A.strictMono_angle 0 zero_lt_one

/-- The glued intervals lie on the arc outside the interval `0`. -/
theorem angle_mem (k : Fin (2 * n)) (t : I) :
    A.angle k.succ t ∈ Ioo (A.angle 0 1) (A.angle 0 0 + 2 * π) :=
  ⟨(A.angle_lt_angle 0 k.succ k.succ_pos).trans_le ((A.strictMono_angle _).monotone nonneg'),
    ((A.strictMono_angle _).monotone le_one').trans_lt (A.angle_lt_add _)⟩

/-- The place of the point `t` of the interval `k + 1` on the lower edge of the strip. -/
def edgePlace (k : Fin (2 * n)) (t : I) : ℝ :=
  edgePosition (A.angle 0 0) (A.angle 0 1) (A.angle k.succ t)

/-- The place is an increasing function of the point. -/
theorem strictMono_edgePlace (k : Fin (2 * n)) : StrictMono (A.edgePlace k) := fun _ _ h =>
  strictMonoOn_edgePosition A.start_lt (A.angle_lt_add 0) (A.angle_mem k _) (A.angle_mem k _)
    (A.strictMono_angle _ h)

/-- The intervals follow each other on the lower edge. -/
theorem edgePlace_lt {k l : Fin (2 * n)} (h : k < l) (s t : I) :
    A.edgePlace k s < A.edgePlace l t :=
  strictMonoOn_edgePosition A.start_lt (A.angle_lt_add 0) (A.angle_mem k _) (A.angle_mem l _)
    (((A.strictMono_angle _).monotone le_one').trans_lt
      ((A.angle_lt_angle _ _ (Fin.succ_lt_succ_iff.2 h)).trans_le
        ((A.strictMono_angle _).monotone nonneg')))

/-- The place depends continuously on the point. -/
theorem continuous_edgePlace (k : Fin (2 * n)) : Continuous (A.edgePlace k) :=
  (continuousOn_edgePosition A.start_lt).comp_continuous (A.continuous_angle _) (A.angle_mem k)

/-- The lower edge is stretched so that the intervals come to their standard places. -/
theorem exists_spacing : ∃ θ : ℝ ≃o ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
    ∀ k : Fin (2 * n), θ (A.edgePlace k 0) = (k : ℕ) + 1 / 4 ∧
      θ (A.edgePlace k 1) = (k : ℕ) + 3 / 4 := by
  let e : Bool → I := fun d => bif d then 1 else 0
  have hlt : ∀ q r : Fin (2 * n) × Bool, A.edgePlace q.1 (e q.2) ≤ A.edgePlace r.1 (e r.2) →
      q = r ∨ q.1 < r.1 ∨ q.1 = r.1 ∧ q.2 = false ∧ r.2 = true := by
    rintro ⟨k, d⟩ ⟨l, d'⟩ h
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact Or.inr (Or.inl hkl)
    · have := (A.strictMono_edgePlace k).le_iff_le.1 h
      revert this
      cases d <;> cases d' <;> simp [e]
    · exact absurd h (A.edgePlace_lt hkl _ _).not_ge
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_increasing
    (x := fun q : Fin (2 * n) × Bool => A.edgePlace q.1 (e q.2))
    (y := fun q => (q.1 : ℕ) + (bif q.2 then 3 / 4 else 1 / 4))
    (fun ⟨k, d⟩ ⟨l, d'⟩ h => by
      rcases hlt _ _ h.le with h' | h' | ⟨rfl, rfl, rfl⟩
      · exact h'
      · exact absurd h (A.edgePlace_lt h' _ _).ne
      · exact absurd h (A.strictMono_edgePlace _ zero_lt_one).ne)
    fun ⟨k, d⟩ ⟨l, d'⟩ h => by
      rcases hlt _ _ h.le with h' | h' | ⟨rfl, rfl, rfl⟩
      · exact absurd (h' ▸ h) (lt_irrefl _)
      · have h5 : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h'
        cases d <;> cases d' <;> simp only [cond_true, cond_false] <;> linarith
      · norm_num
  exact ⟨(strictMono_of_deriv_pos h2).orderIsoOfSurjective θ h3, h1, h2,
    fun k => ⟨h4 (k, false), h4 (k, true)⟩⟩

/-- An increasing map of the line that brings the intervals to their standard places. -/
def spacing : ℝ ≃o ℝ := A.exists_spacing.choose

/-- The map of the disc to the strip `0 ≤ y ≤ 1` of the plane. -/
def toPlane (z : ℂ) : ℂ :=
  ⟨A.spacing (toStrip (A.angle 0 0) (A.angle 0 1) z).re,
    (toStrip (A.angle 0 0) (A.angle 0 1) z).im / π⟩

/-- The map of the strip `0 ≤ y ≤ 1` of the plane to the disc. -/
def ofPlane (ζ : ℂ) : ℂ :=
  ofStrip (A.angle 0 0) (A.angle 0 1) ⟨A.spacing.symm ζ.re, π * ζ.im⟩

/-- The place of the point `t` of the interval `k + 1` on the lower edge, after stretching. -/
def place (k : Fin (2 * n)) (t : I) : ℝ := A.spacing (A.edgePlace k t)

/-- The place is an increasing function of the point. -/
theorem strictMono_place (k : Fin (2 * n)) : StrictMono (A.place k) :=
  A.spacing.strictMono.comp (A.strictMono_edgePlace k)

/-- The place depends continuously on the point. -/
theorem continuous_place (k : Fin (2 * n)) : Continuous (A.place k) :=
  A.spacing.continuous.comp (A.continuous_edgePlace k)

/-- The first end point of an interval has its standard place. -/
theorem place_zero (k : Fin (2 * n)) : A.place k 0 = (k : ℕ) + 1 / 4 :=
  (A.exists_spacing.choose_spec.2.2 k).1

/-- The second end point of an interval has its standard place. -/
theorem place_one (k : Fin (2 * n)) : A.place k 1 = (k : ℕ) + 3 / 4 :=
  (A.exists_spacing.choose_spec.2.2 k).2

/-- The inside of an interval goes to the inside of its standard place. -/
theorem place_mem_Ioo (k : Fin (2 * n)) {t : I} (ht : t ∈ Ioo 0 1) :
    A.place k t ∈ Ioo ((k : ℕ) + 1 / 4 : ℝ) ((k : ℕ) + 3 / 4) :=
  ⟨(A.place_zero k).symm.trans_lt (A.strictMono_place k ht.1),
    (A.strictMono_place k ht.2).trans_eq (A.place_one k)⟩

/-- An interval goes to its standard place. -/
theorem place_mem_Icc (k : Fin (2 * n)) (t : I) :
    A.place k t ∈ Icc ((k : ℕ) + 1 / 4 : ℝ) ((k : ℕ) + 3 / 4) :=
  ⟨(A.place_zero k).symm.trans_le ((A.strictMono_place k).monotone nonneg'),
    ((A.strictMono_place k).monotone le_one').trans_eq (A.place_one k)⟩

/-- The part of the plane where the map to the strip is smooth.  It contains the inside of the disc
and the points of the rim between the ends of the interval `0` and outside this interval. -/
def slit : Set ℂ :=
  {z | z / turn (A.angle 0 0) (A.angle 0 1) ≠ pole (A.angle 0 0) (A.angle 0 1) ∧
    exchange (pole (A.angle 0 0) (A.angle 0 1)) (z / turn (A.angle 0 0) (A.angle 0 1)) ∈ slitPlane}

/-- The smooth part is open. -/
theorem isOpen_slit : IsOpen A.slit := by
  let u : ℂ → ℂ := fun z => z / turn (A.angle 0 0) (A.angle 0 1)
  have hu : Continuous u := continuous_id.div_const _
  have h1 : IsOpen {z | u z ≠ pole (A.angle 0 0) (A.angle 0 1)} := isOpen_ne_fun hu continuous_const
  exact ContinuousOn.isOpen_inter_preimage (f := exchange (pole (A.angle 0 0) (A.angle 0 1)) ∘ u)
    (fun z hz => ((hasDerivAt_exchange hz).continuousAt.comp hu.continuousAt).continuousWithinAt)
    h1 isOpen_slitPlane

/-- The map to the plane is smooth on the smooth part. -/
theorem contDiffOn_toPlane : ContDiffOn ℝ ∞ A.toPlane A.slit := by
  have h1 : DifferentiableOn ℂ (toStrip (A.angle 0 0) (A.angle 0 1)) A.slit := fun z hz => by
    obtain ⟨a, -, ha⟩ := exists_hasDerivAt_toStrip A.start_lt (A.angle_lt_add 0) hz.1 hz.2
    exact ha.differentiableAt.differentiableWithinAt
  have h2 := (h1.contDiffOn A.isOpen_slit (n := ∞)).restrict_scalars ℝ
  exact (equivRealProdCLM.symm.contDiff.comp_contDiffOn
    ((A.exists_spacing.choose_spec.1.comp_contDiffOn (reCLM.contDiff.comp_contDiffOn h2)).prodMk
      ((imCLM.contDiff.comp_contDiffOn h2).div_const π))).congr fun z _ =>
        rfl

/-- The map to the plane preserves orientation. -/
theorem det_fderiv_toPlane_pos {z : ℂ} (hz : z ∈ A.slit) : 0 < (fderiv ℝ A.toPlane z).det := by
  obtain ⟨a, ha0, ha⟩ := exists_hasDerivAt_toStrip A.start_lt (A.angle_lt_add 0) hz.1 hz.2
  set S := toStrip (A.angle 0 0) (A.angle 0 1)
  obtain ⟨hθ, hθ', -⟩ := A.exists_spacing.choose_spec
  have h1 := ha.complexToReal_fderiv
  have h2 := ((hθ.differentiable (by simp)).differentiableAt (x := (S z).re)).hasDerivAt
  have h3 := h2.comp_hasFDerivAt z (reCLM.hasFDerivAt.comp z h1)
  have h4 := (imCLM.hasFDerivAt.comp z h1).mul_const π⁻¹
  have h5 := equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp z (h3.prodMk h4)
  have h6 : HasFDerivAt A.toPlane _ z := h5
  have key : (fderiv ℝ A.toPlane z).det =
      deriv A.exists_spacing.choose (S z).re * normSq a / π := by
    rw [h6.fderiv, Manifold.det_eq_complexCross, Manifold.complexCross, normSq_apply]
    simp
    ring
  rw [key]
  exact div_pos (mul_pos (hθ' _) (normSq_pos.2 ha0)) Real.pi_pos

/-- The map to the plane is smooth inside the disc. -/
theorem mem_slit {z : ℂ} (hz : ‖z‖ < 1) : z ∈ A.slit :=
  ⟨(exchange_im_pos A.start_lt (A.angle_lt_add 0) hz).1,
    Or.inr (exchange_im_pos A.start_lt (A.angle_lt_add 0) hz).2.ne'⟩

/-- The map to the plane is smooth at the points of the glued intervals. -/
theorem exp_mem_slit (k : Fin (2 * n)) (t : I) :
    exp (A.angle k.succ t * Complex.I) ∈ A.slit := by
  obtain ⟨h1, h2⟩ := sin_pos_of_mem A.start_lt (A.angle_mem k t)
  obtain ⟨h3, h4⟩ := exchange_exp (β := A.angle 0 1) h2.ne'
  exact ⟨h3, h4 ▸ ofReal_mem_slitPlane.2 (div_pos h1 h2)⟩

/-- The glued intervals go to their places on the lower edge. -/
theorem toPlane_exp (k : Fin (2 * n)) (t : I) :
    A.toPlane (exp (A.angle k.succ t * Complex.I)) = A.place k t := by
  rw [toPlane, toStrip_exp A.start_lt (A.angle_mem k t), ofReal_re, ofReal_im, zero_div]
  rfl

/-- The rim goes to the lower edge. -/
theorem toPlane_im_eq_zero {z : ℂ} (hz : z ∈ A.slit) (h : ‖z‖ = 1) : (A.toPlane z).im = 0 := by
  have h1 := im_exchange_mul normSq_pole hz.1
  rw [normSq_eq_norm_sq (z / _), norm_div, norm_turn, h, div_one, one_pow, sub_self, mul_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_right (normSq_pos.2 (sub_ne_zero.2 hz.1.symm)).ne'
  have h3 := (mem_slitPlane_iff.1 hz.2).resolve_right (not_not.2 h2)
  rw [toPlane, toStrip, log_im, arg_eq_zero_iff.2 ⟨h3.le, h2⟩, zero_div]

/-- A point inside the standard place of an interval comes from the inside of the interval. -/
theorem exists_place_eq (k : Fin (2 * n)) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℕ) + 1 / 4 : ℝ) ((k : ℕ) + 3 / 4)) : ∃ t ∈ Ioo 0 1, A.place k t = x := by
  obtain ⟨t, rfl⟩ := mem_range_of_exists_le_of_exists_ge (A.continuous_place k)
    ⟨0, (A.place_zero k).trans_le hx.1.le⟩ ⟨1, hx.2.le.trans_eq (A.place_one k).symm⟩
  exact ⟨t, ⟨(A.strictMono_place k).lt_iff_lt.1 ((A.place_zero k).trans_lt hx.1),
    (A.strictMono_place k).lt_iff_lt.1 (hx.2.trans_eq (A.place_one k).symm)⟩, rfl⟩

/-- The places of the points of the intervals are distinct. -/
theorem place_inj {k l : Fin (2 * n)} {s t : I} (h : A.place k s = A.place l t) :
    k = l ∧ s = t := by
  have h1 := A.place_mem_Icc k s
  have h2 := A.place_mem_Icc l t
  rw [h] at h1
  have h3 : ((k : ℕ) : ℝ) < (l : ℕ) + 1 := by linarith [h1.1, h2.2]
  have h4 : ((l : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [h1.2, h2.1]
  obtain rfl : k = l := Fin.ext (by
    norm_cast at h3 h4
    omega)
  exact ⟨rfl, (A.strictMono_place k).injective h⟩

/-- The inside of the disc goes to the inside of the strip. -/
theorem toPlane_im_mem {z : ℂ} (hz : ‖z‖ < 1) : (A.toPlane z).im ∈ Ioo 0 1 := by
  obtain ⟨h1, h2⟩ := toStrip_im_mem A.start_lt (A.angle_lt_add 0) hz
  exact ⟨div_pos h1 Real.pi_pos, (div_lt_one Real.pi_pos).2 h2⟩

/-- A point of the disc is found from its place in the plane. -/
theorem ofPlane_toPlane {z : ℂ} (hz : z ∈ A.slit) : A.ofPlane (A.toPlane z) = z := by
  rw [ofPlane, toPlane, OrderIso.symm_apply_apply, mul_div_cancel₀ _ Real.pi_ne_zero, eta]
  exact ofStrip_toStrip A.start_lt (A.angle_lt_add 0) hz.1 (slitPlane_ne_zero hz.2)

/-- A point of the strip is found from its place in the disc. -/
theorem toPlane_ofPlane {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ 1) : A.toPlane (A.ofPlane ζ) = ζ := by
  rw [ofPlane, toPlane, toStrip_ofStrip A.start_lt (A.angle_lt_add 0)
    (mul_nonneg Real.pi_pos.le h0) (mul_le_of_le_one_right Real.pi_pos.le h1),
    OrderIso.apply_symm_apply, mul_div_cancel_left₀ _ Real.pi_ne_zero, eta]

/-- The inside of the strip goes to the inside of the disc. -/
theorem norm_ofPlane_lt_one {ζ : ℂ} (h0 : 0 < ζ.im) (h1 : ζ.im < 1) : ‖A.ofPlane ζ‖ < 1 :=
  norm_ofStrip_lt_one A.start_lt (A.angle_lt_add 0) (mul_pos Real.pi_pos h0)
    (mul_lt_of_lt_one_right Real.pi_pos h1)

/-- The map of the strip to the disc is continuous. -/
theorem continuousOn_ofPlane : ContinuousOn A.ofPlane {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ 1} := by
  refine (continuousOn_ofStrip A.start_lt (A.angle_lt_add 0)).comp (Continuous.continuousOn ?_)
    fun ζ hζ => ⟨mul_nonneg Real.pi_pos.le hζ.1, mul_le_of_le_one_right Real.pi_pos.le hζ.2⟩
  exact equivRealProdCLM.symm.continuous.comp
    ((A.spacing.symm.continuous.comp continuous_re).prodMk (continuous_const.mul continuous_im))

/-- The interval `0` becomes the upper edge. -/
theorem tendsto_toPlane_im {t : I} (h0 : 0 < t) (h1 : t < 1) :
    Tendsto (fun z => (A.toPlane z).im) (𝓝[ball 0 1] exp (A.angle 0 t * Complex.I)) (𝓝 1) := by
  have h := (tendsto_toStrip_im A.start_lt (A.angle_lt_add 0)
    ⟨A.strictMono_angle 0 h0, A.strictMono_angle 0 h1⟩).div_const π
  rwa [div_self Real.pi_ne_zero] at h

end RimIntervals

end GluingPattern

end
