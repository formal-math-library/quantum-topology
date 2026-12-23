/-
Layers of the standard births and deaths, and their shells.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Layers
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shells of standard births and deaths

In a shell from the radius `1/2` the time of a cobordism grows exponentially with the level.  With
such a change of the time the standard picture of a birth becomes a layer, and the diagram of the
layer is a shell over the standard birth; the same holds for a death.

## Main definitions and results

* `FoamCat.KirbyColour.IsTimeChange Θ Λ`: changes of the time.
* `FoamCat.KirbyColour.IsTimeChange.isLayer`: the layer of the standard birth.
* `FoamCat.KirbyColour.exists_birth_shell`, `FoamCat.KirbyColour.exists_death_shell`: the shells.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ}

/-- A change `Θ` of the levels in `[0, 1]` to times, with the inverse `Λ`. -/
structure IsTimeChange (Θ Λ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Θ
  deriv_pos : ∀ v, 0 < deriv Θ v
  deriv_mem : ∀ v ∈ Icc (0 : ℝ) 1, deriv Θ v ∈ Ioo (1 / 2 : ℝ) (3 / 2)
  map_zero : Θ 0 = 0
  map_one : Θ 1 = 1
  left_inv : ∀ v, Λ (Θ v) = v
  contDiffAt : ∀ v, ContDiffAt ℝ ∞ Λ (Θ v)

/-- The difference of the parameter of the arc from the half, faded in. -/
def blend (Θ : ℝ → ℝ) (w : ℝ) : ℝ := (Θ w - w / 2) * Real.smoothTransition (4 * w - 2)

/-- The parameter of the standard arc at the parameter `w` of the arc of the layer. -/
def arcTurn (Θ : ℝ → ℝ) (w : ℝ) : ℝ := w / 2 + blend Θ w - blend Θ (-w)

theorem blend_of_le (Θ : ℝ → ℝ) {w : ℝ} (hw : w ≤ 1 / 2) : blend Θ w = 0 := by
  simp [blend, Real.smoothTransition.zero_of_nonpos (show 4 * w - 2 ≤ 0 by linarith)]

theorem arcTurn_neg (Θ : ℝ → ℝ) (w : ℝ) : arcTurn Θ (-w) = -arcTurn Θ w := by
  simp only [arcTurn, neg_neg]; ring

theorem arcTurn_zero (Θ : ℝ → ℝ) : arcTurn Θ 0 = 0 := by simp [arcTurn]

/-- The standard arc has equal times at opposite parameters. -/
theorem arcTime_neg (u : ℝ) : arcTime (-u) = arcTime u := by
  simp only [arcTime, mul_neg, neg_neg]; ring

/-- Beyond the middle the time of the standard arc does not fall. -/
theorem deriv_arcTime_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ deriv arcTime u := by
  rcases lt_or_ge u (1 / 2) with h | h
  · have e : arcTime =ᶠ[𝓝 u] fun _ => 1 / 2 := by
      filter_upwards [Ioo_mem_nhds (show -(1 / 2) < u by linarith) h] with v hv
      simp [arcTime, Real.smoothTransition.zero_of_nonpos (show 8 * v - 4 ≤ 0 by linarith [hv.2]),
        Real.smoothTransition.zero_of_nonpos (show -(8 * v) - 4 ≤ 0 by linarith [hv.1])]
    rw [e.deriv_eq, deriv_const]
  · have e : arcTime =ᶠ[𝓝 u] fun v =>
        1 / 2 + (v - 1 / 2) * Real.smoothTransition (8 * v - 4) := by
      filter_upwards [Ioi_mem_nhds (show -(1 / 2) < u by linarith)] with v hv
      simp [arcTime, Real.smoothTransition.zero_of_nonpos
        (show -(8 * v) - 4 ≤ 0 by linarith [mem_Ioi.1 hv])]
    have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (8 * u - 4))
        (8 * u - 4) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hd : HasDerivAt (fun v => 1 / 2 + (v - 1 / 2) * Real.smoothTransition (8 * v - 4))
        (Real.smoothTransition (8 * u - 4) +
          (u - 1 / 2) * (deriv Real.smoothTransition (8 * u - 4) * 8)) u := by
      exact ((((hasDerivAt_id' u).sub_const (1 / 2)).fun_mul (hs.comp u
        (((hasDerivAt_id' u).const_mul 8).sub_const 4))).const_add (1 / 2)).congr_deriv (by simp)
    rw [e.deriv_eq, hd.deriv]
    exact add_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (by linarith)
      (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

/-- The level of the arc of a layer. -/
def arcLevel (Θ Λ : ℝ → ℝ) (w : ℝ) : ℝ := Λ (arcTime (arcTurn Θ w))

/-- The place of the arc of a layer. -/
def arcSpot (Θ : ℝ → ℝ) (j : ℕ) (w : ℝ) : ℝ := arcPlace j (arcTurn Θ w)

namespace IsTimeChange

variable {Θ Λ : ℝ → ℝ} (h : IsTimeChange Θ Λ)

include h

theorem differentiable : Differentiable ℝ Θ := h.contDiff.differentiable (by simp)

theorem strictMono : StrictMono Θ := strictMono_of_deriv_pos h.deriv_pos

/-- The bounds of the slope give bounds of the growth. -/
theorem sub_mem {v w : ℝ} (hv : 0 ≤ v) (hw : w ≤ 1) (hvw : v ≤ w) :
    Θ w - Θ v ∈ Icc ((w - v) / 2) (3 / 2 * (w - v)) := by
  rcases hvw.lt_or_eq with hlt | rfl
  · obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope Θ hlt h.contDiff.continuous.continuousOn
      h.differentiable.differentiableOn
    obtain ⟨h1, h2⟩ := h.deriv_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [e] at h1 h2
    rw [lt_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    constructor <;> linarith
  · simp

theorem early {v : ℝ} (hv : v ≤ 1 / 16) : Θ v ≤ 1 / 8 := by
  have h1 := (h.sub_mem le_rfl (show (1 / 16 : ℝ) ≤ 1 by norm_num) (by norm_num)).2
  rw [h.map_zero] at h1
  linarith [h.strictMono.monotone hv]

theorem late {v : ℝ} (hv : 3 / 4 ≤ v) : 5 / 8 ≤ Θ v := by
  have h1 := (h.sub_mem (show (0 : ℝ) ≤ 3 / 4 by norm_num) le_rfl (by norm_num)).2
  rw [h.map_one] at h1
  linarith [h.strictMono.monotone hv]

theorem very_late {v : ℝ} (hv : 15 / 16 ≤ v) : 3 / 4 ≤ Θ v := by
  have h1 := (h.sub_mem (show (0 : ℝ) ≤ 15 / 16 by norm_num) le_rfl (by norm_num)).2
  rw [h.map_one] at h1
  linarith [h.strictMono.monotone hv]

theorem exists_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ v ∈ Icc (0 : ℝ) 1, Θ v = t :=
  intermediate_value_Icc zero_le_one h.contDiff.continuous.continuousOn
    (by rwa [h.map_zero, h.map_one])

theorem mem_Icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Θ v ∈ Icc (0 : ℝ) 1 :=
  ⟨h.map_zero ▸ h.strictMono.monotone hv.1, h.map_one ▸ h.strictMono.monotone hv.2⟩

theorem contDiff_arcTurn : ContDiff ℝ ∞ (arcTurn Θ) := by
  have hb : ContDiff ℝ ∞ (blend Θ) := (h.contDiff.sub (contDiff_id.div_const 2)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  exact ((contDiff_id.div_const 2).add hb).sub (hb.comp contDiff_id.neg)

theorem deriv_arcTurn_pos (w : ℝ) : 0 < deriv (arcTurn Θ) w := by
  have hs : HasDerivAt Real.smoothTransition _ (4 * w - 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have key : ∀ w : ℝ, 0 ≤ w → 0 < deriv (arcTurn Θ) w := fun w hw => by
    rcases lt_or_ge w (1 / 2) with h1 | h1
    · have e : arcTurn Θ =ᶠ[𝓝 w] fun v => v / 2 := by
        filter_upwards [Ioo_mem_nhds (show -(1 / 2) < w by linarith) h1] with v hv
        simp [arcTurn, blend_of_le Θ hv.2.le, blend_of_le Θ (show -v ≤ 1 / 2 by linarith [hv.1])]
      rw [e.deriv_eq, deriv_div_const, deriv_id'']
      norm_num
    · have e : arcTurn Θ =ᶠ[𝓝 w] fun v => v / 2 + blend Θ v := by
        filter_upwards [Ioi_mem_nhds (show -(1 / 2) < w by linarith)] with v hv
        simp [arcTurn, blend_of_le Θ (show -v ≤ 1 / 2 by linarith [mem_Ioi.1 hv])]
      have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * w - 2))
          (4 * w - 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hd : HasDerivAt (fun v => v / 2 + blend Θ v)
          (1 / 2 + ((deriv Θ w - 1 / 2) * Real.smoothTransition (4 * w - 2) +
            (Θ w - w / 2) * (deriv Real.smoothTransition (4 * w - 2) * 4))) w := by
        simpa [blend] using! ((hasDerivAt_id w).div_const 2).fun_add
          (((h.differentiable w).hasDerivAt.fun_sub ((hasDerivAt_id w).div_const 2)).fun_mul
            (hs.comp w (((hasDerivAt_id w).const_mul 4).sub_const 2)))
      rw [e.deriv_eq, hd.deriv]
      rcases le_or_gt w 1 with h2 | h2
      · have h3 := (h.deriv_mem w ⟨hw, h2⟩).1
        have h4 := (h.sub_mem le_rfl h2 hw).1
        rw [h.map_zero] at h4
        have := mul_nonneg (sub_nonneg.2 h3.le) (Real.smoothTransition.nonneg (4 * w - 2))
        have := mul_nonneg (show 0 ≤ Θ w - w / 2 by linarith)
          (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := 4 * w - 2))
            (show (0 : ℝ) ≤ 4 by norm_num))
        linarith
      · have e1 : deriv Real.smoothTransition (4 * w - 2) = 0 := by
          have : Real.smoothTransition =ᶠ[𝓝 (4 * w - 2)] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 4 * w - 2 by linarith)] with v hv
            exact Real.smoothTransition.one_of_one_le (le_of_lt hv)
          rw [this.deriv_eq, deriv_const]
        rw [e1, Real.smoothTransition.one_of_one_le (by linarith)]
        linarith [h.deriv_pos w]
  rcases le_total 0 w with hw | hw
  · exact key w hw
  · have e : arcTurn Θ = fun v => -arcTurn Θ (-v) :=
      funext fun v => by rw [arcTurn_neg, neg_neg]
    rw [e, deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact key (-w) (by linarith)

theorem strictMono_arcTurn : StrictMono (arcTurn Θ) :=
  strictMono_of_deriv_pos h.deriv_arcTurn_pos

omit h in
theorem arcTurn_of_ge {w : ℝ} (hw : 3 / 4 ≤ w) : arcTurn Θ w = Θ w := by
  rw [arcTurn, blend_of_le Θ (show -w ≤ 1 / 2 by linarith), blend,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * w - 2 by linarith)]
  ring

theorem arcTurn_one : arcTurn Θ 1 = 1 := by rw [arcTurn_of_ge (by norm_num), h.map_one]

theorem exists_arcTurn_eq {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ w ∈ Icc (-1 : ℝ) 1, arcTurn Θ w = u :=
  intermediate_value_Icc (by norm_num) h.contDiff_arcTurn.continuous.continuousOn
    (by rwa [arcTurn_neg, h.arcTurn_one])

/-- The times of the arc are times of levels. -/
theorem exists_eq_arcTime (w : ℝ) : ∃ v, 0 < v ∧ Θ v = arcTime (arcTurn Θ w) := by
  have h1 : |arcTurn Θ w| ≤ Θ (max |w| 1) := by
    have hw : |arcTurn Θ w| ≤ arcTurn Θ (max |w| 1) := abs_le.2
      ⟨(arcTurn_neg Θ _) ▸ h.strictMono_arcTurn.monotone
        (show -(max |w| 1) ≤ w by linarith [le_max_left |w| 1, neg_abs_le w]),
      h.strictMono_arcTurn.monotone ((le_abs_self w).trans (le_max_left _ _))⟩
    rwa [arcTurn_of_ge (le_trans (by norm_num) (le_max_right _ _))] at hw
  have h2 : arcTime (arcTurn Θ w) ≤ Θ (max |w| 1) := by
    rcases le_or_gt (arcTime (arcTurn Θ w)) (3 / 4) with h3 | h3
    · linarith [h.strictMono.monotone (le_max_right |w| 1), h.map_one]
    · refine le_trans ?_ h1
      rcases le_abs.1 (abs_of_arcTime_gt h3).le with h4 | h4
      · rw [arcTime_of_ge (by linarith)]; exact le_abs_self _
      · rw [arcTime_of_le (by linarith)]; exact neg_le_abs _
  have h0 : Θ 0 ≤ arcTime (arcTurn Θ w) := by
    rw [h.map_zero]; linarith [half_le_arcTime (arcTurn Θ w)]
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc (le_trans (abs_nonneg w) (le_max_left _ 1))
    h.contDiff.continuous.continuousOn ⟨h0, h2⟩
  refine ⟨v, hv.1.lt_of_ne ?_, e⟩
  rintro rfl
  linarith [half_le_arcTime (arcTurn Θ w), h.map_zero]

/-- The time of the level of the arc. -/
theorem time_arcLevel (w : ℝ) : Θ (arcLevel Θ Λ w) = arcTime (arcTurn Θ w) := by
  obtain ⟨v, -, e⟩ := h.exists_eq_arcTime w
  rw [arcLevel, ← e, h.left_inv]

theorem contDiff_arcLevel : ContDiff ℝ ∞ (arcLevel Θ Λ) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  obtain ⟨v, -, e⟩ := h.exists_eq_arcTime w
  exact (e ▸ h.contDiffAt v).comp w (contDiff_arcTime.comp h.contDiff_arcTurn).contDiffAt

/-- The velocity of the level of the arc, times the slope of the time. -/
theorem deriv_arcLevel (w : ℝ) : deriv Θ (arcLevel Θ Λ w) * deriv (arcLevel Θ Λ) w =
    deriv arcTime (arcTurn Θ w) * deriv (arcTurn Θ) w := by
  have h1 := ((h.differentiable _).hasDerivAt.comp w
    ((h.contDiff_arcLevel.differentiable (by simp)) w).hasDerivAt).deriv
  have h2 := ((contDiff_arcTime.differentiable (by simp) _).hasDerivAt.comp w
    ((h.contDiff_arcTurn.differentiable (by simp)) w).hasDerivAt).deriv
  rw [← h1, ← h2]
  exact congrArg (deriv · w) (funext h.time_arcLevel)

omit h in
theorem arcLevel_neg (w : ℝ) : arcLevel Θ Λ (-w) = arcLevel Θ Λ w := by
  rw [arcLevel, arcLevel, arcTurn_neg, arcTime_neg]

theorem deriv_arcLevel_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ deriv (arcLevel Θ Λ) w := by
  refine nonneg_of_mul_nonneg_right ?_ (h.deriv_pos (arcLevel Θ Λ w))
  rw [h.deriv_arcLevel]
  exact mul_nonneg (deriv_arcTime_nonneg (arcTurn_zero Θ ▸ h.strictMono_arcTurn.monotone hw))
    (h.deriv_arcTurn_pos w).le

/-- **The layer of the standard birth** in the levels of the change of time. -/
theorem isLayer {m : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) :
    IsLayer m i j (fun a v => strandPath m i j a (Θ v)) (arcLevel Θ Λ) (arcSpot Θ j) := by
  have hd : ∀ w, deriv (arcSpot Θ j) w =
      deriv (arcPlace j) (arcTurn Θ w) * deriv (arcTurn Θ) w := fun w =>
    (((contDiff_arcPlace j).differentiable (by simp) _).hasDerivAt.comp w
      (h.contDiff_arcTurn.differentiable (by simp) w).hasDerivAt).deriv
  have hbig : ∀ w : ℝ, 15 / 16 ≤ w → arcLevel Θ Λ w = w := fun w hw => by
    rw [arcLevel, arcTurn_of_ge (by linarith), arcTime_of_ge (h.late (by linarith)), h.left_inv]
  refine ⟨hj, fun a => (contDiff_strandPath m i j a).comp h.contDiff, h.contDiff_arcLevel,
    (contDiff_arcPlace j).comp h.contDiff_arcTurn, fun a v hv => strandPath_of_le (h.early hv),
    fun a v hv => strandPath_of_ge (by linarith [h.very_late hv]),
    fun a b hc hab v => strandPath_lt hc hab _, fun w => ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w hw => arcPlace_of_ge (by
      rw [arcTurn_of_ge (by linarith)]; exact h.very_late hw),
    fun w => arcPlace_mem j _, fun w hw => h.deriv_arcLevel_nonneg hw, fun w hw => ?_,
    fun w => ?_, fun w => ?_, fun u v e => ?_, fun a ha w => ?_⟩
  · obtain ⟨v, hv, e⟩ := h.exists_eq_arcTime w
    rwa [arcLevel, ← e, h.left_inv]
  · refine h.strictMono.lt_iff_lt.1 ?_
    rw [h.time_arcLevel, h.map_one]
    by_contra! h1
    obtain ⟨hl, hr⟩ := abs_lt.1 hw
    have hu : |arcTurn Θ w| < 1 := abs_lt.2
      ⟨by rw [← h.arcTurn_one, ← arcTurn_neg]; exact h.strictMono_arcTurn hl,
        h.arcTurn_one ▸ h.strictMono_arcTurn hr⟩
    rcases le_abs.1 (abs_of_arcTime_gt (show 3 / 4 < arcTime (arcTurn Θ w) by linarith)).le
      with h4 | h4
    · rw [arcTime_of_ge (by linarith)] at h1; linarith [(abs_lt.1 hu).2]
    · rw [arcTime_of_le (by linarith)] at h1; linarith [(abs_lt.1 hu).1]
  · rcases le_total 0 w with h0 | h0
    · rw [abs_of_nonneg h0] at hw ⊢; exact hbig w hw
    · rw [abs_of_nonpos h0] at hw ⊢; rw [← arcLevel_neg, hbig _ hw]
  · refine arcPlace_of_le ?_
    rw [← neg_neg w, arcTurn_neg, arcTurn_of_ge (by linarith)]
    linarith [h.very_late (show 15 / 16 ≤ -w by linarith)]
  · have e : arcLevel Θ Λ = fun v => arcLevel Θ Λ (-v) := funext fun v => (arcLevel_neg v).symm
    rw [e, deriv_comp_neg]
    exact neg_nonpos.2 (h.deriv_arcLevel_nonneg (by linarith))
  · rw [hd]
    exact mul_nonneg (monotone_arcPlace j).deriv_nonneg (h.deriv_arcTurn_pos w).le
  · rw [hd]
    refine (deriv_arc_ne_zero j (arcTurn Θ w)).symm.imp (fun h1 h2 => h1 ?_)
      fun h1 => mul_ne_zero h1 (h.deriv_arcTurn_pos w).ne'
    have := h.deriv_arcLevel w
    rw [h2, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (h.deriv_arcTurn_pos w).ne'
  · refine h.strictMono_arcTurn.injective (injective_arc j (Prod.ext (Prod.ext_iff.1 e).2 ?_))
    change arcTime (arcTurn Θ u) = arcTime (arcTurn Θ v)
    rw [← h.time_arcLevel, ← h.time_arcLevel]
    exact congrArg Θ (Prod.ext_iff.1 e).1
  · rw [h.time_arcLevel]
    exact arcPlace_ne_strandPath ha _


/-- The points of the standard birth between the times `0` and `1` are those of the layer, the
levels read as times. -/
theorem mem_birth_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
    {m : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    (x, τ) ∈ strandPart T (strandPath m i j) ∪ arcPart T i (fun u => (arcPlace j u, arcTime u)) ∧
        τ ∈ Icc (0 : ℝ) 1 ↔
      ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t : ℝ,
        x = T (layerComp i α) (t, ((layerCurve j (fun (a : Parallel m) v =>
          strandPath m i j a (Θ v)) (arcLevel Θ Λ) (arcSpot Θ j) α u).2 : ℂ)) ∧
        τ = Θ (layerCurve j (fun (a : Parallel m) v => strandPath m i j a (Θ v))
          (arcLevel Θ Λ) (arcSpot Θ j) α u).1 := by
  constructor
  · rintro ⟨⟨a, t, hx⟩ | ⟨u, t, hτ, hx⟩, hmem⟩
    · obtain ⟨v, hv, e⟩ := h.exists_eq hmem
      refine ⟨some a, orient a.2 v, orient_mem _ hv, t, ?_, ?_⟩
      · simp only [layerComp, Option.elim, layerCurve, orient_orient, e]
        exact hx
      · simp only [layerCurve, orient_orient, e]
    · simp only at hτ hx
      have hu : u ∈ Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le]
        by_contra! h1
        rcases lt_abs.1 h1 with h2 | h2
        · rw [arcTime_of_ge (by linarith)] at hτ; linarith [hmem.2]
        · rw [arcTime_of_le (by linarith)] at hτ; linarith [hmem.2]
      obtain ⟨w, hw, e⟩ := h.exists_arcTurn_eq hu
      have hp : arcParam j (orient (j + 1) ((w + 1) / 2)) = w := by
        rw [arcParam, orient_orient]; ring
      refine ⟨none, orient (j + 1) ((w + 1) / 2),
        orient_mem _ ⟨by linarith [hw.1], by linarith [hw.2]⟩, t, ?_, ?_⟩
      · simp only [layerComp, Option.elim, layerCurve, hp, arcSpot, e]
        exact hx
      · simp only [layerCurve, hp, h.time_arcLevel, e, hτ]
  · rintro ⟨_ | a, u, hu, t, hx, hτ⟩ <;>
      simp only [layerComp, Option.elim, layerCurve] at hx hτ
    · refine ⟨Or.inr ⟨arcTurn Θ (arcParam j u), t, ?_, hx⟩, ?_⟩
      · rw [hτ, h.time_arcLevel]
      · rw [hτ]
        exact h.mem_Icc ⟨((h.isLayer hj).level_pos _).le,
          (h.isLayer hj).level_le (abs_arcParam_le j hu)⟩
    · refine ⟨Or.inl ⟨a, t, ?_⟩, hτ ▸ h.mem_Icc (orient_mem _ hu)⟩
      rw [hτ]; exact hx

/-- The change of time read backwards. -/
theorem reverse : IsTimeChange (fun v => 1 - Θ (1 - v)) fun t => 1 - Λ (1 - t) := by
  have hd : ∀ v, deriv (fun v => 1 - Θ (1 - v)) v = deriv Θ (1 - v) := fun v => by
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
  refine ⟨contDiff_const.sub (h.contDiff.comp (contDiff_const.sub contDiff_id)),
    fun v => hd v ▸ h.deriv_pos _, fun v hv => hd v ▸ h.deriv_mem _ (one_sub_mem hv),
    by simp [h.map_one], by simp [h.map_zero], fun v => by simp [h.left_inv], fun v => ?_⟩
  refine contDiffAt_const.sub (ContDiffAt.comp _ ?_ (contDiffAt_const.sub contDiffAt_id))
  rw [show 1 - (1 - Θ (1 - v)) = Θ (1 - v) by ring]
  exact h.contDiffAt _

end IsTimeChange

/-- The time at the level `v` of a shell from the radius `1/2`. -/
def shellLevelTime (v : ℝ) : ℝ := Real.exp (v * Real.log 2) - 1

theorem levelRadius_one (v : ℝ) : levelRadius 1 v = (1 + shellLevelTime v) / 2 := by
  rw [levelRadius, shellLevelTime, sub_one_mul, Real.exp_sub,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), add_sub_cancel]

/-- The time in a shell is a change of time. -/
theorem isTimeChange_shell :
    IsTimeChange shellLevelTime fun t => Real.log (1 + t) / Real.log 2 := by
  have hd : ∀ v, HasDerivAt shellLevelTime (Real.exp (v * Real.log 2) * Real.log 2) v := fun v =>
    ((((hasDerivAt_id' v).mul_const (Real.log 2)).exp).sub_const 1).congr_deriv (by simp)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((contDiff_id.mul contDiff_const).exp).sub contDiff_const,
    fun v => (hd v).deriv ▸ mul_pos (Real.exp_pos _) hl, fun v hv => ?_, by simp [shellLevelTime],
    by simp [shellLevelTime, Real.exp_log]; norm_num, fun v => ?_, fun v => ?_⟩
  · rw [(hd v).deriv]
    have h1 : 1 ≤ Real.exp (v * Real.log 2) := Real.one_le_exp (mul_nonneg hv.1 hl.le)
    have h2 : Real.exp (v * Real.log 2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)] at *
      nlinarith [hv.2]
    constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  · simp [shellLevelTime, hl.ne']
  · refine ((contDiffAt_const.add contDiffAt_id).log ?_).div_const _
    simp [shellLevelTime, (Real.exp_pos (v * Real.log 2)).ne']

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The points of the diagram of a picture of depth `1` are the points of the picture in a shell
from the radius `1/2`. -/
theorem carrier_planarShape_one (T : Knot.Tube L) {κ : Type} (comp : κ → Fin n)
    (c : κ → ℝ → ℝ × ℝ) {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hS : ∀ x τ, (x, τ) ∈ S ↔ ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t : ℝ,
      x = T (comp α) (t, ((c α u).2 : ℂ)) ∧ τ = shellLevelTime (c α u).1) :
    Lasagna.Shape.carrier T.toSphere (planarShape 1 comp c) = Lasagna.radialPoint '' S := by
  have key : ∀ α u (t : ℝ), Lasagna.shellMap T.toSphere (comp α)
      ((stripCurve (radialCurve 1 (c α)) 0 u).1, t, (stripCurve (radialCurve 1 (c α)) 0 u).2) =
      Lasagna.radialPoint (T (comp α) (t, ((c α u).2 : ℂ)), shellLevelTime (c α u).1) :=
    fun α u t => by
      simp only [Lasagna.shellMap, Lasagna.radialPoint, stripCurve, radialCurve, levelRadius_one,
        Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
  ext z
  constructor
  · rintro ⟨_, _, _, ⟨α, u, hu, c', -, e⟩, t, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.1 e |>.imp_right Prod.ext_iff.1
    exact ⟨_, (hS _ _).2 ⟨α, u, hu, t, rfl, rfl⟩, (key α u t).symm⟩
  · rintro ⟨⟨x, τ⟩, hx, rfl⟩
    obtain ⟨α, u, hu, t, rfl, rfl⟩ := (hS x τ).1 hx
    exact ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, (key α u t).symm⟩

variable {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- A picture of depth `1` with the points of a cobordism has a shell over it with its map. -/
theorem IsPlanar.exists_isShellOver {κ : Type} [Finite κ] {m m' : Fin n → ℕ} {comp : κ → Fin n}
    {c : κ → ℝ → ℝ × ℝ} (hc : IsPlanar 1 m m' comp c)
    (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m'))
    (hS : ∀ x τ, (x, τ) ∈ S.surface ↔ ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t : ℝ,
      x = T (comp α) (t, ((c α u).2 : ℂ)) ∧ τ = shellLevelTime (c α u).1) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      E.IsShellOver S ∧ A.totalMap E = hc.map A T one_pos := by
  obtain ⟨hb, hD⟩ := (hc.exists_diagram T one_pos).choose_spec
  refine ⟨_, ⟨fun q _ => ?_, ?_⟩, rfl⟩
  · rw [hb q, levelRadius_one, shellLevelTime]
    norm_num
  · rw [hD.carrier_eq]
    exact carrier_planarShape_one T comp c hS

/-- **A layer whose shell is over an annulus born between parallels.** -/
theorem exists_birth_shell {m : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) :
    ∃ p l y, ∃ h : IsLayer m i j p l y, ∃ S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i)),
      IsPairBirth T m i j S ∧ E.IsShellOver S ∧
        A.totalMap E = h.isPlanar.map A T one_pos := by
  let S := (pairCurves T m i j).toCobordism
    ⟨1 / 8, by norm_num, fun _ ht => isVerticalAt_pairCurves_early T m i j ht⟩
    ⟨1 / 8, by norm_num, fun _ ht => isVerticalAt_pairCurves_late T hj (by linarith)⟩
  obtain ⟨E, hE, hm⟩ := (isTimeChange_shell.isLayer hj).isPlanar.exists_isShellOver A T S
    fun x τ => by
      change (x, τ) ∈ (pairCurves T m i j).carrier ∩ _ ↔ _
      rw [carrier_pairCurves]
      exact isTimeChange_shell.mem_birth_iff T hj x τ
  exact ⟨_, _, _, isTimeChange_shell.isLayer hj, S, E,
    ⟨hj, _, _, isBirthPicture_explicit m i j, carrier_pairCurves T m i j⟩, hE, hm⟩

/-- **A layer upside down whose shell is over an annulus dying between parallels.** -/
theorem exists_death_shell {m : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) :
    ∃ p l y, ∃ h : IsLayer m i j p l y, ∃ S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m),
      IsPairDeath T m i j S ∧ E.IsShellOver S ∧
        A.totalMap E = h.isPlanar_flip.map A T one_pos := by
  have hrev := isTimeChange_shell.reverse
  let S := (pairCurves T m i j).flip.toCobordism
    ⟨1 / 8, by norm_num, fun t ht => by
      simpa using (isVerticalAt_pairCurves_late T hj (t := 1 - t) (by linarith)).flip⟩
    ⟨1 / 8, by norm_num, fun t ht => by
      simpa using (isVerticalAt_pairCurves_early T m i j (t := 1 - t) (by linarith)).flip⟩
  have hcar : S.carrier = {q | (q.1, 1 - q.2) ∈ strandPart T (strandPath m i j) ∪
      arcPart T i (fun u => (arcPlace j u, arcTime u))} :=
    (RotatedCurves.carrier_flip _).trans (by rw [carrier_pairCurves])
  obtain ⟨E, hE, hm⟩ := (hrev.isLayer hj).isPlanar_flip.exists_isShellOver A T S fun x τ => by
    change (x, τ) ∈ S.carrier ∩ _ ↔ _
    rw [hcar]
    have e := hrev.mem_birth_iff T hj x (1 - τ)
    constructor
    · rintro ⟨hx, h0, h1⟩
      obtain ⟨α, u, hu, t, hxe, hτ⟩ := e.1 ⟨hx, by linarith, by linarith⟩
      refine ⟨α, 1 - u, one_sub_mem hu, t, ?_, ?_⟩
      · simpa [flipCurve] using hxe
      · simp only [flipCurve, sub_sub_cancel]; linarith
    · rintro ⟨α, u, hu, t, hxe, hτ⟩
      obtain ⟨hx, h0, h1⟩ := e.2 ⟨α, 1 - u, one_sub_mem hu, t, by simpa [flipCurve] using hxe,
        by simp only [flipCurve] at hτ; linarith⟩
      exact ⟨hx, by linarith, by linarith⟩
  exact ⟨_, _, _, hrev.isLayer hj, S, E,
    ⟨hj, _, _, isBirthPicture_explicit m i j, hcar⟩, hE, hm⟩

end FoamCat.KirbyColour

end
