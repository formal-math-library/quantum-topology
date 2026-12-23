/-
Coefficients and pieces turned around the punctured strip, and translated.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation

/-!
# Turned coefficients and pieces

Coefficients on the strip with one puncture that square to `-1`, with a bound of the term of
order zero at the zero section, have turned ones with bounds made of theirs.  Three turns give
back the coefficients, so coefficients turned twice have these as their turn, and a nondegenerate
piece without normalisation turned twice is one.  Coefficients are translated with the punctures.

## Main results

* `FarFloer.Signs.turnFactor_mul_three`: the factors of three turns multiply to one.
* `FarFloer.Signs.exists_turned_coefficients`: the turned coefficients and their bounds.
* `FarFloer.Signs.isTurnedCoeff_of_twice`: coefficients turned twice turn back.
* `FarFloer.Signs.exists_translated_coefficients`: the translated coefficients.
* `FarFloer.Signs.exists_twice_turned_piece`: the twice turned piece.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞}

/-- Three turns bring a point of the open strip back, and their factors multiply to one. -/
theorem turnFactor_mul_three {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    holoMap (cornerMap 0) (holoMap (cornerMap 0) (holoMap (cornerMap 0) x)) = x ∧
      turnFactor x * (turnFactor (holoMap (cornerMap 0) x) *
        turnFactor (holoMap (cornerMap 0) (holoMap (cornerMap 0) x))) = 1 := by
  set z := Complex.equivRealProdCLM.symm x with hzd
  have hz : z ∈ complexStrip := mem_interior_strip_iff.1 hx
  have h₁ : holoMap (cornerMap 0) x = Complex.equivRealProdCLM (cornerMap 0 z) := by
    simp [holoMap, hzd]
  have h₂ : holoMap (cornerMap 0) (holoMap (cornerMap 0) x) =
      Complex.equivRealProdCLM (cornerInv 0 z) := by
    rw [h₁, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerMap_cornerMap hz]
  have h₃ : holoMap (cornerMap 0) (holoMap (cornerMap 0) (holoMap (cornerMap 0) x)) = x := by
    rw [h₂, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerMap_cornerInv hz, hzd,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨h₃, ?_⟩
  simp only [turnFactor, h₃]
  rw [← hzd, h₂, h₁]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hs : ∀ y, (scale {0} y : ℂ) * (unscale {0} y : ℂ) = 1 := fun y => by
    rw [← Complex.ofReal_mul, (scale_spec {0} y).2.2, Complex.ofReal_one]
  set y := Complex.equivRealProdCLM (cornerMap 0 z)
  set w := Complex.equivRealProdCLM (cornerInv 0 z)
  calc _ = cornerDeriv 0 (cornerInv 0 z) * (cornerDeriv 0 (cornerMap 0 z) * cornerDeriv 0 z) *
        ((scale {0} x : ℂ) * unscale {0} x *
          (((scale {0} y : ℂ) * unscale {0} y) * ((scale {0} w : ℂ) * unscale {0} w))) := by ring
    _ = 1 := by rw [cornerDeriv_cornerInv_mul hz, hs, hs, hs, mul_one, mul_one, mul_one]

/-- The turn preserves null sets. -/
theorem quasiMeasurePreserving_turn :
    Measure.QuasiMeasurePreserving (holoMap (cornerMap 0))
      (puncturedMeasure ({0} : Finset ℝ)) (puncturedMeasure ({0} : Finset ℝ)) := by
  refine ⟨measurable_turnFactor.2, Measure.AbsolutelyContinuous.mk fun s hs h₀ => ?_⟩
  rw [Measure.map_apply measurable_turnFactor.2 hs]
  have h := ae_turn (q := fun y => y ∉ s) (measure_eq_zero_iff_ae_notMem.1 h₀)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h] with x hx using hx

variable [Fact (1 ≤ p)]

/-- The bound of turned coefficients made of the bound `B` and of the radius `r`. -/
theorem norm_turned_le {κ : ℂ} (hκ : ‖κ‖ ≤ 2) {B r : ℝ}
    {a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {v : Fin d → ℂ}
    {Da : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : ‖a‖ ≤ B) (hDa : ‖Da‖ ≤ B) (hDb : ‖Db‖ ≤ B)
    (hv : ‖v‖ ≤ B + B * r) :
    ‖κ.re • Db - κ.im • (a.comp Db + Da.flip v)‖ ≤ 2 * B + 2 * (B * B + B * (B + B * r)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans ha
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((Complex.abs_re_le_norm κ).trans hκ) hDb (norm_nonneg _) zero_le_two
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((Complex.abs_im_le_norm κ).trans hκ) (norm_add_le_of_le ?_ ?_)
      (norm_nonneg _) zero_le_two
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ha hDb (norm_nonneg _) hB)
    · refine (Da.flip.le_opNorm v).trans (mul_le_mul ?_ hv (norm_nonneg _) hB)
      rwa [ContinuousLinearMap.opNorm_flip]

/-- The bound of the variation of the turned coefficients. -/
theorem norm_turned_sub_le {κ : ℂ} (hκ : ‖κ‖ ≤ 2) {B r e : ℝ}
    {a a' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {v v' : Fin d → ℂ}
    {Da Da' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db Db' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (he : 0 ≤ e) (ha : ‖a‖ ≤ B) (hDa' : ‖Da'‖ ≤ B)
    (hDb' : ‖Db'‖ ≤ B) (hv : ‖v‖ ≤ B + B * r) (hda : ‖a - a'‖ ≤ B * e)
    (hdDa : ‖Da - Da'‖ ≤ B * e) (hdDb : ‖Db - Db'‖ ≤ B * e) (hdv : ‖v - v'‖ ≤ B * e) :
    ‖(κ.re • Db - κ.im • (a.comp Db + Da.flip v)) -
        (κ.re • Db' - κ.im • (a'.comp Db' + Da'.flip v'))‖ ≤
      (2 * B + 2 * (B * B + B * B + (B * (B + B * r) + B * B))) * e := by
  have hB : 0 ≤ B := (norm_nonneg _).trans ha
  have h : (κ.re • Db - κ.im • (a.comp Db + Da.flip v)) -
      (κ.re • Db' - κ.im • (a'.comp Db' + Da'.flip v')) =
      κ.re • (Db - Db') - κ.im • (a.comp (Db - Db') + (a - a').comp Db' +
        ((Da.flip v - Da'.flip v) + Da'.flip (v - v'))) := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, map_sub]
    module
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq
    (show 2 * (B * e) + 2 * (B * (B * e) + B * e * B + (B * e * (B + B * r) + B * (B * e))) = _ by
      ring))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((Complex.abs_re_le_norm κ).trans hκ) hdDb (norm_nonneg _) zero_le_two
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((Complex.abs_im_le_norm κ).trans hκ)
      (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) (norm_add_le_of_le ?_ ?_)) (norm_nonneg _)
      zero_le_two
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ha hdDb (norm_nonneg _) hB)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hda hDb' (norm_nonneg _) (mul_nonneg hB he))
    · refine ((Da - Da').flip.le_opNorm v).trans
        (mul_le_mul ?_ hv (norm_nonneg _) (mul_nonneg hB he))
      rwa [ContinuousLinearMap.opNorm_flip]
    · refine (Da'.flip.le_opNorm (v - v')).trans (mul_le_mul ?_ hdv (norm_nonneg _) hB)
      rwa [ContinuousLinearMap.opNorm_flip]

/-- A field measurable along the values read back through two turns is measurable at the turned
points along the values. -/
theorem aestronglyMeasurable_turned {H : Type*} [NormedAddCommGroup H]
    {F : ℝ × ℝ → (Fin d → ℂ) → H} {u : ℝ × ℝ → Fin d → ℂ}
    (hF : AEStronglyMeasurable (fun y => F y (u (holoMap (cornerMap 0) (holoMap (cornerMap 0) y))))
      (puncturedMeasure ({0} : Finset ℝ))) :
    AEStronglyMeasurable (fun x => F (holoMap (cornerMap 0) x) (u x))
      (puncturedMeasure ({0} : Finset ℝ)) := by
  refine (hF.comp_quasiMeasurePreserving quasiMeasurePreserving_turn).congr ?_
  filter_upwards [ae_mem_interior {0}] with x hx
  simp only [Function.comp_apply, (turnFactor_mul_three hx).1]

/-- The measurability of the turned fields. -/
theorem aestronglyMeasurable_turnedFields {μ : Measure (ℝ × ℝ)} {κ : ℝ × ℝ → ℂ}
    (hκ : Measurable κ) {a : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : ℝ × ℝ → Fin d → ℂ}
    {Da : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hDa : AEStronglyMeasurable Da μ)
    (hDb : AEStronglyMeasurable Db μ) :
    AEStronglyMeasurable (fun x => cornerFactor (a x) (κ x) (b x)) μ ∧
      AEStronglyMeasurable (fun x => (κ x).re • Db x -
        (κ x).im • ((a x).comp (Db x) + (Da x).flip (b x))) μ := by
  have hre : AEStronglyMeasurable (fun x => (κ x).re) μ :=
    (Complex.measurable_re.comp hκ).aestronglyMeasurable
  have him : AEStronglyMeasurable (fun x => (κ x).im) μ :=
    (Complex.measurable_im.comp hκ).aestronglyMeasurable
  have hflip : AEStronglyMeasurable (fun x => (Da x).flip) μ :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Fin d → ℂ) (Fin d → ℂ)
      (Fin d → ℂ)).continuous.comp_aestronglyMeasurable hDa
  refine ⟨?_, (hre.smul hDb).sub (him.smul
    ((isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable (ha.prodMk hDb)).add
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hflip.prodMk hb))))⟩
  simp only [cornerFactor_apply]
  exact (hre.smul hb).sub
    (him.smul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (ha.prodMk hb)))

/-- **The turned coefficients.**  Their bounds only depend on those of the coefficients. -/
theorem exists_turned_coefficients (B r : ℝ) :
    ∃ B' : ℝ, ∀ c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
      c.bound ≤ B → c.radius = r →
      (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖c.b x 0‖ ≤ B) →
      (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius,
        ∀ w, c.a x z (c.a x z w) = -w) →
      ∃ c' : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
        IsTurnedCoeff c c' ∧ c'.bound ≤ B' ∧
        (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖c'.b x 0‖ ≤ B') := by
  refine ⟨max (max |B| (2 * (1 + |B|) * |B|))
    (2 * |B| + 2 * (|B| * |B| + |B| * |B| + (|B| * (|B| + |B| * |r|) + |B| * |B|))),
    fun c hB hr hb0 hsq => ?_⟩
  have hnn : (0 : ℝ) ≤ |B| := abs_nonneg B
  have hK : c.bound ≤ |B| := hB.trans (le_abs_self B)
  have hr0 : 0 < r := hr ▸ c.radius_pos
  have hrr : |r| = r := abs_of_pos hr0
  set M := max (max |B| (2 * (1 + |B|) * |B|))
    (2 * |B| + 2 * (|B| * |B| + |B| * |B| + (|B| * (|B| + |B| * |r|) + |B| * |B|)))
  have hbd : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius,
      ‖c.a x z‖ ≤ |B| ∧ ‖c.Da x z‖ ≤ |B| ∧ ‖c.Db x z‖ ≤ |B| ∧ ‖c.b x z‖ ≤ |B| + |B| * r := by
    filter_upwards [c.ae_bound, c.ae_hasFDeriv_b, hb0] with x hx hd h0 z hz
    refine ⟨(hx z hz).1.trans hK, (hx z hz).2.1.trans hK, (hx z hz).2.2.trans hK, ?_⟩
    have h := (convex_closedBall (0 : Fin d → ℂ) _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd (fun w hw => (hx w hw).2.2.trans hK) (mem_closedBall_self c.radius_pos.le) hz
    rw [sub_zero] at h
    have hz' : ‖z‖ ≤ r := hr ▸ mem_closedBall_zero_iff.1 hz
    calc ‖c.b x z‖ ≤ ‖c.b x 0‖ + ‖c.b x z - c.b x 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ |B| + |B| * r := add_le_add (h0.trans (le_abs_self B))
          (h.trans (mul_le_mul_of_nonneg_left hz' (abs_nonneg B)))
  have hk : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖turnFactor x‖ ≤ 2 :=
    (ae_mem_interior {0}).mono fun x hx => (norm_turnFactor_le hx).1
  have hM : |B| ≤ M ∧ 2 * (1 + |B|) * |B| ≤ M :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨Q, hQ⟩ := exists_turnTarget (p := p)
    (c.aestronglyMeasurable_comp (fun _ => 0) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => mem_closedBall_self c.radius_pos.le)).1
    (hbd.mono fun x hx => (hx 0 (mem_closedBall_self c.radius_pos.le)).1)
    (hsq.mono fun x hx => hx 0 (mem_closedBall_self c.radius_pos.le))
  let c' : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ) :=
    { a := fun x z => c.a (holoMap (cornerMap 0) x) z
      b := fun x z => cornerFactor (c.a (holoMap (cornerMap 0) x) z) (turnFactor x)
        (c.b (holoMap (cornerMap 0) x) z)
      Da := fun x z => c.Da (holoMap (cornerMap 0) x) z
      Db := fun x z => (turnFactor x).re • c.Db (holoMap (cornerMap 0) x) z -
        (turnFactor x).im • ((c.a (holoMap (cornerMap 0) x) z).comp
            (c.Db (holoMap (cornerMap 0) x) z) +
          (c.Da (holoMap (cornerMap 0) x) z).flip (c.b (holoMap (cornerMap 0) x) z))
      radius := c.radius
      bound := M
      radius_pos := c.radius_pos
      bound_nonneg := hnn.trans hM.1
      ae_hasFDeriv_a := by
        filter_upwards [ae_turn c.ae_hasFDeriv_a] with x hx using hx
      ae_hasFDeriv_b := by
        filter_upwards [ae_turn c.ae_hasFDeriv_a, ae_turn c.ae_hasFDeriv_b] with x ha hb z hz
        have h := ((hb z hz).const_smul (turnFactor x).re).sub
          (((ha z hz).clm_apply (hb z hz)).const_smul (turnFactor x).im)
        exact h.congr (fun w _ => by rw [cornerFactor_apply]; rfl)
          (by rw [cornerFactor_apply]; rfl)
      ae_bound := by
        filter_upwards [ae_turn hbd, hk] with x hx hκ z hz
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hx z hz
        refine ⟨h₁.trans hM.1, h₂.trans hM.1,
          (norm_turned_le hκ h₁ h₂ h₃ h₄).trans (le_trans ?_ (le_max_right _ _))⟩
        rw [hrr]
        nlinarith [mul_nonneg hnn hnn]
      ae_lipschitz := by
        filter_upwards [ae_turn hbd, ae_turn c.ae_lipschitz, ae_turn c.ae_hasFDeriv_a,
          ae_turn c.ae_hasFDeriv_b, hk] with x hx hl ha hb hκ z hz z' hz'
        have e := norm_nonneg (z - z')
        refine ⟨((hl z hz z' hz').1).trans (mul_le_mul_of_nonneg_right (hK.trans hM.1) e), ?_⟩
        refine (norm_turned_sub_le hκ e (hx z hz).1 (hx z' hz').2.1 (hx z' hz').2.2.1
          (hx z hz).2.2.2
          ?_ (((hl z hz z' hz').1).trans (mul_le_mul_of_nonneg_right hK e))
          (((hl z hz z' hz').2).trans (mul_le_mul_of_nonneg_right hK e)) ?_).trans
          (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) e)
        · exact (convex_closedBall (0 : Fin d → ℂ) _).norm_image_sub_le_of_norm_hasFDerivWithin_le
            ha (fun w hw => (hx w hw).2.1) hz' hz
        · exact (convex_closedBall (0 : Fin d → ℂ) _).norm_image_sub_le_of_norm_hasFDerivWithin_le
            hb (fun w hw => (hx w hw).2.2.1) hz' hz
        · rw [hrr]
      aestronglyMeasurable_comp := fun u hu hmem => by
        have hu' := (hu.comp_quasiMeasurePreserving
          quasiMeasurePreserving_turn).comp_quasiMeasurePreserving quasiMeasurePreserving_turn
        obtain ⟨m₁, m₂, m₃, m₄⟩ := c.aestronglyMeasurable_comp _ hu' (by
          filter_upwards [ae_turn (ae_turn hmem)] with x hx using hx)
        have h₁ := aestronglyMeasurable_turned (F := c.a) (u := u) m₁
        have h₂ := aestronglyMeasurable_turned (F := c.b) (u := u) m₂
        have h₃ := aestronglyMeasurable_turned (F := c.Da) (u := u) m₃
        have h₄ := aestronglyMeasurable_turned (F := c.Db) (u := u) m₄
        obtain ⟨h₅, h₆⟩ := aestronglyMeasurable_turnedFields measurable_turnFactor.1 h₁ h₂ h₃ h₄
        exact ⟨h₁, h₅, h₃, h₆⟩
      memLp_b_zero := by
        refine (Lp.memLp (Q (c.memLp_b_zero.toLp _))).ae_eq ?_
        filter_upwards [hQ (c.memLp_b_zero.toLp _), ae_turn c.memLp_b_zero.coeFn_toLp]
          with x h₁ h₂
        rw [h₁, h₂] }
  refine ⟨c', ⟨rfl, hsq, Eventually.of_forall fun x z _ => ⟨rfl, rfl⟩⟩, le_rfl, ?_⟩
  filter_upwards [ae_turn hbd, ae_turn hb0, hk] with x hx h0 hκ
  refine ((cornerFactor (c.a (holoMap (cornerMap 0) x) 0) (turnFactor x)).le_opNorm _).trans
    (le_trans ?_ hM.2)
  refine mul_le_mul ((norm_cornerFactor_le _ _).trans ?_) (h0.trans (le_abs_self B))
    (norm_nonneg _) (mul_nonneg zero_le_two (by linarith))
  exact mul_le_mul hκ (add_le_add le_rfl (hx 0 (mem_closedBall_self c.radius_pos.le)).1)
    (add_nonneg zero_le_one (norm_nonneg _)) zero_le_two

omit [Fact (1 ≤ p)] in
/-- **Coefficients turned twice turn back.** -/
theorem isTurnedCoeff_of_twice
    {c c₁ c₂ : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}
    (h₁ : IsTurnedCoeff c c₁) (h₂ : IsTurnedCoeff c₁ c₂) : IsTurnedCoeff c₂ c where
  radius := by rw [h₂.radius, h₁.radius]
  ae_sq := by
    filter_upwards [h₂.ae_eq, ae_turn h₂.ae_sq] with x he hq z hz w
    rw [h₂.radius] at hz
    rw [(he z hz).1]
    exact hq z hz w
  ae_eq := by
    filter_upwards [ae_mem_interior {0}, ae_turn h₂.ae_eq, ae_turn (ae_turn h₁.ae_eq), h₁.ae_sq]
      with x hx e₂ e₁ hq z hz
    obtain ⟨h3, hprod⟩ := turnFactor_mul_three hx
    rw [h₂.radius] at hz
    obtain ⟨a₂, b₂⟩ := e₂ z hz
    rw [h₁.radius] at hz
    obtain ⟨a₁, b₁⟩ := e₁ z hz
    rw [h3] at a₁ b₁
    refine ⟨by rw [a₂, a₁], ?_⟩
    rw [a₂, a₁, b₂, a₁, b₁, cornerFactor_cornerFactor (hq z hz),
      cornerFactor_cornerFactor (hq z hz), mul_assoc, hprod, cornerFactor_apply]
    simp

/-- **The translated coefficients.** -/
theorem exists_translated_coefficients {C C' : Finset ℝ} {τ : ℝ} (h : C' = C.image (· + τ))
    (c : Coefficients (puncturedMeasure C) p (Fin d → ℂ)) :
    ∃ c' : Coefficients (puncturedMeasure C') p (Fin d → ℂ), c'.radius = c.radius ∧
      c'.bound = c.bound ∧ (∀ q, c'.a q = c.a (moveTime τ q) ∧ c'.b q = c.b (moveTime τ q) ∧
        c'.Da q = c.Da (moveTime τ q) ∧ c'.Db q = c.Db (moveTime τ q)) := by
  refine ⟨{
    a := fun q => c.a (moveTime τ q)
    b := fun q => c.b (moveTime τ q)
    Da := fun q => c.Da (moveTime τ q)
    Db := fun q => c.Db (moveTime τ q)
    radius := c.radius
    bound := c.bound
    radius_pos := c.radius_pos
    bound_nonneg := c.bound_nonneg
    ae_hasFDeriv_a := ae_moveTime c.ae_hasFDeriv_a C' τ
    ae_hasFDeriv_b := ae_moveTime c.ae_hasFDeriv_b C' τ
    ae_bound := ae_moveTime c.ae_bound C' τ
    ae_lipschitz := ae_moveTime c.ae_lipschitz C' τ
    aestronglyMeasurable_comp := fun u hu hmem => ?_
    memLp_b_zero := ?_ }, rfl, rfl, fun q => ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hu' := hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_moveTime C' C (-τ))
    obtain ⟨m₁, m₂, m₃, m₄⟩ :=
      c.aestronglyMeasurable_comp _ hu' (ae_moveTime hmem C (-τ))
    have hcomp : ∀ {H : Type} [NormedAddCommGroup H] (F : ℝ × ℝ → (Fin d → ℂ) → H),
        AEStronglyMeasurable (fun y => F y (u (moveTime (-τ) y))) (puncturedMeasure C) →
        AEStronglyMeasurable (fun q => F (moveTime τ q) (u q)) (puncturedMeasure C') := fun _ hF =>
      (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_moveTime C C' τ)).congr
        (Eventually.of_forall fun q => by simp [moveTime_neg_moveTime])
    exact ⟨hcomp c.a m₁, hcomp c.b m₂, hcomp c.Da m₃, hcomp c.Db m₄⟩
  · refine (Lp.memLp (shiftValue (isShiftCut_translate h) (c.memLp_b_zero.toLp _))).ae_eq ?_
    filter_upwards [coeFn_shiftValue_translate h (c.memLp_b_zero.toLp _),
      ae_moveTime c.memLp_b_zero.coeFn_toLp C' τ] with q h₁ h₂
    rw [h₁, h₂]

/-- **The twice turned piece.**  A nondegenerate piece without normalisation, turned twice, is
one: its zero is the zero turned twice and its coefficients turn back to those of the piece. -/
theorem exists_twice_turned_piece {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Subsingleton G] (hp : 2 < p) (hp' : p ≠ ⊤)
    (Q : PuncturedPiece (CR.realSubspace d) isSpaced_singleton p G) (hQ : Q.IsNondegenerate)
    {B : ℝ} (hb0 : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖Q.coeff.b x 0‖ ≤ B)
    (hsq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ z ∈ closedBall (0 : Fin d → ℂ) Q.coeff.radius,
      ∀ w, Q.coeff.a x z (Q.coeff.a x z w) = -w) :
    ∃ Q'' : PuncturedPiece (CR.realSubspace d) isSpaced_singleton p G,
      Q''.IsNondegenerate ∧ Q''.sol = turnSections (turnSections Q.sol) ∧
        IsTurnedCoeff Q''.coeff Q.coeff ∧
        ∃ B' : ℝ, ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖Q''.coeff.b x 0‖ ≤ B' := by
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := isSpaced_singleton) hp hp'
  have hst : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  obtain ⟨B₁, hB₁⟩ := exists_turned_coefficients (d := d) (p := p) (max B Q.coeff.bound)
    Q.coeff.radius
  obtain ⟨c₁, hc₁, hc₁B, hc₁0⟩ := hB₁ Q.coeff (le_max_right _ _) rfl
    (hb0.mono fun x hx => hx.trans (le_max_left _ _)) hsq
  have hsq₁ : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ z ∈ closedBall (0 : Fin d → ℂ) c₁.radius, ∀ w, c₁.a x z (c₁.a x z w) = -w := by
    filter_upwards [hc₁.ae_eq, ae_turn hc₁.ae_sq] with x he hq z hz w
    rw [hc₁.radius] at hz
    rw [(he z hz).1]
    exact hq z hz w
  obtain ⟨B₂, hB₂⟩ := exists_turned_coefficients (d := d) (p := p) B₁ c₁.radius
  obtain ⟨c₂, hc₂, -, hc₂0⟩ := hB₂ c₁ hc₁B rfl hc₁0 hsq₁
  have hJQ : ∀ η, ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val η x = Q.jets.val η x := fun η => by
    filter_upwards [hst η, Q.isStoredJets η] with x h₁ h₂ using h₁.1.trans h₂.1.symm
  have hin : Q.coeff.InBall J Q.sol := by
    filter_upwards [hJQ Q.sol, Q.inBall] with x h₁ h₂
    rwa [h₁]
  have hop : Q.coeff.op J Q.sol = Q.coeff.op Q.jets Q.sol := by
    refine Lp.ext ?_
    filter_upwards [Q.coeff.coeFn_op J hin, Q.coeff.coeFn_op Q.jets Q.inBall, hst Q.sol,
      Q.isStoredJets Q.sol] with x h₁ h₂ a b
    rw [h₁, h₂]
    simp only [GLUB.Coefficients.opFun, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]
  have hder : ∀ η, Q.coeff.deriv J hin η = Q.coeff.deriv Q.jets Q.inBall η := fun η => by
    refine Lp.ext ?_
    filter_upwards [Q.coeff.coeFn_deriv J hin η, Q.coeff.coeFn_deriv Q.jets Q.inBall η,
      hst Q.sol, Q.isStoredJets Q.sol, hst η, Q.isStoredJets η] with x h₁ h₂ a b a' b'
    rw [h₁, h₂]
    simp only [GLUB.Coefficients.derivFun, a.1, a.2.2, b.1, b.2.2, a'.1, a'.2.1, a'.2.2, b'.1,
      b'.2.1, b'.2.2]
  obtain ⟨e, he⟩ := hQ
  have hbij : Function.Bijective (Q.coeff.deriv J hin) :=
    ⟨fun u v huv => e.injective (by
      rw [he, he, ← hder, ← hder, huv]; exact Prod.ext rfl (Subsingleton.elim _ _)), fun y => by
      obtain ⟨u, hu⟩ := e.surjective (y, 0)
      refine ⟨u, ?_⟩
      rw [he] at hu
      rw [hder]
      exact congrArg Prod.fst hu⟩
  have hop₁ : c₁.op J (turnSections Q.sol) = 0 :=
    (hc₁.deriv_turn_iff hJ hin).1.2 (hop.trans Q.op_sol)
  have hbij₁ : Function.Bijective (c₁.deriv J (hc₁.inBall hJ hin)) :=
    ((hc₁.deriv_turn_iff hJ hin).2 (hop.trans Q.op_sol)).2.2 hbij
  have hin₂ := hc₂.inBall hJ (hc₁.inBall hJ hin)
  have hbij₂ : Function.Bijective (c₂.deriv J hin₂) :=
    ((hc₂.deriv_turn_iff hJ (hc₁.inBall hJ hin)).2 hop₁).2.2 hbij₁
  have hsol : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ‖J.val (turnSections (turnSections Q.sol)) x‖ ≤ c₂.radius / 2 := by
    filter_upwards [jets_turnSections hJ (turnSections Q.sol),
      ae_turn (jets_turnSections hJ Q.sol), ae_turn (ae_turn (hJQ Q.sol)),
      ae_turn (ae_turn Q.ae_norm_sol_le)] with x h₁ h₂ h₃ h₄
    rw [h₁.1, h₂.1, h₃, hc₂.radius, hc₁.radius]
    exact h₄
  let Q'' : PuncturedPiece (CR.realSubspace d) isSpaced_singleton p G :=
    { jets := J
      isStoredJets := hst
      coeff := c₂
      sol := turnSections (turnSections Q.sol)
      ae_norm_sol_le := hsol
      op_sol := (hc₂.deriv_turn_iff hJ (hc₁.inBall hJ hin)).1.2 hop₁
      functional := 0
      window := 0
      functional_eq_zero := fun ξ _ => rfl }
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_singleton) hp hp'
  let e₂ := ContinuousLinearEquiv.ofBijective (c₂.deriv J hin₂) (LinearMap.ker_eq_bot.2 hbij₂.1)
    (LinearMap.range_eq_top.2 hbij₂.2)
  exact ⟨Q'', ⟨e₂.trans (ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inl ℝ _ G)
      (ContinuousLinearMap.fst ℝ _ G) (fun _ => rfl)
      fun z => Prod.ext rfl (Subsingleton.elim _ _)),
      fun ξ => Prod.ext rfl (Subsingleton.elim _ _)⟩,
    rfl, isTurnedCoeff_of_twice hc₁ hc₂, B₂, hc₂0⟩

end FarFloer.Signs
