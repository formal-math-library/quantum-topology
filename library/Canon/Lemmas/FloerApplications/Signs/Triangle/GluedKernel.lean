/-
Kernel vectors of the linearisation on a glued strip with long neck.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Kernel vectors after gluing

A kernel vector of one of two nondegenerate pieces, inserted in the glued strip, is almost in the
kernel of the glued linearisation.  By the uniform inverse the kernel vector of the linearisation
at a section near the spliced one with the same normalisations is close to it, uniformly in the
neck.  For a triangle and a disc with one normalisation this says where the curve of glued
triangles goes.

## Main results

* `FarFloer.Signs.exists_norm_deriv_glued_sub_le`: linearisations near the spliced section.
* `FarFloer.Signs.exists_norm_kernel_sub_ins_le`: the kernel vector is the inserted one.
* `FarFloer.Signs.exists_bijective_glued_augmented`: the completed linearisation near the spliced
  section is bijective.
* `FarFloer.Signs.rep_ins_disc_eq`: the values of an insertion of a disc.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k))

/-- The linearisations at the spliced section and at one near it differ by the distance, with a
constant independent of the neck. -/
theorem exists_norm_deriv_glued_sub_le (B : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ D, 0 ≤ D ∧ ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T)
      (J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)),
      IsStoredJets J → J.supConst ≤ S →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V, c.bound ≤ B →
      ∀ (η : puncturedSpace R (hN.isSpaced hC) p) (hin : c.InBall J (gluedSection P hN))
        (h : c.InBall J (gluedSection P hN + η)) w,
        ‖c.deriv J hin w - c.deriv J h w‖ ≤ D * ‖η‖ * ‖w‖ := by
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p R hC (G := G)
  set A := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA₀ : 0 ≤ A := by positivity
  refine ⟨|B| * (S + S * S * A + S + S), by positivity,
    fun T hT hN J hJ hJS c hc η hin h w => ?_⟩
  have hJ₀ := J.supConst_nonneg
  have nJ := hJ.norm_le
  refine (GLUA.norm_deriv_sub_deriv_le (x₀ := gluedSection P hN)
    (x₁ := gluedSection P hN + η) hin h le_rfl (A := univ)
    (Eventually.of_forall fun _ _ => ⟨rfl, rfl, rfl⟩) (mul_nonneg hJ₀ (norm_nonneg η)) ?_
    (e := J.dt η) ?_ w ?_).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  · filter_upwards [(J.val.map_add (gluedSection P hN) η) ▸
      Lp.coeFn_add (J.val (gluedSection P hN)) (J.val η), J.ae_norm_val_le η] with x hx hb _
    rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
    exact hb
  · filter_upwards [(J.dt.map_add (gluedSection P hN) η) ▸
      Lp.coeFn_add (J.dt (gluedSection P hN)) (J.dt η)] with x hx _
    rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
  · filter_upwards [Lp.coeFn_sub (c.deriv J hin w) (c.deriv J h w)] with x hx
    rw [indicator_of_mem (mem_univ x), hx, Pi.sub_apply]
  · have hA : ‖J.dt (gluedSection P hN)‖ ≤ A := (hdt P T hT hN J hJ).1
    have hη' : ‖J.dt η‖ ≤ ‖η‖ := (J.dt.le_of_opNorm_le nJ.2.2 η).trans_eq (one_mul _)
    calc c.bound * (J.supConst * ‖η‖ * ‖J.dt‖ +
            J.supConst * ‖η‖ * J.supConst * ‖J.dt (gluedSection P hN)‖ +
            J.supConst * ‖η‖ * ‖J.val‖ + J.supConst * ‖J.dt η‖)
        ≤ |B| * (S * ‖η‖ * 1 + S * ‖η‖ * S * A + S * ‖η‖ * 1 + S * ‖η‖) :=
          mul_le_mul (hc.trans (le_abs_self B)) (by gcongr <;> first | exact nJ.1 | exact nJ.2.2)
            (by positivity) (abs_nonneg B)
      _ = _ := by ring

/-- Let `E` extend `L` by `F` with inverse bounded by `M`.  A vector that a map near `L` kills and
that has the value of `F` of an almost kernel vector is near that vector. -/
theorem norm_sub_le_of_almost_kernel {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {E : W ≃L[ℝ] Y × K} {L : W →L[ℝ] Y} {F : W →L[ℝ] K} {M δ e c x : ℝ} {w i : W}
    (hE : ∀ u, E u = (L u, F u)) (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M)
    (hL : ‖L w‖ ≤ δ * ‖w‖) (hi : ‖L i‖ ≤ e / 2 * x) (hF : F w = F i) (hic : ‖i‖ ≤ c * x)
    (hδ : 0 ≤ δ) (hx : 0 ≤ x) (he : 0 ≤ e) (h₁ : M * δ ≤ 1 / 2) (h₂ : c * δ ≤ e / 2) :
    ‖w - i‖ ≤ 2 * (M + 1) * (e * x) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hz : ‖w - i‖ ≤ M * ‖E (w - i)‖ := by
    simpa using (E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM (E (w - i))
  have hEz : ‖E (w - i)‖ ≤ δ * ‖w‖ + e / 2 * x := by
    rw [hE, map_sub F, hF, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), map_sub]
    exact norm_sub_le_of_le hL hi
  have hw : ‖w‖ ≤ ‖w - i‖ + c * x :=
    (norm_le_norm_add_norm_sub' w i).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hEz hM₀,
    mul_le_mul_of_nonneg_left hw (mul_nonneg hM₀ hδ),
    mul_le_mul_of_nonneg_right h₁ (norm_nonneg (w - i)),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hM₀ hx), mul_nonneg he hx]

/-- **The kernel vector of the glued linearisation.**  For long necks, a vector that the
linearisation near the spliced section kills and whose normalisations are those of an inserted
kernel vector of a piece is near that insertion. -/
theorem exists_norm_kernel_sub_ins_le [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) (k : Bool)
    {x : puncturedSpace R (hC k) p}
    (hx : (P k).coeff.deriv (P k).jets (P k).inBall x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V,
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : puncturedSpace R (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ (h : c.InBall J (gluedSection P hN + η)) w, c.deriv J h w = 0 →
      (∀ j, gluedFunctional P hN j w =
        gluedFunctional P hN j (shiftSections (hN.isShiftCut_ins k) x)) →
      ‖w - shiftSections (hN.isShiftCut_ins k) x‖ ≤ ε := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₁, hδ₁, hinv⟩ := exists_inverse_glued P hp hR hP hreg B S
  obtain ⟨D, hD, hder⟩ := exists_norm_deriv_glued_sub_le P B hS₀
  obtain ⟨cN, hcN, hb⟩ := exists_glue_norm_le p R hC
  have hcN₀ : 0 ≤ cN := zero_le_one.trans hcN
  set e := ε / (2 * (|M| + 1) * (‖x‖ + 1))
  have he : 0 < e := by positivity
  obtain ⟨δ₂, hδ₂, hcom⟩ := exists_commutator_le P hp hP B S (half_pos he)
  set δ₃ := min (1 / (2 * (|M| * D + 1))) (e / (2 * (D * cN + 1)))
  refine ⟨min (min δ₁ δ₂) δ₃, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv, hcom]
    with T hT hinv hcom hN J hJ c hc η hη h w hw hl
  have hr : ∀ j, (P j).coeff.radius = (P false).coeff.radius := fun j => by
    cases j
    exacts [rfl, hP.radius_eq]
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [ae_norm_val_gluedSection_le P hN hr hJ] with y hy
    rw [mem_closedBall_zero_iff, (hc.radius_eq false).trans (hr false)]
    linarith [(P false).coeff.radius_pos]
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p V
      (puncturedSpace R (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hJ le_rfl c _ ((min_le_left _ _).trans (min_le_left _ _)) hc hin
  obtain ⟨hins, -⟩ :=
    hcom hN J' hJ le_rfl c _ ((min_le_left _ _).trans (min_le_right _ _)) hc hin k
  have hD₁ : |M| * (D * ‖η‖) ≤ 1 / 2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((hη.trans (min_le_right _ _)).trans (min_le_left _ _))
      (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hD₂ : cN * (D * ‖η‖) ≤ e / 2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((hη.trans (min_le_right _ _)).trans (min_le_right _ _))
      (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hD hcN₀]
  have hkill : ‖c.deriv J' hin w‖ ≤ D * ‖η‖ * ‖w‖ := by
    have h' := hder T hT hN J' hJ le_rfl c hc.bound_le η hin h w
    rwa [show c.deriv J' h w = 0 from hw, sub_zero] at h'
  have hins' : ‖c.deriv J' hin (shiftSections (hN.isShiftCut_ins k) x)‖ ≤ e / 2 * ‖x‖ := by
    simpa only [hx, map_zero, sub_zero] using hins x
  refine (norm_sub_le_of_almost_kernel (F := ContinuousLinearMap.pi (gluedFunctional P hN)) hE
    (hEn.trans (le_abs_self M)) hkill hins' (funext hl)
    (ContinuousLinearMap.le_of_opNorm_le _ (hb T hT hN k).1 x) (mul_nonneg hD (norm_nonneg η))
    (norm_nonneg x) he.le hD₁ hD₂).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) he.le) (by positivity)) (le_of_eq ?_)
  simp only [e]
  field_simp

/-- A map near an isomorphism, by less than the inverse of the norm of its inverse, is
bijective. -/
theorem bijective_of_norm_symm_lt {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (E : W ≃L[ℝ] Y) {g : W →L[ℝ] Y}
    {M D : ℝ} (hM : ‖(E.symm : Y →L[ℝ] W)‖ ≤ M) (hg : ∀ w, ‖E w - g w‖ ≤ D * ‖w‖)
    (hMD : M * D < 1) : Function.Bijective g := by
  set L : W →L[ℝ] W := (E.symm : Y →L[ℝ] W).comp g
  have hn : ‖1 - L‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 _) fun w => ?_)
      (max_lt one_pos hMD)
    rw [show (1 - L) w = E.symm (E w - g w) by simp [L]]
    refine ((E.symm : Y →L[ℝ] W).le_of_opNorm_le hM _).trans
      ((mul_le_mul_of_nonneg_left (hg w) ((norm_nonneg _).trans hM)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right 0 _) (norm_nonneg w)
  have hu := isUnit_one_sub_of_norm_lt_one (R := W →L[ℝ] W) hn
  rw [sub_sub_cancel] at hu
  have hb := E.bijective.comp (ContinuousLinearMap.isUnit_iff_bijective.1 hu)
  rwa [show (⇑E ∘ ⇑L) = ⇑g from funext fun w => by simp [L]] at hb

/-- **The completed linearisation is bijective near the spliced section.**  For long necks this
holds at every section within a distance independent of the neck. -/
theorem exists_bijective_glued_augmented [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V,
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : puncturedSpace R (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c.InBall J (gluedSection P hN + η), Function.Bijective fun w =>
        (c.deriv J h w, fun k => gluedFunctional P hN k w) := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₁, hδ₁, hinv⟩ := exists_inverse_glued P hp hR hP hreg B S
  obtain ⟨D, hD, hder⟩ := exists_norm_deriv_glued_sub_le P B hS₀
  refine ⟨min δ₁ (1 / (2 * (|M| * D + 1))), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv] with T hT hinv hN J hJ c hc η hη h
  have hr : ∀ j, (P j).coeff.radius = (P false).coeff.radius := fun j => by
    cases j
    exacts [rfl, hP.radius_eq]
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [ae_norm_val_gluedSection_le P hN hr hJ] with y hy
    rw [mem_closedBall_zero_iff, (hc.radius_eq false).trans (hr false)]
    linarith [(P false).coeff.radius_pos]
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p V
      (puncturedSpace R (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hJ le_rfl c _ (min_le_left _ _) hc hin
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  refine bijective_of_norm_symm_lt E (hEn.trans (le_abs_self M))
    (g := (c.deriv J' h).prod (ContinuousLinearMap.pi (gluedFunctional P hN))) (fun w => ?_)
    (D := D * ‖η‖) ?_
  · rw [hE, ContinuousLinearMap.prod_apply, Prod.mk_sub_mk,
      show (fun k => gluedFunctional P hN k w) =
      ContinuousLinearMap.pi (gluedFunctional P hN) w from rfl, sub_self, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)]
    exact hder T hT hN J' hJ le_rfl c hc.bound_le η hin h w
  · calc |M| * (D * ‖η‖) ≤ |M| * (D * (1 / (2 * (|M| * D + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hD)
            (abs_nonneg M)
      _ < 1 := by
        rw [← mul_assoc, mul_one_div, div_lt_one (by positivity)]
        nlinarith [abs_nonneg M]

/-- Near the time of the disc an inserted section of the disc is that section moved there. -/
theorem rep_ins_disc_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ}
    {hC : ∀ k, IsSpaced (C k)} (hC₂ : C true = ∅) {T w : ℝ} (hT : 4 ≤ T) (hw : 4 * w ≤ T)
    (hN : IsLongNeck C T) (x : PuncturedSections d (hC true) p) {q : ℝ × ℝ}
    (hqw : |q.2| ≤ w) (h : q + (0, glueShift T true) ∈ puncturedStrip (gluePunctures C T)) :
    rep (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins true) x)
        (q + (0, glueShift T true)) = rep x q := by
  have hm : moveTime (glueShift T true) (q + (0, glueShift T true)) = q := by
    ext <;> simp [moveTime]
  have e := eqOn_puncturedStrip_of_ae
      (rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_ins true) x)
      (continuousOn_rep _) (((isCutoff_insCut T true).contDiff.continuous.comp
        continuous_snd).continuousOn.fun_smul ((continuousOn_rep x).comp
          (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
            fun a ha => by rw [puncturedStrip_disc hC₂]; exact ⟨ha.1.1, mem_univ _⟩)) h
  have hi : insCut T true (q.2 + glueShift T true) = 1 := by
    simpa using (cuts_eq_of_abs_le hT hw (t := q.2 + glueShift T true) (j := true)
      (by simpa using hqw) true).1
  simpa [hi, hm, moveTime] using e

end FarFloer.Signs
