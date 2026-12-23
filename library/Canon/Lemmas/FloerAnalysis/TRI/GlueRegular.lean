/-
The linearisation of the glued equation near the spliced section.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces

/-!
# Regularity near the spliced section

Two nondegenerate pieces without normalisation are glued along a long neck.  Then the
linearisation of glued coefficients near theirs is bijective at every section in a ball about the
spliced one whose radius does not depend on the neck: in particular the glued zeros are regular.

## Main results

* `FloerAnalysis.Punctured.bijective_of_norm_sub_le`: maps near an isomorphism.
* `FloerAnalysis.Punctured.exists_bijective_deriv_glued`: the uniform ball.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

/-- A map near the first component of an isomorphism with a trivial second factor is
bijective. -/
theorem bijective_of_norm_sub_le {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K]
    [NormedSpace ℝ K] [Subsingleton K] {E : W ≃L[ℝ] Y × K} {f g : W →L[ℝ] Y}
    (hf : ∀ w, (E w).1 = f w) {M D : ℝ} (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M)
    (hfg : ∀ w, ‖f w - g w‖ ≤ D * ‖w‖) (hMD : M * D < 1) : Function.Bijective g := by
  set L : W →L[ℝ] W := (E.symm : Y × K →L[ℝ] W).comp (g.prod 0) with hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hEL : ∀ w, (E (L w)).1 = g w := fun w => by simp [hL]
  have hnorm : ‖1 - L‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound' _ (le_max_left 0 _) fun w hw => ?_)
      (max_lt one_pos hMD)
    have e : (1 - L) w = E.symm (E w - (g w, 0)) := by simp [hL]
    rw [e]
    refine ((E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 _) (norm_nonneg w))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hf, Subsingleton.elim ((E w).2 - 0) 0,
      norm_zero, max_eq_left (norm_nonneg _)]
    exact hfg w
  have hbij : Function.Bijective L := by
    have := isUnit_one_sub_of_norm_lt_one (R := W →L[ℝ] W) hnorm
    rw [sub_sub_cancel] at this
    exact ContinuousLinearMap.isUnit_iff_bijective.1 this
  refine ⟨fun u v huv => hbij.1 (E.injective (Prod.ext ?_ (Subsingleton.elim _ _))), fun y => ?_⟩
  · rw [hEL, hEL, huv]
  · obtain ⟨w, hw⟩ := hbij.2 (E.symm (y, 0))
    exact ⟨w, (hEL w).symm.trans (by rw [hw, E.apply_symm_apply])⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k))

/-- **Regularity near the spliced section.**  For a long neck and coefficients near those of both
nondegenerate pieces without normalisation the linearisation is bijective at every section within
`ε` of the spliced one, with `ε` independent of the neck. -/
theorem exists_bijective_deriv_glued [∀ k, CompleteSpace (G k)] [∀ k, Subsingleton (G k)]
    (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) :
    ∃ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V,
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : puncturedSpace R (hN.isSpaced hC) p, ‖η‖ ≤ ε →
      ∀ h : c.InBall J (gluedSection P hN + η), Function.Bijective (c.deriv J h) := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₀, hδ₀, hinv⟩ := exists_inverse_glued P hp hR hP hreg B S
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p R hC (G := G)
  have hr : ∀ k, (P k).coeff.radius = (P false).coeff.radius := fun k => by
    cases k
    exacts [rfl, hP.radius_eq]
  set A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA₀ : 0 ≤ A := by positivity
  set D : ℝ := |B| * (S + S * S * A + S + S)
  have hD : 0 ≤ D := by positivity
  refine ⟨1 / (2 * (|M| * D + 1)), by positivity, δ₀, hδ₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv] with T hT hinv hN J hJ c hc η hη h
  have hval := ae_norm_val_gluedSection_le P hN hr hJ
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [hval] with x hx
    rw [mem_closedBall_zero_iff, (hc.radius_eq false).trans (hr false)]
    linarith [(P false).coeff.radius_pos]
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p V
      (puncturedSpace R (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hJ le_rfl c _ le_rfl hc hin
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  -- the linearisation at the nearby section differs by little
  have hdiff : ∀ w, ‖c.deriv J' hin w - c.deriv J' h w‖ ≤ D * ‖η‖ * ‖w‖ := fun w => by
    refine (GLUA.norm_deriv_sub_deriv_le (c := c) (c' := c) (J := J')
      (x₀ := gluedSection P hN) (x₁ := gluedSection P hN + η) hin h le_rfl (A := univ)
      (Eventually.of_forall fun _ _ => ⟨rfl, rfl, rfl⟩) (mul_nonneg hS₀ (norm_nonneg η)) ?_
      (e := J'.dt η) ?_ w ?_).trans ?_
    · filter_upwards [(J'.val.map_add (gluedSection P hN) η) ▸
          Lp.coeFn_add (J'.val (gluedSection P hN)) (J'.val η), hS T hT hN J hJ η] with x hx hb _
      rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
      exact hb
    · filter_upwards [(J'.dt.map_add (gluedSection P hN) η) ▸
          Lp.coeFn_add (J'.dt (gluedSection P hN)) (J'.dt η)] with x hx _
      rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
    · filter_upwards [Lp.coeFn_sub (c.deriv J' hin w) (c.deriv J' h w)] with x hx
      rw [indicator_of_mem (mem_univ x), hx, Pi.sub_apply]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      have hval1 : ‖J'.val‖ ≤ 1 := hJ.norm_le.1
      have hdt1 : ‖J'.dt‖ ≤ 1 := hJ.norm_le.2.2
      have hA : ‖J'.dt (gluedSection P hN)‖ ≤ A := (hdt P T hT hN J hJ).1
      have hη' : ‖J'.dt η‖ ≤ ‖η‖ :=
        (J'.dt.le_of_opNorm_le hdt1 η).trans_eq (one_mul _)
      calc c.bound * (S * ‖η‖ * ‖J'.dt‖ + S * ‖η‖ * S * ‖J'.dt (gluedSection P hN)‖ +
              S * ‖η‖ * ‖J'.val‖ + S * ‖J'.dt η‖)
          ≤ |B| * (S * ‖η‖ * 1 + S * ‖η‖ * S * A + S * ‖η‖ * 1 + S * ‖η‖) :=
            mul_le_mul (hc.bound_le.trans (le_abs_self B)) (by gcongr) (by positivity)
              (abs_nonneg B)
        _ = D * ‖η‖ := by ring
  refine bijective_of_norm_sub_le (fun w => congrArg Prod.fst (hE w))
    (hEn.trans (le_abs_self M)) hdiff ?_
  calc |M| * (D * ‖η‖) ≤ |M| * (D * (1 / (2 * (|M| * D + 1)))) := by gcongr
    _ < 1 := by
      rw [← mul_assoc, mul_one_div, div_lt_one (by positivity)]
      nlinarith [abs_nonneg M]

end FloerAnalysis.Punctured
