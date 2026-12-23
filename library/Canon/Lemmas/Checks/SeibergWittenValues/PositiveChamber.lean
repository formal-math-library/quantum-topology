/-
The positive chamber of the Seiberg-Witten equations, by Poincaré duality.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.HalfTurnDual

/-!
# The positive chamber by Poincaré duality

On a closed oriented three-manifold with first Betti number one let `i F` be the curvature of a
smooth gauge field on the determinant line bundle of a spin-c structure, and let `t ∈ H₁(M)` have
infinite order.  A closed two-form `η` lies in the positive chamber exactly when the de Rham class
of `η + F` is Poincaré dual to a positive multiple of `t`.

## Main results

* `Checks.SeibergWittenValues.isPeriodDual_iff`: duality, read on the harmonic form.
* `Checks.SeibergWittenValues.mem_positiveChamber_iff_isPeriodDual`: the positive chamber.
-/

universe u

open Set MeasureTheory AlgebraicTopology Manifold Manifold.FrameHodge Module SeibergWitten
open scoped Manifold ContDiff

namespace Checks.SeibergWittenValues

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {k : ℕ}

/-- A closed two-form is dual to the multiple of `t` that its pairing with the harmonic form
gives. -/
theorem isPeriodDual_iff (L : ChamberLine he t) (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hμ : μ ∈ closedTwoForms he k) {r : ℝ} :
    IsPeriodDual I o μ r t ↔
      ∫ x, ∑ i, μ x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e = r * L.cls t := by
  refine ⟨Chambers.integral_form_mul_of_isPeriodDual L o ho hμ, fun h => ⟨inferInstance,
    inferInstance, finrank_euclideanSpace_fin.symm, fun G β hG _ hβ => ?_⟩⟩
  obtain ⟨f, hf, hfe⟩ := L.angular G β hG hβ
  have hne : (L.cls t : ℝ) ≠ 0 := by exact_mod_cast L.cls_pos.ne'
  obtain ⟨i2, h2⟩ := hμ.2 f hf (HasCompactSupport.of_compactSpace _)
  have i1 := (Chambers.integrable_sum_mul_harmonic (Chambers.memLp_apply_frame hμ)
    L.harmonic).const_mul ((β t : ℝ) / L.cls t)
  have hfun : (fun x => ∑ i, angularForm I G x (fun _ => e i x) *
      μ x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      (β t : ℝ) / L.cls t * ∑ i, μ x ![e (i + 1) x, e (i + 2) x] * L.form x i +
        ∑ i, frameDeriv e i f x * μ x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hfe x i]; ring
  rw [integral_wedgeOne_eq_integral_frameVolume I o he ho _ _ (by rw [hfun]; exact i1.add i2),
    hfun, integral_add i1 i2, h2, add_zero, integral_const_mul, h]
  field_simp

/-- **The positive chamber.** -/
theorem mem_positiveChamber_iff_isPeriodDual [ConnectedSpace M] (hb : bettiNumber 1 M = 1)
    (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η F : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k)
    {a : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hF : ∀ x (i : Fin 3), F x ![e (i + 1) x, e (i + 2) x] =
      curvature he u x (a x) (fun i => frameDeriv e i a x) (i + 1) (i + 2)) :
    η ∈ IsChamberInvariant.positiveChamber o he u k t ↔
      ∃ r > 0, IsPeriodDual I o (η + F) r t := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  have ha' : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => a x i := contMDiff_pi_space.1 ha
  have hF' : ∀ x (i : Fin 3), F x ![e (i + 1) x, e (i + 2) x] =
      frameCurl he (fun i x => a x i) i x -
        areaComponent e (direction he u) (i + 1) (i + 2) x := fun x i => by
    have h1 : ∀ i j, frameDeriv e i a x j = frameDeriv e i (fun y => a y j) x := fun i j =>
      (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
        (ha.mdifferentiable (by simp) x)).symm
    rw [hF, curvature, frameCurl, areaComponent]
    simp only [h1]
  have hFc : F ∈ closedTwoForms he k := by
    have h1 := sub_mem_closedTwoForms (frameTwoForm_frameCurl_mem_closedTwoForms he k ha')
      (frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 k)
    refine (congrArg (· ∈ closedTwoForms he k) ?_).mpr h1
    rw [eq_frameTwoForm_of_apply_succ he hF', eq_comm]
    exact eq_frameTwoForm_of_apply_succ he fun x i => by
      simp [frameTwoForm_apply_succ]
  have hsum : η + F ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 1 hη hFc
  have hα : (0 : ℝ) < L.cls t := by exact_mod_cast L.cls_pos
  have hw : ∫ x, ∑ i, (η + F) x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e =
      -wallCoord he u η L.form := by
    obtain ⟨hL, hcl, -⟩ := (mem_harmonicForms he).1 L.harmonic
    obtain ⟨i1, h1⟩ := integral_sum_mul_frameCurl he (contMDiff_pi_space.1 hL) ha' hcl
    rw [wallCoord, ← zero_sub, ← h1, ← integral_sub i1 (Chambers.integrable_sum_mul_harmonic
      (memLp_wallForm_and_closed he hu hu0 hη).1 L.harmonic)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hF', wallForm]
    ring
  rw [Chambers.mem_positiveChamber_iff hu hu0 L o ho, and_iff_right hη, ← neg_pos, ← hw]
  simp only [isPeriodDual_iff L o ho hsum]
  refine ⟨fun h => ⟨_, div_pos h hα, (div_mul_cancel₀ _ hα.ne').symm⟩, ?_⟩
  rintro ⟨r, hr, h⟩
  exact h ▸ mul_pos hr hα

end Checks.SeibergWittenValues
