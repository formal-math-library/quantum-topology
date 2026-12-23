/-
Bordered normal forms on the triangle near one with a bounded inverse.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIndex

/-!
# Borders and potentials near a framed one

Turning carries a glued normal form only near a glued normal form.  When the bordered extension of
the first has an inverse with a bound, every nearby border frames every nearby normal form, with
the same orientation.  Evaluations at nearby points late at an end are nearby forms, since the
sections are Hölder continuous there.

## Main results

* `FarFloer.Signs.exists_framing_of_near`: nearby borders frame nearby operators, with the relative
  sign one.
* `FarFloer.Signs.exists_norm_triangleModelMap_sub_le`: potentials close in the weighted sup norm
  have close maps.
* `FarFloer.Signs.exists_norm_triangleEval_sub_le`: evaluations at close points late at the ends
  are close.
* `FarFloer.Signs.IsTriangleModelSign.exists_eq_of_near`: an orientation takes one value on
  nearby borders of nearby normal forms.
-/

open Set Filter MeasureTheory SingularInstanton FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleForms)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal Matrix

noncomputable section

namespace FarFloer.Signs

/-- A map near one with a bounded inverse has an inverse with twice the bound. -/
theorem exists_equiv_of_near {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] (A : V ≃L[ℝ] V') {B : V →L[ℝ] V'}
    {C δ : ℝ} (hA : ‖(A.symm : V' →L[ℝ] V)‖ ≤ C) (hB : ‖B - (A : V →L[ℝ] V')‖ ≤ δ)
    (hsmall : C * δ ≤ 1 / 2) :
    ∃ A' : V ≃L[ℝ] V', (∀ x, A' x = B x) ∧ ‖(A'.symm : V' →L[ℝ] V)‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hA
  set t : V →L[ℝ] V := (A.symm : V' →L[ℝ] V).comp ((A : V →L[ℝ] V') - B) with ht
  have htn : ‖t‖ < 1 := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA (norm_sub_rev B (A : V →L[ℝ] V') ▸ hB) (norm_nonneg _) hC)).trans_lt ?_
    linarith
  set U := ContinuousLinearEquiv.unitsEquiv ℝ V (Units.oneSub t htn)
  have hU : ∀ x, A (U x) = B x := fun x => by
    show A ((1 - t) x) = B x
    simp [ht]
  refine ⟨U.trans A, hU, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (U.trans A).surjective y
  show ‖(U.trans A).symm ((U.trans A) x)‖ ≤ _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.trans_apply, hU]
  have h1 : ‖x‖ ≤ C * ‖A x‖ := by
    simpa using (A.symm : V' →L[ℝ] V).le_of_opNorm_le hA (A x)
  have h2 : ‖A x‖ ≤ ‖B x‖ + δ * ‖x‖ := by
    have := (B - (A : V →L[ℝ] V')).le_of_opNorm_le hB x
    rw [sub_apply] at this
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl this)
  nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- Bordered extensions of nearby operators by nearby vectors and forms are nearby. -/
theorem norm_bordered_sub_le {m n : ℕ} {L L' : W →L[ℝ] E} {e e' : Fin m → E}
    {ℓ ℓ' : Fin n → W →L[ℝ] ℝ} (M : Matrix (Fin n) (Fin m) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hL : ‖L' - L‖ ≤ δ) (he : ∀ j, ‖e' j - e j‖ ≤ δ) (hℓ : ∀ i, ‖ℓ' i - ℓ i‖ ≤ δ) :
    ‖bordered L' e' ℓ' M - bordered L e ℓ M‖ ≤ (m + 1) * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [sub_apply, bordered_apply, bordered_apply, Prod.mk_sub_mk, Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
  · rw [show L' x.1 + ∑ j, x.2 j • e' j - (L x.1 + ∑ j, x.2 j • e j) =
        (L' - L) x.1 + ∑ j, x.2 j • (e' j - e j) by
      simp [smul_sub, Finset.sum_sub_distrib]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (((L' - L).le_of_opNorm_le hL _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hδ)) ((Patching.norm_sum_smul_le x.2 _ he).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity)))).trans_eq ?_)
    ring
  · simp only [Pi.sub_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    rw [← sub_apply]
    refine (((ℓ' i - ℓ i).le_of_opNorm_le (hℓ i) _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hδ)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ (by simp)) (norm_nonneg _)

/-- Borders with the same vectors and nearby forms have one orientation. -/
theorem exists_relSign_eq_one_of_near_forms (R : Realisation U0 T0 Q0 W E) (C : ℝ) (n : ℕ) :
    ∃ δ₀ > 0, ∀ (D : U → T) (L : W →L[ℝ] E), R.Realises D L →
      ∀ (m : ℕ) (ψ : Fin m → T) (Q Q' : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
        (_ : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
        (hg : Border.IsFraming (⟨m, n, ψ, Q', M⟩ : Border U T) D U0 T0 Q0)
        (ℓ ℓ' : Fin n → W →L[ℝ] ℝ), (∀ i, ∀ u : U0, Q u i = ℓ i (R.emb u)) →
        (∀ i, ∀ u : U0, Q' u i = ℓ' i (R.emb u)) →
        ∀ (A : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ)),
          (∀ x, A x = bordered L (fun j => R.tgt ⟨ψ j, hg.1 j⟩) ℓ' M x) →
          ‖(A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ))‖ ≤ C →
          (∀ i, ‖ℓ i - ℓ' i‖ ≤ δ₀) →
            relSign D (U0 : Set U) T0 Q0 (⟨m, n, ψ, Q, M⟩ : Border U T)
              (⟨m, n, ψ, Q', M⟩ : Border U T) = 1 := by
  obtain ⟨δ, hδ, hdet⟩ := exists_sign_det_eq (A₀ := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp)
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_pos_forall_mul_lt (abs_nonneg C) hδ
  refine ⟨δ₀, hδ₀, fun D L hR m ψ Q Q' M hf hg ℓ ℓ' hℓ hℓ' A hA hAn hnear => ?_⟩
  have hD := hR.isLinearMap
  rw [relSign_eq_sign_compMatrix hD hf hg]
  set g : Border U T := ⟨m, n, ψ, Q', M⟩
  have h0 : Border.solve D (U0 : Set U) ψ Q' M (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : Q' 0 = 0 := hg.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  -- the solution for a unit of the equations is bounded
  have hrow : ∀ i k : Fin n, |(Q (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).1 -
      Q' (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).1) i| < δ := fun i k => by
    obtain ⟨hu, e⟩ := R.bordered_solve hR (b := g) hg hℓ' T0.zero_mem (Pi.single k (1 : ℝ))
    set z : W × (Fin m → ℝ) :=
      (R.emb ⟨_, hu⟩, (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).2)
    have hz : z = A.symm (0, Pi.single k 1) := by
      rw [A.eq_symm_apply, hA]
      refine e.trans (Prod.ext ?_ rfl)
      exact map_zero R.tgt
    refine lt_of_eq_of_lt (congrArg abs ((Pi.sub_apply _ _ i).trans
      (congrArg₂ (· - ·) (hℓ i ⟨_, hu⟩) (hℓ' i ⟨_, hu⟩)))) ?_
    rw [← Real.norm_eq_abs, ← sub_apply]
    refine ((ℓ i - ℓ' i).le_of_opNorm_le (hnear i) _).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_fst_le z).trans ?_) hδ₀.le)
      (mul_comm δ₀ |C| ▸ hsmall δ₀ le_rfl)
    rw [hz]
    refine ((A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).le_of_opNorm_le
      (hAn.trans (le_abs_self C)) _).trans_eq ?_
    simp [Prod.norm_def, Pi.norm_single]
  have hQ00 : ∀ i, Q 0 i = 0 ∧ Q' 0 i = 0 := fun i =>
    ⟨by simpa using hℓ i 0, by simpa using hℓ' i 0⟩
  have hblock : Border.compMatrix D (U0 : Set U) ψ ψ Q Q' M M = Matrix.fromBlocks 1
      (Matrix.of fun i k => (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).2 i) 0
      (Matrix.of fun i k => (1 : Matrix (Fin n) (Fin n) ℝ) i k +
        (Q (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).1 -
          Q' (Border.solve D (U0 : Set U) ψ Q' M (0, Pi.single k 1)).1) i) := by
    ext (i | i) (j | j) <;> simp [Border.compMatrix, Matrix.one_apply, h0, hQ00]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    hdet _ fun i j => by simpa [add_sub_cancel_left] using hrow i j]
  simp

/-- **Nearby borders frame nearby operators with one orientation.**  Let the extension of `L` by
the vectors `ψ` and the forms `Q` have an inverse of norm at most `C`, and let `L'`, `ψ'`, `Q'` be
nearby.  Then both borders frame `L'` and their relative sign there is one. -/
theorem exists_framing_of_near [CompleteSpace W] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E)
    (C : ℝ) (m n : ℕ) :
    ∃ δ₀ > 0, ∀ (L : W →L[ℝ] E) (D' : U → T) (L' : W →L[ℝ] E), R.Realises D' L' →
      IsFredholm L' → ‖L' - L‖ ≤ δ₀ →
      ∀ (ψ ψ' : Fin m → T) (Q Q' : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
        (hψ : ∀ j, ψ j ∈ T0) (hψ' : ∀ j, ψ' j ∈ T0),
        (∀ i, (fun u => Q u i) ∈ Q0) → (∀ i, (fun u => Q' u i) ∈ Q0) →
        ∀ (ℓ ℓ' : Fin n → W →L[ℝ] ℝ), (∀ i, ∀ u : U0, Q u i = ℓ i (R.emb u)) →
        (∀ i, ∀ u : U0, Q' u i = ℓ' i (R.emb u)) →
        ∀ (A : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ)),
          (∀ x, A x = bordered L (fun j => R.tgt ⟨ψ j, hψ j⟩) ℓ M x) →
          ‖(A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ))‖ ≤ C →
          (∀ j, ‖R.tgt ⟨ψ' j, hψ' j⟩ - R.tgt ⟨ψ j, hψ j⟩‖ ≤ δ₀) →
          (∀ i, ‖ℓ' i - ℓ i‖ ≤ δ₀) →
            Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D' U0 T0 Q0 ∧
            Border.IsFraming (⟨m, n, ψ', Q', M⟩ : Border U T) D' U0 T0 Q0 ∧
            relSign D' (U0 : Set U) T0 Q0 (⟨m, n, ψ, Q, M⟩ : Border U T)
              (⟨m, n, ψ', Q', M⟩ : Border U T) = 1 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_relSign_eq_one_of_near (R := R) (2 * C) m
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_relSign_eq_one_of_near_forms (R := R) (2 * C) n
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_pos_forall_mul_lt
    (K := |C| * ((m : ℝ) + 1)) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun L D' L' hR hL' hLL ψ ψ' Q Q' M hψ hψ' hQ hQ' ℓ ℓ' hℓ hℓ' A hA hAn hψn hℓn => ?_⟩
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 ≤ δ := (lt_min hδ₁ (lt_min hδ₂ hδ₃)).le
  have hsmall : C * (((m : ℝ) + 1) * δ) ≤ 1 / 2 := by
    refine le_trans ?_ (h₃ δ ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hAeq : (A : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)) =
      bordered L (fun j => R.tgt ⟨ψ j, hψ j⟩) ℓ M := ContinuousLinearMap.ext hA
  have hnear : ∀ (φ : Fin m → T) (hφ : ∀ j, φ j ∈ T0) (k : Fin n → W →L[ℝ] ℝ),
      (∀ j, ‖R.tgt ⟨φ j, hφ j⟩ - R.tgt ⟨ψ j, hψ j⟩‖ ≤ δ) → (∀ i, ‖k i - ℓ i‖ ≤ δ) →
      ∃ B : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ),
        (∀ x, B x = bordered L' (fun j => R.tgt ⟨φ j, hφ j⟩) k M x) ∧
        ‖(B.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ))‖ ≤ 2 * C := fun φ hφ k hφn hkn =>
    exists_equiv_of_near A hAn (hAeq ▸ norm_bordered_sub_le M hδ hLL hφn hkn) hsmall
  have frame : ∀ (φ : Fin m → T) (hφ : ∀ j, φ j ∈ T0) (P : U → Fin n → ℝ)
      (k : Fin n → W →L[ℝ] ℝ) (B : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ)),
      (∀ i, (fun u => P u i) ∈ Q0) → (∀ i, ∀ u : U0, P u i = k i (R.emb u)) →
      (∀ x, B x = bordered L' (fun j => R.tgt ⟨φ j, hφ j⟩) k M x) →
      Border.IsFraming (⟨m, n, φ, P, M⟩ : Border U T) D' U0 T0 Q0 :=
    fun φ hφ P k B hP hk hB =>
      (R.isFraming_iff hR hL' (⟨m, n, φ, P, M⟩ : Border U T) hφ hP k hk).2
        ((funext hB : ⇑B = _) ▸ B.bijective)
  have hz : ∀ j, ‖R.tgt ⟨ψ j, hψ j⟩ - R.tgt ⟨ψ j, hψ j⟩‖ ≤ δ := fun j => by simpa using hδ
  have hz' : ∀ i, ‖ℓ i - ℓ i‖ ≤ δ := fun i => by simpa using hδ
  obtain ⟨B₁, hB₁, hB₁n⟩ := hnear ψ hψ ℓ hz hz'
  obtain ⟨B₂, hB₂, hB₂n⟩ := hnear ψ' hψ' ℓ hψn hz'
  obtain ⟨B₃, hB₃, hB₃n⟩ := hnear ψ' hψ' ℓ' hψn hℓn
  have hg := frame ψ hψ Q ℓ B₁ hQ hℓ hB₁
  have hh := frame ψ' hψ' Q ℓ B₂ hQ hℓ hB₂
  have hf := frame ψ' hψ' Q' ℓ' B₃ hQ' hℓ' hB₃
  refine ⟨hg, hf, ?_⟩
  rw [← relSign_trans hR.isLinearMap hg hh hf,
    h₁ D' L' hR n ψ ψ' Q M hg hh ℓ hℓ B₂ hB₂ hB₂n fun j => by
      rw [norm_sub_rev]; exact (hψn j).trans (min_le_left _ _),
    h₂ D' L' hR m ψ' Q Q' M hh hf ℓ ℓ' hℓ hℓ' B₃ hB₃ hB₃n fun i => by
      rw [norm_sub_rev]; exact (hℓn i).trans ((min_le_right _ _).trans (min_le_left _ _)),
    one_mul]

variable {d : ℕ}

/-- **Potentials close in the weighted sup norm have close maps.** -/
theorem exists_norm_triangleModelMap_sub_le : ∃ M, 0 ≤ M ∧
    ∀ (a b c a' b' c' : Fin d → ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ε : ℝ),
      IsTrianglePotential a b c S → IsTrianglePotential a' b' c' S' → 0 ≤ ε →
      (∀ x ∈ triangleStrip, ‖triangleWeight x • (S x - S' x)‖ ≤ ε) →
        ‖triangleModelMap d S - triangleModelMap d S'‖ ≤ M * ε := by
  obtain ⟨M, hM0, hM⟩ := exists_scale_smul_le (d := d)
  refine ⟨M, hM0, fun a b c a' b' c' S S' ε hS hS' hε h => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (triangleModelMap d S η) (triangleModelMap d S' η),
    coeFn_triangleModelMap hS η, coeFn_triangleModelMap hS' η,
    ae_mem_openStrip] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_left_eq_sub, ← smul_sub, ← sub_apply, ← smul_apply]
  have hx' := openStrip_subset_triangleStrip hx
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (hM (fun p => S p - S' p) ε x hx' (h x hx')) (norm_fst_le _) (norm_nonneg _) (by positivity))

/-- **Evaluations at close points late at the ends are close.** -/
theorem exists_norm_triangleEval_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ strip, ∀ y ∈ strip, 1 ≤ |x.2| → 1 ≤ |y.2| →
      ‖triangleEval (d := d) hp hp' y - triangleEval hp hp' x‖ ≤
        K * ‖y - x‖ ^ (1 - 2 / p.toReal) := by
  obtain ⟨K, hK, hb⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  set P : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] _ :=
    Punctured.mainPart (d := d) (p := p) (hC := isSpaced_zero)
  refine ⟨K * ‖P‖, by positivity, fun x hx y hy hx1 hy1 => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) fun ξ => ?_
  have hfar : ∀ z ∈ strip, 1 ≤ |z.2| →
      1 / 4 ≤ cornerSize 0 (Complex.equivRealProdCLM.symm z) := fun z _ h => by
    by_contra hlt
    have := abs_sub_lt_of_cornerSize_lt (not_le.1 hlt)
    simp [Complex.equivRealProdCLM_symm_apply] at this
    linarith
  have hrep : ∀ z ∈ strip, 1 ≤ |z.2| →
      Punctured.rep ξ z = CR.rep (Punctured.mainPart ξ) z := fun z hz h => by
    have hm : z ∈ Punctured.puncturedStrip ({0} : Finset ℝ) :=
      ⟨hz, fun c hc => by
        rw [Finset.mem_singleton.1 hc]
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) (hfar z hz h))⟩
    have hc : ∀ c ∈ ({0} : Finset ℝ), 1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm z) :=
      fun c hc => Finset.mem_singleton.1 hc ▸ hfar z hz h
    rw [Punctured.rep_apply ξ hm, show mainCut Punctured.hole ({0} : Finset ℝ) z = 1 from
        Punctured.mainCut_eq_one (a := 1 / 128) (b := 1 / 64) (by norm_num) (by norm_num) hc,
      one_smul, Finset.sum_eq_zero fun c _ => by
        rw [show punctureCut Punctured.outer (c : ℝ) z = 0 from
          profile_of_ge (by norm_num) (by linarith [hc c c.2]), zero_smul], add_zero]
  rw [sub_apply, triangleEval_apply, triangleEval_apply, hrep y hy hy1, hrep x hx hx1]
  refine (((hb (CR.jet (P ξ)) (P ξ).2.1 _ (CR.continuousOn_rep _) (CR.rep_ae_eq _)).2 x hx y
    hy).trans (mul_le_mul_of_nonneg_left (P.le_opNorm ξ) ?_)).trans_eq (by ring)
  exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)

/-- **An orientation takes one value on nearby borders of nearby normal forms**, near one whose
bordered map has an inverse with a bound. -/
theorem IsTriangleModelSign.exists_eq_of_near {a b c : Fin d → ℝ} (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsTriangleModelSign a b c sgn) (C : ℝ) (m n : ℕ) :
    ∃ δ > 0, ∀ S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential a b c S → IsTrianglePotential a b c S' →
      (∀ x ∈ triangleStrip, ‖triangleWeight x • (S' x - S x)‖ ≤ δ) →
      ∀ (ψ ψ' : Fin m → ℝ × ℝ → Fin d → ℂ) (Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ)
        (M : Matrix (Fin n) (Fin m) ℝ) (hψ : ∀ j, ψ j ∈ triangleTargetSubmodule d)
        (hψ' : ∀ j, ψ' j ∈ triangleTargetSubmodule d),
        HasInverse (W := TriangleW d) (E := TriangleE d) Punctured.rep (triangleSpaces d)
          (triangleModelMap d S) (⟨m, n, ψ, Q, M⟩ : StripBorder d) C →
        (∀ i, (fun u => Q' u i) ∈ triangleForms d) →
        (∀ j, ‖(triangleSpaces d).tgt ⟨ψ' j, hψ' j⟩ - (triangleSpaces d).tgt ⟨ψ j, hψ j⟩‖ ≤ δ) →
        (∀ i (w : TriangleW d),
          |Q' (Punctured.rep w) i - Q (Punctured.rep w) i| ≤ δ * ‖w‖) →
          IsTriangleFraming (⟨m, n, ψ', Q', M⟩ : StripBorder d) S' ∧
            sgn S' ⟨m, n, ψ', Q', M⟩ = sgn S ⟨m, n, ψ, Q, M⟩ := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_framing_of_near (R := triangleSpaces d) C m n
  obtain ⟨K, hK, hmap⟩ := exists_norm_triangleModelMap_sub_le (d := d)
  refine ⟨δ₀ / (K + 1), by positivity, fun S S' hS hS' hSS ψ ψ' Q Q' M hψ hψ' hinv hQ'
    hψn hQn => ?_⟩
  have hle : δ₀ / (K + 1) ≤ δ₀ := div_le_self hδ₀.le (by linarith)
  obtain ⟨hQ, _, ℓ, hℓ, A, hA, hAn⟩ := hinv
  choose ℓ' hℓ' using fun i => exists_clm_of_triangleForm (hQ' i)
  set Sτ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S p + τ • S' p
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (Sτ τ) := fun τ hτ =>
    convex_isTrianglePotential a b c hS hS' (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, IsTriangleFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) (Sτ τ) ∧
      IsTriangleFraming (⟨m, n, ψ', Q', M⟩ : StripBorder d) (Sτ τ) ∧
      relSign (triangleModelOperator (Sτ τ)) (triangleSectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
        (triangleTargetSubmodule d) (triangleForms d) ⟨m, n, ψ, Q, M⟩ ⟨m, n, ψ', Q', M⟩ = 1 := by
    intro τ hτ
    refine hnear (triangleModelMap d S) _ _ (realises_triangleModelMap ha hb hc (hP τ hτ))
      (isFredholm_triangleModelMap (hP τ hτ) ha hb hc) ?_ ψ ψ' Q Q' M hψ hψ' hQ hQ' ℓ ℓ'
      (fun i u => ((hℓ i _).trans (congrArg (fun v => Q v i)
        (rep_triangleSectionEmb two_lt_four four_ne_top u))).symm)
      (fun i u => ((hℓ' i _).trans (congrArg (fun v => Q' v i)
        (rep_triangleSectionEmb two_lt_four four_ne_top u))).symm)
      A hA hAn (fun j => (hψn j).trans hle) fun i => ?_
    · refine (hmap a b c a b c _ _ (δ₀ / (K + 1)) (hP τ hτ) hS (by positivity) fun x hx => ?_).trans
        ?_
      · have e : Sτ τ x - S x = τ • (S' x - S x) := by simp only [Sτ]; module
        rw [e, smul_comm, norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (hSS x hx)
      · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    · refine ContinuousLinearMap.opNorm_le_bound _ hδ₀.le fun w => ?_
      rw [sub_apply, hℓ', show ℓ i w = Q (Punctured.rep w) i from hℓ i w, Real.norm_eq_abs]
      exact (hQn i w).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg w))
  obtain ⟨-, hf1, hrel⟩ := key 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨hg1, -, -⟩ := key 1 (right_mem_Icc.2 zero_le_one)
  have h1 : Sτ 1 = S' := funext fun p => by simp only [Sτ]; module
  have h0 : Sτ 0 = S := funext fun p => by simp only [Sτ]; module
  have hconst := h.eq_of_framing ha hb hc (S := Sτ) (u := 0) (v := 1)
    (by rwa [uIcc_of_le zero_le_one]) (isTriangleSupContinuous_segment continuousOn_id hS hS')
    (f := ⟨m, n, ψ, Q, M⟩) (by rw [uIcc_of_le zero_le_one]; exact fun τ hτ => (key τ hτ).1)
  rw [h1] at hf1 hg1 hrel hconst
  rw [h0] at hconst
  refine ⟨hf1, ?_⟩
  rw [h.mul_relSign S' _ _ hS' hg1 hf1, hconst]
  exact (congrArg _ hrel).trans (mul_one _)

end FarFloer.Signs
