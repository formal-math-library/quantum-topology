/-
Bounded inverses under the turn of the punctured strip, near a zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation

/-!
# Turned inverses at approximate zeros

At a zero the turn of the punctured strip carries the linearisation of coefficients to that of
the turned coefficients.  Away from a zero the two differ by at most a multiple of the size of the
equation, with a factor that depends only on the bounds.  So where the equation is small, a
completed linearisation with a bounded inverse gives one with a bounded inverse at the turned
section, with the functional read through the turn.

## Main results

* `FarFloer.Signs.quasilinearDeriv_turn_sub`: the difference at a point.
* `FarFloer.Signs.exists_turnTarget_bounds`: the change of the targets with uniform bounds.
* `FarFloer.Signs.exists_turned_inverse`: the turned inverse.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal NNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A holomorphic change of variable multiplies the linearised expression by the endomorphism, up
to a term with the value of the expression. -/
theorem quasilinearDeriv_turn_sub {a a' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b b' : (Fin d → ℂ) → Fin d → ℂ}
    {Da Da' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db Db' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {r : ℝ} (hr : 0 < r) {κ : ℂ}
    {v : Fin d → ℂ} (hv : v ∈ closedBall (0 : Fin d → ℂ) r)
    (he : ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
      a' z = a z ∧ b' z = cornerFactor (a z) κ (b z))
    (hq : ∀ z ∈ closedBall (0 : Fin d → ℂ) r, ∀ w, a z (a z w) = -w)
    (ha : HasFDerivWithinAt a (Da v) (closedBall 0 r) v)
    (hb : HasFDerivWithinAt b (Db v) (closedBall 0 r) v)
    (ha' : HasFDerivWithinAt a' (Da' v) (closedBall 0 r) v)
    (hb' : HasFDerivWithinAt b' (Db' v) (closedBall 0 r) v) (g h e eg eh : Fin d → ℂ) :
    GLUB.quasilinearDeriv a' Da' Db' v (-κ.im • g + κ.re • h) e
        (κ.re • eg + κ.im • eh) (-κ.im • eg + κ.re • eh) =
      cornerFactor (a v) κ (GLUB.quasilinearDeriv a Da Db v h e eg eh) -
        κ.im • Da v e (g + a v h + b v) := by
  set Z := g + a v h + b v with hZ
  have hd : HasFDerivWithinAt (fun z => cornerFactor (a z) κ Z) (-(κ.im • (Da v).flip Z))
      (closedBall 0 r) v := by
    have h1 := ((hasFDerivWithinAt_const (κ.re • Z) v (closedBall (0 : Fin d → ℂ) r)).sub
      ((ha.clm_apply (hasFDerivWithinAt_const Z v _)).const_smul κ.im))
    refine (h1.congr (fun z _ => cornerFactor_apply _ _ _) (cornerFactor_apply _ _ _)).congr_fderiv
      ?_
    ext w
    simp
  have key := quasilinearDeriv_turn hr hv (a := a) (a' := a') (b := fun z => b z - Z)
    (b' := fun z => b' z - cornerFactor (a z) κ Z) (Da := Da) (Da' := Da') (Db := Db)
    (Db' := fun z => Db' z + κ.im • (Da z).flip Z) (g := g) (h := h)
    (fun z hz => ⟨(he z hz).1, by rw [(he z hz).2, map_sub]⟩) hq ha (hb.sub_const Z) ha'
    ((hb'.sub hd).congr_fderiv (sub_neg_eq_add _ _)) (κ := κ) (by rw [hZ]; module) e eg eh
  simp only [GLUB.quasilinearDeriv, add_apply, smul_apply, ContinuousLinearMap.flip_apply]
    at key ⊢
  linear_combination (norm := module) key

/-- The size of that difference. -/
theorem norm_quasilinearDeriv_turn_sub_le {a a' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b b' : (Fin d → ℂ) → Fin d → ℂ}
    {Da Da' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db Db' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {r : ℝ} (hr : 0 < r) {κ : ℂ}
    {v : Fin d → ℂ} (hv : v ∈ closedBall (0 : Fin d → ℂ) r)
    (he : ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
      a' z = a z ∧ b' z = cornerFactor (a z) κ (b z))
    (hq : ∀ z ∈ closedBall (0 : Fin d → ℂ) r, ∀ w, a z (a z w) = -w)
    (ha : HasFDerivWithinAt a (Da v) (closedBall 0 r) v)
    (hb : HasFDerivWithinAt b (Db v) (closedBall 0 r) v)
    (ha' : HasFDerivWithinAt a' (Da' v) (closedBall 0 r) v)
    (hb' : HasFDerivWithinAt b' (Db' v) (closedBall 0 r) v) {B m : ℝ} (hκ : ‖κ‖ ≤ 2)
    (hDa : ‖Da v‖ ≤ B) (g h e eg eh : Fin d → ℂ) (hm : ‖e‖ ≤ m) :
    ‖GLUB.quasilinearDeriv a' Da' Db' v (-κ.im • g + κ.re • h) e
        (κ.re • eg + κ.im • eh) (-κ.im • eg + κ.re • eh) -
      cornerFactor (a v) κ (GLUB.quasilinearDeriv a Da Db v h e eg eh)‖ ≤
      2 * B * m * ‖g + a v h + b v‖ := by
  rw [quasilinearDeriv_turn_sub hr hv he hq ha hb ha' hb', sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul ((Complex.abs_im_le_norm κ).trans hκ)
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDa hm (norm_nonneg _)
        ((ContinuousLinearMap.opNorm_nonneg _).trans hDa))) (norm_nonneg _)))
    (norm_nonneg _) zero_le_two).trans_eq ?_
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The values at the turned points, as an operator on the targets; three of them are the
identity. -/
theorem exists_turnValue :
    ∃ I : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      (∀ f, I f =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x => f (holoMap (cornerMap 0) x)) ∧
        ∀ f, I (I (I f)) = f := by
  obtain ⟨k, _, hs⟩ := exists_isSubstitution_turn ℝ
  have hI : IsSubstitution (puncturedMeasure ({0} : Finset ℝ))
      (puncturedMeasure ({0} : Finset ℝ)) (interior strip) (holoMap (cornerMap 0))
      (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) k 1 :=
    ⟨hs.measurableSet, hs.aemeasurable, hs.map_le, aestronglyMeasurable_const,
      .of_forall fun _ => ContinuousLinearMap.norm_id_le⟩
  have hco : ∀ f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      substitution hI f =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        fun x => f (holoMap (cornerMap 0) x) := fun f => by
    filter_upwards [coeFn_substitution hI f, ae_mem_interior {0}] with x hx hs
    exact hx.trans (indicator_of_mem hs _)
  refine ⟨substitution hI, hco, fun f => Lp.ext ?_⟩
  filter_upwards [hco (substitution hI (substitution hI f)), ae_turn (hco (substitution hI f)),
    ae_turn (ae_turn (hco f)), ae_mem_interior {0}] with x h₁ h₂ h₃ hs
  rw [h₁, h₂, h₃]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [cornerMap_cornerMap (mem_interior_strip_iff.1 hs),
    cornerMap_cornerInv (mem_interior_strip_iff.1 hs), ContinuousLinearEquiv.apply_symm_apply]

/-- The change of the targets under the turn, with bounds for it and its inverse that depend only
on the bound of the field. -/
theorem exists_turnTarget_bounds (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      AEStronglyMeasurable A (puncturedMeasure ({0} : Finset ℝ)) →
      (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖A x‖ ≤ K) →
      (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ w, A x (A x w) = -w) →
      ∃ Q : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
        (∀ f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
          (Q f : ℝ × ℝ → Fin d → ℂ) =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x =>
            cornerFactor (A (holoMap (cornerMap 0) x)) (turnFactor x)
              (f (holoMap (cornerMap 0) x))) ∧
        (∀ f, ‖Q f‖ ≤ C * ‖f‖) ∧ ∀ f, ‖Q.symm f‖ ≤ C * ‖f‖ := by
  obtain ⟨I, hI, hI3⟩ := exists_turnValue (d := d) (p := p)
  set B := 2 * (1 + |K|) with hBdef
  refine ⟨max 1 (max (B * ‖I‖) (‖I‖ * ‖I‖ * B)), le_max_left _ _, fun A hAm hbd hsq => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_turnTarget (p := p) hAm hbd hsq
  have hfac : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ w : Fin d → ℂ,
      ‖cornerFactor (A (holoMap (cornerMap 0) x)) (turnFactor x) w‖ ≤ B * ‖w‖ ∧
        ‖w‖ ≤ B * ‖cornerFactor (A (holoMap (cornerMap 0) x)) (turnFactor x) w‖ := by
    filter_upwards [ae_turn hbd, ae_turn hsq, ae_mem_interior {0}] with x hx hq hs w
    obtain ⟨h2, h3⟩ := norm_turnFactor_le hs
    have hκ : ∀ κ : ℂ, ‖κ‖ ≤ 2 → ∀ u, ‖cornerFactor (A (holoMap (cornerMap 0) x)) κ u‖ ≤
        B * ‖u‖ := fun κ hκ u =>
      (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
        ((norm_cornerFactor_le _ _).trans (mul_le_mul hκ
          (add_le_add le_rfl (hx.trans (le_abs_self K))) (by positivity) zero_le_two))
        (norm_nonneg u))
    refine ⟨hκ _ h2 w, ?_⟩
    have hne : turnFactor x ≠ 0 := fun e => by
      rw [e, norm_zero] at h3
      norm_num at h3
    have h := hκ (turnFactor x)⁻¹
      (by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (by norm_num at h3 ⊢; linarith))
      (cornerFactor (A (holoMap (cornerMap 0) x)) (turnFactor x) w)
    rw [cornerFactor_cornerFactor hq, inv_mul_cancel₀ hne] at h
    simpa [cornerFactor_apply] using h
  have hB : 0 ≤ B := by positivity
  have hle : ∀ f, ‖Q f‖ ≤ B * ‖I‖ * ‖f‖ := fun f => by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := I f) (c := B) ?_).trans ?_
    · filter_upwards [hQ f, hI f, hfac] with x h₁ h₂ h₃
      rw [h₁, h₂]
      exact (h₃ _).1
    · exact (mul_le_mul_of_nonneg_left (I.le_opNorm f) hB).trans_eq (mul_assoc B ‖I‖ ‖f‖).symm
  have hge : ∀ f, ‖f‖ ≤ ‖I‖ * ‖I‖ * B * ‖Q f‖ := fun f => by
    have h1 : ‖I f‖ ≤ B * ‖Q f‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [hQ f, hI f, hfac] with x h₁ h₂ h₃
      rw [h₁, h₂]
      exact (h₃ _).2)
    calc ‖f‖ = ‖I (I (I f))‖ := by rw [hI3]
      _ ≤ ‖I‖ * (‖I‖ * ‖I f‖) := (I.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (I.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖I‖ * (‖I‖ * (B * ‖Q f‖)) := by gcongr
      _ = ‖I‖ * ‖I‖ * B * ‖Q f‖ := by ring
  refine ⟨Q, hQ, fun f => (hle f).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)), fun f => ?_⟩
  have h := hge (Q.symm f)
  rw [Q.apply_symm_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (norm_nonneg _))

/-- The representative of a section read back through the turn. -/
theorem rep_symm_turnSections (w : PuncturedSections d isSpaced_singleton p) :
    EqOn (rep w) (fun x => rep (turnSections.symm w) (holoMap (cornerMap 0) x))
      (puncturedStrip {0}) := by
  have h := rep_turnSections (turnSections.symm w)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

variable {J : GLUB.Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
    (PuncturedSections d isSpaced_singleton p)}

/-- The arithmetic of the smallness. -/
theorem mul_le_half {L a M n : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hMn : 0 ≤ M * n)
    (h : 2 * (a + 1) * (L + 1) * M * n ≤ 1) : L * n * (a * M) ≤ 1 / 2 := by
  nlinarith [mul_nonneg hMn (add_nonneg ha hL), hMn]

/-- The arithmetic of the bound. -/
theorem mul_bound_le {L a M : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hM : 0 ≤ M) :
    2 * (a * M) ≤ 2 * (a + 1) * (L + 1) * M := by
  nlinarith [mul_nonneg hM (add_nonneg (mul_nonneg ha hL) hL)]

/-- A completed map near one with a bounded inverse that is read through isomorphisms of the
source and the target has a bounded inverse. -/
theorem exists_equiv_conj_of_near {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] {D D' : W →L[ℝ] Y} {f : W →L[ℝ] K}
    (E : W ≃L[ℝ] Y × K) (hE : ∀ w, E w = (D w, f w)) (U : W ≃L[ℝ] W) (Q : Y ≃L[ℝ] Y)
    {M u q ε : ℝ} (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M) (hq : 1 ≤ q)
    (hU : ‖(U : W →L[ℝ] W)‖ ≤ u) (hQ : ∀ y, ‖Q.symm y‖ ≤ q * ‖y‖) (hε : 0 ≤ ε)
    (hD : ∀ w, ‖D' w - Q (D (U.symm w))‖ ≤ ε * ‖w‖) (hsmall : ε * (u * q * M) ≤ 1 / 2) :
    ∃ E' : W ≃L[ℝ] Y × K, (∀ w, E' w = (D' w, f (U.symm w))) ∧
      ‖(E'.symm : Y × K →L[ℝ] W)‖ ≤ 2 * (u * q * M) := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hU
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  let A : W ≃L[ℝ] Y × K := U.symm.trans (E.trans (Q.prodCongr (ContinuousLinearEquiv.refl ℝ K)))
  have hA : ‖(A.symm : Y × K →L[ℝ] W)‖ ≤ u * q * M := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hu (by linarith)) hM0) fun z => ?_
    have hz : ‖(Q.symm z.1, z.2)‖ ≤ q * ‖z‖ := max_le
      ((hQ z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by linarith)))
      ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) hq))
    calc ‖A.symm z‖ ≤ u * (M * ‖(Q.symm z.1, z.2)‖) :=
          ((U : W →L[ℝ] W).le_of_opNorm_le hU _).trans (mul_le_mul_of_nonneg_left
            ((E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM _) hu)
      _ ≤ u * (M * (q * ‖z‖)) := by gcongr
      _ = u * q * M * ‖z‖ := by ring
  let P : W →L[ℝ] Y × K :=
    (D' - (Q : Y →L[ℝ] Y).comp (D.comp (U.symm : W →L[ℝ] W))).prod 0
  have hP : ‖P‖ ≤ ε := ContinuousLinearMap.opNorm_le_bound _ hε fun w => by
    simpa [P, Prod.norm_def] using hD w
  obtain ⟨E', hE', hn⟩ := exists_equiv_of_norm_mul_le A P
    ((mul_le_mul hP hA (norm_nonneg _) hε).trans hsmall)
  refine ⟨E', fun w => ?_, hn.trans (mul_le_mul_of_nonneg_left hA zero_le_two)⟩
  rw [hE', show A w = (Q (E (U.symm w)).1, (E (U.symm w)).2) from rfl, hE]
  simp [P]

/-- At the turned section the linearisation of turned coefficients differs from the changed one by
a multiple of the size of the equation. -/
theorem exists_norm_deriv_turn_sub_le (B S : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c c' : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
      c.bound ≤ B → ∀ h : IsTurnedCoeff c c',
      ∀ hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
        ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
          J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
            (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
          J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
            (puncturedMeasure ({0} : Finset ℝ))) x).2.2,
      J.supConst ≤ S →
      ∀ (ξ : PuncturedSections d isSpaced_singleton p) (hξ : c.InBall J ξ)
        (Q : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))),
      (∀ f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
        (Q f : ℝ × ℝ → Fin d → ℂ) =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x =>
          cornerFactor (c.a (holoMap (cornerMap 0) x) (J.val ξ (holoMap (cornerMap 0) x)))
            (turnFactor x) (f (holoMap (cornerMap 0) x))) →
      ∀ w, ‖c'.deriv J (h.inBall hJ hξ) w - Q (c.deriv J hξ (turnSections.symm w))‖ ≤
        L * ‖c.op J ξ‖ * ‖w‖ := by
  obtain ⟨I, hI, -⟩ := exists_turnValue (d := d) (p := p)
  set u := ‖((turnSections (d := d) (p := p)).symm :
    PuncturedSections d isSpaced_singleton p →L[ℝ] PuncturedSections d isSpaced_singleton p)‖
    with hu
  refine ⟨2 * |B| * |S| * ‖I‖ * u, by positivity, fun c c' hB h hJ hS ξ hξ Q hQ w => ?_⟩
  obtain ⟨δ, rfl⟩ := (turnSections (d := d) (p := p)).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hδ : ‖δ‖ ≤ u * ‖turnSections δ‖ := by
    have := ((turnSections (d := d) (p := p)).symm : PuncturedSections d isSpaced_singleton p →L[ℝ]
      PuncturedSections d isSpaced_singleton p).le_opNorm (turnSections δ)
    rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hδ
    (show 0 ≤ 2 * |B| * |S| * ‖I‖ * ‖c.op J ξ‖ by positivity)).trans_eq (by ring))
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := I (c.op J ξ))
    (c := 2 * |B| * (|S| * ‖δ‖)) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (c'.deriv J (h.inBall hJ hξ) (turnSections δ))
        (Q (c.deriv J hξ δ)),
      c'.coeFn_deriv J (h.inBall hJ hξ) (turnSections δ), hQ (c.deriv J hξ δ),
      ae_turn (c.coeFn_deriv J hξ δ), hI (c.op J ξ), ae_turn (c.coeFn_op J hξ),
      h.ae_eq, ae_turn h.ae_sq, ae_turn hξ, jets_turnSections hJ ξ, jets_turnSections hJ δ,
      c'.ae_hasFDeriv_a, c'.ae_hasFDeriv_b, ae_turn c.ae_hasFDeriv_a, ae_turn c.ae_hasFDeriv_b,
      ae_turn c.ae_bound, ae_turn (J.ae_norm_val_le δ), ae_mem_interior {0}]
      with x h₀ h₁ h₂ h₃ h₄ h₅ he hq hb hj hjδ ha' hb' ha hb₀ hbd hv hs
    rw [h₀, Pi.sub_apply, h₁, h₂, h₃, h₄, h₅]
    rw [h.radius] at ha' hb'
    simp only [GLUB.Coefficients.derivFun, GLUB.Coefficients.opFun, GLUB.quasilinear, hj.1,
      hj.2.2, hjδ.1, hjδ.2.1, hjδ.2.2]
    exact norm_quasilinearDeriv_turn_sub_le c.radius_pos hb he hq (ha _ hb) (hb₀ _ hb) (ha' _ hb)
      (hb' _ hb) (norm_turnFactor_le hs).1 (((hbd _ hb).2.1.trans hB).trans (le_abs_self B))
      _ _ _ _ _ (hv.trans (mul_le_mul_of_nonneg_right (hS.trans (le_abs_self S)) (norm_nonneg δ)))
  · refine (mul_le_mul_of_nonneg_left (I.le_opNorm _) (by positivity)).trans_eq ?_
    ring

/-- **The turned inverse.**  Where the equation is small against the bound of the inverse, the
linearisation of the turned coefficients at the turned section, completed by the functional read
through the turn, has an inverse bounded by a multiple of that bound. -/
theorem exists_turned_inverse (hp : 2 < p) (hp' : p ≠ ⊤) (B S : ℝ) :
    ∃ C > 0, ∀ c c' : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
      c.bound ≤ B → ∀ h : IsTurnedCoeff c c',
      ∀ hJ : ∀ ξ : PuncturedSections d isSpaced_singleton p,
        ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ x = rep ξ x ∧
          J.ds ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
            (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
          J.dt ξ x = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
            (puncturedMeasure ({0} : Finset ℝ))) x).2.2,
      J.supConst ≤ S →
      ∀ (ξ : PuncturedSections d isSpaced_singleton p) (hξ : c.InBall J ξ) {K : Type*}
        [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
        (f : PuncturedSections d isSpaced_singleton p →L[ℝ] K)
        (E : PuncturedSections d isSpaced_singleton p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × K),
      (∀ w, E w = (c.deriv J hξ w, f w)) → ∀ M,
      ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × K →L[ℝ]
        PuncturedSections d isSpaced_singleton p)‖ ≤ M →
      C * M * ‖c.op J ξ‖ ≤ 1 →
      ∃ E' : PuncturedSections d isSpaced_singleton p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × K,
        (∀ w, E' w = (c'.deriv J (h.inBall hJ hξ) w, f (turnSections.symm w))) ∧
        ‖(E'.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × K →L[ℝ]
          PuncturedSections d isSpaced_singleton p)‖ ≤ C * M := by
  obtain ⟨q, hq, hQex⟩ := exists_turnTarget_bounds (d := d) (p := p) |B|
  obtain ⟨L, hL, hdiff⟩ := exists_norm_deriv_turn_sub_le (J := J) B S
  set u := ‖(turnSections (d := d) (p := p) : PuncturedSections d isSpaced_singleton p →L[ℝ]
    PuncturedSections d isSpaced_singleton p)‖
  refine ⟨2 * (u * q + 1) * (L + 1), by positivity, ?_⟩
  intro c c' hB h hJ hS ξ hξ K _ _ _ f E hE M hM hsmall
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hM
  have := completeSpace_puncturedSections (d := d) (hC := isSpaced_singleton) hp hp'
  have hsq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ w, c.a x (J.val ξ x) (c.a x (J.val ξ x) w) = -w := by
    filter_upwards [h.ae_sq, hξ] with x hx hb using hx _ hb
  obtain ⟨Q, hQ, -, hQs⟩ := hQex _
    (c.aestronglyMeasurable_comp _ (Lp.aestronglyMeasurable _) hξ).1
    (by filter_upwards [c.ae_bound, hξ] with x hx hb
        using ((hx _ hb).1.trans hB).trans (le_abs_self B)) hsq
  have hu : 0 ≤ u * q := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by linarith)
  have hclose := hdiff c c' hB h hJ hS ξ hξ Q hQ
  obtain ⟨E', hE', hn⟩ := exists_equiv_conj_of_near (D := c.deriv J hξ)
    (D' := c'.deriv J (h.inBall hJ hξ)) (f := f) (M := M) (u := u) (q := q)
    (ε := L * ‖c.op J ξ‖) E hE turnSections Q hM hq le_rfl hQs
    (mul_nonneg hL (norm_nonneg (c.op J ξ))) hclose
    (mul_le_half hL hu (mul_nonneg hM0 (norm_nonneg _)) hsmall)
  exact ⟨E', hE', hn.trans (mul_bound_le hL hu hM0)⟩

end FarFloer.Signs
