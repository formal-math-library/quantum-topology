/-
Representatives in complex frames over discs with constant boundary.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalZero
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Transport

/-!
# Representatives in complex frames

A map of the strip with a field of complex frames and a potential is a representative whose
operator, for the complex structure, is the normal form of the potential.  Along a map that is
constant outside a small square there is such a field that, outside a disc, is the standard one
turned in the first coordinate by some number of turns.

## Main definitions

* `FloerAnalysis.Orientation.firstScale`: the diagonal map that differs from one in the first
  coordinate.
* `FloerAnalysis.Orientation.frameRep`: the representative.

## Main results

* `FloerAnalysis.Orientation.operator_frameRep`, `FloerAnalysis.Orientation.isOver_frameRep`.
* `FloerAnalysis.Orientation.exists_boxFrame`: the field of frames.
* `FloerAnalysis.Orientation.isInsertion_zeroFactor`: the factor inserts its zeros.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section FirstScale

variable [NeZero d]

/-- The value of an entry, with the index read as a number. -/
theorem firstEntry_apply_val (z : ℂ) (v : Fin d → ℂ) (k : Fin d) :
    firstEntry d z v k = if (k : ℕ) = 0 then z * v k else 0 := by
  simp only [firstEntry_apply, Fin.val_eq_zero_iff]
  split_ifs with h <;> simp [h]

/-- The multiplication of the first coordinate by `z`. -/
def firstScale (d : ℕ) [NeZero d] (z : ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  1 + firstEntry d (z - 1)

theorem firstScale_apply (z : ℂ) (v : Fin d → ℂ) (k : Fin d) :
    firstScale d z v k = if (k : ℕ) = 0 then z * v k else v k := by
  simp [firstScale, firstEntry_apply_val]
  split_ifs <;> ring

theorem firstScale_one : firstScale d 1 = 1 := by simp [firstScale]

theorem firstScale_mul (z w : ℂ) : firstScale d z * firstScale d w = firstScale d (z * w) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show firstScale d z (firstScale d w v) k = _
  simp only [firstScale_apply]
  split_ifs <;> ring

theorem isUnit_firstScale {z : ℂ} (hz : z ≠ 0) : IsUnit (firstScale d z) :=
  ⟨⟨firstScale d z, firstScale d z⁻¹, by rw [firstScale_mul, mul_inv_cancel₀ hz, firstScale_one],
    by rw [firstScale_mul, inv_mul_cancel₀ hz, firstScale_one]⟩, rfl⟩

theorem commute_firstScale_mulI (z : ℂ) : Commute (firstScale d z) (Gauge.mulI d) :=
  (Commute.one_left _).add_left (commute_firstEntry_mulI _)

theorem commute_firstScale_endRotation (z : ℂ) (φ : Fin d → ℝ) (s : ℝ) :
    Commute (firstScale d z) (TR.endRotation φ s) :=
  ContinuousLinearMap.ext fun v => funext fun k => by
    show firstScale d z (TR.endRotation φ s v) k = TR.endRotation φ s (firstScale d z v) k
    simp only [firstScale_apply, TR.endRotation_apply]
    split_ifs <;> ring

/-- A turn of the first coordinate. -/
theorem endRotation_shiftEnd_zero (k : ℤ) (s : ℝ) :
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s =
      firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * s)) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  rw [TR.endRotation_apply, firstScale_apply]
  beta_reduce
  rw [shiftEnd_zero_apply]
  split
  · push_cast
    ring_nf
  · simp

omit [NeZero d] in
theorem endRotation_smul (c s : ℝ) (φ : Fin d → ℝ) :
    TR.endRotation (c • φ) s = TR.endRotation φ (c * s) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp only [TR.endRotation_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring_nf

/-- The frame rotated with the shifted angles. -/
theorem endRotation_mul_firstScale (k : ℤ) (a : Fin d → ℝ) (s : ℝ) :
    TR.endRotation a s * firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * s)) =
      TR.endRotation (shiftEnd k a) s := by
  rw [← endRotation_shiftEnd_zero, ← endRotation_add, ← shiftEnd_eq_add]

theorem contDiff_firstScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun e => firstScale d (f e) :=
  contDiff_const.add ((firstEntry d).contDiff.comp (hf.sub contDiff_const))

end FirstScale

/-! ### Representatives -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative with the map `w`, the complex frames `Ψ` and the potential `S`. -/
def frameRep (w : ℝ × ℝ → X) (Ψ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (w, Ψ, fun q => Ring.inverse (Ψ q), S)

variable {w : ℝ × ℝ → X} {Ψ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
theorem frame_comp_coframe_frameRep (hu : ∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d))
    (q : ℝ × ℝ) :
    ((frameRep w Ψ S).frame q).comp ((frameRep w Ψ S).coframe q) = ContinuousLinearMap.id ℝ _ ∧
      ((frameRep w Ψ S).coframe q).comp ((frameRep w Ψ S).frame q) =
        ContinuousLinearMap.id ℝ _ :=
  ⟨Ring.mul_inverse_cancel _ (hu q).1, Ring.inverse_mul_cancel _ (hu q).1⟩

/-- For the complex structure its operator is the normal form of the potential. -/
theorem operator_frameRep (hu : ∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ (s : ℝ) (y : X) (v : Fin d → ℂ), (show Fin d → ℂ from J s y v) = Complex.I • v) :
    (frameRep w Ψ S).operator J = modelOperator S := by
  funext ξ q
  simp only [StripRep.operator, modelOperator, fieldOperator]
  split_ifs with hq
  · refine congrArg (fun e => fderivWithin ℝ ξ HeegaardFloer.strip q (1, 0) + e +
      S q (ξ q)) ?_
    show Ring.inverse (Ψ q) (show Fin d → ℂ from J q.1 (w q) (Ψ q _)) = Gauge.mulI d _
    rw [hJ, ← commute_mulI_iff.1 (hu q).2]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu q).1) _
  · rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Its frame is smooth. -/
theorem contMDiff_frameRep (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ w)
    (hs : ∀ q z, w q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      ContDiffAt ℝ ∞ (fun q' => chartDeriv z (w q') * Ψ q') q) :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
        (⟨(frameRep w Ψ S).map a.1, (frameRep w Ψ S).frame a.1 a.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) := by
  intro a
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (w a.1)
  rw [Bundle.contMDiffAt_totalSpace]
  have hw' : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a' : (ℝ × ℝ) × (Fin d → ℂ) => w a'.1) a :=
    (hw a.1).comp a contDiffAt_fst.contMDiffAt
  refine ⟨hw', contMDiffAt_iff_contDiffAt.2 ?_⟩
  refine (((hs a.1 (w a.1) hz).comp a contDiffAt_fst).clm_apply
    contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [hw'.continuousAt.eventually_mem ((isOpen_extChartAt_source _).mem_nhds hz)]
    with a' ha'
  exact trivializationAt_snd_eq ha' _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An end at which the map is the point and the frame is a rotated one. -/
theorem hasEnd_frameRep {x : X} {σ : ℤˣ} {R : ℝ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsUnit B) {a : Fin d → ℝ}
    (hA : (chartDeriv x x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1)
    (hw : ∀ q ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      w q = x ∧ Ψ q = B * TR.endRotation a q.1)
    (hS : EndLimit S (fun _ => diagI a) σ) : (frameRep w Ψ S).HasEnd x σ := by
  have hl : ContDiff ℝ ∞ fun s => B * TR.endRotation a s :=
    contDiff_const.clm_comp (TR.contDiff_endRotation a)
  refine hasEnd_of_endLimits (R := R) (l := fun s => B * TR.endRotation a s)
    (fun p hp hR => by
      show w p ∈ _
      rw [(hw p hp hR).1]
      exact mem_extChartAt_source x)
    (fun s _ => hB.mul (isUnit_endRotation a s))
    ((EndLimit.const _ σ).congr (T₀ := R) fun p hp hR => by
      show extChartAt _ x (w p) = _
      rw [(hw p hp hR).1])
    ((EndLimit.of_fst hl.contDiffOn σ).congr (T₀ := R) fun p hp hR => by
      show (chartDeriv x (w p)).comp (Ψ p) = _
      rw [(hw p hp hR).1, hA, (hw p hp hR).2]
      rfl)
    (hS.congr_limit fun s hs => ?_)
  have hd : HasDerivAt (fun s => B * TR.endRotation a s) (B * (TR.endRotation a s * diagI a)) s :=
    (TR.hasDerivAt_endRotation a s).const_mul B
  show Ring.inverse (B * TR.endRotation a s) * derivWithin _ _ s = _
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), ← mul_assoc B,
    ← mul_assoc, Ring.inverse_mul_cancel _ (hB.mul (isUnit_endRotation a s)), one_mul]

/-- The representative lies over the class of its disc. -/
theorem isOver_frameRep {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    (hu : ∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d))
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ w)
    (hs : ∀ q z, w q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      ContDiffAt ℝ ∞ (fun q' => chartDeriv z (w q') * Ψ q') q)
    (hS : ContDiffOn ℝ ∞ S HeegaardFloer.strip)
    (hdisc : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ q ∈ HeegaardFloer.strip, w q = diskExtension u (HeegaardFloer.stripPoint q))
    (hedge : ∀ t : ℝ, Ψ (1, t) '' realVectors d = tangentVectors Tα (w (1, t)) ∧
      Ψ (0, t) '' realVectors d = tangentVectors Tβ (w (0, t)))
    (hx : (frameRep w Ψ S).HasEnd x (-1)) (hy : (frameRep w Ψ S).HasEnd y 1) :
    (frameRep w Ψ S).IsOver φ :=
  ⟨hdisc, fun q _ => frame_comp_coframe_frameRep hu q, (contMDiff_frameRep hw hs).contMDiffOn,
    hS, hedge, hx, hy⟩

variable [NeZero d] [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The frames along a boxed map.**  Outside a disc they are the frames rotated from `B` by the
angles `a`, turned `k` times in the first coordinate. -/
theorem exists_boxFrame {v : ℝ × ℝ → X} {x : X}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v)
    (hx : ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B ∧ Commute B (Gauge.mulI d))
    (a : Fin d → ℝ) :
    ∃ (k : ℤ) (Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d)) ∧
      (∀ q z, v (scaled q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffAt ℝ ∞ (fun q' => chartDeriv z (v (scaled q')) * Ψ q') q) ∧
      ∀ q : ℝ × ℝ, 1 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -1 ∨ 3 ≤ (scaled q).2 →
        Ψ q = B * TR.endRotation a q.1 *
          firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * turnAngle q)) := by
  obtain ⟨Φ, hΦu, hΦs, hΦ1, hΦtop⟩ := exists_planeTransport hv hx
  have hline : ContDiff ℝ ∞ fun t : ℝ => Φ (t, 2) := contDiff_iff_contDiffAt.2 fun t => by
    have hvt : ∀ t : ℝ, v (t, 2) = x := fun t => hx _ (Or.inr (by norm_num))
    have h := (hΦs (t, 2) x (by rw [hvt]; exact mem_extChartAt_source x)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
    simpa [Function.comp_def, hvt, chartDeriv_self] using h
  set L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t => Ring.inverse B * Ring.inverse (Φ (t, 2)) * B
  have hLs : ContDiff ℝ ∞ L := by
    refine (contDiff_const.clm_comp (contDiff_iff_contDiffAt.2 fun t => ?_)).clm_comp contDiff_const
    obtain ⟨u, hu⟩ := (hΦu (t, 2)).1
    exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (Φ (t, 2))).comp t
      hline.contDiffAt
  obtain ⟨m, P, hPs, hPu, hP0, hP1, hPout⟩ := exists_loop_homotopy (T := 1) hLs
    (fun t => (hB.1.ringInverse.mul (hΦu _).1.ringInverse).mul hB.1)
    (fun t => ((commute_inverse hB.2 hB.1).mul_left
      (commute_inverse (hΦu _).2 (hΦu _).1)).mul_left hB.2)
    (fun t ht => by
      show Ring.inverse B * Ring.inverse (Φ (t, 2)) * B = 1
      rw [hΦ1 (t, 2) (Or.inl ht), Ring.inverse_one, mul_one, Ring.inverse_mul_cancel _ hB.1])
    contDiff_phaseStep (fun t ht => blend_of_le ht) (fun t ht => blend_of_ge ht)
  set k : ℤ := -m
  have hk : ∀ s : ℝ, firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * s)) =
      TR.endRotation (shiftEnd (-m) (0 : Fin d → ℝ)) s := fun s =>
    (endRotation_shiftEnd_zero k s).symm
  set ζ : ℝ → ℝ := fun b => Real.smoothTransition (b - 2)
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp (2 * Real.pi * Complex.I * k *
    (phaseShare q.2 * (q.1 - phaseStep (scaled q).1) : ℝ))
  set Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    Φ (scaled q) * (B * P (ζ (scaled q).2, (scaled q).1) * TR.endRotation a q.1 *
      firstScale d (E q)) with hΨ
  refine ⟨k, Ψ, fun q => ⟨(hΦu _).1.mul (((hB.1.mul (hPu _).1).mul
    (isUnit_endRotation _ _)).mul (isUnit_firstScale (Complex.exp_ne_zero _))),
    (hΦu _).2.mul_left (((hB.2.mul_left (hPu _).2).mul_left (commute_endRotation _ _)).mul_left
      (commute_firstScale_mulI _))⟩, fun q z hz => ?_, fun q hq => ?_⟩
  · have hrest : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        B * P (ζ (scaled q).2, (scaled q).1) * TR.endRotation a q.1 * firstScale d (E q) := by
      refine ((contDiff_const.clm_comp (hPs.comp (((Real.smoothTransition.contDiff.comp
        ((contDiff_snd.comp contDiff_scaled).sub contDiff_const))).prodMk
          (contDiff_fst.comp contDiff_scaled)))).clm_comp
        ((TR.contDiff_endRotation a).comp contDiff_fst)).clm_comp (contDiff_firstScale ?_)
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
          (contDiff_fst.sub (contDiff_phaseStep.comp (contDiff_fst.comp contDiff_scaled)))))).cexp
    simpa only [hΨ, Function.comp_apply, mul_assoc] using
      ((hΦs (scaled q) z hz).comp q contDiff_scaled.contDiffAt).mul hrest.contDiffAt
  · set σ := phaseStep (scaled q).1
    have key : Φ (scaled q) * (B * P (ζ (scaled q).2, (scaled q).1)) = B *
        firstScale d (Complex.exp (2 * Real.pi * Complex.I * k *
          ((if 0 < q.2 then σ else 0 : ℝ) : ℂ))) := by
      rcases hq with h | h | h
      · rw [hΦ1 _ (Or.inl h), hPout _ _ h, one_mul, mul_one]
        have : Complex.exp (2 * Real.pi * Complex.I * k * ((if 0 < q.2 then σ else 0 : ℝ) : ℂ)) =
            1 := by
          refine Complex.exp_eq_one_iff.2 ?_
          split_ifs
          · rcases phaseStep_eq_zero_or_one h with e | e
            · exact ⟨0, by simp [σ, e]⟩
            · exact ⟨k, by simp [σ, e]; ring⟩
          · exact ⟨0, by simp⟩
        rw [this, firstScale_one, mul_one]
      · rw [hΦ1 _ (Or.inr h), show ζ (scaled q).2 = 0 from
          Real.smoothTransition.zero_of_nonpos (by linarith), hP0,
          if_neg (by simp [scaled] at h; linarith)]
        simp [firstScale_one]
      · have htop : Φ (scaled q) = Φ ((scaled q).1, 2) :=
          hΦtop (scaled q).1 (scaled q).2 (by linarith)
        rw [htop, show ζ (scaled q).2 = 1 from
          Real.smoothTransition.one_of_one_le (show 1 ≤ (scaled q).2 - 2 by linarith), hP1,
          endRotation_smul, mul_one,
          if_pos (by simp [scaled] at h; linarith), hk]
        show Φ ((scaled q).1, 2) * (B * (Ring.inverse B * Ring.inverse (Φ ((scaled q).1, 2)) * B *
          _)) = _
        simp only [← mul_assoc]
        rw [mul_assoc (Φ _) B, Ring.mul_inverse_cancel _ hB.1, mul_one,
          Ring.mul_inverse_cancel _ (hΦu _).1, one_mul]
    show Φ (scaled q) * (B * P _ * _ * _) = _
    rw [mul_assoc (B * P _), ← mul_assoc (Φ _), key,
      mul_assoc B (TR.endRotation a q.1), mul_assoc B,
      ← mul_assoc (firstScale d _) (TR.endRotation a q.1),
      (commute_firstScale_endRotation _ a q.1).eq, mul_assoc (TR.endRotation a q.1),
      firstScale_mul, ← Complex.exp_add, turnAngle]
    congr 4
    push_cast
    ring

/-! ### The insertion -/

/-- `∂̄` of a scaled first coordinate. -/
theorem dbarField_firstScale {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    dbarField (fun x => firstScale d (g x)) q = firstEntry d (dbar g q) := by
  have h : HasFDerivAt (fun x => firstScale d (g x)) ((firstEntry d).comp (fderiv ℝ g q)) q := by
    have := (((firstEntry d).hasFDerivAt).comp q
      (((hg.differentiable (by simp)) q).hasFDerivAt.sub_const 1)).const_add
        (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    exact this
  simp only [dbarField, h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip q hq), dbar,
    ContinuousLinearMap.coe_comp, Function.comp_apply, map_add]
  congr 1
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show (Gauge.mulI d (firstEntry d _ v)) k = _
  simp only [Gauge.mulI_apply, Pi.smul_apply, smul_eq_mul, firstEntry_apply_val]
  split_ifs <;> ring

/-- The potential of the factor at its ends. -/
theorem endLimit_logDbar (n : ℕ) (σ : ℤˣ) :
    EndLimit (fun q => firstEntry d (logDbar (zeroFactor n) q))
      (fun _ => if σ = 1 then diagI (shiftEnd (-(n : ℤ)) (0 : Fin d → ℝ)) else 0) σ := by
  refine ((EndLimit.const _ σ)).congr (T₀ := 3) fun q _ hq => ?_
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp at hq
    have hev : zeroFactor n =ᶠ[𝓝 q]
        fun x => Complex.exp (-(2 * Real.pi * Complex.I) * n * (x.1 : ℂ)) := by
      filter_upwards [continuous_snd.continuousAt.eventually_const_lt
        (show (2 : ℝ) < q.2 by linarith)] with x hx
      rw [zeroFactor_of_outside (Or.inr (Or.inr (by simp [scaled]; linarith))), turnAngle,
        phaseShare, Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith)]
      congr 1
      push_cast
      ring
    have hd := ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      (x := q)).const_mul (-(2 * (Real.pi : ℂ) * Complex.I) * n) |>.cexp
    have hd' : HasFDerivAt (fun x : ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I) * n * (x.1 : ℂ))) _ q := hd
    have hval : logDbar (zeroFactor n) q = -(2 * Real.pi * Complex.I) * n := by
      rw [logDbar, if_neg (by rw [hev.eq_of_nhds]; exact Complex.exp_ne_zero _), dbar,
        hev.fderiv_eq (𝕜 := ℝ), hd'.fderiv, hev.eq_of_nhds,
        div_eq_iff (Complex.exp_ne_zero _)]
      simp
      ring
    rw [if_pos rfl, hval]
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    rw [firstEntry_apply_val, diagI, CR.diagTerm_apply]
    beta_reduce
    rw [shiftEnd_zero_apply]
    split_ifs <;> push_cast <;> ring
  · simp at hq
    have hev : zeroFactor n =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const
        (show q.2 < -1 by linarith)] with x hx
      rw [zeroFactor_of_outside (Or.inr (Or.inl (by simp [scaled]; linarith))), turnAngle,
        phaseShare, Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
      simp
    have hval : logDbar (zeroFactor n) q = 0 := by
      simp [logDbar, dbar, hev.fderiv_eq (𝕜 := ℝ)]
    rw [hval, map_zero, if_neg (by decide)]

theorem contDiff_logDbar_zeroFactor (n : ℕ) : ContDiff ℝ ∞ (logDbar (zeroFactor n)) :=
  contDiff_logDbar (contDiff_zeroFactor n) fun q hq => by
    obtain ⟨k, rfl⟩ := zeroFactor_eq_zero_iff.1 hq
    exact dbar_zeroFactor_eventually n k

/-- Static potentials moved by multiples of the quotient are potentials. -/
theorem isPotential_logDbar (n : ℕ) (a : Fin d → ℝ) (c : ℤ) :
    IsPotential a (shiftEnd (-(c * n)) a)
      (fun q => diagI a + (c : ℝ) • firstEntry d (logDbar (zeroFactor n) q)) := by
  have h : ∀ σ : ℤˣ, EndLimit
      (fun q => diagI a + (c : ℝ) • firstEntry d (logDbar (zeroFactor n) q))
      (fun _ => diagI a + (c : ℝ) •
        if σ = 1 then diagI (shiftEnd (-(n : ℤ)) (0 : Fin d → ℝ)) else 0) σ := fun σ =>
    (endLimit_logDbar n σ).comp_contDiff (contDiff_const.add (contDiff_const_smul (c : ℝ)))
  refine isPotential_of_endLimits ((contDiff_const.add ((contDiff_const_smul (c : ℝ)).comp
    ((firstEntry d).contDiff.comp (contDiff_logDbar_zeroFactor n)))).contDiffOn) ?_ ?_
  · exact (h (-1)).congr_limit fun s _ => by simp
  · refine (h 1).congr_limit fun s _ => ?_
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    simp only [if_pos, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, diagI, CR.diagTerm_apply,
      shiftEnd, Complex.real_smul, Pi.zero_apply]
    split_ifs <;> push_cast <;> ring

/-- **The factor inserts its zeros.** -/
theorem isInsertion_zeroFactor (n : ℕ) (a : Fin d → ℝ) (c : ℤ) :
    IsInsertion a (shiftEnd (-(c * n)) a)
      (fun q => diagI a + (c : ℝ) • firstEntry d (logDbar (zeroFactor n) q))
      (fun q => diagI a + ((c - 1 : ℤ) : ℝ) • firstEntry d (logDbar (zeroFactor n) q))
      (fun q => firstScale d (zeroFactor n q)) (zeroPoint n)
      (fun _ => ContinuousLinearMap.proj (0 : Fin d)) := by
  have hg := contDiff_zeroFactor n
  have hM : ContDiff ℝ ∞ fun q => firstScale d (zeroFactor n q) := contDiff_firstScale hg
  have hmid : ∀ k, zeroPoint n k ∈ HeegaardFloer.strip := fun k =>
    ⟨Ioo_subset_Icc_self (zeroPoint_mem n k).1, mem_univ _⟩
  have hscale0 : ∀ v : Fin d → ℂ, firstScale d 0 v 0 = 0 := fun v => by
    simp [firstScale_apply]
  refine ⟨isPotential_logDbar n a c, ?_, hM.contDiffOn,
    fun q _ => commute_mulI_iff.1 (commute_firstScale_mulI _), fun t => ?_, ?_, ?_,
    zeroPoint_injective n, zeroPoint_mem n, fun q _ hq => ?_, fun k z => ?_, fun k v => ?_,
    fun k => ?_, fun k v => ?_, fun ξ hξ => ?_⟩
  · rw [show shiftEnd ((n : ℕ) : ℤ) (shiftEnd (-(c * n)) a) = shiftEnd (-((c - 1) * n)) a by
      rw [shiftEnd_shiftEnd]; ring_nf]
    exact isPotential_logDbar n a (c - 1)
  · have he : ∀ s : ℝ, s = 0 ∨ s = 1 → zeroFactor n (s, t) = 1 := fun s hs => by
      have h1 : 1 ≤ |(scaled (s, t)).1| := by rcases hs with rfl | rfl <;> norm_num [scaled]
      rw [zeroFactor_of_outside (Or.inl h1)]
      refine Complex.exp_eq_one_iff.2 ?_
      rcases hs with rfl | rfl
      · refine ⟨0, ?_⟩
        simp only [turnAngle, phaseStep, scaled,
          blend_of_le (show (16 : ℝ) * (0 - 1 / 2) ≤ -1 by norm_num)]
        simp
      · refine ⟨-(if 0 < t then (n : ℤ) else 0), ?_⟩
        simp only [turnAngle, phaseStep, scaled,
          blend_of_ge (show (1 : ℝ) ≤ 16 * (1 - 1 / 2) by norm_num)]
        split_ifs <;> push_cast <;> ring
    exact ⟨by rw [he 0 (Or.inl rfl), firstScale_one]; rfl,
      by rw [he 1 (Or.inr rfl), firstScale_one]; rfl⟩
  · refine ((EndLimit.const _ (-1 : ℤˣ)).congr (T₀ := 3) fun q _ hq => ?_).convergesAtEnd
    simp at hq
    rw [zeroFactor_of_outside (Or.inr (Or.inl (by simp [scaled]; linarith))), turnAngle,
      phaseShare, Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
    simp [firstScale_one, ← ContinuousLinearMap.one_def]
  · refine ((EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn 1).congr (T₀ := 3)
      fun q _ hq => ?_).convergesAtEnd
    simp at hq
    rw [endRotation_shiftEnd_zero,
      zeroFactor_of_outside (Or.inr (Or.inr (by simp [scaled]; linarith))), turnAngle,
      phaseShare, Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith)]
    congr 2
    push_cast
    ring
  · exact ContinuousLinearMap.isUnit_iff_bijective.1
      (isUnit_firstScale fun h => hq (zeroFactor_eq_zero_iff.1 h))
  · exact ⟨fun _ => z, rfl⟩
  · rw [(zeroFactor_eq_zero_iff).2 ⟨k, rfl⟩]
    refine ⟨fun (h : v 0 = 0) => ⟨v, funext fun i => ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [firstScale_apply]
      split_ifs with hi
      · rw [show i = 0 from Fin.ext hi, h, mul_zero]
      · rfl
    · show v 0 = 0
      rw [← hu, hscale0]
  · refine ⟨Pi.single 0 1, ?_⟩
    obtain ⟨h1, h2⟩ := fderiv_zeroFactor n k
    have hd : ∀ u : ℝ × ℝ, fderivWithin ℝ (fun q => firstScale d (zeroFactor n q))
        HeegaardFloer.strip (zeroPoint n k) u =
          firstEntry d (fderiv ℝ (zeroFactor n) (zeroPoint n k) u) := fun u => by
      have h : HasFDerivAt (fun q => firstScale d (zeroFactor n q))
          ((firstEntry d).comp (fderiv ℝ (zeroFactor n) (zeroPoint n k))) (zeroPoint n k) :=
        ((((firstEntry d).hasFDerivAt).comp _
          (((hg.differentiable (by simp)) _).hasFDerivAt.sub_const 1)).const_add
            (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :)
      rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip _ (hmid k))]
      rfl
    rw [hd, hd]
    refine ⟨?_, ?_, ?_⟩
    · -- the first coordinate vanishes, the others are kept
      rw [(zeroFactor_eq_zero_iff).2 ⟨k, rfl⟩]
      funext i
      rw [firstScale_apply]
      split_ifs with hi
      · simp
      · exact Pi.single_eq_of_ne (fun e => hi (by simp [e])) _
    · show firstEntry d _ (Pi.single 0 (1 : ℂ)) 0 ≠ 0
      simpa [firstEntry_apply_val] using h1
    · show firstEntry d _ (Pi.single 0 (1 : ℂ)) 0 =
        Complex.I * firstEntry d _ (Pi.single 0 (1 : ℂ)) 0
      simpa [firstEntry_apply_val] using h2
  · show Complex.I • v 0 = _
    rfl
  · refine Intertwines.operator_comp
      ⟨hM.contDiffOn, fun q _ => commute_firstScale_mulI _, fun q hq => ?_⟩
      (hξ.1.2.1.differentiableOn (by simp))
    rw [dbarField_firstScale hg hq, ← logDbar_mul (fun x hx => by
      obtain ⟨j, rfl⟩ := zeroFactor_eq_zero_iff.1 hx
      exact dbar_zeroFactor_eventually n j) q]
    refine ContinuousLinearMap.ext fun v => funext fun i => ?_
    simp only [add_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      Pi.add_apply, Pi.smul_apply, diagI, CR.diagTerm_apply, firstEntry_apply_val, firstScale_apply,
      Complex.real_smul]
    split_ifs <;> push_cast <;> ring

end FloerAnalysis.Orientation
