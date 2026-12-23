/-
The ends of insertions: rotations of the first component, and potentials after a change.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining

/-!
# The ends of insertions

An insertion of `n` zeros tends at the right end to the rotation `s ↦ e^{-2πins}` of the first
component, which commutes with `i diag b` and so turns it into `i diag (b + 2πn e₀)`.

## Main definitions

* `FloerAnalysis.Orientation.zeroRotation`: the rotation.

## Main results

* `FloerAnalysis.Orientation.isPotential_changePotential`: the ends after a change.
* `FloerAnalysis.Orientation.IsInsertion.fieldMul_mem_sections`: insertions keep decaying sections.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The rotation `s ↦ e^{-2πins}` of the first component. -/
abbrev zeroRotation (d : ℕ) (n : ℤ) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation (shiftEnd (-n) (0 : Fin d → ℝ)) s

/-- The rate of the rotation. -/
theorem shiftEnd_zero_apply (n : ℤ) (k : Fin d) :
    shiftEnd n (0 : Fin d → ℝ) k = if (k : ℕ) = 0 then 2 * Real.pi * n else 0 := by
  simp [shiftEnd]

/-- The value of the rotation. -/
theorem zeroRotation_apply (n : ℤ) (s : ℝ) (v : Fin d → ℂ) (k : Fin d) :
    zeroRotation d n s v k =
      if (k : ℕ) = 0 then Complex.exp (-2 * Real.pi * n * s * Complex.I) * v k else v k := by
  rw [TR.endRotation_apply]
  beta_reduce
  rw [shiftEnd_zero_apply]
  split
  · push_cast
    ring_nf
  · simp

/-- No zero, no rotation. -/
theorem zeroRotation_zero (s : ℝ) : zeroRotation d 0 s = 1 := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [zeroRotation_apply]

/-- Rotations compose. -/
theorem zeroRotation_mul (m n : ℤ) (s : ℝ) :
    zeroRotation d m s * zeroRotation d n s = zeroRotation d (m + n) s := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show zeroRotation d m s (zeroRotation d n s v) k = _
  simp only [zeroRotation_apply]
  split
  · rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · rfl

/-- A rotation is invertible. -/
theorem isUnit_zeroRotation (n : ℤ) (s : ℝ) : IsUnit (zeroRotation d n s) :=
  ⟨⟨zeroRotation d n s, zeroRotation d (-n) s,
    by rw [zeroRotation_mul, add_neg_cancel, zeroRotation_zero],
    by rw [zeroRotation_mul, neg_add_cancel, zeroRotation_zero]⟩, rfl⟩

/-- The inverse of a rotation. -/
theorem inverse_zeroRotation (n : ℤ) (s : ℝ) :
    Ring.inverse (zeroRotation d n s) = zeroRotation d (-n) s := by
  have h := Ring.inverse_mul_cancel _ (isUnit_zeroRotation (d := d) n s)
  calc Ring.inverse (zeroRotation d n s)
      = Ring.inverse (zeroRotation d n s) * (zeroRotation d n s * zeroRotation d (-n) s) := by
        rw [zeroRotation_mul, add_neg_cancel, zeroRotation_zero, mul_one]
    _ = zeroRotation d (-n) s := by rw [← mul_assoc, h, one_mul]

/-- On the edges a rotation is the identity. -/
theorem zeroRotation_edge (n : ℤ) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    zeroRotation d n s = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [zeroRotation_apply]
  rcases hs with rfl | rfl
  · simp
  · have : Complex.exp (-2 * Real.pi * n * ((1 : ℝ) : ℂ) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨-n, by push_cast; ring⟩
    split_ifs
    · rw [this, one_mul]; rfl
    · rfl

/-- The derivative of a rotation, in the frame it makes. -/
theorem derivWithin_zeroRotation (n : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (zeroRotation d n) (Icc 0 1) s =
      diagI (shiftEnd (-n) (0 : Fin d → ℝ)) * zeroRotation d n s := by
  refine ContinuousLinearMap.ext fun v => ?_
  set φ : Fin d → ℝ := shiftEnd (-n) 0
  have h : HasDerivAt (TR.endRotation φ) (deriv (TR.endRotation φ) s) s :=
    ((TR.contDiff_endRotation φ (n := 1)).differentiable (by simp) s).hasDerivAt
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  have h1 : HasDerivAt (fun r => TR.endRotation φ r v) (deriv (TR.endRotation φ) s v) s := by
    exact (((ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).hasFDerivAt).comp_hasDerivAt s h :)
  have h2 : HasDerivAt (fun r => TR.endRotation φ r v)
      (diagI φ (TR.endRotation φ s v)) s := by
    refine hasDerivAt_pi.2 fun k => ?_
    simp only [TR.endRotation_apply, diagI, CR.diagTerm_apply]
    have := ((((hasDerivAt_id (s : ℂ)).const_mul ((φ k : ℂ) * Complex.I)).cexp).mul_const
      (v k)).comp_ofReal
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact h1.unique h2

/-- Shifts compose. -/
theorem shiftEnd_shiftEnd (m n : ℤ) (b : Fin d → ℝ) :
    shiftEnd m (shiftEnd n b) = shiftEnd (m + n) b := by
  funext k
  simp only [shiftEnd]
  split
  · push_cast
    ring
  · rfl

/-- Shifts keep generic ends generic. -/
theorem isGeneric_shiftEnd (n : ℤ) {b : Fin d → ℝ} (hb : IsGeneric b) :
    IsGeneric (shiftEnd n b) := by
  intro k m h
  simp only [shiftEnd] at h
  split at h
  · exact hb k (m - 2 * n) (by push_cast; linarith)
  · exact hb k m h

/-- A shift by `n` adds `2n` to the sum of the levels. -/
theorem sum_floor_shiftEnd [NeZero d] (n : ℤ) (b : Fin d → ℝ) :
    ∑ k, ⌊shiftEnd n b k / Real.pi⌋ = ∑ k, ⌊b k / Real.pi⌋ + 2 * n := by
  have h : ∀ k : Fin d, ⌊shiftEnd n b k / Real.pi⌋ =
      ⌊b k / Real.pi⌋ + if k = 0 then 2 * n else 0 := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [if_pos rfl, ← Int.floor_add_intCast]
      congr 1
      simp [shiftEnd]
      field_simp
    · have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simp [h]))
      simp [shiftEnd, this, hk]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A rotation commutes with a diagonal term. -/
theorem commute_zeroRotation_diagI (n : ℤ) (s : ℝ) (e : Fin d → ℝ) :
    Commute (zeroRotation d n s) (diagI e) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show zeroRotation d n s (diagI e v) k = diagI e (zeroRotation d n s v) k
  simp only [zeroRotation_apply, diagI, CR.diagTerm_apply]
  split <;> ring

/-- Sums of diagonal terms. -/
theorem diagI_sub (a b : Fin d → ℝ) : diagI a - diagI b = diagI (a - b) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [diagI, sub_mul]

/-- A change with a rotation as limit shifts the limit of the potential. -/
theorem endLimit_changePotential {M S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {n : ℤ}
    {e : Fin d → ℝ} (hM : EndLimit M (zeroRotation d n) σ)
    (hS : EndLimit S (fun _ => diagI e) σ) :
    EndLimit (changePotential M S) (fun _ => diagI (shiftEnd n e)) σ := by
  have hd : EndLimit (dbarField M) (fun s => derivWithin (zeroRotation d n) (Icc 0 1) s) σ :=
    ((hM.fderivWithin_apply (1, 0)).add ((EndLimit.const (Gauge.mulI d) σ).mul
      (hM.fderivWithin_apply (0, 1)))).congr_limit fun s _ => by simp
  have hneg : EndLimit (fun p => -dbarField M p)
      (fun s => -derivWithin (zeroRotation d n) (Icc 0 1) s) σ :=
    hd.comp_contDiff contDiff_neg
  refine ((((hM.mul hS).add hneg).mul (hM.inverse fun s _ => isUnit_zeroRotation n s)).congr
    (T₀ := 0) fun p _ _ => by simp [changePotential, sub_eq_add_neg]).congr_limit fun s hs => ?_
  beta_reduce
  rw [derivWithin_zeroRotation n hs, inverse_zeroRotation, (commute_zeroRotation_diagI n s e).eq,
    ← sub_eq_add_neg, ← sub_mul, mul_assoc, zeroRotation_mul, add_neg_cancel, zeroRotation_zero,
    mul_one, diagI_sub]
  congr 1
  funext k
  simp only [shiftEnd, Pi.sub_apply, Pi.zero_apply]
  split <;> simp

/-- The limit of a potential at the left end. -/
theorem IsPotential.endLimit_left {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    EndLimit S (fun _ => diagI a) (-1) :=
  endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left) contDiffOn_const
    hS.left

/-- The limit of a potential at the right end. -/
theorem IsPotential.endLimit_right {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    EndLimit S (fun _ => diagI b) 1 :=
  endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left) contDiffOn_const
    hS.right

/-- Smooth potentials from limits at the two ends. -/
theorem isPotential_of_endLimits {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : ContDiffOn ℝ ∞ S strip)
    (hl : EndLimit S (fun _ => diagI a) (-1)) (hr : EndLimit S (fun _ => diagI b) 1) :
    IsPotential a b S :=
  ⟨hS, hl.convergesAtEnd, hr.convergesAtEnd⟩

/-- The potential after a change by a field that is invertible everywhere. -/
theorem isPotential_changePotential {a b : Fin d → ℝ}
    {M S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {n : ℤ} (hS : IsPotential a b S)
    (hM : ContDiffOn ℝ ∞ M strip) (hu : ∀ q ∈ strip, IsUnit (M q))
    (hl : EndLimit M (zeroRotation d 0) (-1)) (hr : EndLimit M (zeroRotation d n) 1) :
    IsPotential a (shiftEnd n b) (changePotential M S) := by
  refine isPotential_of_endLimits (fun q hq => ?_)
    ((endLimit_changePotential hl hS.endLimit_left).congr_limit fun _ _ => by
      rw [shiftEnd_zero]) (endLimit_changePotential hr hS.endLimit_right)
  obtain ⟨u, hu'⟩ := hu q hq
  have hi : ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (M x)) strip q :=
    (hu' ▸ u.contDiffAt_ringInverse).comp_contDiffWithinAt q (hM q hq)
  have hdM : ∀ v : ℝ × ℝ, ContDiffWithinAt ℝ ∞ (fun x => fderivWithin ℝ M strip x v) strip q :=
      fun v =>
    ((hM.fderivWithin uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const) q hq
  exact (((hM q hq).clm_comp (hS.contDiffOn q hq)).sub
    ((hdM _).add (contDiffWithinAt_const.clm_comp (hdM _)))).clm_comp hi

namespace IsInsertion

variable {n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- An insertion is complex linear. -/
theorem commute (h : IsInsertion a b S S' M p v) {q : ℝ × ℝ} (hq : q ∈ strip) :
    Commute (M q) (Gauge.mulI d) :=
  commute_mulI_iff.2 (h.map_smul_I q hq)

/-- The pointwise equation of an insertion. -/
theorem intertwines (h : IsInsertion a b S S' M p v) : Intertwines S S' M :=
  intertwines_of_operator_comp h.potential.contDiffOn.continuousOn
    h.potential'.contDiffOn.continuousOn h.contDiffOn (fun _ hq => h.commute hq) h.operator_comp

/-- The limit at the left end. -/
theorem endLimit_left (h : IsInsertion a b S S' M p v) : EndLimit M (zeroRotation d 0) (-1) :=
  (endLimit_of_convergesAtEnd (R := 0) (h.contDiffOn.mono inter_subset_left) contDiffOn_const
    h.left).congr_limit fun s _ => zeroRotation_zero s

/-- The limit at the right end. -/
theorem endLimit_right (h : IsInsertion a b S S' M p v) :
    EndLimit M (zeroRotation d n) 1 :=
  endLimit_of_convergesAtEnd (R := 0) (h.contDiffOn.mono inter_subset_left)
    (TR.contDiff_endRotation _).contDiffOn h.right

/-- An insertion has bounded derivatives. -/
theorem hasBoundedDeriv (h : IsInsertion a b S S' M p v) : HasBoundedDeriv M strip :=
  hasBoundedDeriv_of_endLimits h.contDiffOn h.endLimit_right h.endLimit_left

/-- An insertion keeps decaying right-hand sides. -/
theorem fieldMul_mem_targets (h : IsInsertion a b S S' M p v) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) : fieldMul M f ∈ stripTargets d :=
  clm_apply_mem_stripTargets h.hasBoundedDeriv hf

/-- An insertion keeps decaying sections. -/
theorem fieldMul_mem_sections (h : IsInsertion a b S S' M p v) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripSections d) : fieldMul M f ∈ stripSections d := by
  refine ⟨h.fieldMul_mem_targets hf.1, fun t => ?_⟩
  simp only [fieldMul_apply, (h.edges t).1, (h.edges t).2, ContinuousLinearMap.id_apply]
  exact hf.2 t

end IsInsertion

end FloerAnalysis.Orientation
