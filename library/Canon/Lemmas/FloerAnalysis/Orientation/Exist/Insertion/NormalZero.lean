/-
The normal insertion of one zero.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalFunction

/-!
# The normal insertion

The field that multiplies the first component by the normal zero at `p` carries the diagonal
potential with given ends to the one less the multiplier in the first component.  These data
depend continuously on `p`, uniformly on the strip.

## Main definitions

* `FloerAnalysis.Orientation.firstEntry`: a number in the first diagonal entry.
* `FloerAnalysis.Orientation.normalField`, `FloerAnalysis.Orientation.normalPotential`: the data.

## Main results

* `FloerAnalysis.Orientation.isInsertion_normal`: the normal insertion.
* `FloerAnalysis.Orientation.isSupContinuous_normalField`: continuity in the point.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} [NeZero d]

/-- A number in the first diagonal entry, zero elsewhere. -/
def firstEntry (d : ℕ) [NeZero d] : ℂ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ℂ (Fin d → ℂ))
      (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℂ) 0)).comp
    (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ℂ ℂ).flip
      (ContinuousLinearMap.proj 0)).comp (ContinuousLinearMap.mul ℝ ℂ))

/-- The value. -/
theorem firstEntry_apply (z : ℂ) (w : Fin d → ℂ) (k : Fin d) :
    firstEntry d z w k = if k = 0 then z * w 0 else 0 := by
  show (Pi.single 0 (z * w 0) : Fin d → ℂ) k = _
  rw [Pi.single_apply]

/-- Entries multiply. -/
theorem firstEntry_mul (z w : ℂ) : firstEntry d z * firstEntry d w = firstEntry d (z * w) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show firstEntry d z (firstEntry d w v) k = _
  simp [firstEntry_apply, mul_assoc]

/-- An entry commutes with diagonal terms. -/
theorem commute_firstEntry_diagI (z : ℂ) (e : Fin d → ℝ) :
    Commute (firstEntry d z) (diagI e) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show firstEntry d z (diagI e v) k = diagI e (firstEntry d z v) k
  simp only [firstEntry_apply, diagI, CR.diagTerm_apply]
  split
  · subst k; ring
  · simp

/-- Multiplication by `i` keeps entries. -/
theorem mulI_mul_firstEntry (z : ℂ) :
    Gauge.mulI d * firstEntry d z = firstEntry d (Complex.I * z) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show Gauge.mulI d (firstEntry d z v) k = _
  simp only [Gauge.mulI_apply, Pi.smul_apply, smul_eq_mul, firstEntry_apply]
  split <;> ring

/-- An entry is complex linear. -/
theorem commute_firstEntry_mulI (z : ℂ) : Commute (firstEntry d z) (Gauge.mulI d) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show firstEntry d z (Gauge.mulI d v) k = Gauge.mulI d (firstEntry d z v) k
  simp only [Gauge.mulI_apply, Pi.smul_apply, smul_eq_mul, firstEntry_apply]
  split <;> ring

/-- The first component times the normal zero at `p`. -/
def normalField (d : ℕ) [NeZero d] (p q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  1 + firstEntry d (zeroFunction p q - 1)

/-- The diagonal potential between given ends. -/
def stdPotential (a b : Fin d → ℝ) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 - Real.smoothTransition q.2) • diagI a + Real.smoothTransition q.2 • diagI b

/-- The potential after the normal insertion at `p`. -/
def normalPotential (a b : Fin d → ℝ) (p q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  stdPotential a b q - firstEntry d (zeroRate p q)

/-- The value of the field. -/
theorem normalField_apply (p q : ℝ × ℝ) (w : Fin d → ℂ) (k : Fin d) :
    normalField d p q w k = if k = 0 then zeroFunction p q * w 0 else w k := by
  show w k + firstEntry d (zeroFunction p q - 1) w k = _
  rw [firstEntry_apply]
  split
  · subst k; ring
  · rw [add_zero]

omit [NeZero d] in
/-- The diagonal potential is a potential, constant beyond the time one. -/
theorem isPotential_stdPotential (a b : Fin d → ℝ) :
    IsPotential a b (stdPotential a b) ∧ IsStatic a b 1 (stdPotential a b) := by
  refine ⟨isPotential_of_endLimits ?_ ?_ ?_, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.2 :=
      Real.smoothTransition.contDiff.comp contDiff_snd
    exact (((contDiff_const.sub hc).smul contDiff_const).add
      (hc.smul contDiff_const)).contDiffOn
  · refine (EndLimit.const (diagI a) (-1)).congr (T₀ := 0) fun q _ hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
    rw [stdPotential, Real.smoothTransition.zero_of_nonpos (show q.2 ≤ 0 by linarith)]
    module
  · refine (EndLimit.const (diagI b) 1).congr (T₀ := 1) fun q _ hq => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hq
    rw [stdPotential, Real.smoothTransition.one_of_one_le hq]
    module
  · rw [stdPotential, Real.smoothTransition.zero_of_nonpos (show (s, t).2 ≤ 0 by simp; linarith)]
    module
  · rw [stdPotential, Real.smoothTransition.one_of_one_le (show 1 ≤ (s, t).2 from ht)]
    module

/-- The data are smooth in both arguments. -/
theorem contDiffOn_normal (a b : Fin d → ℝ) :
    ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℝ × ℝ => normalField d x.1 x.2)
        {x | x.1.1 ∈ Ioo (0 : ℝ) 1} ∧
      ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℝ × ℝ => normalPotential a b x.1 x.2)
        {x | x.1.1 ∈ Ioo (0 : ℝ) 1} := by
  have hc : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ × ℝ => Real.smoothTransition x.2.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ⟨contDiffOn_const.add ((firstEntry d).contDiff.comp_contDiffOn
      (contDiffOn_zeroFunction.sub contDiffOn_const)),
    (((contDiff_const.sub hc).smul contDiff_const).add (hc.smul contDiff_const)).contDiffOn.sub
      ((firstEntry d).contDiff.comp_contDiffOn contDiffOn_zeroRate)⟩

variable {p : ℝ × ℝ}

/-- For a fixed point the field is smooth. -/
theorem contDiff_normalField (hp : p.1 ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (normalField d p) :=
  contDiff_const.add ((firstEntry d).contDiff.comp ((contDiff_zeroFunction hp).sub contDiff_const))

/-- The field far from `p` and the potential there. -/
theorem normal_of_lt (a b : Fin d → ℝ) {q : ℝ × ℝ} (h : q.2 - p.2 < -2) :
    normalField d p q = 1 ∧ normalPotential a b p q = stdPotential a b q := by
  simp [normalField, normalPotential, (zeroFunction_of_lt h).1, (zeroFunction_of_lt h).2]

/-- The field late. -/
theorem normal_of_gt (a b : Fin d → ℝ) {q : ℝ × ℝ} (h : 2 < q.2 - p.2) :
    normalField d p q = zeroRotation d ((1 : ℕ) : ℤ) q.1 ∧ normalPotential a b p q =
      stdPotential a b q + firstEntry d (2 * Real.pi * Complex.I) := by
  refine ⟨ContinuousLinearMap.ext fun w => funext fun k => ?_, by
    simp [normalPotential, (zeroFunction_of_gt h).2, map_neg, sub_eq_add_neg]⟩
  rw [normalField_apply, zeroRotation_apply, (zeroFunction_of_gt h).1]
  by_cases hk : k = 0
  · subst hk
    simp [angleExp]
  · rw [if_neg hk, if_neg fun h0 => hk (Fin.ext (by simpa using h0))]

/-- The field is one on the edges. -/
theorem normalField_edge (hp : p.1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q.1 = 0 ∨ q.1 = 1) :
    normalField d p q = 1 := by
  simp [normalField, zeroFunction_edge hp hq]

/-- The pointwise equation. -/
theorem intertwines_normal (a b : Fin d → ℝ) (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    Intertwines (stdPotential a b) (normalPotential a b p) (normalField d p) where
  contDiffOn := (contDiff_normalField hp).contDiffOn
  commute q _ := (Commute.one_left _).add_left (commute_firstEntry_mulI _)
  eq q hq := by
    have hd : HasFDerivAt (normalField d p)
        ((firstEntry d).comp (fderiv ℝ (zeroFunction p) q)) q :=
      ((firstEntry d).hasFDerivAt.comp q
        (((contDiff_zeroFunction hp).differentiable (by simp) q).hasFDerivAt.sub_const
          1)).const_add 1
    have hdb : dbarField (normalField d p) q = firstEntry d (dbar (zeroFunction p) q) := by
      rw [dbarField, hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip q hq)]
      simp only [ContinuousLinearMap.comp_apply, mulI_mul_firstEntry, ← map_add, dbar]
    have hc : firstEntry d (zeroFunction p q - 1) * stdPotential a b q =
        stdPotential a b q * firstEntry d (zeroFunction p q - 1) :=
      ContinuousLinearMap.ext fun w => by
        have e : ∀ (c : Fin d → ℝ) (x : Fin d → ℂ), firstEntry d (zeroFunction p q - 1)
            (diagI c x) = diagI c (firstEntry d (zeroFunction p q - 1) x) := fun c x =>
          DFunLike.congr_fun (commute_firstEntry_diagI _ c).eq x
        show firstEntry d _ (stdPotential a b q w) = stdPotential a b q (firstEntry d _ w)
        simp only [stdPotential, add_apply, smul_apply, map_add, map_smul, e]
    rw [hdb, dbar_zeroFunction hp q, normalField, add_mul, one_mul, hc]
    simp only [normalPotential, sub_mul, mul_add, mul_one, firstEntry_mul]
    rw [show zeroRate p q * zeroFunction p q =
      zeroRate p q + zeroRate p q * (zeroFunction p q - 1) by ring, map_add]
    abel

/-- **The normal insertion.** -/
theorem isInsertion_normal (a b : Fin d → ℝ) (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    IsInsertion a b (stdPotential a b) (normalPotential a b p) (normalField d p)
      (fun _ : Fin 1 => p) (fun _ => ContinuousLinearMap.proj 0) := by
  have hpstrip : p ∈ strip := ⟨Ioo_subset_Icc_self hp, mem_univ _⟩
  have hsingle : ∀ z : ℂ, normalField d p p (Pi.single 0 z) = 0 := fun z => funext fun k => by
    rw [normalField_apply, (zeroFunction_eq_zero_iff hp hpstrip.1).2 rfl]
    split
    · simp
    · next hk => simp [Pi.single_eq_of_ne hk]
  have hder : ∀ v : ℝ × ℝ, fderivWithin ℝ (normalField d p) strip p v (Pi.single 0 1) 0 =
      fderiv ℝ (zeroFunction p) p v := fun v => by
    have hd : HasFDerivAt (normalField d p)
        ((firstEntry d).comp (fderiv ℝ (zeroFunction p) p)) p :=
      ((firstEntry d).hasFDerivAt.comp p
        (((contDiff_zeroFunction hp).differentiable (by simp) p).hasFDerivAt.sub_const
          1)).const_add 1
    rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hpstrip),
      ContinuousLinearMap.comp_apply, firstEntry_apply, if_pos rfl, Pi.single_eq_same, mul_one]
  exact
    { potential := (isPotential_stdPotential a b).1
      potential' := by
        refine isPotential_of_endLimits
          ((contDiffOn_normal a b).2.comp (f := fun q : ℝ × ℝ => (p, q))
            (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => hp) ?_ ?_
        · refine (isPotential_stdPotential a b).1.endLimit_left.congr (T₀ := 3 - p.2)
            fun q _ hq => ?_
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
          exact (normal_of_lt a b (by linarith)).2
        · refine ((((isPotential_stdPotential a b).1.endLimit_right).add (EndLimit.const
            (firstEntry d (2 * Real.pi * Complex.I)) 1)).congr (T₀ := 3 + p.2)
            fun q _ hq => ?_).congr_limit fun s _ => ?_
          · simp only [Units.val_one, Int.cast_one, one_mul] at hq
            exact (normal_of_gt a b (by linarith)).2
          · refine ContinuousLinearMap.ext fun w => funext fun k => ?_
            simp only [add_apply, Pi.add_apply, diagI, CR.diagTerm_apply, firstEntry_apply,
              shiftEnd]
            by_cases hk : k = 0
            · subst hk
              simp
              ring
            · rw [if_neg fun h0 => hk (Fin.ext (by simpa using h0)), if_neg hk, add_zero]
      contDiffOn := (contDiff_normalField hp).contDiffOn
      map_smul_I := fun q hq => commute_mulI_iff.1 ((intertwines_normal a b hp).commute q hq)
      edges := fun t => ⟨normalField_edge hp (Or.inl rfl), normalField_edge hp (Or.inr rfl)⟩
      left := ((EndLimit.const (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (-1)).congr (T₀ := 3 - p.2)
        fun q _ hq => by
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
          exact (normal_of_lt a b (by linarith)).1).convergesAtEnd
      right := ((EndLimit.of_fst (l := zeroRotation d ((1 : ℕ) : ℤ))
        (TR.contDiff_endRotation _).contDiffOn 1).congr (T₀ := 3 + p.2) fun q _ hq => by
          simp only [Units.val_one, Int.cast_one, one_mul] at hq
          exact (normal_of_gt a b (by linarith)).1).convergesAtEnd
      injective := Function.injective_of_subsingleton _
      interior := fun _ => ⟨hp, mem_univ _⟩
      bijective := fun q hq hne => by
        have h0 : zeroFunction p q ≠ 0 := fun h =>
          hne ⟨0, ((zeroFunction_eq_zero_iff hp hq.1).1 h).symm⟩
        refine ContinuousLinearMap.isUnit_iff_bijective.1 ⟨⟨normalField d p q,
          1 + firstEntry d ((zeroFunction p q)⁻¹ - 1), ?_, ?_⟩, rfl⟩ <;>
        · simp only [normalField, mul_add, add_mul, mul_one, one_mul, firstEntry_mul]
          rw [add_assoc, ← map_add, ← map_add]
          rw [show ∀ x y : ℂ, x + (y + x * y) = (1 + x) * (1 + y) - 1 from fun x y => by ring]
          simp [h0]
      surjective := fun _ z => ⟨Pi.single 0 z, Pi.single_eq_same (M := fun _ : Fin d => ℂ) 0 z⟩
      eq_zero_iff := fun _ w => by
        refine ⟨fun h => ⟨w, funext fun k => ?_⟩, ?_⟩
        · rw [normalField_apply, (zeroFunction_eq_zero_iff hp hpstrip.1).2 rfl]
          split
          · next hk =>
            subst hk
            simpa using h.symm
          · rfl
        · rintro ⟨x, rfl⟩
          show normalField d p p x 0 = 0
          simp [normalField_apply, (zeroFunction_eq_zero_iff hp hpstrip.1).2 rfl]
      simpleZero := fun _ => ⟨Pi.single 0 1, hsingle 1, by
        show fderivWithin ℝ (normalField d p) strip p (1, 0) (Pi.single 0 1) 0 ≠ 0
        rw [hder]
        exact (fderiv_zeroFunction_self hp).1, by
        show fderivWithin ℝ (normalField d p) strip p (0, 1) (Pi.single 0 1) 0 =
          Complex.I * fderivWithin ℝ (normalField d p) strip p (1, 0) (Pi.single 0 1) 0
        rw [hder, hder]
        exact (fderiv_zeroFunction_self hp).2⟩
      apply_smul_I := fun _ w => rfl
      operator_comp := fun ξ hξ => (intertwines_normal a b hp).operator_comp
        (hξ.1.2.1.differentiableOn (by simp)) }

/-- The normal data depend continuously on the point, uniformly on the strip. -/
theorem isSupContinuous_normalField (a b : Fin d → ℝ) {P : ℝ → ℝ × ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hmem : ∀ σ ∈ Icc (0 : ℝ) 1, (P σ).1 ∈ Ioo (0 : ℝ) 1) :
    IsSupContinuous (fun σ => normalField d (P σ)) (Icc 0 1) ∧
      IsSupContinuous (fun σ => normalPotential a b (P σ)) (Icc 0 1) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_snd.comp_continuousOn hP)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ {F : Type} [NormedAddCommGroup F] (G : ℝ × ℝ → ℝ × ℝ → F),
      ContinuousOn (fun x : (ℝ × ℝ) × ℝ × ℝ => G x.1 x.2) {x | x.1.1 ∈ Ioo (0 : ℝ) 1} →
      (∀ p p' q : ℝ × ℝ, |p.2| ≤ B → |p'.2| ≤ B → B + 2 < |q.2| → G p q = G p' q) →
      IsSupContinuous (fun σ => G (P σ)) (Icc 0 1) := by
    intro F _ G hG hst
    have hc : ∀ {R : ℝ → ℝ × ℝ}, ContinuousOn R (Icc 0 1) →
        (∀ σ ∈ Icc (0 : ℝ) 1, (R σ).1 ∈ Ioo (0 : ℝ) 1) →
        ContinuousOn (fun x : ℝ × ℝ × ℝ => G (R x.1) x.2) (Icc (0 : ℝ) 1 ×ˢ strip) := fun hR hm =>
      hG.comp (f := fun x : ℝ × ℝ × ℝ => (_, x.2))
        ((hR.comp continuousOn_fst fun x hx => hx.1).prodMk continuousOn_snd)
        fun x hx => hm x.1 hx.1
    have h := isSupContinuous_of_static
      (G := fun x : ℝ × ℝ × ℝ => G (P x.1) x.2 - G (P 0) x.2) (c := 0) (T := B + 2)
      ((hc hP hmem).sub (hc continuousOn_const fun _ _ => hmem 0 h0))
      fun σ hσ q _ hq => sub_eq_zero.2 (hst _ _ q (by simpa using hB σ hσ)
        (by simpa using hB 0 h0) hq)
    exact (h.add (isSupContinuous_const fun q => G (P 0) q)).congr fun σ _ q _ => by simp
  refine ⟨key _ (contDiffOn_normal a b).1.continuousOn fun p p' q hp hp' hq => ?_,
    key _ (contDiffOn_normal a b).2.continuousOn fun p p' q hp hp' hq => ?_⟩
  all_goals
    rcases lt_abs.1 hq with h | h
    · have h1 : 2 < q.2 - p.2 := by linarith [le_abs_self p.2]
      have h2 : 2 < q.2 - p'.2 := by linarith [le_abs_self p'.2]
      simp only [(normal_of_gt a b h1).1, (normal_of_gt a b h1).2, (normal_of_gt a b h2).1,
        (normal_of_gt a b h2).2]
    · have h1 : q.2 - p.2 < -2 := by linarith [neg_le_abs p.2]
      have h2 : q.2 - p'.2 < -2 := by linarith [neg_le_abs p'.2]
      simp only [(normal_of_lt a b h1).1, (normal_of_lt a b h1).2, (normal_of_lt a b h2).1,
        (normal_of_lt a b h2).2]

end FloerAnalysis.Orientation
