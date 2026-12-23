/-
Coherent orientations of normal forms are coherent signs of operators between paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.SquareStrip.MovedPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConvexSigns

/-!
# Coherent signs on the strip

The normal form of a Cauchy-Riemann operator on the strip is realised by an operator between square
integrable paths.  Coherent orientations of the normal forms are coherent signs of these operators.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.exists_isRealisedSign`: orientations of the normal forms
  with two ends are signs of the operators.
* `FloerAnalysis.Orientation.IsSignSystem.exists_isRealisedSign`: **coherent orientations** are
  coherent signs.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer SingularInstanton
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Combinations of terms of potentials. -/
theorem IsSliceTerm.combination {A A' A'' P : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' β'' B : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (h' : IsSliceTerm A' β') (h'' : IsSliceTerm A'' β'') {u v w : ℝ} (huvw : u + v + w = 1)
    (hP : ∀ s, P s = u • A s + v • A' s + w • A'' s) (hB : B = u • β + v • β' + w • β'') :
    IsSliceTerm P B := by
  intro f g hf
  filter_upwards [h hf, h' hf, h'' hf, Lp.coeFn_add (u • β f + v • β' f) (w • β'' f),
    Lp.coeFn_add (u • β f) (v • β' f), Lp.coeFn_smul u (β f), Lp.coeFn_smul v (β' f),
    Lp.coeFn_smul w (β'' f)] with s h1 h2 h3 h4 h5 h6 h7 h8
  rw [hB, hP]
  change (u • β f + v • β' f + w • β'' f : IntervalFunctions d 0 1) s = _
  rw [h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    h1, h2, h3, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  refine congrArg (hermitian d) ?_
  obtain rfl : w = 1 - u - v := by linarith
  simp only [add_apply, smul_apply]
  module

/-- Terms of equal potentials are equal. -/
theorem IsSliceTerm.eq {A A' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (h' : IsSliceTerm A' β') (hA : ∀ s ∈ Icc (0 : ℝ) 1, A s = A' s) : β = β' := by
  have h1 := IsSliceTerm.norm_sub_le (@h) (@h') le_rfl fun s hs => by
    rw [hA s hs, sub_self, norm_zero]
  rw [zero_mul, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The Green operator of the strip. -/
abbrev stripGreen (d : ℕ) : PathOperator (IntervalFunctions d 0 1) :=
  timeGreen (intervalInverse 0 1)

/-- The signs `σ` of operators between paths are the orientations `sgn` of the normal forms with the
ends `a` and `b` which they realise. -/
def IsRealisedSign (a b : Fin d → ℝ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (σ : BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))) : Prop :=
  ∀ ⦃S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)⦄
    ⦃B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1⦄ ⦃f : StripBorder d⦄ ⦃s : ℤ⦄,
    IsPotential a b S → (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) → IsModelFraming f S →
      (squareRealisation d).HasReadSign (greenOperator (stripGreen d) B) σ f s → sgn S f = s

variable {a b c : Fin d → ℝ} {β β' β'' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- Framings have the sign which belongs to the orientation of the normal form. -/
theorem IsRealisedSign.hasReadSign
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    {σ : BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))} (h : IsRealisedSign a b sgn σ) (ha : IsGeneric a)
    (hb : IsGeneric b) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} {f : StripBorder d}
    (hS : IsPotential a b S) (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t))
    (hf : IsModelFraming f S) :
    (squareRealisation d).HasReadSign (greenOperator (stripGreen d) B) σ f (sgn S f) := by
  obtain ⟨T, hT, -⟩ := (realises_greenOperator ha hb hS hB).exists_reads
    (isFredholm_index_greenOperator ha hb hS hB).1 hf ⊥
  exact ⟨T, hT, (h hS hB hf ⟨T, hT, rfl⟩).symm⟩

/-- The operators of the potentials with two ends are comparable Fredholm operators. -/
theorem isOperatorClass_interval (ha : IsGeneric a) (hb : IsGeneric b)
    (hβ : IsSliceTerm (fun _ => diagI a) β) (hβ' : IsSliceTerm (fun _ => diagI b) β') :
    IsOperatorClass (greenOperators 1 (stripGreen d) β β') :=
  isGreen_interval.isOperatorClass (one_mul 1) (hβ.isInvertible ha) (hβ'.isInvertible hb)

/-- There is a static potential with given ends, and an operator which reads a framing of it. -/
theorem exists_reads_static (ha : IsGeneric a) (hb : IsGeneric b) :
    ∃ (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) (f : StripBorder d)
      (T : SquarePaths (IntervalFunctions d 0 1) × (Fin f.m → ℝ) →L[ℝ]
        SquarePaths (IntervalFunctions d 0 1) × (Fin f.n → ℝ)), IsPotential a b S ∧
      IsStatic a b 1 S ∧ (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) ∧ IsModelFraming f S ∧
        (squareRealisation d).Reads (greenOperator (stripGreen d) B) f T := by
  obtain ⟨S, hS, hR⟩ := exists_static_potential a b
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨B, hB⟩ := exists_isSliceTerm hS.contDiffOn.continuousOn hC
  obtain ⟨f, hf⟩ : ∃ f : StripBorder d, IsModelFraming f S :=
    (realisation d).exists_framing ((stripModel d).realises a b S ha hb hS)
      ((stripModel d).isFredholm a b S ha hb hS)
  obtain ⟨T, hT, -⟩ := (realises_greenOperator ha hb hS hB).exists_reads
    (isFredholm_index_greenOperator ha hb hS hB).1 hf ⊥
  exact ⟨S, B, f, T, hS, hR, hB, hf, hT⟩

/-- **Orientations of the normal forms** with two ends are signs of the operators. -/
theorem IsModelSign.exists_isRealisedSign
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (h : IsModelSign a b sgn)
    (ha : IsGeneric a) (hb : IsGeneric b) (hβ : IsSliceTerm (fun _ => diagI a) β)
    (hβ' : IsSliceTerm (fun _ => diagI b) β') :
    ∃ σ, Orients (greenOperators 1 (stripGreen d) β β') σ ∧ IsRealisedSign a b sgn σ := by
  have h𝒟 := isOperatorClass_interval ha hb hβ hβ'
  obtain ⟨S₀, B₀, f₀, T₀, hS₀, -, hB₀, hf₀, hT₀⟩ := exists_reads_static ha hb
  obtain ⟨C₀, hC₀⟩ := hS₀.exists_bound
  have h1 : sgn S₀ f₀ * sgn S₀ f₀ = 1 := by
    rcases h.eq_one_or S₀ f₀ hS₀ hf₀ with e | e <;> simp [e]
  have hL₀ := greenOperator_mem_greenOperators hS₀ hB₀ hβ hβ'
  obtain ⟨σ, hσ, hσ₀⟩ := h𝒟.exists_orients (hT₀.corner_eq.symm ▸ hL₀) hT₀.isInvertible h1
  refine ⟨σ, hσ, fun S B f s hS hB hf hs => ?_⟩
  obtain ⟨C, hC⟩ := hS.exists_bound
  let P (τ : ℝ) (p : ℝ × ℝ) := (1 - τ) • S₀ p + τ • S p
  have hP (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : IsPotential a b (P τ) :=
    convex_isPotential a b hS₀ hS (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hP0 : P 0 = S₀ := funext fun p => ContinuousLinearMap.ext fun v => by simp [P]
  have hP1 : P 1 = S := funext fun p => ContinuousLinearMap.ext fun v => by simp [P]
  have hPb (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (hp : p ∈ strip) :
      ‖P τ p‖ ≤ |C₀| + |C| := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])).trans ?_
      exact (hC₀ p hp).trans (le_abs_self _)
    · rw [norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans ((hC p hp).trans (le_abs_self _))
  let L (τ : ℝ) := greenOperator (stripGreen d) (AffineMap.lineMap B₀ B τ)
  have hLB (τ t : ℝ) : IsSliceTerm (fun s => P τ (s, t)) (AffineMap.lineMap B₀ B τ t) :=
    fun {_ _} => IsSliceTerm.combination (@hB₀ t) (@hB t) (@hB t) (u := 1 - τ) (v := τ) (w := 0)
      (by ring) (fun s => ContinuousLinearMap.ext fun v => by simp [P])
      (ContinuousLinearMap.ext fun v => by simp [AffineMap.lineMap_apply_module])
  have key := Realisation.transportSign_iff_of_hasReadSign (R := squareRealisation d)
    (N := sectionSize d) (N' := targetSize d) (D := fun τ => modelOperator (P τ)) (L := L)
    (s := σ T₀ * s) (fun τ hτ => realises_greenOperator ha hb (hP τ hτ) (hLB τ))
    (by
      simp only [L, greenOperator_lineMap]
      fun_prop) (areControlled_stripForms d) (realisation d).forms_separate
    (hasGain_modelOperator (M := |C₀| + |C|) (eventually_principal.2 hPb)) h𝒟 hσ
    (fun τ hτ => greenOperator_mem_greenOperators (hP τ hτ) (hLB τ) hβ hβ')
    (f := f₀) (g := f) (s₀ := σ T₀) (s₁ := s) ⟨T₀, by simpa [L] using hT₀, rfl⟩
    (by simpa [L] using hs) hf₀.2.1 hf.2.1
  have h2 := h.transport P f₀ f _ hP (isSupContinuous_segment continuousOn_id (C := |C₀| + |C|)
    fun p hp => ?_) (hP0.symm ▸ hf₀) (hP1.symm ▸ hf) (key.2 rfl)
  · rw [hP0, hP1, hσ₀] at h2
    rw [h2]
    linear_combination s * h1
  · exact (norm_sub_le _ _).trans ((add_le_add (hC p hp) (hC₀ p hp)).trans
      (by linarith [le_abs_self C, le_abs_self C₀]))

/-- Two potentials with a common end which follow each other after a long time. -/
private theorem glueField_translate_eq {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hR : IsStatic a b 1 S) (hR' : IsStatic b c 1 S') {T : ℝ} (hT : 1 ≤ T) (s t : ℝ) :
    glueField S S' T (s, t - T) = S (s, t) + S' (s, t - 2 * T) - diagI b := by
  rw [glueField]
  split_ifs with h
  · rw [(hR' s (t - 2 * T)).1 (by linarith [show t - T ≤ 0 from h]), add_sub_cancel_right,
      sub_add_cancel]
  · rw [(hR s t).2 (by linarith [show 0 < t - T from not_le.1 h]), add_sub_cancel_left, sub_sub,
      two_mul]

/-- **Signs multiply** if potentials are glued. -/
private theorem IsSignSystem.multiplies
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (h : IsSignSystem sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hβ : IsSliceTerm (fun _ => diagI a) β)
    (hβ' : IsSliceTerm (fun _ => diagI b) β') (hβ'' : IsSliceTerm (fun _ => diagI c) β'')
    {σ σ₁ σ₂ : BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (hσ : Orients (greenOperators 1 (stripGreen d) β β'') σ) (hs : IsRealisedSign a c (sgn a c) σ)
    (hσ₁ : Orients (greenOperators 1 (stripGreen d) β β') σ₁)
    (hs₁ : IsRealisedSign a b (sgn a b) σ₁)
    (hσ₂ : Orients (greenOperators 1 (stripGreen d) β' β'') σ₂)
    (hs₂ : IsRealisedSign b c (sgn b c) σ₂) (x : ℝ) :
    Multiplies atTop (timePieces (one_mul (1 : ℝ)) x) 1 (greenOperators 1 (stripGreen d) β β'') σ
      (greenOperators 1 (stripGreen d) β β') σ₁ (greenOperators 1 (stripGreen d) β' β'') σ₂ := by
  have hg := isGreen_interval.isGlueing (one_mul (1 : ℝ)) x (hβ.isInvertible ha)
    (hβ'.isInvertible hb) (hβ''.isInvertible hc)
  obtain ⟨S, B, f, T, hS, hR, hB, hf, hT⟩ := exists_reads_static ha hb
  obtain ⟨S', B', f', T', hS', hR', hB', hf', hT'⟩ := exists_reads_static hb hc
  have hL := greenOperator_mem_greenOperators hS hB hβ hβ'
  have hL' := greenOperator_mem_greenOperators hS' hB' hβ' hβ''
  refine hg.multiplies_of_pair hσ hσ₁ hσ₂ (S₁ := T) (S₂ := T') (hT.corner_eq.symm ▸ hL)
    (hT'.corner_eq.symm ▸ hL') hT.isInvertible hT'.isInvertible
      (hg.hasGluedSign hσ hT.isInvertible hT'.isInvertible fun ε hε => ?_)
  -- the potentials which follow each other, and their terms
  let T₁ (r : Ioi (0 : ℝ)) : ℝ := r - x
  have hT₁ : Tendsto T₁ atTop atTop :=
    tendsto_atTop_add_const_right _ (-x) (map_val_Ioi_atTop 0).le
  let P (r : Ioi (0 : ℝ)) (q : ℝ × ℝ) := glueField S S' (T₁ r) (q.1, q.2 - T₁ r)
  let B₁ (r : Ioi (0 : ℝ)) := followed β' (-(1 * (2 * r - 2 * x))) B B'
  have hB₁ : ∀ᶠ r in atTop, ∀ t, IsSliceTerm (fun s => P r (s, t)) (B₁ r t) := by
    filter_upwards [hT₁.eventually_ge_atTop 1] with r hr t
    refine fun {_ _} => IsSliceTerm.combination (@hB t) (@hB' (t - 2 * T₁ r)) (@hβ') (u := 1)
      (v := 1) (w := -1) (by norm_num)
      (fun s => (glueField_translate_eq hR hR' hr s t).trans (ContinuousLinearMap.ext fun v => by
        simp [sub_eq_add_neg])) ?_
    have h2 : t + -(1 * (2 * r - 2 * x)) = t - 2 * T₁ r := by
      simp only [T₁]
      ring
    change B t + (B' (t + -(1 * (2 * r - 2 * x))) - β') = _
    rw [h2]
    exact ContinuousLinearMap.ext fun v => by simp [sub_eq_add_neg, add_assoc]
  have hP : ∀ᶠ r in atTop, IsPotential a c (P r) := by
    filter_upwards [hT₁.eventually_gt_atTop |1|] with r hr
    exact (hS.glue hR hS' hR' hr).translate _
  have hlim : Tendsto (fun t => B (1 * t)) atTop (𝓝 β') := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [one_mul]
    exact IsSliceTerm.eq (@hβ') (@hB t) fun s _ => ((hR s t).2 ht).symm
  have hlim' : Tendsto (fun t => B' (1 * t)) atBot (𝓝 β') := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-1)] with t ht
    rw [one_mul]
    exact IsSliceTerm.eq (@hβ') (@hB' t) fun s _ => ((hR' s t).1 ht).symm
  have hsplit := isGreen_interval.isSplitting_followed (one_mul (1 : ℝ)) x hlim hlim'
  have hL₁ : ∀ᶠ r in atTop, greenOperator (stripGreen d) (B₁ r) ∈
      greenOperators 1 (stripGreen d) β β'' := by
    filter_upwards [hP, hB₁] with r h1 h2
    exact greenOperator_mem_greenOperators h1 h2 hβ hβ''
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨C', hC'⟩ := hS'.exists_bound
  have key := Realisation.IsPlacedBy.eventually_hasReadSign_glued (R := squareRealisation d)
    (D := fun r => modelOperator (P r)) (L := fun r => greenOperator (stripGreen d) (B₁ r))
    (isExhausting_timePieces (one_mul (1 : ℝ)) x) (by rwa [hT.corner_eq, hT'.corner_eq])
    (hP.and hB₁ |>.mono fun r hr => realises_greenOperator ha hc hr.1 hr.2)
    (hasGain_modelOperator (M := max C C') (.of_forall fun r q hq => ?_)) hσ hL₁ hT.isInvertible
    hT'.isInvertible
    (isPlacedBy_swap_timePieces (one_mul (1 : ℝ)) x hT' (realises_greenOperator hb hc hS' hB')
      hf'.2.1)
    (isPlacedBy_timePieces (one_mul (1 : ℝ)) x hT (realises_greenOperator ha hb hS hB) hf.2.1)
  · obtain ⟨T₀, hT₀⟩ := h.glue a b c ha hb hc 1 S S' f f' hS hR hS' hR' hf hf'
    filter_upwards [key, hP, hB₁, hL₁, hsplit ε hε, hT₁.eventually_ge_atTop T₀,
      hT₁.eventually_gt_atTop |1|] with r k1 k2 k3 k4 k5 k6 k7
    refine ⟨greenOperator (stripGreen d) (B₁ r), k4, by rwa [hT.corner_eq, hT'.corner_eq], ?_⟩
    obtain ⟨k8, k9⟩ := hT₀ _ k6
    have k10 := hS.glue hR hS' hR' k7
    have h2 : (gluedBorder f f' (T₁ r)).transport (stripShift (T₁ r)) (stripShift (-T₁ r)) =
        f.append (f'.transport (stripShift (1 * (2 * r - 2 * x)))
          (stripShift (-(1 * (2 * r - 2 * x))))) := by
      have h3 : (stripShift (0 : ℝ) : (ℝ × ℝ → Fin d → ℂ) → _) = id := funext stripShift_zero
      rw [transport_gluedBorder, stripShift_comp, stripShift_comp, stripShift_comp, add_neg_cancel,
        h3, transport_id, ← neg_add]
      have h4 : T₁ r + T₁ r = 1 * (2 * r - 2 * x) := by
        simp only [T₁]
        ring
      rw [h4]
    have h3 := hs k2 k3 (h2 ▸ IsModelFraming.translate ha hc k10 k8 (T₁ r)) k1
    refine h3.symm.trans ((congrArg (sgn a c (P r)) h2.symm).trans
      ((h.translate a c ha hc _ _ (T₁ r) k10 k8).trans (k9.trans ?_)))
    rw [hs₁ hS hB hf ⟨T, hT, rfl⟩, hs₂ hS' hB' hf' ⟨T', hT', rfl⟩, one_mul]
  · change ‖glueField S S' (T₁ r) (q.1, q.2 - T₁ r)‖ ≤ _
    rw [glueField]
    split_ifs
    · exact le_max_of_le_left (hC _ ⟨hq.1, mem_univ _⟩)
    · exact le_max_of_le_right (hC' _ ⟨hq.1, mem_univ _⟩)

/-- **Coherent orientations** of the normal forms are coherent signs of operators. -/
theorem IsSignSystem.exists_isRealisedSign
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (h : IsSignSystem sgn) {𝓛 : Type*} {a : 𝓛 → Fin d → ℝ}
    (ha : ∀ s, IsGeneric (a s)) {β : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ s, IsSliceTerm (fun _ => diagI (a s)) (β s)) :
    ∃ τ, IsGreenLine (one_mul (1 : ℝ)) (stripGreen d) β τ ∧
      ∀ s t, IsRealisedSign (a s) (a t) (sgn (a s) (a t)) (τ s t) := by
  choose σ hσ hs using fun s t => (h.isModelSign _ _ (ha s) (ha t)).exists_isRealisedSign (ha s)
    (ha t) (@hβ s) (@hβ t)
  have hi (s : 𝓛) := IsSliceTerm.isInvertible (@hβ s) (ha s)
  obtain ⟨τ, hτ, hm⟩ := isGreen_interval.exists_isGreenLine (hσ := one_mul (1 : ℝ)) hi (τ := σ)
    ⟨fun r s t => .of_forall fun x => isGreen_interval.isGlueing (one_mul (1 : ℝ)) x (hi r) (hi s)
      (hi t), hσ, fun r s t => .of_forall fun x => h.multiplies (ha r) (ha s) (ha t) (@hβ r) (@hβ s)
        (@hβ t) (hσ r t) (hs r t) (hσ r s) (hs r s) (hσ s t) (hs s t) x⟩
  refine ⟨τ, hτ, fun s t S B f n hS hB hf ⟨T, hT, hn⟩ => hs s t hS hB hf ⟨T, hT, ?_⟩⟩
  rw [← hn, hm s t T (hT.corner_eq.symm ▸ greenOperator_mem_greenOperators hS hB (@hβ s) (@hβ t))
    hT.isInvertible, one_mul]

end FloerAnalysis.Orientation
