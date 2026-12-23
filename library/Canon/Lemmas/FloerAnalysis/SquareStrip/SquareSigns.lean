/-
Signs of normal forms on the strip as signs of operators between square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.SquareStrip.MovedPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConvexSigns
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Signs of normal forms between square integrable paths

The Cauchy-Riemann operators on the strip have signs which are defined by evaluations of sections at
points.  They are signs of the operators `1 + b R` between square integrable paths, and these are
coherent.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.exists_orients`: signs for two given ends.
* `FloerAnalysis.Orientation.IsSignSystem.exists_isGreenLine`: **coherent signs.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer SingularInstanton
open FurtherProofs.InstantonKnot
open AffineMap (lineMap lineMap_apply_module')

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- Terms of sums of potentials. -/
theorem IsSliceTerm.add_smul_sub {A A' A'' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' β'' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (h' : IsSliceTerm A' β') (h'' : IsSliceTerm A'' β'') (z : ℝ) :
    IsSliceTerm (fun s => A s + z • (A' s - A'' s)) (β + z • (β' - β'')) := by
  intro f g hf
  filter_upwards [h hf, h' hf, h'' hf, Lp.coeFn_add (β f) (z • (β' f - β'' f)),
    Lp.coeFn_smul z (β' f - β'' f), Lp.coeFn_sub (β' f) (β'' f)] with s h1 h2 h3 h4 h5 h6
  refine h4.trans ?_
  rw [Pi.add_apply, h5, Pi.smul_apply, h6, Pi.sub_apply, h1, h2, h3, ← map_sub, ← map_smul,
    ← map_add]
  refine congrArg (hermitian d) ?_
  simp only [add_apply, smul_apply, sub_apply]
  module

/-- A static potential with its terms and a border. -/
private theorem exists_static (ha : IsGeneric a) (hb : IsGeneric b) :
    ∃ (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) (f : StripBorder d),
      IsPotential a b S ∧ IsStatic a b 1 S ∧ (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) ∧
        IsModelFraming f S := by
  obtain ⟨S, hS, hR⟩ := exists_static_potential a b
  obtain ⟨M, hM⟩ := hS.exists_bound
  obtain ⟨B, hB⟩ := exists_isSliceTerm hS.contDiffOn.continuousOn hM
  obtain ⟨f, hf, -⟩ := (realises_greenOperator ha hb hS hB).exists_isFraming
    (isFredholm_index_greenOperator ha hb hS hB).1
      (fun q hq => (areControlled_stripForms d q hq).1)
        fun u hu => (realisation d).forms_separate u hu
  exact ⟨S, B, f, hS, hR, hB, hf⟩

section Segments

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (v w : V)

private theorem segment_zero : (1 - (0 : ℝ)) • v + (0 : ℝ) • w = v := by module

private theorem segment_one : (1 - (1 : ℝ)) • v + (1 : ℝ) • w = w := by module

private theorem segment_eq_add_smul_sub (z : ℝ) : (1 - z) • v + z • w = v + z • (w - v) := by module

end Segments

private theorem continuousOn_of_eq_lineMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {v w : V} {s : Set ℝ} (h : ∀ z, f z = lineMap v w z) : ContinuousOn f s :=
  funext h ▸ AffineMap.lineMap_continuous.continuousOn

/-- **Signs for two given ends** are signs of operators between square integrable paths. -/
theorem IsModelSign.exists_orients (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (h : IsModelSign a b sgn)
    {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : IsSliceTerm (fun _ => diagI a) β) (hβ' : IsSliceTerm (fun _ => diagI b) β') :
    ∃ τ, Orients (greenHull 1 (timeGreen (intervalInverse 0 1)) β β') τ ∧
      ∀ (S) (f : StripBorder d) (B : ℝ →ᵇ _), IsPotential a b S →
        (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) → IsModelFraming f S →
          (squareRealisation d).HasReadSign (greenOperator (timeGreen (intervalInverse 0 1)) B) τ f
            (sgn S f) := by
  have hclass := (isGreen_interval.isOperatorClass (one_mul 1) (hβ.isInvertible ha)
    (hβ'.isInvertible hb)).hull
  obtain ⟨S₀, B₀, f₀, hS₀, -, hB₀, hf₀⟩ := exists_static ha hb
  obtain ⟨M₀, hM₀⟩ := hS₀.exists_bound
  obtain ⟨T₀, hT₀, -⟩ := (realises_greenOperator ha hb hS₀ hB₀).exists_reads
    (isFredholm_index_greenOperator ha hb hS₀ hB₀).1 hf₀ ⊥
  have hs₀ : sgn S₀ f₀ * sgn S₀ f₀ = 1 := by
    rcases h.eq_one_or S₀ f₀ hS₀ hf₀ with e | e <;> rw [e] <;> rfl
  obtain ⟨τ, hτ, hτ₀⟩ := hclass.exists_orients (S := T₀) (by
    rw [hT₀.corner_eq]
    exact subset_hull _ (greenOperator_mem_greenOperators hS₀ hB₀ hβ hβ')) hT₀.isInvertible hs₀
  refine ⟨τ, hτ, fun S f B hS hB hf => ?_⟩
  obtain ⟨M, hM⟩ := hS.exists_bound
  obtain ⟨T, hT, -⟩ := (realises_greenOperator ha hb hS hB).exists_reads
    (isFredholm_index_greenOperator ha hb hS hB).1 hf ⊥
  -- the potentials on the segment
  let P (z : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - z) • S₀ p + z • S p
  have hP0 : P 0 = S₀ := funext fun p => segment_zero (S₀ p) (S p)
  have hP1 : P 1 = S := funext fun p => segment_one (S₀ p) (S p)
  have hP (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : IsPotential a b (P z) :=
    convex_isPotential a b hS₀ hS (sub_nonneg.2 hz.2) hz.1 (sub_add_cancel 1 z)
  have hPB (z t : ℝ) : IsSliceTerm (fun s => P z (s, t)) (lineMap B₀ B z t) := by
    have h1 : (fun s => P z (s, t)) = fun s => S₀ (s, t) + z • (S (s, t) - S₀ (s, t)) :=
      funext fun s => segment_eq_add_smul_sub (S₀ (s, t)) (S (s, t)) z
    rw [h1, lineMap_apply_module', add_comm]
    exact fun {_ _} hf => IsSliceTerm.add_smul_sub (hB₀ t) (hB t) (hB₀ t) z hf
  have hPc : IsSupContinuous P (Icc 0 1) := isSupContinuous_segment continuousOn_id (C := M + M₀)
    fun p hp => (norm_sub_le _ _).trans (add_le_add (hM p hp) (hM₀ p hp))
  have key := Realisation.transportSign_iff_of_hasReadSign (R := squareRealisation d)
    (D := fun z => modelOperator (P z)) (L := fun z => greenOperator _ (lineMap B₀ B z)) (f := f₀)
    (g := f) (s := sgn S₀ f₀ * τ T) (s₀ := sgn S₀ f₀) (s₁ := τ T)
    (fun z hz => realises_greenOperator ha hb (hP z hz) (hPB z)) ?_ (areControlled_stripForms d)
    (fun u hu => (realisation d).forms_separate u hu) (hasGain_modelOperator (M := |M₀| + |M|) ?_)
    hclass hτ (fun z hz => subset_hull _
      (greenOperator_mem_greenOperators (hP z hz) (hPB z) hβ hβ'))
    (by rw [AffineMap.lineMap_apply_zero]; exact ⟨T₀, hT₀, hτ₀⟩)
    (by rw [AffineMap.lineMap_apply_one]; exact ⟨T, hT, rfl⟩) hf₀.2.1 hf.2.1
  · have h1 := h.transport P f₀ f _ hP hPc (hP0.symm ▸ hf₀) (hP1.symm ▸ hf) (key.2 rfl)
    rw [hP0, hP1] at h1
    refine ⟨T, hT, ?_⟩
    rw [h1]
    linear_combination -τ T * hs₀
  · exact continuousOn_of_eq_lineMap fun z => greenOperator_lineMap ..
  · refine eventually_principal.2 fun z hz p hp => (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hz.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hz.1)).trans
        ((hM₀ p hp).trans (le_abs_self _))
    · rw [norm_smul, Real.norm_of_nonneg hz.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans ((hM p hp).trans (le_abs_self _))

variable {c : Fin d → ℝ} {S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} {R T : ℝ}

/-- Two static potentials, one after the other. -/
private theorem glueField_eq (hR : IsStatic a b R S) (hR' : IsStatic b c R S') (hT : R ≤ T)
    (s t : ℝ) : glueField S S' T (s, t - T) =
      S (s, t) + (1 : ℝ) • (S' (s, t + -(T + T)) - diagI b) := by
  rw [one_smul, glueField]
  split_ifs with h
  · rw [(hR' s (t + -(T + T))).1 (by dsimp only at h; linarith), sub_self, add_zero,
      sub_add_cancel]
  · rw [(hR s t).2 (by dsimp only at h; linarith), add_sub_cancel]
    congr 2
    ring

/-- The terms of two static potentials, one after the other. -/
private theorem isSliceTerm_followed {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hR : IsStatic a b R S) (hR' : IsStatic b c R S') (hT : R ≤ T)
    (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t))
    (hB' : ∀ t, IsSliceTerm (fun s => S' (s, t)) (B' t)) (hβ : IsSliceTerm (fun _ => diagI b) β)
    (t : ℝ) :
    IsSliceTerm (fun s => glueField S S' T (s, t - T)) (followed β (-(T + T)) B B' t) := by
  have h1 : followed β (-(T + T)) B B' t = B t + (1 : ℝ) • (B' (t + -(T + T)) - β) := by
    rw [one_smul]
    rfl
  rw [funext fun s => glueField_eq hR hR' hT s t, h1]
  exact fun {_ _} hf => IsSliceTerm.add_smul_sub (hB t) (hB' _) hβ 1 hf

/-- A glued border which is moved such that the first part stays in place. -/
private theorem transport_gluedBorder_eq (f g : StripBorder d) (T : ℝ) :
    (gluedBorder f g T).transport (stripShift T) (stripShift (-T)) =
      f.append (g.transport (stripShift (T + T)) (stripShift (-(T + T)))) := by
  have h1 : (stripShift 0 : (ℝ × ℝ → Fin d → ℂ) → _) = id := funext stripShift_zero
  rw [transport_gluedBorder, stripShift_comp, stripShift_comp, stripShift_comp, add_neg_cancel, h1,
    transport_id, ← neg_add]

/-- **Signs of the normal forms** are coherent signs of operators between square integrable
paths. -/
theorem IsSignSystem.exists_isGreenLine {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (h : IsSignSystem sgn)
    {β : {a : Fin d → ℝ // IsGeneric a} → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ a, IsSliceTerm (fun _ => diagI a.1) (β a)) :
    ∃ τ, IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ ∧
      ∀ (a b : {a : Fin d → ℝ // IsGeneric a}) (S) (f : StripBorder d) (B : ℝ →ᵇ _),
        IsPotential a.1 b.1 S → (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) → IsModelFraming f S →
          (squareRealisation d).HasReadSign (greenOperator (timeGreen (intervalInverse 0 1)) B)
            (τ a b) f (sgn a b S f) := by
  choose τ hτ h1 using fun a b : {a : Fin d → ℝ // IsGeneric a} =>
    (h.isModelSign a b a.2 b.2).exists_orients a.2 b.2 (hβ a) (hβ b)
  have hi (a : {a : Fin d → ℝ // IsGeneric a}) := IsSliceTerm.isInvertible (hβ a) a.2
  have hg (a b c) (x : ℝ) :=
    (isGreen_interval.isGlueing (one_mul 1) x (hi a) (hi b) (hi c)).hull
  refine ⟨τ, ⟨isGreen_interval, hi, fun a b c => .of_forall fun x => hg a b c x, hτ,
    fun a b c => .of_forall fun x => ?_⟩, h1⟩
  obtain ⟨S, B, f, hS, hR, hB, hf⟩ := exists_static a.2 b.2
  obtain ⟨S', B', f', hS', hR', hB', hf'⟩ := exists_static b.2 c.2
  obtain ⟨U, hU, hUs⟩ := h1 a b S f B hS hB hf
  obtain ⟨U', hU', hUs'⟩ := h1 b c S' f' B' hS' hB' hf'
  refine (hg a b c x).multiplies_of_pair (hτ a c) (hτ a b) (hτ b c) (S₁ := U) (S₂ := U')
    (hU.corner_eq ▸ subset_hull _ (greenOperator_mem_greenOperators hS hB (hβ a) (hβ b)))
    (hU'.corner_eq ▸ subset_hull _ (greenOperator_mem_greenOperators hS' hB' (hβ b) (hβ c)))
    hU.isInvertible hU'.isInvertible ((hg a b c x).hasGluedSign (hτ a c) hU.isInvertible
      hU'.isInvertible fun ε hε => ?_)
  rw [hU.corner_eq, hU'.corner_eq, hUs, hUs', one_mul]
  -- the operators with one potential after the other
  let K (r : Ioi (0 : ℝ)) := greenOperator (timeGreen (intervalInverse 0 1))
    (followed (β b) (-(1 * (2 * (r : ℝ) - 2 * x))) B B')
  have hb : Tendsto B atTop (𝓝 (β b)) :=
    tendsto_term hS.right hB (hβ b) (tendsto_id.congr fun t => by simp)
  have hb' : Tendsto B' atBot (𝓝 (β b)) :=
    tendsto_term hS'.left hB' (hβ b) (by simpa using tendsto_neg_atBot_atTop)
  have hK : IsSplitting atTop (timePieces (one_mul 1) x) K
      ((greenOperator (timeGreen (intervalInverse 0 1)) B).prodMap (greenOperator _ B')) :=
    isGreen_interval.isSplitting_followed (one_mul 1) x (by simpa only [one_mul] using hb)
      (by simpa only [one_mul] using hb')
  let P (r : Ioi (0 : ℝ)) (q : ℝ × ℝ) := glueField S S' (r - x) (q.1, q.2 - (r - x))
  have hv : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) - x) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (map_val_Ioi_atTop 0).le
  have hr2 (r : Ioi (0 : ℝ)) : 1 * (2 * (r : ℝ) - 2 * x) = (r - x) + (r - x) := by ring
  have hP : ∀ᶠ r in atTop, IsPotential a.1 c.1 (P r) ∧ ∀ t, IsSliceTerm (fun s => P r (s, t))
      (followed (β b) (-(1 * (2 * (r : ℝ) - 2 * x))) B B' t) := by
    filter_upwards [hv.eventually_gt_atTop 1] with r hr
    refine ⟨(hS.glue hR hS' hR' (by rwa [abs_one])).translate (r - x), fun t => ?_⟩
    rw [hr2]
    exact isSliceTerm_followed hR hR' hr.le hB hB' (hβ b) t
  obtain ⟨M, hM⟩ := hS.exists_bound
  obtain ⟨M', hM'⟩ := hS'.exists_bound
  have hgain : (squareRealisation d).HasGain (sectionSize d) (targetSize d) atTop
      fun r => modelOperator (P r) :=
    hasGain_modelOperator (M := max M M') (.of_forall fun r p hp => by
      simp only [P, glueField]
      split_ifs
      · exact le_max_of_le_left (hM _ ⟨hp.1, mem_univ _⟩)
      · exact le_max_of_le_right (hM' _ ⟨hp.1, mem_univ _⟩))
  have hKD : ∀ᶠ r in atTop, (squareRealisation d).Realises (modelOperator (P r)) (K r) :=
    hP.mono fun r hr => realises_greenOperator a.2 c.2 hr.1 hr.2
  have hKm : ∀ᶠ r in atTop, K r ∈ greenHull 1 (timeGreen (intervalInverse 0 1)) (β a) (β c) :=
    hP.mono fun r hr => subset_hull _ (greenOperator_mem_greenOperators hr.1 hr.2 (hβ a) (hβ c))
  have hread := Realisation.IsPlacedBy.eventually_hasReadSign_glued (hg a b c x).isExhausting
    (by rwa [hU.corner_eq, hU'.corner_eq]) hKD hgain (hτ a c) hKm hU.isInvertible hU'.isInvertible
      (isPlacedBy_swap_timePieces (one_mul 1) x hU'
        (realises_greenOperator b.2 c.2 hS' hB') hf'.2.1)
      (isPlacedBy_timePieces (one_mul 1) x hU (realises_greenOperator a.2 b.2 hS hB) hf.2.1)
  obtain ⟨T₀, hT₀⟩ := h.glue a b c a.2 b.2 c.2 1 S S' f f' hS hR hS' hR' hf hf'
  filter_upwards [hK ε hε, hP, hKD, hKm, hread, hv.eventually_ge_atTop T₀,
    hv.eventually_gt_atTop 1] with r h2 h3 h4 h5 h6 h7 h8
  refine ⟨K r, h5, h2, ?_⟩
  -- the glued border is read by the glued operator, so it is a framing
  obtain ⟨g, hg'⟩ : ∃ g, g = (gluedBorder f f' (r - x)).transport (stripShift (r - x))
    (stripShift (-(r - x))) := ⟨_, rfl⟩
  have h9 : (squareRealisation d).HasReadSign (K r) (τ a c) g
      (τ a c ((timePieces (one_mul 1) x r).glued (K r) (together U U'))) := by
    rw [hg', transport_gluedBorder_eq, ← hr2]
    exact h6
  have hgQ : ∀ i, (fun u => g.Q u i) ∈ stripForms d := by
    rw [hg']
    intro i
    obtain ⟨p, ℓ, hp, hq⟩ := (hT₀ _ h7).1.2.1 i
    exact ⟨(p.1, p.2 - -(r - x)), ℓ, ⟨hp.1, mem_univ _⟩,
      funext fun u => congrFun hq (stripShift (-(r - x)) u)⟩
  have hlin : ∀ q ∈ stripForms d, IsLinearMap ℝ fun u : sectionSubmodule d => q u := fun q hq =>
    (areControlled_stripForms d q hq).1
  obtain ⟨V, hV, -⟩ := id h9
  rw [h9.eq (h1 a c (P r) g _ h3.1 h3.2 (hV.isFraming h4 hlin hgQ)) h4 (hτ a c) h5 hlin hgQ, hg',
    h.translate a c a.2 c.2 _ _ _ (hS.glue hR hS' hR' (by rwa [abs_one])) (hT₀ _ h7).1,
    (hT₀ _ h7).2]

end FloerAnalysis.Orientation
