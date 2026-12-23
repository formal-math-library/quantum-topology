/-
Potentials glued in time and the orientation of moving glued borders.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Potentials glued in time

Two static potentials with a common end glue to a static potential, which varies continuously,
uniformly on the strip, with the time of gluing.  An orientation of the normal forms is constant
on the glued borders of an interval of times on which they are framings.

## Main results

* `FloerAnalysis.Orientation.IsPotential.glue`: glued potentials.
* `FloerAnalysis.Orientation.IsStatic.isSupContinuous_glueField`: continuity in the time.
* `FloerAnalysis.Orientation.IsModelSign.gluedBorder_eq`: moving glued borders.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b c : Fin d → ℝ} {R T : ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The radius of a static potential may be enlarged. -/
theorem IsStatic.mono (hS : IsStatic a b R S) {R' : ℝ} (h : R ≤ R') : IsStatic a b R' S :=
  fun s t => ⟨fun ht => (hS s t).1 (by linarith), fun ht => (hS s t).2 (h.trans ht)⟩

/-- A translated potential is static beyond a larger time. -/
theorem IsStatic.translate (hS : IsStatic a b R S) (u : ℝ) :
    IsStatic a b (R + |u|) fun q => S (q.1, q.2 - u) := fun s t =>
  ⟨fun ht => (hS s (t - u)).1 (by linarith [neg_abs_le u]),
    fun ht => (hS s (t - u)).2 (by linarith [le_abs_self u])⟩

/-- A glued static potential is static. -/
theorem IsStatic.glue (hS : IsStatic a b R S) (hS' : IsStatic b c R S') (hT : |R| < T) :
    IsStatic a c (R + T) (glueField S S' T) := fun s t => by
  have h := neg_abs_le R
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [glueField, if_pos (show t ≤ 0 by linarith)]
    exact (hS s (t + T)).1 (by linarith)
  · rw [glueField, if_neg (show ¬t ≤ 0 by linarith)]
    exact (hS' s (t - T)).2 (by linarith)

/-- Between the two pieces the glued potential is the common end. -/
theorem IsStatic.glueField_middle (hS : IsStatic a b R S) (hS' : IsStatic b c R S') (s : ℝ) {t : ℝ}
    (ht : |t| ≤ T - R) : glueField S S' T (s, t) = diagI b := by
  rw [glueField]
  split_ifs
  · exact (hS s (t + T)).2 (by linarith [neg_abs_le t])
  · exact (hS' s (t - T)).1 (by linarith [le_abs_self t])

/-- Fields that agree near the end have the same limit there. -/
theorem convergesAtEnd_congr_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) {R₀ : ℝ}
    (he : ∀ q ∈ strip, R₀ < ((σ : ℤ) : ℝ) * q.2 → g q = f q) : ConvergesAtEnd g l σ := by
  intro n
  obtain ⟨δ, hδ, C, R₁, hC⟩ := h n
  refine ⟨δ, hδ, C, max R₁ (R₀ + 1), fun p hp hR => ?_⟩
  have hev : (fun q => g q - l q.1) =ᶠ[𝓝[strip] p] fun q => f q - l q.1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show R₀ < ((σ : ℤ) : ℝ) * p.2 by
          linarith [le_max_right R₁ (R₀ + 1)])))] with q hqs hq
    rw [he q hqs hq]
  rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin hp) n]
  exact hC p hp ((le_max_left _ _).trans hR)

/-- Two static potentials with a common end glue to a potential. -/
theorem IsPotential.glue (hS : IsPotential a b S) (hR : IsStatic a b R S)
    (hS' : IsPotential b c S') (hR' : IsStatic b c R S') (hT : |R| < T) :
    IsPotential a c (glueField S S' T) := by
  have h := le_abs_self R
  refine ⟨fun p hp => ?_, convergesAtEnd_congr_tail (hS.translate (-T)).left (R₀ := 0) ?_,
    convergesAtEnd_congr_tail (hS'.translate T).right (R₀ := 0) ?_⟩
  · rcases lt_trichotomy p.2 0 with h0 | h0 | h0
    · refine ((hS.translate (-T)).contDiffOn p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0))] with q hq
        simp [glueField, le_of_lt (show q.2 < 0 from hq)]
      · simp [glueField, h0.le]
    · refine (contDiffWithinAt_const (c := diagI b)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (continuous_snd.abs.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (show |p.2| < T - R by rw [h0, abs_zero]; linarith)))] with q hq
        exact hR.glueField_middle hR' q.1 (le_of_lt hq)
      · exact hR.glueField_middle hR' p.1 (by rw [h0, abs_zero]; linarith)
    · refine ((hS'.translate T).contDiffOn p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h0))] with q hq
        simp [glueField, not_le.2 (show 0 < q.2 from hq)]
      · simp [glueField, not_le.2 h0]
  · intro q _ hq
    replace hq : q.2 ≤ 0 := by simp at hq; linarith
    simp [glueField, hq]
  · intro q _ hq
    replace hq : ¬q.2 ≤ 0 := by simp at hq; linarith
    simp [glueField, hq]

/-- Gluing at a fixed time keeps uniform continuity. -/
theorem IsSupContinuous.glue {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {S S' : P → ℝ × ℝ → F} {K : Set P} (h : IsSupContinuous S K) (h' : IsSupContinuous S' K)
    (T : ℝ) : IsSupContinuous (fun τ => glueField (S τ) (S' τ) T) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ ε hε, h' τ₀ hτ₀ ε hε] with τ h1 h2 p hp
  simp only [glueField]
  split_ifs
  · exact h1 _ ⟨hp.1, mem_univ _⟩
  · exact h2 _ ⟨hp.1, mem_univ _⟩

/-- A static potential varies little under small translations, uniformly on the strip. -/
theorem IsStatic.exists_modulus (hS : IsPotential a b S) (hR : IsStatic a b R S) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |t - t'| < δ →
      ‖S (s, t) - S (s, t')‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
    (hS.contDiffOn.continuousOn.mono (prod_mono le_rfl (subset_univ _)))) ε hε
  refine ⟨δ, hδ, fun s hs t t' htt => ?_⟩
  let cl : ℝ → ℝ := fun t => max (-|R|) (min |R| t)
  have hcl : ∀ u, S (s, u) = S (s, cl u) := fun u => by
    have h := le_abs_self R
    have hneg := neg_abs_le R
    rcases le_total u (-|R|) with h1 | h1
    · rw [show cl u = -|R| from max_eq_left ((min_le_right _ _).trans h1),
        (hR s u).1 (by linarith), (hR s (-|R|)).1 (by linarith)]
    · rcases le_total |R| u with h2 | h2
      · rw [show cl u = |R| by simp only [cl, min_eq_left h2]; exact max_eq_right (by linarith [abs_nonneg R]),
          (hR s u).2 (by linarith), (hR s |R|).2 h]
      · rw [show cl u = u by simp only [cl, min_eq_right h2, max_eq_right h1]]
  have hmem : ∀ u, (s, cl u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R| := fun u =>
    ⟨hs, le_max_left _ _, max_le (by linarith [abs_nonneg R]) (min_le_left _ _)⟩
  have hlip : |cl t - cl t'| ≤ |t - t'| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  rw [hcl t, hcl t', ← dist_eq_norm]
  refine (hu _ (hmem t) _ (hmem t') ?_).le
  simp only [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt hδ (hlip.trans_lt htt)

/-- The glued potential depends continuously on the time of gluing. -/
theorem IsStatic.isSupContinuous_glueField (hR : IsStatic a b R S) (hR' : IsStatic b c R S')
    (hS : IsPotential a b S) (hS' : IsPotential b c S') :
    IsSupContinuous (fun T => glueField S S' T) univ := by
  intro T₀ _ ε hε
  obtain ⟨δ, hδ, h⟩ := hR.exists_modulus hS hε
  obtain ⟨δ', hδ', h'⟩ := hR'.exists_modulus hS' hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds T₀ (lt_min hδ hδ'))] with T hT p hp
  replace hT : |T - T₀| < min δ δ' := hT
  simp only [glueField]
  split_ifs
  · exact h p.1 hp.1 _ _ (by
      rw [show p.2 + T - (p.2 + T₀) = T - T₀ by ring]; exact hT.trans_le (min_le_left _ _))
  · exact h' p.1 hp.1 _ _ (by
      rw [show p.2 - T - (p.2 - T₀) = -(T - T₀) by ring, abs_neg]
      exact hT.trans_le (min_le_right _ _))

/-- The glued border is constant in level, its vectors are the moved ones and its equations are
those of the two borders read at moved sections. -/
theorem gluedBorder_mk {m n m' n' : ℕ} (ψ : Fin m → ℝ × ℝ → Fin d → ℂ)
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (ψ' : Fin m' → ℝ × ℝ → Fin d → ℂ) (Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n' → ℝ)
    (M' : Matrix (Fin n') (Fin m') ℝ) (T : ℝ) :
    gluedBorder (⟨m, n, ψ, Q, M⟩ : StripBorder d) ⟨m', n', ψ', Q', M'⟩ T =
      ⟨m + m', n + n',
        Fin.append (fun j => stripShift (-T) (ψ j)) (fun j => stripShift T (ψ' j)),
        fun u => Fin.append (Q (stripShift T u)) (Q' (stripShift (-T) u)),
        Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (M' i₂) j) i⟩ :=
  rfl

/-- A form of the strip read at a section moved by `T` is one functional of `W^{1,4}`, continuous
in `T`. -/
theorem exists_movingForm {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ stripForms d) :
    ∃ ℓ : ℝ → StripW d →L[ℝ] ℝ, Continuous ℓ ∧
      ∀ (T : ℝ) (u : sectionSubmodule d), q (stripShift T (u : ℝ × ℝ → Fin d → ℂ)) =
        ℓ T ((realisation d).emb u) := by
  obtain ⟨p, ℓ₀, hp, rfl⟩ := hq
  refine ⟨fun T => ℓ₀.comp (evaluation d (p.1, p.2 - T)), ?_, fun T u => ?_⟩
  · exact ((ContinuousLinearMap.compL ℝ (StripW d) (Fin d → ℂ) ℝ) ℓ₀).continuous.comp
      (continuousOn_evaluation d |>.comp_continuous
        (continuous_const.prodMk (continuous_const.sub continuous_id)) fun T => ⟨hp.1, mem_univ _⟩)
  · show ℓ₀ _ = ℓ₀ (evaluation d _ _)
    rw [evaluation_emb d (q := (p.1, p.2 - T)) ⟨hp.1, mem_univ _⟩]
    rfl

/-- Glued borders that move continuously and stay framings transport with the sign one. -/
theorem transportSign_gluedBorder (ha : IsGeneric a) (hc : IsGeneric c) {g : ℝ → ℝ}
    (hgc : Continuous g) {P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a c (P τ)) (hsc : IsSupContinuous P (Icc 0 1))
    (f f' : StripBorder d)
    (hf : ∀ j, f.ψ j ∈ stripTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d)
    (hf' : ∀ j, f'.ψ j ∈ stripTargets d) (hQ' : ∀ i, (fun u => f'.Q u i) ∈ stripForms d)
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1, IsModelFraming (gluedBorder f f' (g τ)) (P τ)) :
    TransportSign (fun τ => modelOperator (P τ)) (stripSections d) (stripTargets d) (stripForms d)
      (gluedBorder f f' (g 0)) (gluedBorder f f' (g 1)) 1 := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  choose ℓ hℓc hℓ using fun i => exists_movingForm (hQ i)
  choose ℓ' hℓc' hℓ' using fun i => exists_movingForm (hQ' i)
  let e : ℝ → Fin (m + m') → StripE d := fun τ => Fin.append
    (fun j => (realisation d).tgt ⟨stripShift (-g τ) (ψ j), stripShift_mem_stripTargets _ (hf j)⟩)
    (fun j => (realisation d).tgt ⟨stripShift (g τ) (ψ' j), stripShift_mem_stripTargets _ (hf' j)⟩)
  let l : ℝ → Fin (n + n') → StripW d →L[ℝ] ℝ := fun τ =>
    Fin.append (fun i => ℓ i (g τ)) (fun i => ℓ' i (-g τ))
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (realisation d).Realises (modelOperator (P τ)) (modelMap d (P τ)) :=
    fun τ hτ => (stripModel d).realises a c _ ha hc (hP τ hτ)
  have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (modelMap d (P τ)) :=
    fun τ hτ => (stripModel d).isFredholm a c _ ha hc (hP τ hτ)
  have h3 : ContinuousOn (fun τ => modelMap d (P τ)) (Icc 0 1) :=
    (stripModel d).continuousOn _ _ a c ha hc hP hsc
  rw [gluedBorder_mk, gluedBorder_mk]
  have hh := Realisation.transportSign_of_varying (W := StripW d) (E := StripE d) (realisation d)
    (Dt := fun τ => modelOperator (P τ)) (Lt := fun τ => modelMap d (P τ))
    (ψ := fun τ => Fin.append (fun j => stripShift (-g τ) (ψ j))
      (fun j => stripShift (g τ) (ψ' j)))
    (Q := fun τ w => Fin.append (Q (stripShift (g τ) w)) (Q' (stripShift (-g τ) w)))
    (M := fun _ => Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
        (fun i₂ => Fin.addCases 0 (M' i₂) j) i)
    (eψ := e) (ℓ := l) h1 h2 h3
  refine hh (fun τ hτ => ?_) ?_ ?_ ?_ ?_ continuousOn_const
  · rw [← gluedBorder_mk]
    exact hfr τ hτ
  · intro τ _ j
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j <;> simp [e]
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [e, Fin.append_left]
      exact ((continuous_targetEmb_stripShift four_ne_top ⟨ψ j, hf j⟩).comp hgc.neg).continuousOn
    · simp only [e, Fin.append_right]
      exact ((continuous_targetEmb_stripShift four_ne_top ⟨ψ' j, hf' j⟩).comp hgc).continuousOn
  · intro τ _ i w
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [l, Fin.append_left]
      exact hℓ i (g τ) w
    · simp only [l, Fin.append_right]
      exact hℓ' i (-g τ) w
  · refine continuousOn_pi.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [l, Fin.append_left]
      exact ((hℓc i).comp hgc).continuousOn
    · simp only [l, Fin.append_right]
      exact ((hℓc' i).comp hgc.neg).continuousOn

/-- **Moving glued borders.**  On an interval of times on which the glued border is a framing, the
orientation of the glued potential in it is constant. -/
theorem IsModelSign.gluedBorder_eq (ha : IsGeneric a) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a c sgn) (hS : IsPotential a b S) (hR : IsStatic a b R S)
    (hS' : IsPotential b c S') (hR' : IsStatic b c R S') (f f' : StripBorder d)
    (hf : ∀ j, f.ψ j ∈ stripTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d)
    (hf' : ∀ j, f'.ψ j ∈ stripTargets d) (hQ' : ∀ i, (fun u => f'.Q u i) ∈ stripForms d)
    {u v : ℝ} (hu : |R| < u) (hv : |R| < v)
    (hfr : ∀ T ∈ uIcc u v, IsModelFraming (gluedBorder f f' T) (glueField S S' T)) :
    sgn (glueField S S' v) (gluedBorder f f' v) = sgn (glueField S S' u) (gluedBorder f f' u) := by
  set g : ℝ → ℝ := fun τ => u + τ * (v - u) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
  have hgm : MapsTo g (Icc 0 1) (uIcc u v) := fun τ hτ => by
    rcases le_total u v with hle | hle
    · rw [uIcc_of_le hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.1], by simp only [hg]; nlinarith [hτ.2]⟩
    · rw [uIcc_of_ge hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.2], by simp only [hg]; nlinarith [hτ.1]⟩
  have hlow : ∀ T ∈ uIcc u v, |R| < T := fun T hT => (lt_min hu hv).trans_le hT.1
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a c (glueField S S' (g τ)) := fun τ hτ =>
    hS.glue hR hS' hR' (hlow _ (hgm hτ))
  have hsc : IsSupContinuous (fun τ => glueField S S' (g τ)) (Icc 0 1) :=
    (hR.isSupContinuous_glueField hR' hS hS').comp hgc.continuousOn (mapsTo_univ _ _)
  have hts := transportSign_gluedBorder ha hc hgc hP hsc f f' hf hQ hf' hQ'
    fun τ hτ => hfr _ (hgm hτ)
  have key := h.transport _ _ _ 1 hP hsc (hfr _ (hgm (left_mem_Icc.2 zero_le_one)))
    (hfr _ (hgm (right_mem_Icc.2 zero_le_one))) hts
  simpa [hg] using key

end FloerAnalysis.Orientation
