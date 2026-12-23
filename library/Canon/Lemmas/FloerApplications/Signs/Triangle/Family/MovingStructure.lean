/-
Representatives of one section over the triangle for a moving family of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.ParameterBounds

/-!
# Moving structures over the triangle

For a path of families of structures over the triangle whose coefficients in a chart family are
smooth in the parameter, the representatives of one section form a continuous family up to the
three ends, also where the paths of the structures at the ends move.

## Main results

* `FarFloer.Signs.isContinuousTriangleFamily_moving`: the continuity.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter HeegaardFloer FloerAnalysis Complex
open FarFloer.ContactIndependence (frameStructure cornerRep cornerPoint cornerDerivative scaleBy
  triangleSections IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {ρ R : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {H : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {f : ℝ × ℝ → Fin d → ℂ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The potential of a representative for a member of a family with parameters. -/
theorem potential_triangleRep_parameter (c : P) (p : ℝ × ℝ) (η : Fin d → ℂ) :
    (triangleRep Φ (H c) f).potential p η =
      fderiv ℝ (fun w => triangleLead Φ H p (c, w)) (f p) η
          (fderivWithin ℝ f HeegaardFloer.strip p (0, 1)) +
        fderiv ℝ (fun w => triangleZero Φ H p (c, w)) (f p) η :=
  potential_triangleRep_apply f p η

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Its potential at the middle corner. -/
theorem potential_cornerRep_parameter (c : P) (q : ℝ × ℝ) (η : Fin d → ℂ) :
    (cornerRep (triangleRep Φ (H c) f) (H c)).potential q η =
      Punctured.cornerFactor (triangleLead Φ H (cornerPoint q) (c, f (cornerPoint q)))
        (cornerDerivative q) ((triangleRep Φ (H c) f).potential (cornerPoint q) η) := by
  show scaleBy _ (frameStructure _ (H c) (cornerPoint q))
    ((triangleRep Φ (H c) f).potential (cornerPoint q) η) = _
  rw [scaleBy_conj, frameStructure_triangleRep]
  rfl

/-- The map and the frame of a representative do not depend on the structures. -/
theorem map_frame_triangleRep_congr (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    ((triangleRep Φ K f).map = (triangleRep Φ K' f).map ∧
      (triangleRep Φ K f).frame = (triangleRep Φ K' f).frame) ∧
    (cornerRep (triangleRep Φ K f) K).map = (cornerRep (triangleRep Φ K' f) K').map ∧
      (cornerRep (triangleRep Φ K f) K).frame = (cornerRep (triangleRep Φ K' f) K').frame := by
  have h₁ : (triangleRep Φ K f).map = (triangleRep Φ K' f).map :=
    funext fun q => (map_triangleRep (K := K) q).trans (map_triangleRep (K := K') q).symm
  have h₂ : (triangleRep Φ K f).frame = (triangleRep Φ K' f).frame :=
    funext fun q => (frame_triangleRep (K := K) q).trans (frame_triangleRep (K := K') q).symm
  exact ⟨⟨h₁, h₂⟩, congrArg (· ∘ cornerPoint) h₁, congrArg (· ∘ cornerPoint) h₂⟩

section Near

variable [ProperSpace P]
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} U ρ R (triangleLead Φ H) (triangleZero Φ H))
    (hf : f ∈ triangleSections d) {r : ℝ} (hr : r < ρ)
    (hfr : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ ≤ r)
include hab hf hr hfr

/-- Late in the strip the representatives for near parameters are near. -/
theorem exists_near_side {c₀ : P} (hc₀ : c₀ ∈ U) : ∃ T : ℝ, ∀ ε > 0, ∀ᶠ c in 𝓝 c₀,
    ∀ p ∈ HeegaardFloer.strip, T ≤ |p.2| →
      ‖(triangleRep Φ (H c) f).potential p - (triangleRep Φ (H c₀) f).potential p‖ < ε ∧
        ‖frameStructure (triangleRep Φ (H c) f) (H c) p -
          frameStructure (triangleRep Φ (H c₀) f) (H c₀) p‖ < ε := by
  obtain ⟨T, hT1, hT, -⟩ := exists_norm_section_le hf one_pos
  obtain ⟨B, hB0, δ, hδ, hB⟩ := exists_near_side_bounds hab hr hc₀
  refine ⟨T, fun ε hε => ?_⟩
  filter_upwards [ball_mem_nhds c₀ (lt_min hδ (show 0 < ε / (2 * B + 1) / 2 by positivity))]
    with c hc p hp hpT
  have hpT' : p ∈ FloerAnalysis.triangleStrip := ⟨hp, fun h => by
    rw [mem_singleton_iff.1 h, Prod.snd_zero, abs_zero] at hpT
    linarith⟩
  obtain ⟨h1, h2⟩ := hB c (ball_subset_ball (min_le_left _ _) hc) (f p) (hfr p hpT') p hpT'
  have hw : ‖fderivWithin ℝ f HeegaardFloer.strip p (0, 1)‖ ≤ 1 :=
    ((fderivWithin ℝ f HeegaardFloer.strip p).le_opNorm _).trans
      (mul_le_one₀ (hT p hp hpT).2 (norm_nonneg _) (by simp))
  have hsm : (2 * B + 1) * ‖c - c₀‖ ≤ ε / 2 := by
    have := ((mem_ball_iff_norm.1 hc).trans_le (min_le_right _ _)).le
    rw [div_right_comm, le_div_iff₀ (by positivity)] at this
    linarith
  have hn := norm_nonneg (c - c₀)
  refine ⟨(ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun η => ?_).trans_lt
    (half_lt_self hε), ?_⟩
  · rw [sub_apply, potential_triangleRep_parameter, potential_triangleRep_parameter]
    refine (h2 (hT1.trans hpT) _ η).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg η))
    refine le_trans ?_ hsm
    gcongr
    nlinarith
  · rw [frameStructure_triangleRep, frameStructure_triangleRep]
    refine h1.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
    refine le_trans ?_ hsm
    gcongr
    linarith

/-- Deep at the middle corner the representatives for near parameters are near. -/
theorem exists_near_corner {c₀ : P} (hc₀ : c₀ ∈ U) : ∃ T : ℝ, ∀ ε > 0, ∀ᶠ c in 𝓝 c₀,
    ∀ q ∈ HeegaardFloer.strip, T ≤ -q.2 →
      ‖(cornerRep (triangleRep Φ (H c) f) (H c)).potential q -
          (cornerRep (triangleRep Φ (H c₀) f) (H c₀)).potential q‖ < ε ∧
        ‖frameStructure (triangleRep Φ (H c) f) (H c) (cornerPoint q) -
          frameStructure (triangleRep Φ (H c₀) f) (H c₀) (cornerPoint q)‖ < ε := by
  obtain ⟨T, hT1, -, hT⟩ := exists_norm_section_le hf one_pos
  obtain ⟨B, hB0, δ, hδ, hB⟩ := exists_near_side_bounds hab hr hc₀
  obtain ⟨B', hB'0, δ', hδ', hB'⟩ := exists_near_corner_bounds hab hr hc₀
  refine ⟨max T (|R| + 3), fun ε hε => ?_⟩
  filter_upwards [ball_mem_nhds c₀ (lt_min (lt_min hδ hδ')
    (show 0 < ε / (B + 2 * B' + 1) / 2 by positivity))] with c hc q hq hqT
  have hq0 : q.2 < 0 := by linarith [(le_max_left _ _).trans hqT]
  have hp := (cornerPoint_mem hq hq0).1
  have hcδ := ball_subset_ball (min_le_left _ _) hc
  have h1 := (hB c (ball_subset_ball (min_le_left _ _) hcδ) (f (cornerPoint q)) (hfr _ hp) _ hp).1
  have h2 := hB' c (ball_subset_ball (min_le_right _ _) hcδ) (f (cornerPoint q)) (hfr _ hp) q hq
    (by linarith [(le_max_right _ _).trans hqT])
  have hw : ‖cornerDerivative q‖ * ‖fderivWithin ℝ f HeegaardFloer.strip (cornerPoint q) (0, 1)‖
      ≤ 1 := (norm_cornerDerivative_mul_le hq hq0 (differentiableWithinAt_strip hf.1.2.1 hp)).trans
        (hT q hq (by linarith [(le_max_left _ _).trans hqT])).2
  have hsm : (B + 2 * B' + 1) * ‖c - c₀‖ ≤ ε / 2 := by
    have := ((mem_ball_iff_norm.1 hc).trans_le (min_le_right _ _)).le
    rw [div_right_comm, le_div_iff₀ (by positivity)] at this
    linarith
  have hn := norm_nonneg (c - c₀)
  refine ⟨(ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun η => ?_).trans_lt
    (half_lt_self hε), ?_⟩
  · rw [sub_apply, potential_cornerRep_parameter, potential_cornerRep_parameter,
      potential_triangleRep_parameter, potential_triangleRep_parameter]
    refine (h2 _ η).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg η))
    refine le_trans ?_ hsm
    gcongr
    nlinarith
  · rw [frameStructure_triangleRep, frameStructure_triangleRep]
    refine h1.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
    refine le_trans ?_ hsm
    gcongr
    linarith

end Near

/-- Representatives with one map and one frame have a uniform end as soon as each of them has it and
late potentials for near times are near. -/
theorem hasUniformEnd_of_near {q : ℝ → StripRep d X} {z : X} {σ : ℤˣ}
    (hmap : ∀ τ, (q τ).map = (q 0).map) (hframe : ∀ τ, (q τ).frame = (q 0).frame)
    (hq : ∀ τ ∈ Icc (0 : ℝ) 1, StripRep.HasUniformEnd (fun _ => q τ) z σ)
    (hnear : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ T : ℝ, ∀ᶠ τ in 𝓝[Icc 0 1] τ₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, T ≤ ((σ : ℤ) : ℝ) * t →
        ‖(q τ).potential (s, t) - (q τ₀).potential (s, t)‖ < ε) :
    StripRep.HasUniformEnd q z σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := hq 0 h0 ε hε
  obtain ⟨R₂, hR₂⟩ := exists_settling_of_near (σ := σ) (f := fun τ p => (q τ).potential p)
    isCompact_Icc (fun τ hτ ε hε => (hq τ hτ ε hε).imp fun R' hR' s hs t t' ht ht' =>
      (hR' 0 h0 s hs t t' ht ht').2.2.2) hnear hε
  refine ⟨max R₁ R₂, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨b₁, b₂, b₃, -⟩ := hR₁ 0 h0 s hs t t' ((le_max_left _ _).trans ht)
    ((le_max_left _ _).trans ht')
  have e : (q τ).frameInChart z = (q 0).frameInChart z := funext fun p =>
    congrArg₂ (fun (a : X) (F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z) a).comp F) (congrFun (hmap τ) p) (congrFun (hframe τ) p)
  rw [hmap τ, e]
  exact ⟨b₁, b₂, b₃, hR₂ τ hτ s hs t t' ((le_max_right _ _).trans ht)
    ((le_max_right _ _).trans ht')⟩

/-- Tangent vectors with one foot and one coordinate agree. -/
theorem tangent_mk_congr {x x' : X} (hx : x = x') {v v' : Fin d → ℂ} (hv : v = v') :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) = ⟨x', v'⟩ := by
  subst hx hv
  rfl

/-- **The structures move.**  For a path of families in which the coefficients of a chart family are
smooth in the parameter, the representatives of one section form a continuous family as soon as
each of them does. -/
theorem isContinuousTriangleFamily_moving [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [ProperSpace P]
    {c : ℝ → P} {x y v : X}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} U ρ R (triangleLead Φ H) (triangleZero Φ H))
    (hf : f ∈ triangleSections d) {r : ℝ} (hr : r < ρ)
    (hfr : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ ≤ r) (hc : ContinuousOn c (Icc 0 1))
    (hcU : MapsTo c (Icc 0 1) U)
    (hbase : ∀ τ ∈ Icc (0 : ℝ) 1, IsContinuousTriangleFamily (fun _ => triangleRep Φ (H (c τ)) f)
      (fun _ => H (c τ)) x y v) :
    IsContinuousTriangleFamily (fun τ => triangleRep Φ (H (c τ)) f) (fun τ => H (c τ)) x y v := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hside : ∀ (σ : ℤˣ), ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ T : ℝ, ∀ᶠ τ in 𝓝[Icc 0 1] τ₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, T ≤ ((σ : ℤ) : ℝ) * t →
        ‖(triangleRep Φ (H (c τ)) f).potential (s, t) -
          (triangleRep Φ (H (c τ₀)) f).potential (s, t)‖ < ε ∧
        ‖frameStructure (triangleRep Φ (H (c τ)) f) (H (c τ)) (s, t) -
          frameStructure (triangleRep Φ (H (c τ₀)) f) (H (c τ₀)) (s, t)‖ < ε := by
    intro σ τ₀ hτ₀ ε hε
    obtain ⟨T, hT⟩ := exists_near_side hab hf hr hfr (hcU hτ₀)
    refine ⟨T, ((hc _ hτ₀).eventually (hT ε hε)).mono fun τ hτ s hs t ht =>
      hτ (s, t) ⟨hs, mem_univ _⟩ (ht.trans ?_)⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have hcorner : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ T : ℝ, ∀ᶠ τ in 𝓝[Icc 0 1] τ₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t →
        ‖(cornerRep (triangleRep Φ (H (c τ)) f) (H (c τ))).potential (s, t) -
          (cornerRep (triangleRep Φ (H (c τ₀)) f) (H (c τ₀))).potential (s, t)‖ < ε ∧
        ‖frameStructure (triangleRep Φ (H (c τ)) f) (H (c τ)) (cornerPoint (s, t)) -
          frameStructure (triangleRep Φ (H (c τ₀)) f) (H (c τ₀)) (cornerPoint (s, t))‖ < ε := by
    intro τ₀ hτ₀ ε hε
    obtain ⟨T, hT⟩ := exists_near_corner hab hf hr hfr (hcU hτ₀)
    exact ⟨T, ((hc _ hτ₀).eventually (hT ε hε)).mono fun τ hτ s hs t ht =>
      hτ (s, t) ⟨hs, mem_univ _⟩ (by simpa using ht)⟩
  have hstr : ∀ (σ : ℤˣ), (∀ τ ∈ Icc (0 : ℝ) 1, HasUniformStructure
      (fun _ : ℝ => triangleRep Φ (H (c τ)) f) (fun _ => H (c τ)) id σ) →
      HasUniformStructure (fun τ => triangleRep Φ (H (c τ)) f) (fun τ => H (c τ)) id σ :=
    fun σ hb ε hε => exists_settling_of_near (σ := σ)
      (f := fun τ p => frameStructure (triangleRep Φ (H (c τ)) f) (H (c τ)) p) isCompact_Icc
      (fun τ hτ ε hε => (hb τ hτ ε hε).imp fun R' hR' => hR' 0 h0)
      (fun τ₀ hτ₀ ε hε => (hside σ τ₀ hτ₀ ε hε).imp fun T hT => hT.mono fun τ hτ s hs t ht =>
        (hτ s hs t ht).2) hε
  have hcg := fun τ => map_frame_triangleRep_congr (Φ := Φ) (f := f) (H (c τ)) (H (c 0))
  refine ⟨(hbase 0 h0).1.congr fun a _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tangent_mk_congr (congrFun (hcg a.1).1.1 a.2.1)
      (DFunLike.congr_fun (congrFun (hcg a.1).1.2 a.2.1) a.2.2)
  · refine continuousOn_clm_apply.2 fun η => ?_
    exact ((continuousOn_parameter_term hab η).comp
      (f := fun a : ℝ × (ℝ × ℝ) => (c a.1, (a.2, f a.2),
        fderivWithin ℝ f HeegaardFloer.strip a.2 (0, 1)))
      ((hc.comp continuousOn_fst fun a ha => ha.1).prodMk ((continuousOn_snd.prodMk
        (hf.1.2.1.continuousOn.comp continuousOn_snd fun a ha => ha.2)).prodMk
          ((((hf.1.2.1.continuousOn_fderivWithin uniqueDiffOn_triangleStrip (by simp)).congr
            fun p hp => (fderivWithin_triangleStrip _ hp).symm).clm_apply
              continuousOn_const).comp continuousOn_snd fun a ha => ha.2)))
      fun a ha => ⟨hcU ha.1, ⟨ha.2, mem_ball_zero_iff.2 ((hfr _ ha.2).trans_lt hr)⟩,
        mem_univ _⟩).congr fun a _ => potential_triangleRep_parameter (c a.1) a.2 η
  · exact hasUniformEnd_of_near (fun τ => (hcg τ).1.1) (fun τ => (hcg τ).1.2)
      (fun τ hτ => (hbase τ hτ).2.2.1)
      fun τ₀ hτ₀ ε hε => (hside (-1) τ₀ hτ₀ ε hε).imp fun T hT => hT.mono fun τ hτ s hs t ht =>
        (hτ s hs t ht).1
  · exact hasUniformEnd_of_near (fun τ => (hcg τ).1.1) (fun τ => (hcg τ).1.2)
      (fun τ hτ => (hbase τ hτ).2.2.2.1)
      fun τ₀ hτ₀ ε hε => (hside 1 τ₀ hτ₀ ε hε).imp fun T hT => hT.mono fun τ hτ s hs t ht =>
        (hτ s hs t ht).1
  · exact hasUniformEnd_of_near (fun τ => (hcg τ).2.1) (fun τ => (hcg τ).2.2)
      (fun τ hτ => (hbase τ hτ).2.2.2.2.1)
      fun τ₀ hτ₀ ε hε => (hcorner τ₀ hτ₀ ε hε).imp fun T hT => hT.mono fun τ hτ s hs t ht =>
        (hτ s hs t ht).1
  · exact hstr (-1) fun τ hτ => (hbase τ hτ).2.2.2.2.2.1
  · exact hstr 1 fun τ hτ => (hbase τ hτ).2.2.2.2.2.2.1
  · exact fun ε hε => exists_settling_of_near (σ := -1)
      (f := fun τ p => frameStructure (triangleRep Φ (H (c τ)) f) (H (c τ)) (cornerPoint p))
      isCompact_Icc (fun τ hτ ε hε => ((hbase τ hτ).2.2.2.2.2.2.2 ε hε).imp fun R' hR' => hR' 0 h0)
      (fun τ₀ hτ₀ ε hε => (hcorner τ₀ hτ₀ ε hε).imp fun T hT => hT.mono fun τ hτ s hs t ht =>
        (hτ s hs t ht).2) hε

end FarFloer.Signs

end
