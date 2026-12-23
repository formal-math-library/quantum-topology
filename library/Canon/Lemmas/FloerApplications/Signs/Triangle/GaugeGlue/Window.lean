/-
Framings of the operators on the triangle that are seen away from the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.CornerGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.CompactFraming

/-!
# Framings in a window of the triangle

Right-hand sides that vanish near the three corners are dense and bijective bordered extensions
form an open set, so the normal forms, and the operators of representatives at a complex family,
have framings that are seen in a window away from the corners.

## Main definitions

* `FarFloer.Signs.IsTriangleWindowed`: a border that is seen in a window.

## Main results

* `FarFloer.Signs.exists_isTriangleFraming_windowed`: for normal forms.
* `FarFloer.Signs.IsTriangleGauge.exists_framing_windowed`: for representatives.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (exists_scaleMul puncturedMeasure puncturedDensity measurable_puncturedDensity
  one_le_puncturedDensity)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  IsOverTriangle triangleTargets triangleSections triangleForms triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The vectors of the border vanish beyond the time `ρ` at the two ends and before `-ρ` at the
middle corner, and its equations read nothing there. -/
structure IsTriangleWindowed (b : StripBorder d) (ρ : ℝ) : Prop where
  vector : ∀ j, ∀ q ∈ triangleStrip, ρ ≤ |q.2| ∨ (cornerCoordinate q).2 ≤ -ρ → b.ψ j q = 0
  equation : ∀ i, ∃ (q : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    q ∈ triangleStrip ∧ |q.2| < ρ ∧ -ρ < (cornerCoordinate q).2 ∧
      (fun u => b.Q u i) = fun u => ℓ (u q)

/-- A larger window is a window. -/
theorem IsTriangleWindowed.mono {b : StripBorder d} {ρ ρ' : ℝ} (h : IsTriangleWindowed b ρ)
    (hρ : ρ ≤ ρ') : IsTriangleWindowed b ρ' :=
  ⟨fun j q hq h' => h.vector j q hq (h'.imp hρ.trans fun h'' => h''.trans (neg_le_neg hρ)),
    fun i => let ⟨q, ℓ, hq, h1, h2, hl⟩ := h.equation i
      ⟨q, ℓ, hq, h1.trans_le hρ, (neg_le_neg hρ).trans_lt h2, hl⟩⟩

/-- A border read in another field is seen in the same window. -/
theorem IsTriangleWindowed.changeBorder {b : StripBorder d} {ρ : ℝ} (h : IsTriangleWindowed b ρ)
    (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsTriangleWindowed (changeBorder G H b) ρ := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  refine ⟨fun j q hq h' => ?_, fun i => ?_⟩
  · show H q (ψ j q) = 0
    have e : ψ j q = 0 := h.vector j q hq h'
    rw [e, map_zero]
  · obtain ⟨q, ℓ, hq, h1, h2, hl⟩ := h.equation i
    replace hl : ∀ u, Q u i = ℓ (u q) := congrFun hl
    exact ⟨q, ℓ.comp (G q), hq, h1, h2, funext fun u => hl _⟩

/-- A right-hand side that vanishes near the origin and beyond a time vanishes outside a
window. -/
theorem exists_vanishing_window {f : ℝ × ℝ → Fin d → ℂ} (h0 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), f y = 0) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ q ∈ triangleStrip, (cornerCoordinate q).2 ≤ -ρ → f q = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨Rs, -, hRs⟩ := exists_forall_cornerCoordinate_small
  obtain ⟨R₀, hR₀⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  refine ⟨max 1 (max Rs R₀), le_max_left _ _, fun q hq hc => hball ?_⟩
  obtain ⟨-, e, -, -⟩ := hRs q hq
    (by linarith [le_max_right 1 (max Rs R₀), le_max_left Rs R₀])
  have hn := hR₀ (cornerCoordinate q) (by
    linarith [le_max_right 1 (max Rs R₀), le_max_right Rs R₀])
  rw [e] at hn
  rwa [dist_zero_right]

/-- **Right-hand sides that vanish near the three corners are dense.** -/
theorem dense_windowed_targets :
    Dense {e : TriangleE d | ∃ f : triangleTargetSubmodule d,
      (∃ ρ : ℝ, ∀ q ∈ triangleStrip, ρ ≤ |q.2| ∨ (cornerCoordinate q).2 ≤ -ρ →
        (f : ℝ × ℝ → Fin d → ℂ) q = 0) ∧ (triangleSpaces d).tgt f = e} := by
  obtain ⟨M, hd, hM⟩ := exists_scaleMul (E := Fin d → ℂ) (μ := volume.restrict strip)
    (p := (4 : ENNReal)) (measurable_puncturedDensity {0}) (one_le_puncturedDensity {0})
    FloerAnalysis.Orientation.two_lt_four.le FloerAnalysis.Orientation.four_ne_top
  have hs : Dense {F : Lp (Fin d → ℂ) 4 (volume.restrict strip) | ∃ g : ℝ × ℝ → Fin d → ℂ,
      F =ᵐ[volume.restrict strip] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), g y = 0} := by
    refine Metric.dense_iff.2 fun F ε hε => ?_
    obtain ⟨g, hgc, hg, hgd⟩ := (Lp.memLp F).exist_eLpNorm_sub_le
      FloerAnalysis.Orientation.four_ne_top Fact.out (show 0 < ε / 3 by positivity)
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨φ, hφ, hφ0, hφb, A, -, hfar, hAμ⟩ :=
      exists_cutoff (finite_singleton (0 : ℝ × ℝ)) C (half_pos hε)
    set g' : ℝ × ℝ → Fin d → ℂ := fun y => φ y • g y with hg'
    have hg'c : HasCompactSupport g' := hgc.mono fun y hy h0 => hy (by simp [g', h0])
    have hg'm : MemLp g' 4 (volume.restrict strip) :=
      (hφ.smul hg).continuous.memLp_of_hasCompactSupport hg'c
    refine ⟨hg'm.toLp g', Metric.mem_ball.2 ?_, g', hg'm.coeFn_toLp, hg'c, hφ.smul hg, ?_⟩
    · rw [dist_comm, Lp.dist_def]
      refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (b := ε / 3 + ε / 2) (by positivity)
        ?_) (by linarith)
      rw [eLpNorm_congr_ae (g := (⇑F - g) + (g - g')) ?_]
      · refine (eLpNorm_add_le ((Lp.aestronglyMeasurable F).sub hg.continuous.aestronglyMeasurable)
          (hg.continuous.aestronglyMeasurable.sub (hφ.smul hg).continuous.aestronglyMeasurable)
            Fact.out).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add hgd (le_trans (eLpNorm_mono (g := A.indicator fun _ => C) fun y => ?_)
          hAμ)
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy, Real.norm_of_nonneg hC0, Pi.sub_apply]
          refine le_of_eq_of_le (congrArg norm (show g y - φ y • g y = (1 - φ y) • g y by
            simp [sub_smul])) ?_
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hφb y)).trans (hC y)
        · simp [hfar y hy, indicator_of_notMem hy]
      · filter_upwards [hg'm.coeFn_toLp] with y hy
        simp [hy]
    · filter_upwards [hφ0 0 rfl] with y hy
      simp [g', hy]
  refine (hd.dense_image M.continuous hs).mono ?_
  rintro _ ⟨F, ⟨g, hFg, hgc, hg, hg0⟩, rfl⟩
  refine ⟨⟨_, indicator_weight_smul_mem_targets hgc hg⟩, ?_, Lp.ext ?_⟩
  · obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball 0
    obtain ⟨ρ, -, hρ⟩ := exists_vanishing_window (f := g) hg0
    refine ⟨max ρ R, fun q hq h => ?_⟩
    have e : g q = 0 := by
      rcases h with h | h
      · refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have h1 := mem_ball_zero_iff.1 (hR hm)
        have h2 : |q.2| ≤ ‖q‖ := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le q)
        linarith [le_max_right ρ R]
      · exact hρ q hq (by linarith [le_max_left ρ R])
    show triangleStrip.indicator (fun x => triangleWeight x • g x) q = 0
    rw [indicator_of_mem hq, e, smul_zero]
  · refine (triangleTargetEmb_ae_eq (p := (4 : ENNReal))
      FloerAnalysis.Orientation.four_ne_top _).trans (EventuallyEq.symm ?_)
    refine (hM F).trans ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _ :
        puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict strip).ae_le hFg, ae_mem_openStrip]
      with x h₁ hx
    have hx' := openStrip_subset_triangleStrip hx
    rw [h₁, indicator_of_mem hx', scaleRatio, smul_smul,
      div_mul_cancel₀ _ (triangleWeight_pos hx'.2).ne']
    rfl

variable {a b c : Fin d → ℝ}

/-- **Framings of normal forms seen in a window exist.** -/
theorem exists_isTriangleFraming_windowed (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsTrianglePotential a b c S) :
    ∃ (f : StripBorder d) (ρ : ℝ), IsTriangleFraming f S ∧ IsTriangleWindowed f ρ := by
  have hR := realises_triangleModelMap ha hb hc hS
  have hL := isFredholm_triangleModelMap hS ha hb hc
  obtain ⟨b₀, hb₀⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨m, n, ψ, Q, M⟩ := b₀
  obtain ⟨ℓ, hℓ⟩ := (triangleSpaces d).exists_borderForms hb₀.2.1
  set e : Fin m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨ψ j, hb₀.1 j⟩
  have h0 := ((triangleSpaces d).isFraming_iff hR hL (⟨m, n, ψ, Q, M⟩ : StripBorder d) hb₀.1
    hb₀.2.1 ℓ hℓ).1 hb₀
  have hopen := (ContinuousLinearEquiv.isOpen (E := TriangleW d × (Fin m → ℝ))
    (F := TriangleE d × (Fin n → ℝ)) (𝕜 := ℝ)).mem_nhds
      ⟨ContinuousLinearEquiv.ofBijective (bordered (triangleModelMap d S) e ℓ M)
        (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((continuous_bordered_vectors (triangleModelMap d S) ℓ M).continuousAt.preimage_mem_nhds hopen)
  choose w hwb hw using fun j => Metric.dense_iff.1 dense_windowed_targets (e j) ε hε
  choose f hρ hfw using hw
  choose R hR' using hρ
  choose q lq hq hlq using hb₀.2.1
  obtain ⟨A, hA⟩ := hball (show w ∈ Metric.ball e ε from
    (dist_pi_lt_iff hε).2 fun j => Metric.mem_ball.1 (hwb j))
  set P := (∑ j, |R j|) + (∑ i, (|(q i).2| + |(cornerCoordinate (q i)).2|)) + 1 with hP
  refine ⟨⟨m, n, fun j => (f j : ℝ × ℝ → Fin d → ℂ), Q, M⟩, P,
    ((triangleSpaces d).isFraming_iff hR hL
      (⟨m, n, fun j => (f j : ℝ × ℝ → Fin d → ℂ), Q, M⟩ : StripBorder d)
      (fun j => (f j).2) hb₀.2.1 ℓ hℓ).2 ?_, fun j p hp h => hR' j p hp ?_, fun i =>
      ⟨q i, lq i, hq i, ?_, ?_, hlq i⟩⟩
  · show Function.Bijective (bordered (triangleModelMap d S)
      (fun j => (triangleSpaces d).tgt ⟨f j, (f j).2⟩) ℓ M)
    have e : (↑A : TriangleW d × (Fin m → ℝ) →L[ℝ] TriangleE d × (Fin n → ℝ)) =
        bordered (triangleModelMap d S) w ℓ M := hA
    rw [show (fun j => (triangleSpaces d).tgt ⟨f j, (f j).2⟩) = w from funext hfw, ← e]
    exact A.bijective
  all_goals
    have h2 : (0 : ℝ) ≤ ∑ i, (|(q i).2| + |(cornerCoordinate (q i)).2|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h3 : (0 : ℝ) ≤ ∑ j, |R j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  · have h1 := (le_abs_self (R j)).trans (Finset.single_le_sum
      (f := fun j => |R j|) (fun k _ => abs_nonneg _) (Finset.mem_univ j))
    exact h.imp (fun h' => by linarith) fun h' => by linarith
  · have h1 := Finset.single_le_sum (f := fun i => |(q i).2| + |(cornerCoordinate (q i)).2|)
      (fun k _ => by positivity) (Finset.mem_univ i)
    linarith [abs_nonneg (cornerCoordinate (q i)).2]
  · have h1 := Finset.single_le_sum (f := fun i => |(q i).2| + |(cornerCoordinate (q i)).2|)
      (fun k _ => by positivity) (Finset.mem_univ i)
    linarith [abs_nonneg (q i).2, neg_abs_le (cornerCoordinate (q i)).2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Framings of the operator of a representative seen in a window exist.** -/
theorem IsTriangleGauge.exists_framing_windowed (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    ∃ (f : StripBorder d) (ρ : ℝ), f.IsFraming (triangleOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d) ∧ IsTriangleWindowed f ρ := by
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  obtain ⟨g, ρ, hg, hgw⟩ :=
    exists_isTriangleFraming_windowed ha hb hc (hG.isTrianglePotential hr hK)
  set C := hG.change hr hK
  have hI := hG.intertwines hr hK
  have hout : InvOn (fieldMul G) C.out (triangleTargetSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
      (triangleTargetSubmodule d) := by
    refine ⟨fun u hu => funext fun p => ?_, fun u hu => funext fun p => ?_⟩ <;>
      by_cases hp : p ∈ triangleStrip
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) _
    · simp [C, IsTriangleGauge.change, hu.1 p hp]
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hp)) _
    · simp [C, IsTriangleGauge.change, hu.1 p hp]
  have hback : InvOn (fieldMul fun p => Ring.inverse (G p)) C.back
      (triangleSectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (triangleSectionSubmodule d) := by
    refine ⟨fun u hu => funext fun p => ?_, fun u hu => funext fun p => ?_⟩ <;>
      by_cases hp : p ∈ triangleStrip
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hp)) _
    · simp [C, IsTriangleGauge.change, hu.1.1 p hp]
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) _
    · simp [C, IsTriangleGauge.change, hu.1.1 p hp]
  let C' : SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) :=
    { out := fieldMul G
      back := fieldMul fun p => Ring.inverse (G p)
      bijOn_out := C.bijOn_out.symm hout.symm
      bijOn_back := C.bijOn_back.symm hback.symm
      form_mem := by
        rintro q ⟨p, ℓ, hp, rfl⟩
        exact ⟨p, ℓ.comp (Ring.inverse (G p)), hp, rfl⟩
      exists_form := by
        rintro q' ⟨p, ℓ, hp, rfl⟩
        refine ⟨_, ⟨p, ℓ.comp (G p), hp, rfl⟩, fun u _ => ?_⟩
        simp only [ContinuousLinearMap.comp_apply, fieldMul_apply]
        rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hG.isUnit hp)]
        rfl }
  have hI' : C'.Intertwines (triangleModelOperator (gaugePotential r G))
      (triangleOperator r K) := by
    refine ⟨hI.isLinearMap', fun u hu => ?_, fun u hu => ?_⟩
    · rw [hI.eq u hu]
      exact C.bijOn_out.mapsTo (hI.mapsTo _ (C.bijOn_back.mapsTo hu))
    · show triangleOperator r K u = fieldMul G (triangleModelOperator (gaugePotential r G)
        (fieldMul (fun p => Ring.inverse (G p)) u))
      rw [hI.eq _ (C'.bijOn_back.mapsTo hu)]
      show _ = fieldMul G (C.out (triangleOperator r K
        (C.back (fieldMul (fun p => Ring.inverse (G p)) u))))
      rw [hback.2 hu]
      exact (hout.1 (hI.mapsTo u hu)).symm
  exact ⟨_, ρ, C'.isFraming hI' hg, hgw.changeBorder (fun p => Ring.inverse (G p)) G⟩

end FarFloer.Signs
