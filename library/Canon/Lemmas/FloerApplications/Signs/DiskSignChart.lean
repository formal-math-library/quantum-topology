/-
The sign of a rigid disc read in a chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalPiece
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.TranslationNonzero
import Canon.Lemmas.FloerAnalysis.GLUB.PieceOfDisc
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation

/-!
# The sign of a rigid disc in a chart

At a regular disc of index one that is a piece in a chart family the velocity of translation
spans the kernel.  A form that is positive on it at some point completes the linearised equation
to a bijection, grows with positive speed along the disc moved in time, and its border has for
the joining constant in time the sign of the disc.

## Main results

* `FarFloer.Signs.exists_velocity_section`: the velocity as an element of the kernel.
* `FarFloer.Signs.frame_chartVelocity`: it is the velocity in the frame of the section.
* `FarFloer.Signs.exists_diskSign_eq_familySign`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The velocity in the frame.**  At a point of the open strip the frame of the representative
of a section carries the velocity in the chart to the derivative in time of its map. -/
theorem frame_chartVelocity {x y : X} (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {f : ℝ × ℝ → Fin d → ℂ} (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, f q))
    (hfW : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧ Ψ (q, stripForm u q) = f q)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) HeegaardFloer.strip)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (memberRep Φ K f).frame q (GLUB.chartVelocity Ψ (stripForm u) q) =
      fderiv ℝ (fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) ((memberRep Φ K f).map q)
        ((memberRep Φ K f).map q')) q (0, 1) := by
  have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hU : HeegaardFloer.strip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  set z := (memberRep Φ K f).map q
  have hzu : z = stripForm u q := (map_memberRep q).trans (hu q hqs).symm
  have hzs : stripForm u q ∈ (chartAt (Fin d → ℂ) z).source := hzu ▸ mem_chart_source _ z
  have hev : (fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) z ((memberRep Φ K f).map q')) =ᶠ[𝓝 q]
      fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u q') :=
    mem_of_superset hU fun q' hq' => by
      show extChartAt 𝓘(ℝ, Fin d → ℂ) z ((memberRep Φ K f).map q') = _
      simp only [map_memberRep, hu q' hq']
  rw [hev.fderiv_eq]
  have hgd : DifferentiableAt ℝ (fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u q')) q :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hzs).comp q
        ((hf.contMDiffAt hU).mdifferentiableAt (by simp)))
  have hshift : HasDerivAt (fun τ : ℝ => ((q.1, q.2 + τ) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_add q.2)
  have h1 : HasDerivAt (fun τ : ℝ => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u (q.1, q.2 + τ)))
      (fderiv ℝ (fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u q')) q (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u q'))
      (0 : ℝ) (by simpa using hgd.hasFDerivAt) hshift
  obtain ⟨-, hvel⟩ := GLUB.contDiffOn_chartVelocity hc hf fun q hq => (hfW q hq).1
  obtain ⟨hd, hin⟩ := hvel q hqs
  obtain ⟨hW₀, hΨ₀⟩ := hfW q hqs
  have hV : (q, f q) ∈ V := hΨ₀ ▸ (hc.right_inv _ hW₀).1
  have hdiff := Transverse.mdifferentiableAt_chart hc hV
  have hzs' : Φ (q, f q) ∈ (chartAt (Fin d → ℂ) z).source := hu q hqs ▸ hzs
  have hgΦ : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (q, f q) :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hzs').comp _ hdiff)
  have hpair : HasDerivAt (fun τ : ℝ => (q, Ψ (q, stripForm u (q.1, q.2 + τ))))
      ((0 : ℝ × ℝ), GLUB.chartVelocity Ψ (stripForm u) q) 0 :=
    (hasDerivAt_const (0 : ℝ) q).prodMk hd
  have h2 : HasDerivAt (fun τ : ℝ => extChartAt 𝓘(ℝ, Fin d → ℂ) z (stripForm u (q.1, q.2 + τ)))
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (q, f q)
        ((0 : ℝ × ℝ), GLUB.chartVelocity Ψ (stripForm u) q)) 0 := by
    refine (HasFDerivAt.comp_hasDerivAt (l := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (0 : ℝ)
      (by simpa [hΨ₀] using hgΦ.hasFDerivAt) hpair).congr_of_eventuallyEq ?_
    filter_upwards [hin] with τ hτ
    show _ = extChartAt 𝓘(ℝ, Fin d → ℂ) z (Φ (q, Ψ (q, stripForm u (q.1, q.2 + τ))))
    rw [(hc.right_inv _ hτ).2]
  rw [h1.unique h2]
  have h3 := congrArg (fun D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      D (GLUB.chartVelocity Ψ (stripForm u) q))
    (Transverse.frameInChart_chartRep (J := K q.2) hc hV hzs')
  simp only [StripRep.frameInChart, Transverse.map_chartRep, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] at h3
  have key : ∀ w, w = z → ∀ v : Fin d → ℂ,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) w v = v := by
    rintro _ rfl v
    rw [mfderiv_extChartAt_self]
    rfl
  refine Eq.trans ?_ ((key _ ((hu q hqs).symm.trans hzu.symm) _).symm.trans h3)
  rw [frame_memberRep, Transverse.frame_chartRep]
  rfl

/-- **The velocity as an element of the kernel** at the zero of a piece that is a disc. -/
theorem exists_velocity_section {x y : X} (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (P : GLUA.Piece hW)
    (hco : IsFamilyCoefficients P.coeff Φ (fun _ => J) r) (hξ : IsSectionOf Φ ρ P.sol u) :
    ∃ k : StripSections d p, fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol k = 0 ∧
      EqOn (CR.rep k) (GLUB.chartVelocity Ψ (stripForm u)) HeegaardFloer.strip := by
  have hfs := TR.contMDiffOn_stripForm_of_smooth hsm
  have hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ P.coeff.radius / 2 := fun q hq => by
    obtain ⟨h₁, h₂⟩ := hξ.eq_inverse hc hq
    refine ⟨h₁, h₂.symm ▸ ?_⟩
    exact GLUB.norm_rep_le_of_ae P.sol isOpen_univ (P.ae_norm_sol_le.mono fun _ h _ => h) q hq
      (mem_univ q)
  obtain ⟨sol, k, h, hjet, -, -, -, -, hk, hkv⟩ := GLUB.exists_zero_and_kernel_of_disc hc hJ hu
    hhol hsm hends hW P.coeff (hco.radius_eq ▸ hr)
    (fun q hq v hv => hco.a_eq q hq v (hco.radius_eq ▸ hv))
    (fun q hq v hv => hco.b_eq q hq v (hco.radius_eq ▸ hv)) hnear
  have hsol : sol = P.sol := Orientation.eq_of_rep_eqOn fun q hq =>
    (GLUB.rep_eqOn_chart hc (fun a ha => (hnear a ha).1) sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq).1.trans (hξ.eq_inverse hc hq).2
  subst hsol
  refine ⟨k, by rw [fderiv_equation_sol P hco]; exact hk, ?_⟩
  refine CR.rep_eqOn k (GLUB.contDiffOn_chartVelocity hc hfs
    fun q hq => (hnear q hq).1).1.continuousOn ?_
  filter_upwards [hW.coeFn_jets k, hkv] with q hq hq' using hq.1.symm.trans hq'

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {S : ℝ}

/-- **The sign of a rigid disc in a chart.** -/
theorem exists_diskSign_eq_familySign (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) (hr : r < ρ)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ z, u z ≠ (a : X))
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    (P : GLUA.Piece hW) (hco : IsFamilyCoefficients P.coeff Φ (fun _ => J) r)
    (hξ : IsSectionOf Φ ρ P.sol u)
    (hsurj : Function.Surjective (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol))
    (hker : Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol).ker = 1) :
    ∃ p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (v : ℝ), 0 < v ∧
      HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) v 0 ∧
      (Function.Bijective fun w : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol w, ℓ (CR.rep w p₀))) ∧
      o.diskSign J φ O = Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep P.sol))
        (fun _ => J) (evalBorder p₀ ℓ) := by
  obtain ⟨hJc, hwu, hφ, hhol⟩ := id hu
  have hfW := fun q hq => hξ.eq_inverse hc (q := q) hq
  have hfs := TR.contMDiffOn_stripForm_of_smooth hsm
  have hf := isDecayingSection_rep hc hsm hends hξ
  obtain ⟨k, hk, hkrep⟩ := exists_velocity_section hc hr hJc hwu hhol hsm hends P hco hξ
  obtain ⟨hks, hDk⟩ := kernel_mem_stripSections hp hp' hF hL hc hwu hf hξ.2 hk
  obtain ⟨p₀, hp₀, hv₀⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc hc hwu hne
    (StripDisc.contMDiffOn_stripForm hhol.1)
    fun q hq => (hfW q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  have hp₀s : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀, mem_univ _⟩
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (CR.rep k p₀)
    (norm_ne_zero_iff.2 (hkrep hp₀s ▸ hv₀))
  have hpos : 0 < ℓ (CR.rep k p₀) := by
    rw [hℓ]
    simpa using norm_pos_iff.2 (hkrep hp₀s ▸ hv₀)
  have hder : HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) (ℓ (CR.rep k p₀)) 0 := by
    rw [hkrep hp₀s]
    refine (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((GLUB.contDiffOn_chartVelocity hc hfs
      fun q hq => (hfW q hq).1).2 p₀ hp₀s).1).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun h => by
      simp [coordinate, FloerAnalysis.Continuation.stripForm_translate h u hp₀s]
  set L := fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol
  have : Module.Free ℝ L.ker := Module.Free.of_divisionRing ℝ _
  have hk0 : k ≠ 0 := fun h0 => hpos.ne' (by simp [h0])
  have hspan : ∀ w, L w = 0 → ∃ c : ℝ, c • k = w := fun w hw =>
    ((finrank_eq_one_iff_of_nonzero' ⟨k, hk⟩ fun h0 => hk0 (congrArg Subtype.val h0)).1 hker
      ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h
  have hbij : Function.Bijective fun w : StripSections d p => (L w, ℓ (CR.rep w p₀)) :=
    bijective_prod_of_ne_zero L.toLinearMap
      (Orientation.evalForm hp hp' (⟨p₀, hp₀s⟩ : HeegaardFloer.strip) ℓ).toLinearMap hsurj hk
      hspan hpos.ne'
  have hfr := hL.isFraming_memberRep_eval hp hp' hF hc hwu hf hξ.2 hp₀s hbij
  rw [Orientation.fieldOperator_familyLead_const] at hfr hDk
  have hr : (memberRep Φ (fun _ => J) (CR.rep P.sol)).IsOver φ := hφ ▸ hL.isOver hc hf hwu hξ.2
  have hlin : (memberRep Φ (fun _ => J) (CR.rep P.sol)).IsLinearization J := by
    refine Transverse.isLinearization_chartRep hc hJc hf.contDiffOn (fun q hq => hf.norm_lt hq)
      fun q hq => ?_
    have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    have hU : HeegaardFloer.strip ∈ 𝓝 q :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hev : CR.rep P.sol =ᶠ[𝓝 q] fun q' => Ψ (q', stripForm u q') :=
      mem_of_superset hU fun q' hq' => (hfW q' hq').2.symm
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact GLUB.chart_equation_of_flat_equation hc (hfs.contMDiffAt hU) (hfW q hqs).1
      (GLUB.flat_equation_of_isHolomorphicDisk hJc.1 hhol hq.1)
  have key : o.HasDiskSign J φ O
      (o.sign φ J (memberRep Φ (fun _ => J) (CR.rep P.sol)) (evalBorder p₀ ℓ)) :=
    ⟨hJm, hO, u, huO, _, _, Orientation.isSmoothlyOver_of_isOver hr, fun q hq => by
      rw [map_memberRep, Transverse.diskExtension_stripPoint, hξ.2 q hq], hlin, rfl, rfl, hfr,
      ⟨CR.rep k, hks, ⟨fun q hq => by
        rw [hkrep ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
        exact frame_chartVelocity hc hξ.2 (fun q hq => hfW q hq) hfs hq, hDk⟩,
      fun _ => hpos⟩, rfl⟩
  refine ⟨p₀, ⟨hp₀, mem_univ _⟩, ℓ, _, hpos, hder, hbij, ?_⟩
  rw [FloerAnalysis.Orientation.diskSign_eq o key,
    Orientation.familySign_const hI hF (hL.tamed 0) hJm hs hr hfr]

end FarFloer.Signs
