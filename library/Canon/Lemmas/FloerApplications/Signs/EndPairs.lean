/-
The direction of the solutions at the ends, from charts.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerApplications.Signs.MemberEndSign
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces

/-!
# The signs of the ends in joined charts

Let a family of paths join `J₀` to `J₁`, and let a rigid disc of an end path and a solution with
bijective linearisation follow one another in joined chart families, where the disc is onto with
kernel of dimension one.  An injective half line of solutions that breaks into them runs, in the
coordinates of positive sign, in the direction of the product of their signs when the disc comes
first, and against it when it comes second.  Nothing is assumed of the target beyond this, so the
statements serve pointed and based diagrams alike.

## Main results

* `FarFloer.Signs.forall_isDirectedAt_diskSign_memberSign_of_charts`: the disc first.
* `FarFloer.Signs.forall_isDirectedAt_memberSign_diskSign_of_charts`: the disc second.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)

noncomputable section

namespace FarFloer.Signs

/-- The section of a disk is the one with its values on the strip. -/
theorem isSectionOf_of_eqOn {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    {ξ ζ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (h : EqOn (CR.rep ζ) (fun q => Ψ (q, stripForm u q)) HeegaardFloer.strip) :
    IsSectionOf Φ ρ ζ u :=
  (Orientation.eq_of_rep_eqOn fun _ hq =>
    (h hq).trans (hξ.eq_inverse hc hq).2 : ζ = ξ) ▸ hξ

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E] {e : X → E}
  {x y v : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) v} {φ : WhitneyClass Tα Tβ (x : X) y}
  {ψ : WhitneyClass Tα Tβ (y : X) v} {r q : C(closedBall (0 : ℂ) 1, X)}
  {O : Set C(closedBall (0 : ℂ) 1, X)} {T₀ l₀ : ℝ} {γ : ℝ → discs K Tα Tβ (x : X) v χ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₂ : ℝ}
  {ξ₁ ξ₂ : StripSections d p}

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hS : IsStraightJoining Tα Tβ K T) (h : IsPathJoining K J₀ J₁ T) (hp : 2 < p) (hp' : p ≠ ⊤)
  (he : Topology.IsEmbedding e)
  (hsmooth : ∀ τ : ℝ, ∀ w ∈ discs (fun t => K (t + τ)) Tα Tβ (x : X) v χ,
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) v)
  (hC : GLUB.IsOrientingFamily (positiveCoordinates (a := x) (a' := v) o p K χ))
  (hj : GLUB.IsJoinedChart Tα Tβ (x : X) y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  (hχ : juxtapose φ ψ = χ) (hc : ContinuousOn γ (Ioi l₀)) (hi : InjOn γ (Ioi l₀))
include hI hF hS h hp hp' he hsmooth hC hj hχ hc hi

/-- **A disc of `J₀` and a solution.** -/
theorem forall_isDirectedAt_diskSign_memberSign_of_charts (hJm : J₀ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₀ ∈ 𝒥)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ) (hrO : r ∈ O)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) r (x : X) y) (hne : ∃ z z', r z ≠ r z')
    (hξ₁ : IsSectionOf Φ₁ ρ ξ₁ r) (hb₁ : ∀ a, ‖CR.rep ξ₁ a‖ ≤ ρ / 4)
    (hdisc : ∀ {Kj : ℝ} (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj)
      (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)),
      GLUB.IsClampedChart c Φ₁ J₀ R (ρ / 2) →
      ∀ (w : StripSections d p) (hw : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun a => Ψ₁ (a, stripForm r a)) →
      Function.Surjective (c.deriv hW.jets hw) ∧
        Module.finrank ℝ (c.deriv hW.jets hw).ker = 1)
    (hq : q ∈ discs K Tα Tβ (y : X) v ψ) (hsmq : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) q)
    (hendsq : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) q (y : X) v)
    (hξ₂ : IsSectionOf Φ₂ ρ ξ₂ q) (hb₂ : ∀ a, ‖CR.rep ξ₂ a‖ ≤ ρ / 4)
    (hab : IsStripCoeff univ ρ R₂ (familyLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hbij : ∀ ξ : StripSections d p, IsSectionOf Φ₂ ρ ξ q →
      Function.Bijective (fderiv ℝ (equation Φ₂ K) ξ))
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e r) (stripCurve e q) ε
      (-(T₀ + l)) 0 (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (o.diskSign (x := x) (y := y) J₀ φ O * memberSign (a := y) (b := v) o K ψ q) l := by
  have hbot : K (-T) = J₀ := h.eq_bot (-T) le_rfl
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hr
  obtain ⟨hqW, hqψ, -, -⟩ := (mem_discs_iff h).1 hq
  have hρ := hj.fst.radius_pos
  have hn₁ := fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha
  have hn₂ := fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₁, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hj.fst
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends hne hn₁ (hdisc hW)
  have hT' := le_max_left T (R + 1)
  have hR' := le_max_right T (R + 1)
  obtain ⟨c, hcf⟩ := exists_isClampedFamily hj.snd h hT' hR' hab p
    (half_pos hρ) (half_lt_self hρ)
  have hc₂ := hcf.isFamilyCoefficients hj.snd h hT' hR' (half_lt_self hρ)
  obtain ⟨P₂, rfl, hrank, hsec₂, -, hsmall₂⟩ := exists_piece_of_member (hW := hW) hp hp' hj.snd h
    hc₂ (half_lt_self hρ) hq hsmq hendsq hn₂ hbij
  have hjoin := isJoined_disc_member hj h hT' hR' (half_lt_self hρ) hP.isClamped hcf hP.small
    hsmall₂
  have hc₁ := isFamilyCoefficients_of_isClampedChart hj.fst (half_lt_self hρ) hP.isClamped
  have hsec₁ := isSectionOf_of_eqOn hj.fst hξ₁ hP.rep_sol
  obtain ⟨hsur, hker⟩ := hdisc hW P₁.coeff hP.isClamped P₁.sol P₁.inBall (by
      filter_upwards [hW.coeFn_jets P₁.sol, CR.rep_ae_eq P₁.sol,
        ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
      exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P₁ hc₁] at hsur hker
  have hL : IsStraightJoining Tα Tβ (fun _ => J₀) 0 := hS.of_path ⟨-T, hbot⟩ 0
  obtain ⟨p₀, hp₀, ℓ, s, hs₀, hder, hb, hsign⟩ := exists_diskSign_eq_familySign (o := o) (a := x)
    (b := y) hI hF hp hp' hL hJm hs hj.fst (half_lt_self hρ) hr hsm hends
    (by
      obtain ⟨z, z', hz⟩ := hne
      by_contra! hne'
      exact hz (by rw [hne' z, hne' z']))
    hO hrO P₁ hc₁ hsec₁ hsur hker
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hball⟩ := P₂.exists_isControlledBall_sol
  have : Subsingleton (Fin P₂.rank → ℝ) := by rw [hrank]; infer_instance
  have hd₂ := isDecayingSection_rep hj.snd hsmq hendsq hsec₂
  have hfr := isFraming_noBorder_of_mem_ball (a := y) (a' := v) hF hS hp hp' hj.snd hc₂ hball
    (mem_ball_self hδ₂) hd₂
  have e0 : (fun t => K (t + 0)) = K := by simp
  have hrep := isMemberRep_chartMember (τ := 0) hS hj.snd hq hd₂ (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  rw [hsign, memberSign_eq (a := y) (b := v) (o := o) hI hF hS.toIsTamedJoining hrep
    (by rw [e0]; exact hfr)]
  rw [e0, ← hbot] at *
  exact forall_isDirectedAt_disc_member (o := o) (a := x) (a' := y) (a'' := v)
    (u₁ := ⟨r, hrW⟩) (u₂ := ⟨q, hqW⟩) (T₀ := T₀) hI hF hS hp hp' hsmooth
    hC hj (half_lt_self hρ) hjoin (isDecayingSection_rep hj.fst hsm hends hsec₁) hd₂
    (fun z hz => hsec₁.2 z hz) (fun z hz => hsec₂.2 z hz) hrφ hqψ hχ
    ⟨Ioo_subset_Icc_self hp₀.1, hp₀.2⟩ hs₀ hc hi hc₁ hc₂ hrank
    hb hder (fun ε hε => (hsp ε hε).mono fun _ hl => (GLUA.isSplicedAt_comp_isometry hisom).1 hl) hl

/-- **A solution and a disc of `J₁`.** -/
theorem forall_isDirectedAt_memberSign_diskSign_of_charts (hJm : J₁ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₁ ∈ 𝒥)
    (hq : q ∈ discs K Tα Tβ (x : X) y φ) (hsmq : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) q)
    (hendsq : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) q (x : X) y)
    (hξ₁ : IsSectionOf Φ₁ ρ ξ₁ q) (hb₁ : ∀ a, ‖CR.rep ξ₁ a‖ ≤ ρ / 4)
    (hab : IsStripCoeff univ ρ R₂ (familyLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hbij : ∀ ξ : StripSections d p, IsSectionOf Φ₁ ρ ξ q →
      Function.Bijective (fderiv ℝ (equation Φ₁ K) ξ))
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₁ Tα Tβ (y : X) v ψ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₁ Tα Tβ (y : X) v ψ) (hrO : r ∈ O)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) r (y : X) v) (hne : ∃ z z', r z ≠ r z')
    (hξ₂ : IsSectionOf Φ₂ ρ ξ₂ r) (hb₂ : ∀ a, ‖CR.rep ξ₂ a‖ ≤ ρ / 4)
    (hdisc : ∀ {Kj : ℝ} (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj)
      (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)),
      GLUB.IsClampedChart c Φ₂ J₁ R (ρ / 2) →
      ∀ (w : StripSections d p) (hw : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun a => Ψ₂ (a, stripForm r a)) →
      Function.Surjective (c.deriv hW.jets hw) ∧
        Module.finrank ℝ (c.deriv hW.jets hw).ker = 1)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e q) (stripCurve e r) ε
      0 (T₀ + l) (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (-(memberSign (a := x) (b := y) o K φ q * o.diskSign (x := y) (y := v) J₁ ψ O)) l := by
  have htop : K T = J₁ := h.eq_top T le_rfl
  obtain ⟨hJc, hrW, hrψ, hhol⟩ := id hr
  obtain ⟨hqW, hqφ, -, -⟩ := (mem_discs_iff h).1 hq
  have hρ := hj.fst.radius_pos
  have hn₁ := fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha
  have hn₂ := fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₂, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hj.snd
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends hne hn₂ (hdisc hW)
  have hT' := le_max_left T (R + 1)
  have hR' := le_max_right T (R + 1)
  obtain ⟨c, hcf⟩ := exists_isClampedFamily hj.fst h hT' hR' hab p
    (half_pos hρ) (half_lt_self hρ)
  have hc₁ := hcf.isFamilyCoefficients hj.fst h hT' hR' (half_lt_self hρ)
  obtain ⟨P₁, rfl, hrank, hsec₁, -, hsmall₁⟩ := exists_piece_of_member (hW := hW) hp hp' hj.fst h
    hc₁ (half_lt_self hρ) hq hsmq hendsq hn₁ hbij
  have hjoin := isJoined_member_disc hj h hT' hR' (half_lt_self hρ) hcf hP.isClamped hsmall₁
    hP.small
  have hc₂ := isFamilyCoefficients_of_isClampedChart hj.snd (half_lt_self hρ) hP.isClamped
  have hsec₂ := isSectionOf_of_eqOn hj.snd hξ₂ hP.rep_sol
  obtain ⟨hsur, hker⟩ := hdisc hW P₂.coeff hP.isClamped P₂.sol P₂.inBall (by
      filter_upwards [hW.coeFn_jets P₂.sol, CR.rep_ae_eq P₂.sol,
        ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
      exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P₂ hc₂] at hsur hker
  have hL : IsStraightJoining Tα Tβ (fun _ => J₁) 0 := hS.of_path ⟨T, htop⟩ 0
  obtain ⟨p₀, hp₀, ℓ, s, hs₀, hder, hb, hsign⟩ := exists_diskSign_eq_familySign (o := o) (a := y)
    (b := v) hI hF hp hp' hL hJm hs hj.snd (half_lt_self hρ) hr hsm hends
    (by
      obtain ⟨z, z', hz⟩ := hne
      by_contra! hne'
      exact hz (by rw [hne' z, hne' z']))
    hO hrO P₂ hc₂ hsec₂ hsur hker
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hball⟩ := P₁.exists_isControlledBall_sol
  have : Subsingleton (Fin P₁.rank → ℝ) := by rw [hrank]; infer_instance
  have hd₁ := isDecayingSection_rep hj.fst hsmq hendsq hsec₁
  have hfr := isFraming_noBorder_of_mem_ball (a := x) (a' := y) hF hS hp hp' hj.fst hc₁ hball
    (mem_ball_self hδ₁) hd₁
  have e0 : (fun t => K (t + 0)) = K := by simp
  have hrep := isMemberRep_chartMember (τ := 0) hS hj.fst hq hd₁ (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  rw [hsign, memberSign_eq (a := x) (b := y) (o := o) hI hF hS.toIsTamedJoining hrep
    (by rw [e0]; exact hfr)]
  rw [e0, ← htop] at *
  exact forall_isDirectedAt_member_disc (o := o) (a := x) (a' := y) (a'' := v)
    (u₁ := ⟨q, hqW⟩) (u₂ := ⟨r, hrW⟩) (T₀ := T₀) hI hF hS hp hp' hsmooth
    hC hj (half_lt_self hρ) hjoin hd₁ (isDecayingSection_rep hj.snd hsm hends hsec₂)
    (fun z hz => hsec₁.2 z hz) (fun z hz => hsec₂.2 z hz) hqφ hrψ hχ
    ⟨Ioo_subset_Icc_self hp₀.1, hp₀.2⟩ hs₀ hc hi hc₁ hc₂ hrank
    hb hder (fun ε hε => (hsp ε hε).mono fun _ hl => (GLUA.isSplicedAt_comp_isometry hisom).1 hl) hl

end FarFloer.Signs
