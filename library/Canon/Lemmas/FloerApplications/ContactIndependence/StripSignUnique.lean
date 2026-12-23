/-
A strip of a family has at most one sign.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberLinearization
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# The sign of a strip of a family is unique

A family cut off at a time is again a tamed joining, and the times of cutting and the scalings
towards the complex structure together give a square of Fredholm operators.  So the transport
along the cuts gives the orientation that the system gives to the operator of the family, which
depends neither on the framing at the early path nor on the linearisation along the strip.

## Main definitions

* `FarFloer.ContactIndependence.cutClock`: the time at which a cut family is read.
* `FarFloer.ContactIndependence.familyPaths`: the paths of a family over the strip.

## Main results

* `FarFloer.ContactIndependence.isTamedJoining_cutClock`: cutting off keeps tamed joinings.
* `FarFloer.ContactIndependence.familySign_eq_mul_of_cutPath`: the cuts compute the orientation.
* `FarFloer.ContactIndependence.hasStripSign_unique`: a strip has at most one sign.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.ContactIndependence

/-- The time at which the family cut off at `c` reads the family. -/
def cutClock (c t : ℝ) : ℝ :=
  t + Real.smoothTransition (t - c) * (c - t)

/-- Up to the cut the clock runs. -/
theorem cutClock_of_le {c t : ℝ} (h : t ≤ c) : cutClock c t = t := by
  simp [cutClock, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- After one more unit of time the clock stands at the cut. -/
theorem cutClock_of_add_one_le {c t : ℝ} (h : c + 1 ≤ t) : cutClock c t = c := by
  simp [cutClock, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ t - c)]

/-- The clock stays below the time one unit after the cut. -/
theorem cutClock_le (c t : ℝ) : cutClock c t ≤ c + 1 := by
  rcases le_total t c with h | h
  · rw [cutClock_of_le h]
    linarith
  · rcases le_total (c + 1) t with h' | h'
    · rw [cutClock_of_add_one_le h']
      linarith
    · simp only [cutClock]
      nlinarith [Real.smoothTransition.nonneg (t - c)]

/-- After the cut the clock is past it. -/
theorem le_cutClock {c t : ℝ} (h : c ≤ t) : c ≤ cutClock c t := by
  simp only [cutClock]
  nlinarith [Real.smoothTransition.le_one (t - c)]

/-- The clock is smooth in the cut and the time. -/
theorem contDiff_cutClock : ContDiff ℝ ∞ fun a : ℝ × ℝ => cutClock a.1 a.2 :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_fst)).mul
    (contDiff_fst.sub contDiff_snd))

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- **Cutting off keeps tamed joinings.** -/
theorem isTamedJoining_cutClock (hK : IsTamedJoining Tα Tβ K T) (c : ℝ) :
    IsTamedJoining Tα Tβ (fun t => K (cutClock c t)) (|T| + |c| + 1) := by
  have h1 := abs_nonneg T
  have h2 := abs_nonneg c
  have h3 := le_abs_self T
  have h4 := le_abs_self c
  have h5 := neg_abs_le c
  refine ⟨fun t => hK.tamed _, fun t ht => ?_, fun t ht => ?_, fun z => ?_⟩
  · rw [cutClock_of_le (by linarith), cutClock_of_le (by linarith), hK.eq_bot t (by linarith),
      hK.eq_bot (-(|T| + |c| + 1)) (by linarith)]
  · rw [cutClock_of_add_one_le (by linarith), cutClock_of_add_one_le (by linarith)]
  · exact (hK.contDiffOn z).comp
      (f := fun a : ℝ × (ℝ × (Fin d → ℂ)) => (cutClock c a.1, a.2))
      ((contDiff_cutClock.comp (contDiff_const.prodMk contDiff_fst)).prodMk
        contDiff_snd).contDiffOn fun a ha => ⟨mem_univ _, ha.2⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X}

/-- The cuts and the scalings give structures that vary continuously, uniformly on the strip. -/
theorem isSupContinuous_cut (hK : IsTamedJoining Tα Tβ K (|T| + 1)) (hr : r.IsOver φ) :
    IsSupContinuous (fun z : ℝ × ℝ => familyLead r fun t =>
        Scaling.scaledPath (fun _ _ => z.2) (K (cutClock (sweepTime T z.1) t)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc := isContinuousFamily_const hr
  have hsw : Continuous fun z : ℝ × ℝ => sweepTime T z.1 := by
    unfold sweepTime
    fun_prop
  have hJ : ∀ z, ContinuousOn (fun a : ((ℝ × ℝ) × ℝ) × (ℝ × (Fin d → ℂ)) =>
      coefficients (Scaling.scaledPath (fun _ _ => a.1.1.2)
        (K (cutClock (sweepTime T a.1.1.1) a.1.2))) z a.2)
        ((S ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := fun z =>
    continuousOn_coefficients_scaled_of_coefficients (P := (ℝ × ℝ) × ℝ) (K := S ×ˢ univ)
      (J := fun a => K (cutClock (sweepTime T a.1.1) a.2)) (c := fun a => a.1.2) (z := z)
      ((hK.contDiffOn z).continuousOn.comp
        (f := fun a : ((ℝ × ℝ) × ℝ) × (ℝ × (Fin d → ℂ)) =>
          (cutClock (sweepTime T a.1.1.1) a.1.2, a.2))
        ((contDiff_cutClock.continuous.comp (((hsw.comp continuous_fst).comp
          continuous_fst).prodMk (continuous_snd.comp continuous_fst))).prodMk
            continuous_snd).continuousOn
        fun a ha => ⟨mem_univ _, ha.2⟩)
      (fun a _ => hK.tamed _) (continuous_snd.comp continuous_fst).continuousOn
      fun a ha => ha.1.2
  refine isSupContinuous_of_uniform_ends ?_ fun σ ε hε => ?_
  · have hl := continuousOn_lead_family (P := (ℝ × ℝ) × ℝ) (K := S ×ˢ univ) (r := fun _ => r)
      (x := (x : X)) (y := (y : X))
      (J := fun a : (ℝ × ℝ) × ℝ =>
        Scaling.scaledPath (fun _ _ => a.1.2) (K (cutClock (sweepTime T a.1.1) a.2)))
      (g := fun _ => (0 : ℝ)) continuousOn_const (fun _ _ => left_mem_Icc.2 zero_le_one)
      (fun _ _ => hr) hc hJ
    exact hl.comp (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1, a.2.2), a.2))
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        continuous_snd).continuousOn fun a ha => ⟨⟨ha.1, mem_univ _⟩, ha.2⟩
  · let e : ℝ × ℝ → ℝ := fun z => if σ = 1 then sweepTime T z.1 else -(|T| + 1)
    have he : Continuous e := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [e] using hsw
      · simpa [e] using continuous_const
    have hz : ∀ z, ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × (Fin d → ℂ)) =>
        coefficients (Scaling.scaledPath (fun _ _ => a.1.2) (K (e a.1))) z a.2)
          (S ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := fun z =>
      continuousOn_coefficients_scaled_of_coefficients (P := ℝ × ℝ) (K := S)
        (J := fun a => K (e a)) (c := fun a => a.2) (z := z)
        ((hK.contDiffOn z).continuousOn.comp
          (f := fun a : (ℝ × ℝ) × (ℝ × (Fin d → ℂ)) => (e a.1, a.2))
          ((he.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun a ha => ⟨mem_univ _, ha.2⟩)
        (fun a _ => hK.tamed _) continuous_snd.continuousOn fun a ha => ha.2
    obtain ⟨R, hR⟩ := exists_uniform_end_lead (r := fun _ => r) (x := (x : X)) (y := (y : X))
      (J := fun z : ℝ × ℝ => Scaling.scaledPath (fun _ _ => z.2) (K (e z)))
      (g := fun _ => (0 : ℝ)) continuousOn_const (fun _ _ => left_mem_Icc.2 zero_le_one)
      (fun _ _ => hr) hc hz hS σ hε
    have key : ∀ z ∈ S, ∀ t : ℝ, |T| + 3 ≤ ((σ : ℤ) : ℝ) * t →
        K (cutClock (sweepTime T z.1) t) = K (e z) := by
      intro z hz t ht
      have h1 : |sweepTime T z.1| ≤ |T| + 2 := by
        rw [sweepTime, abs_mul, abs_of_nonneg (show 0 ≤ |T| + 2 by positivity)]
        exact mul_le_of_le_one_left (by positivity)
          (abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [Units.val_one, Int.cast_one, one_mul] at ht
        simp [e, cutClock_of_add_one_le (show sweepTime T z.1 + 1 ≤ t by linarith)]
      · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ht
        rw [cutClock_of_le (by linarith), hK.eq_bot t (by linarith)]
        simp [e]
    refine ⟨max R (|T| + 3), fun z hz s hs t t' ht ht' => ?_⟩
    simp only [familyLead, key z hz t ((le_max_right _ _).trans ht),
      key z hz t' ((le_max_right _ _).trans ht')]
    exact hR z hz s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {f b : StripBorder d} {σ : ℤ}

/-- **The cuts compute the orientation of a joining**: transport along them from a framing at
the early path gives the sign of a framing of the joining. -/
theorem familySign_eq_mul_of_cutPath (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsTamedJoining Tα Tβ K (|T| + 1)) (hbot : ∀ t ≤ -(|T| + 1), K t = J) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥) (hr : r.IsOver φ)
    (hf : f.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb : b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => familyOperator r (cutPath (fun s t => K t s) T τ))
      (stripSections d) (stripTargets d) (stripForms d) f b σ) :
    familySign o φ r K b = σ * o.sign φ J r f := by
  have hJ : IsTamedPath Tα Tβ J := hbot (-(|T| + 1)) le_rfl ▸ hK.tamed _
  obtain ⟨g, hg⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨σ₁, h₁⟩ := hK.exists_transportSign_familyScaling hF hr g b
  obtain ⟨σ₀, h₀⟩ := (hJ.isTamedJoining 0).exists_transportSign_familyScaling hF hr g f
  have e₀ : o.sign φ J r f = σ₀ * o.sign φ (complexPath d X) r g :=
    (familySign_const hI hF hJ hJm hs hr hf).symm.trans
      (familySign_eq hI hF (hJ.isTamedJoining 0) hr hg h₀)
  rw [familySign_eq hI hF hK hr hg h₁, e₀, ← mul_assoc]
  congr 1
  let L : ℝ → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ t => K (cutClock (sweepTime T τ) t)
  have hL : ∀ τ, IsTamedJoining Tα Tβ (L τ) (|(|T| + 1)| + |sweepTime T τ| + 1) := fun τ =>
    isTamedJoining_cutClock hK _
  have hL0 : L 0 = fun _ => J := funext fun t => hbot _ <| (cutClock_le _ t).trans (by
    unfold sweepTime
    linarith [le_abs_self T])
  have hL1 : L 1 = K := funext fun t => by
    rcases le_total t (sweepTime T 1) with ht | ht
    · exact congrArg K (cutClock_of_le ht)
    · have h1 : |T| + 1 ≤ sweepTime T 1 := by
        unfold sweepTime
        linarith
      exact (hK.eq_top _ (h1.trans (le_cutClock ht))).trans (hK.eq_top t (h1.trans ht)).symm
  let D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun z => familyScaling r (L z.1) z.2
  let A : ℝ × ℝ → StripW d →L[ℝ] StripE d := fun z =>
    TR.linOperator (familyLead r fun t => Scaling.scaledPath (fun _ _ => z.2) (L z.1 t)) r.potential
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hS
  have hR : ∀ z ∈ S, (realisation d).Realises (D z) (A z) := fun z hz =>
    ((hL z.1).scaled hz.2).realises two_lt_four four_ne_top hF hr
  have hFr : ∀ z ∈ S, (A z).IsFredholm := fun z hz =>
    ((hL z.1).scaled hz.2).isFredholm two_lt_four four_ne_top hF hr
  have hA : ContinuousOn A S := by
    have hB := (hasUniformDerivBounds_coefficients hr (hK.tamed 0).1).2
    refine continuousOn_linOperator_of_isSupContinuous
      (fun z hz => (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).1.continuousOn)
      (fun _ _ => (hB.1 ()).continuousOn) (fun z hz => ?_) (isSupContinuous_cut hK hr)
      (isSupContinuous_potential (r := fun _ => r) (g := fun _ => (0 : ℝ)) continuousOn_const
        (fun _ _ => left_mem_Icc.2 zero_le_one) (isContinuousFamily_const hr))
    obtain ⟨C, -, hC⟩ := (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).uniform.exists_norm_le
    obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
    exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
      (hC' () q hq).trans (le_max_right _ _)⟩⟩
  have eD0 : ∀ τ, D (τ, 0) = r.operator (complexPath d X) := fun τ => familyScaling_zero r _
  have eD1 : ∀ τ, D (τ, 1) = fieldOperator (familyLead r (L τ)) r.potential := fun τ =>
    (hL τ).familyScaling_one r
  have eC : D (0, 1) = r.operator J := by
    rw [eD1, hL0, fieldOperator_familyLead_const]
  have eK : D (1, 1) = fieldOperator (familyLead r K) r.potential := by rw [eD1, hL1]
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d => D (0, 1) u :=
    (hL 0).isLinearMap_familyScaling hF hr (right_mem_Icc.2 zero_le_one)
  have t₂ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun t => D (0, t)) (D' := fun t => D (t, 1)) hlin rfl (by rw [eC]; exact hf)
    (transportSign_congr (fun t _ u _ => by simp only [D, hL0]) h₀)
    (transportSign_congr (fun t _ u _ => by
      rw [eD1]
      exact congrFun (familyOperator_eq_fieldOperator r (L t)) u) hσ)
  let γ₀ : ℝ → ℝ × ℝ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1)
  let γ₁ : ℝ → ℝ × ℝ := fun t => (1, t)
  let H : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1) • γ₀ p.2 + p.1 • γ₁ p.2
  have hγ₀ : Continuous γ₀ := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun t ht => by
      subst ht
      norm_num
  have hHc : Continuous H := ((continuous_const.sub continuous_fst).smul
    (hγ₀.comp continuous_snd)).add (continuous_fst.smul ((continuous_const.prodMk
      continuous_id).comp continuous_snd))
  have hHm : MapsTo H S S := fun p hp => by
    refine ((convex_Icc _ _).prod (convex_Icc _ _)) ?_ ?_ (sub_nonneg.2 hp.1.2) hp.1.1
      (sub_add_cancel 1 p.1)
    · simp only [γ₀]
      split
      · exact ⟨left_mem_Icc.2 zero_le_one, by linarith [hp.2.1], by linarith⟩
      · exact ⟨⟨by linarith, by linarith [hp.2.2]⟩, right_mem_Icc.2 zero_le_one⟩
    · exact ⟨right_mem_Icc.2 zero_le_one, hp.2⟩
  refine ((realisation d).transportSign_eq_of_square (D := fun p => D (H p))
    (L := fun p => A (H p)) (fun p hp => hR _ (hHm hp)) (fun p hp => hFr _ (hHm hp))
    (hA.comp hHc.continuousOn hHm) (f0 := g) (f1 := b) (fun s _ => ?_) (fun s _ => ?_)
    (transportSign_congr (fun t _ u _ => ?_) t₂)
    (transportSign_congr (fun t _ u _ => ?_) h₁)).symm.trans (mul_comm _ _)
  · have e : H (s, 0) = (s, 0) := by simp [H, γ₀, γ₁]
    show g.IsFraming (D (H (s, 0))) _ _ _
    rw [e, eD0]
    exact hg
  · have e : H (s, 1) = (1, 1) := by norm_num [H, γ₀, γ₁]
    show b.IsFraming (D (H (s, 1))) _ _ _
    rw [e, eK]
    exact hb
  · simp only [H, γ₀, sub_zero, one_smul, zero_smul, add_zero]
    split <;> rfl
  · simp only [H, γ₁, sub_self, one_smul, zero_smul, zero_add, D, hL1]

/-- The paths of a family over the strip, completed by the path `J` off the strip. -/
def familyPaths (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun t s => if s ∈ Icc (0 : ℝ) 1 then K s t else J s

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The completion does not change the operators. -/
theorem familyOperator_familyPaths (r : StripRep d X) (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    familyOperator r (fun s t => familyPaths K J t s) = familyOperator r K := by
  funext ξ p
  simp only [familyOperator, StripRep.operator]
  split
  · next hp => simp only [familyPaths, if_pos hp.1]
  · rfl

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- The paths of a family of nearly symmetric structures form a tamed joining. -/
theorem isTamedJoining_familyPaths
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K) :
    IsTamedJoining (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (familyPaths K J₀)
      (|T| + 1) := by
  have hT := le_abs_self T
  refine ⟨fun t => D.isTamedPath ⟨⟨fun s hs p v => ?_, ?_⟩, fun s hs x hx v => ?_,
    fun s hs p hp v w hv he => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun z => ?_⟩
  · simp only [familyPaths, if_pos hs]
    exact hK.1.1 s hs t p v
  · exact (hK.1.2.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
      contMDiff_snd).contMDiffOn fun a ha => ⟨⟨ha.1, mem_univ t⟩, mem_univ _⟩).congr
      fun a ha => by simp only [familyPaths, if_pos ha.1, Function.comp_apply]
  · simp only [familyPaths, if_pos hs]
    exact (hK.2 s hs t).1.1.2.2.1 0 (left_mem_Icc.2 zero_le_one) x hx v
  · simp only [familyPaths, if_pos hs] at he
    exact (hK.2 s hs t).1.1.2.2.2 0 (left_mem_Icc.2 zero_le_one) p hp v w hv he
  · funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [familyPaths, if_pos hs]
      rw [(hK.2 s hs t).2.1 (by linarith), (hK.2 s hs _).2.1 (by linarith)]
    · simp only [familyPaths, if_neg hs]
  · funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [familyPaths, if_pos hs]
      rw [(hK.2 s hs t).2.2 (by linarith), (hK.2 s hs _).2.2 (by linarith)]
    · simp only [familyPaths, if_neg hs]
  · refine ((contDiffOn_coefficients_family (J := fun w : ℝ × ℝ => K w.1 w.2) hK.1.2 z).comp
      (f := fun a : ℝ × (ℝ × (Fin (D.genus + 1 - 1) → ℂ)) => ((a.2.1, a.1), a.2.2))
      (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun a ha => ⟨⟨ha.2.1, mem_univ _⟩, ha.2.2⟩).congr fun a ha => ?_
    simp only [coefficients, familyPaths, if_pos ha.2.1]
    rfl

/-- **A strip of a family of nearly symmetric structures has at most one sign.** -/
theorem hasStripSign_unique {o : D.Orientations}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K)
    {x y : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)} {ε ε' : ℤ}
    (h : HasStripSign o J₀ K T φ u ε) (h' : HasStripSign o J₀ K T φ u ε') : ε = ε' := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hL := isTamedJoining_familyPaths hK
  set L := familyPaths K J₀
  obtain ⟨P₀, ⟨-, -, -, hdiag, -, -, hg⟩, hP₀⟩ := D.exists_isNearlySymmetric
  have hscaled : ∀ {P : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct},
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric P →
      ∀ c ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
        D.metric (Scaling.scaledPath (fun _ _ => c) P) := fun hP c hc =>
    Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hP contMDiffOn_const fun _ _ _ => hc
  have hI : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (complexPath (D.genus + 1 - 1) D.SymProduct) :=
    scaledPath_zero (d := D.genus + 1 - 1) (X := D.SymProduct) (fun _ => P₀) ▸
      hscaled hP₀ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hJ, -, r, f, σ, hr, hm, hl, hb, hf, hσ, rfl⟩ := h
  obtain ⟨-, -, r', f', σ', hr', hm', hl', hb', hf', hσ', rfl⟩ := h'
  have hT := le_abs_self T
  have hbot : ∀ t ≤ -(|T| + 1), L t = J₀ := fun t ht => funext fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [L, familyPaths, if_pos hs]
      exact (hK.2 s hs t).2.1 (by linarith)
    · simp only [L, familyPaths, if_neg hs]
  have hop : ∀ q : StripRep (D.genus + 1 - 1) D.SymProduct,
      familyOperator q (fun s t => L t s) = familyOperator q K := fun q =>
    familyOperator_familyPaths q K J₀
  have hlin : ∀ q : StripRep (D.genus + 1 - 1) D.SymProduct, IsFamilyLinearization q K →
      IsFamilyLinearization q fun s t => L t s := by
    intro q hq ξ hξ p hp
    have hs : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    have := hq ξ hξ p hp
    rw [hop]
    simpa only [L, familyPaths, if_pos hs, pathInChart] using this
  have hfr : ∀ {q : StripRep (D.genus + 1 - 1) D.SymProduct},
      (emptyBorder _).IsFraming (familyOperator q K) (stripSections _) (stripTargets _)
        (stripForms _) →
      (emptyBorder _).IsFraming (fieldOperator (familyLead q L) q.potential) (stripSections _)
        (stripTargets _) (stripForms _) := fun {q} hq => by
    rw [← familyOperator_eq_fieldOperator, hop]
    exact hq
  have hsweep : ∀ q : StripRep (D.genus + 1 - 1) D.SymProduct, ∀ τ,
      familyOperator q (cutPath (fun s t => L t s) T τ) = familyOperator q (cutPath K T τ) :=
    fun q τ => by
      funext ξ p
      simp only [familyOperator, StripRep.operator, cutPath, cutFamily]
      split
      · next hp => simp only [L, familyPaths, if_pos hp.1]
      · rfl
  have hs := hscaled hJ
  rw [← familySign_eq_mul_of_cutPath (o := o) hI hF hL hbot hJ hs hr hf (hfr hb)
      (transportSign_congr (fun τ _ v _ => by rw [hsweep]) hσ),
    ← familySign_eq_mul_of_cutPath (o := o) hI hF hL hbot hJ hs hr' hf' (hfr hb')
      (transportSign_congr (fun τ _ v _ => by rw [hsweep]) hσ')]
  have key := Continuation.familySign_eq_of_isFamilyLinearization (o := o) (c := 0) hI hF hL hr hr'
    (fun p hp => by rw [sub_zero, hm p hp, hm' p hp]) (hlin r hl) (by simpa using hlin r' hl')
    (hfr hb)
  have e : (emptyBorder (D.genus + 1 - 1)).transport (r.reframe r' 0) (r'.reframe r (-0)) =
      emptyBorder (D.genus + 1 - 1) := by
    simp only [emptyBorder, Border.transport]
    rw [show (fun j : Fin 0 => r.reframe r' 0 j.elim0) = Fin.elim0 from funext fun j => j.elim0]
  rw [e] at key
  simpa only [sub_zero] using key.symm

end Diagram

end FarFloer.ContactIndependence

end
