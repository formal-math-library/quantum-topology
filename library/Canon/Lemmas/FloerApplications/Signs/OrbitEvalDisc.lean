/-
Lemmas only: regular discs in chart families as evaluated pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerApplications.Signs.OrbitEndBall
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberPiece
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces

/-!
# Regular discs as evaluated pieces

A regular disc of index one that is a small section of a chart family is a piece normalised by
the value of a form at an interior point, positive on the velocity of translation, whose border
has the sign of its orbit.  Two consecutive ones are such pieces in joined chart families.  This
needs nothing of a diagram, so it serves pointed and based diagrams alike.

## Main results

* `FarFloer.Signs.exists_evalDisc_of_chart`: one disc.
* `FarFloer.Signs.exists_isEvalPair_of_joinedChart`: two discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b c : ↥(Tα ∩ Tβ)} {S : ℝ}

/-- **One disc.**  A regular disc of index one that is a small section of a chart family is a
piece normalised by an evaluation at an interior point that is positive on the velocity and has
the sign of the orbit. -/
theorem exists_evalDisc_of_chart (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
    {φ : WhitneyClass Tα Tβ (a : X) b} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ q q', u q ≠ u q')
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) (hr₀ : 0 < r) (hr : r < ρ)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ q, ‖CR.rep ξ q‖ ≤ r / 2)
    (hreg : ∀ (C : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), GLUB.IsClampedChart C Φ J R r →
      ∀ (w : StripSections d p) (h : C.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (C.deriv hW.jets h) ∧
        Module.finrank ℝ (C.deriv hW.jets h).ker = 1) :
    ∃ P : GLUA.Piece hW, GLUB.IsClampedChart P.coeff Φ J R r ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧
      IsDecayingSection ρ (CR.rep P.sol) ∧
      (∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep P.sol q)) ∧
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep P.sol q‖ ≤ r / 2) ∧
      ∃ p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
        (∃ g : (Fin P.rank → ℝ) → ℝ, Function.Bijective g ∧ ∀ w,
          g (P.functional w) = ℓ (CR.rep w p₀) ∧ ‖P.functional w‖ ≤ |ℓ (CR.rep w p₀)|) ∧
        Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep P.sol)) (fun _ => J)
            (evalBorder p₀ ℓ) = o.diskSign J φ O ∧
        ∃ k, HasDerivAt (fun h => Ψ (p₀, stripForm u (p₀.1, p₀.2 + h))) k 0 ∧ 0 < ℓ k := by
  obtain ⟨hJc, hwu, -, hhol⟩ := id hu
  have hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ r / 2 := fun q hq =>
    ⟨(hξ.eq_inverse hc hq).1, (hξ.eq_inverse hc hq).2.symm ▸ hb q⟩
  obtain ⟨P, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hc hr₀ hr hJc hwu hhol hsm hends hne
    hnear hreg
  have hco := isFamilyCoefficients_of_isClampedChart hc hr hP.isClamped
  have hsec : IsSectionOf Φ ρ P.sol u :=
    (Orientation.eq_of_rep_eqOn fun q hq => (hP.rep_sol hq).trans (hξ.eq_inverse hc hq).2 :
      P.sol = ξ) ▸ hξ
  obtain ⟨hsur, hker⟩ := hreg P.coeff hP.isClamped P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
    exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P hco] at hsur hker
  obtain ⟨p₀, hp₀, ℓ, v, hv, hder, hbij, hsign⟩ := exists_diskSign_eq_familySign (o := o)
    hI hF hp hp' hL hJm hs hc hr hu hsm hends
    (by
      obtain ⟨z, z', hz⟩ := hne
      by_contra! hne'
      exact hz (by rw [hne' z, hne' z']))
    hO huO P hco hsec hsur hker
  have hp₀' : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  rw [fderiv_equation_sol P hco] at hbij
  obtain ⟨Q, hQc, hQs, hfun⟩ := exists_evalPiece hp hp' P hp₀' ℓ hbij
  have hk := ((GLUB.contDiffOn_chartVelocity hc (contMDiffOn_stripForm_of_smooth hsm)
    fun q hq => (hnear q hq).1).2 p₀ hp₀').1
  have hval : ℓ (GLUB.chartVelocity Ψ (stripForm u) p₀) = v :=
    HasDerivAt.unique ((ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hk).congr_of_eventuallyEq
      (Eventually.of_forall fun h => by
        simp [coordinate, FloerAnalysis.Continuation.stripForm_translate h u hp₀'])) hder
  exact ⟨Q, hQc ▸ hP.isClamped, hQs ▸ hP.small, hQs ▸ isDecayingSection_rep hc hsm hends hsec,
    hQs ▸ hsec.2, hQs ▸ hP.norm_rep_le,
    p₀, hp₀, ℓ, hfun, hQs ▸ hsign.symm, _, hk, hval ▸ hv⟩

/-- **Two discs.**  Two consecutive regular discs of index one that are small sections of joined
chart families are evaluated pieces, with the signs of their orbits. -/
theorem exists_isEvalPair_of_joinedChart (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
    {φ₁ : WhitneyClass Tα Tβ (a : X) b} {φ₂ : WhitneyClass Tα Tβ (b : X) c}
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu₁ : u₁ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ₁)
    (hu₂ : u₂ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (b : X) c φ₂)
    (hsm₁ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₁)
    (hsm₂ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₂)
    (hends₁ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₁ (a : X) b)
    (hends₂ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₂ (b : X) c)
    (hne₁ : ∃ q q', u₁ q ≠ u₁ q') (hne₂ : ∃ q q', u₂ q ≠ u₂ q')
    {O₁ O₂ : Set C(closedBall (0 : ℂ) 1, X)}
    (hO₁ : O₁ ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ₁)
    (hO₂ : O₂ ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (b : X) c φ₂)
    (huO₁ : u₁ ∈ O₁) (huO₂ : u₂ ∈ O₂)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hj : GLUB.IsJoinedChart Tα Tβ (a : X) b c Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    {ξ₁ ξ₂ : StripSections d p} (hξ₁ : IsSectionOf Φ₁ ρ ξ₁ u₁) (hξ₂ : IsSectionOf Φ₂ ρ ξ₂ u₂)
    (hb₁ : ∀ q, ‖CR.rep ξ₁ q‖ ≤ ρ / 4) (hb₂ : ∀ q, ‖CR.rep ξ₂ q‖ ≤ ρ / 4)
    (hreg₁ : ∀ (C : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), GLUB.IsClampedChart C Φ₁ J R (ρ / 2) →
      ∀ (w : StripSections d p) (h : C.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₁ (q, stripForm u₁ q)) →
      Function.Surjective (C.deriv hW.jets h) ∧
        Module.finrank ℝ (C.deriv hW.jets h).ker = 1)
    (hreg₂ : ∀ (C : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), GLUB.IsClampedChart C Φ₂ J R (ρ / 2) →
      ∀ (w : StripSections d p) (h : C.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₂ (q, stripForm u₂ q)) →
      Function.Surjective (C.deriv hW.jets h) ∧
        Module.finrank ℝ (C.deriv hW.jets h).ker = 1) :
    ∃ (P₁ P₂ : GLUA.Piece hW) (p₁ p₂ : ℝ × ℝ) (ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ),
      IsEvalPair Tα Tβ (a : X) b c J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R (R + 1) (ρ / 2)
        P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂ ∧
      Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
        (evalBorder p₁ ℓ₁) = o.diskSign J φ₁ O₁ ∧
      Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
        (evalBorder p₂ ℓ₂) = o.diskSign J φ₂ O₂ ∧
      (∃ k, HasDerivAt (fun h => Ψ₁ (p₁, stripForm u₁ (p₁.1, p₁.2 + h))) k 0 ∧ 0 < ℓ₁ k) ∧
      ∃ k, HasDerivAt (fun h => Ψ₂ (p₂, stripForm u₂ (p₂.1, p₂.2 + h))) k 0 ∧ 0 < ℓ₂ k := by
  have hρ := hj.fst.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨P₁, hP₁, hs₁, hde₁, hmap₁, hsmall₁, p₁, hp₁, ℓ₁, hf₁, hsg₁, hk₁⟩ :=
    exists_evalDisc_of_chart (o := o) hI hF hp hp' hL hJm hs hu₁ hsm₁ hends₁ hne₁ hO₁ huO₁ hj.fst
      (half_pos hρ) hr hξ₁ (fun q => (hb₁ q).trans (by linarith)) hreg₁
  obtain ⟨P₂, hP₂, hs₂, hde₂, hmap₂, hsmall₂, p₂, hp₂, ℓ₂, hf₂, hsg₂, hk₂⟩ :=
    exists_evalDisc_of_chart (o := o) hI hF hp hp' hL hJm hs hu₂ hsm₂ hends₂ hne₂ hO₂ huO₂ hj.snd
      (half_pos hρ) hr hξ₂ (fun q => (hb₂ q).trans (by linarith)) hreg₂
  exact ⟨P₁, P₂, p₁, p₂, ℓ₁, ℓ₂,
    { chart := hj
      radius := hr
      small₁ := fun q hq => (hsmall₁ q hq).trans (by linarith)
      small₂ := fun q hq => (hsmall₂ q hq).trans (by linarith)
      joined := GLUB.isJoined_of_isJoinedChart hj hr hP₁ hP₂ hs₁ hs₂
      coeff₁ := isFamilyCoefficients_of_isClampedChart hj.fst hr hP₁
      coeff₂ := isFamilyCoefficients_of_isClampedChart hj.snd hr hP₂
      decay₁ := hde₁
      decay₂ := hde₂
      disk₁ := hu₁.2.1
      disk₂ := hu₂.2.1
      map₁ := hmap₁
      map₂ := hmap₂
      point₁ := hp₁
      point₂ := hp₂
      functional₁ := hf₁
      functional₂ := hf₂ },
    hsg₁, hsg₂, hk₁, hk₂⟩

end FarFloer.Signs

end
