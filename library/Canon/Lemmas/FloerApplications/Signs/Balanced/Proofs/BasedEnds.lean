/-
The direction of the solutions at the ends of a class of index one on a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedMembers
import Canon.Lemmas.FloerApplications.Signs.EndPairs

/-!
# The signs of the ends on a based diagram

A rigid regular disc of an end path of a family and a regular solution of index zero follow one
another.  An injective half line of solutions that breaks into them runs, in the coordinates of
positive sign, in the direction of the product of their signs when the disc comes first, and
against it when it comes second.

## Main results

* `FarFloer.Signs.forall_isDirectedAt_diskSign_memberSign_based`: the disc first.
* `FarFloer.Signs.forall_isDirectedAt_memberSign_diskSign_based`: the disc second.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

variable {D : BasedDiagram} {A : Based.AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {x y v : D.Generator}
  {χ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 v.1}
  {φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1}
  {ψ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1}
  {r q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {T₀ l₀ : ℝ}
  {γ : ℝ → discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 v.1 χ}

variable (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
  (hF : F.ExtendsLocally)
  (hS : IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T)
  (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
  (he : Topology.IsEmbedding e)
  (hC : GLUB.IsOrientingFamily (positiveCoordinates (a := x) (a' := v) o p K χ))
  (hχ : juxtapose φ ψ = χ) (hc : ContinuousOn γ (Ioi l₀)) (hi : InjOn γ (Ioi l₀))
include hI hF hS h hK hp hp' he hC hχ hc hi

/-- **A disc of `J₀` and a solution.** -/
theorem forall_isDirectedAt_diskSign_memberSign_based (hJm : J₀ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₀ ∈ 𝒥)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
      x.1 y.1 φ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D)
      (Based.TR.upperTorus D) x.1 y.1 φ)
    (hrO : r ∈ O) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r x.1 y.1)
    (hregr : IsRegularDisc p J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 r)
    (hq : q ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 ψ)
    (hregq : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 q)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e r) (stripCurve e q) ε
      (-(T₀ + l)) 0 (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (o.diskSign (x := x) (y := y) J₀ φ O * memberSign (a := y) (b := v) o K ψ q) l := by
  have hJ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  obtain ⟨-, hrW, hrφ, hhol⟩ := id hr
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    Based.Continuation.exists_joinedChart_disc_member h hK hp hp' hrW hhol hsm hends hregr hq hregq
  obtain ⟨hsmq, hendsq⟩ :=
    Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  exact forall_isDirectedAt_diskSign_memberSign_of_charts hI hF hS h hp hp' he
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    hC hj hχ hc hi hJm hs hr hO hrO hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ one_ne_zero hrW hrφ)
    hξ₁ hb₁
    (fun hW => Based.GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₀, hJ⟩) hp hp'
      (A.hasDiscIndex hp hp') hμ hr hregr hj.fst hW (half_lt_self hj.fst.radius_pos)
      fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha)
    hq hsmq hendsq hξ₂ hb₂ (Based.Continuation.isStripCoeff_of_joining h hK hj.snd)
    (fun ξ hξ => Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq
      hregq (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp
        hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1) hj.snd hξ)
    hsp hl

/-- **A solution and a disc of `J₁`.** -/
theorem forall_isDirectedAt_memberSign_diskSign_based (hJm : J₁ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₁ ∈ 𝒥)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1)
    (hq : q ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 φ)
    (hregq : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 q)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
      y.1 v.1 ψ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (Based.TR.lowerTorus D)
      (Based.TR.upperTorus D) y.1 v.1 ψ)
    (hrO : r ∈ O) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r y.1 v.1)
    (hregr : IsRegularDisc p J₁ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 r)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e q) (stripCurve e r) ε
      0 (T₀ + l) (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (-(memberSign (a := x) (b := y) o K φ q * o.diskSign (x := y) (y := v) J₁ ψ O)) l := by
  have hJ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨-, hrW, hrψ, hhol⟩ := id hr
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    Based.Continuation.exists_joinedChart_member_disc h hK hp hp' hq hregq hrW hhol hsm hends hregr
  obtain ⟨hsmq, hendsq⟩ :=
    Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  exact forall_isDirectedAt_memberSign_diskSign_of_charts hI hF hS h hp hp' he
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    hC hj hχ hc hi hJm hs hq hsmq hendsq hξ₁ hb₁
    (Based.Continuation.isStripCoeff_of_joining h hK hj.fst)
    (fun ξ hξ => Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq
      hregq (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp
        hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1) hj.fst hξ)
    hr hO hrO hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      y.2 hμ one_ne_zero hrW hrψ)
    hξ₂ hb₂
    (fun hW => Based.GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₁, hJ⟩) hp hp'
      (A.hasDiscIndex hp hp') hμ hr hregr hj.snd hW (half_lt_self hj.snd.radius_pos)
      fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha)
    hsp hl

end FarFloer.Signs
