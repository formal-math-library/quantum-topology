/-
The members of a regular family of a based diagram with their orientations and signs.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# Oriented members of a family of a based diagram

Let a family of paths of the data of a based diagram be regular at the solutions of a class.  In
index one the coordinates of positive sign then orient the solutions, and in index zero every
solution has the sign `1` or `-1`.  The families of paths of the data are straight joinings.

## Main results

* `FarFloer.Signs.isStraightJoining_based`: the families are straight joinings.
* `FarFloer.Signs.isOrientingFamily_positiveCoordinates_based`: the orientation in index one.
* `FarFloer.Signs.memberSign_eq_one_or_based`: the signs in index zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

/-- A path of the data of a based diagram is tamed for its two tori. -/
theorem isTamedPath_based {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    Orientation.IsTamedPath (Based.TR.lowerTorus D) (Based.TR.upperTorus D) J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
    D.isCurveFamily_upper
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp) hVT hJ

/-- The complex structure is a path of the data as soon as there is one. -/
theorem isPath_complexPath_based {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    A.IsPath (Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d)) :=
  Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
    A.isPath_scaledPath hJ (left_mem_Icc.2 zero_le_one)

/-- **A joining family of paths of the data is a straight joining.** -/
theorem isStraightJoining_based {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) :
    IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T where
  tamed t := isTamedPath_based A (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := Based.TorusChart.exists_straightening_lower A (hK t) hz
  straightβ t _ hz := Based.TorusChart.exists_straightening_upper A (hK t) hz

variable {D : BasedDiagram} {A : Based.AnalyticData D}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : D.Generator}
  {χ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1}
  (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
  (hF : F.ExtendsLocally)
  (hS : IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T)
  (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
include hI hF hS h hK hp hp'

/-- **The positive coordinates orient the solutions of a class of index one** at which the family
is regular. -/
theorem isOrientingFamily_positiveCoordinates_based
    (hreg : ∀ u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 χ,
      IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 u)
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    GLUB.IsOrientingFamily (positiveCoordinates (a := a) (a' := b) o p K χ) := by
  refine isOrientingFamily_positiveCoordinates hI hF hS hp hp'
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    fun w => ?_
  have hw := hreg _ w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hw
  have hs := Based.Continuation.surjective_fderiv_equation_of_isRegularMember h hK hp hp' w.2 hw
    hc hξ
  have hk := (Based.Continuation.finrank_ker_of_surjective h hK hp hp' w.2 hc hξ hs hχ).2
  refine ⟨0, Φ, Ψ, V, W, ρ, R, hc, ξ, ?_, ?_⟩
  · rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
  · have e : (fun t => K (t + 0)) = K := funext fun t => by rw [add_zero]
    rw [e]
    exact ⟨hs, by exact_mod_cast hk⟩

/-- **A regular solution of index zero has the sign `1` or `-1`.** -/
theorem memberSign_eq_one_or_based
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 χ)
    (hreg : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0) :
    memberSign (a := a) (b := b) o K χ u = 1 ∨ memberSign (a := a) (b := b) o K χ u = -1 := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hreg
  obtain ⟨hsm, hends⟩ := Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  exact memberSign_eq_one_or_chartMember hI hF hS hp hp' hc hu
    (isDecayingSection_rep hc hsm hends hξ) hξ
    (Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hu hreg
      (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp hp' hu
        hc hξ hs hμ).imp id Nat.cast_eq_zero.1) hc hξ)

end FarFloer.Signs
