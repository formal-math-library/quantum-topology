/-
The members of a generic family of a diagram with their orientations and signs.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Oriented members of a family of a diagram

Let a family of paths of the data join two paths and be regular at its solutions that are not
constant.  Then every solution is regular, so the positive coordinates orient the solutions of a
class of index one, and every solution of index zero, the constant ones with them, has the sign
`1` or `-1`.

## Main results

* `FarFloer.Signs.isOrientingFamily_positiveCoordinates_diagram`: the orientation in index one.
* `FarFloer.Signs.memberSign_point_eq_one_or`: the signs in index zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Degeneration (familyPoints Point Cls)

noncomputable section

namespace FarFloer.Signs

section PointedDiagram

variable {D : PointedDiagram} {A : AnalyticData D}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (lowerTorus D) (upperTorus D)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
  (hF : F.ExtendsLocally) (hS : IsStraightJoining (lowerTorus D) (upperTorus D) K 1)
  (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (lowerTorus D) (upperTorus D) a.1 b.1 u)
include hI hF hS h hK hp hp' hreg

/-- **The positive coordinates orient the members of a class of index one** of a family that is
regular at its solutions that are not constant. -/
theorem isOrientingFamily_positiveCoordinates_diagram {a b : D.Generator}
    {χ : Cls D.lower D.upper a b}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    GLUB.IsOrientingFamily (positiveCoordinates (a := a) (a' := b) o p K χ) := by
  refine isOrientingFamily_positiveCoordinates hI hF hS hp hp'
    (fun τ w hw => isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ) (fun t => hK _) hw)
    fun w => ?_
  have hw := MinusContinuation.isRegularMember_of_mem (A := A) hp hp' h hK hreg w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hw
  have hs := surjective_fderiv_equation_of_isRegularMember h hK hp hp' w.2 hw hc hξ
  have hk := (finrank_ker_of_surjective h hK hp hp' w.2 hc hξ hs hχ).2
  refine ⟨0, Φ, Ψ, V, W, ρ, R, hc, ξ, ?_, ?_⟩
  · rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
  · have e : (fun t => K (t + 0)) = K := funext fun t => by rw [add_zero]
    rw [e]
    exact ⟨hs, by exact_mod_cast hk⟩

/-- **A point over a class of index zero has the sign `1` or `-1`**, the constant one with them. -/
theorem memberSign_point_eq_one_or {a b : D.Generator} (t : Point (familyPoints K) a b) :
    memberSign (a := a) (b := b) o K t.1.1 t.2.1 = 1 ∨
      memberSign (a := a) (b := b) o K t.1.1 t.2.1 = -1 := by
  have hm := MinusContinuation.isRegularMember_of_mem (A := A) hp hp' h hK hreg t.2.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hm
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK t.2.2
  exact memberSign_eq_one_or_chartMember hI hF hS hp hp' hc t.2.2
    (isDecayingSection_rep hc hsm hends hξ) hξ
    (bijective_fderiv_equation_of_isRegularMember h hK hp hp' t.2.2 hm
      (fun _ _ _ _ _ _ hc _ hξ hs =>
        (finrank_ker_of_surjective h hK hp hp' t.2.2 hc hξ hs t.1.2).imp id Nat.cast_eq_zero.1)
      hc hξ)

end PointedDiagram

end FarFloer.Signs
