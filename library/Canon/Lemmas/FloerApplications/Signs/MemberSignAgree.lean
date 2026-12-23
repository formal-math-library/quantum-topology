/-
The two signs of a member agree.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberLinearization

/-!
# The two signs of a member agree

`FarFloer.Signs.IsMemberRep` and `FarFloer.Signs.memberSign` are those of
`FloerAnalysis.Continuation` of the same names.  The signed continuation proofs use the former,
so as not to import the module of the latter; this file, which they do not import, links the two.

## Main results

* `FarFloer.Signs.isMemberRep_iff`: the linearisations along a member are the same.
* `FarFloer.Signs.memberSign_eq_continuation_memberSign`: the signs are equal.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The linearisations along a member are those of the continuation files. -/
theorem isMemberRep_iff {x y : X} {φ : WhitneyClass Tα Tβ x y} {τ : ℝ} {r : StripRep d X} :
    IsMemberRep K φ u τ r ↔ Continuation.IsMemberRep K φ u τ r :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The sign of a member is that of the continuation files. -/
theorem memberSign_eq_continuation_memberSign {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 Tα Tβ) {a b : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (a : X) b) :
    memberSign o K φ u = Continuation.memberSign o K φ u := by
  classical
  have key : ∀ (P Q : ℝ × StripRep d X → Prop) (f : ℝ × StripRep d X → ℤ), P = Q →
      (if h : ∃ z, P z then f h.choose else 0) = if h : ∃ z, Q z then f h.choose else 0 := by
    rintro P Q f rfl
    rfl
  exact key _ _
    (fun z => Orientation.familySign o φ z.2 (fun t => K (t + z.1)) (Orientation.noBorder d))
    (funext fun _ => propext isMemberRep_iff)

end FarFloer.Signs

end
