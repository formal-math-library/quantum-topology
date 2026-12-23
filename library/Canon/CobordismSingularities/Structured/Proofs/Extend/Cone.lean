import Canon.CobordismSingularities.Structured.ConeComparison
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SimplexRetraction
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingFill
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingSmoothMove

/-!
# The cone of a framed datum among the structured bordisms

The map from the framed bordisms to those of the structured datum sends the cone on a link to
the half-interval times that link, moved by its smoothing at the standard frame.  Two smoothings
at one frame are the ends of a smoothing along the constant path, so the half-interval times the
link is in that component at every smoothing of the standard frame.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.mk_cone_eq`: the smoothings at one frame
  give one component.
* `CobordismSingularities.SingularityDatum.mk_toStructuredBord_cone`: the component of the cone.
* `CobordismSingularities.SingularityDatum.sendsConesToCones_toStructuredBord`: the map to the
  structured bordisms sends cones to cones.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle HigherBord
  HigherCat

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Two smoothings at one frame are the ends of a smoothing along the constant path. -/
theorem exists_smoothFrame_one (p q : X.smoothFrames _⦋0⦌) (h : p.1.1 = q.1.1) :
    ∃ P : X.smoothFrames _⦋1⦌, X.smoothFrames.δ 1 P = p ∧ X.smoothFrames.δ 0 P = q := by
  classical
  obtain ⟨r, hr, hfix⟩ := ExtSimplex.exists_retraction_simplexAndHyperplanes 1
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  have hv : ∀ t : ExtSimplex 0, t = v := fun t => Subsingleton.elim _ _
  let β : C(ExtSimplex 1, X.TopFrame) := ContinuousMap.const _ (p.1.1 v)
  let S : Fin 2 → SmoothingGraph k 0 := fun a => if a = 1 then p.1.2 else q.1.2
  have hS : ∀ a : Fin 2, ∃ N σ,
      StrataSmoothing.IsSmoothMove X (fun t => (β (ExtSimplex.map a.succAbove t)).proj) N σ ∧
        S a = StrataSmoothing.moveGraph X
          (fun t => (β (ExtSimplex.map a.succAbove t)).proj) N σ := by
    intro a
    have hp : (fun t => (β (ExtSimplex.map a.succAbove t)).proj) = fun t => (p.1.1 t).proj :=
      funext fun t => by rw [hv t]; rfl
    have hq : (fun t => (β (ExtSimplex.map a.succAbove t)).proj) = fun t => (q.1.1 t).proj := by
      rw [hp, h]
    by_cases ha : a = 1
    · rw [hp, show S a = p.1.2 from if_pos ha]
      exact StrataSmoothing.exists_isSmoothMove_of_isSmoothing p.2
    · rw [hq, show S a = q.1.2 from if_neg ha]
      exact StrataSmoothing.exists_isSmoothMove_of_isSmoothing q.2
  obtain ⟨S', hS', hface⟩ := StrataSmoothing.exists_isSmoothing_fill β Finset.univ r
    (fun a _ s hs => hfix s (Or.inr ⟨a, hs⟩)) (Or.inr ⟨rfl, hr⟩) S (fun a _ => hS a)
    fun a _ b _ m f g e => by
      obtain rfl : f = g := funext fun i => Fin.ext (by omega)
      obtain rfl : a = b := by
        have h0 := congrFun e 0
        simp only [Function.comp_apply, show f 0 = 0 from Fin.ext (by omega)] at h0
        revert h0
        fin_cases a <;> fin_cases b <;> simp
      rfl
  refine ⟨⟨(β.comp r, S'), hS'⟩, Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_),
    Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)⟩
  · show p.1.1 v = p.1.1 t
    rw [hv t]
  · exact (hface 1 (Finset.mem_univ _)).trans (if_pos rfl)
  · show p.1.1 v = q.1.1 t
    rw [hv t, h]
  · exact (hface 0 (Finset.mem_univ _)).trans (if_neg Fin.zero_ne_one)

/-- The component of the cone depends only on the frame. -/
theorem mk_cone_eq {p q : X.smoothFrames _⦋0⦌}
    (h : X.forgetSmoothing.app (op ⦋0⦌) p = X.forgetSmoothing.app (op ⦋0⦌) q) :
    SSet.π₀.mk (X.cone p) = SSet.π₀.mk (X.cone q) := by
  obtain ⟨P, h1, h0⟩ := X.exists_smoothFrame_one p q h
  rw [← X.coneMap_app p, ← X.coneMap_app q]
  exact SSet.π₀.sound ((SSet.Edge.mk P h1 h0).map X.coneMap)

end StructuredSingularityDatum

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The map to the structured bordisms takes the cone on a link into the component of the
half-interval times the link at every smoothing of its standard frame. -/
theorem mk_toStructuredBord_cone :
    let standardFrame : (Bundle.orthonormalFrameBundle (n - (k + 1))
        (X.toStructured.bundle (Fin.last (k + 1))).Fiber).TotalSpace :=
      ⟨WithTopology.toTopology ⊥ x, EuclideanSpace.basisFun (Fin (n - (k + 1))) ℝ⟩
    ∀ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
        ContinuousMap.const (ExtSimplex 0) standardFrame →
      SSet.π₀.mk (((X.toStructuredBord.app (1 : ℕ)).app
          (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (X.cone x)) =
        SSet.π₀.mk (X.toStructured.cone s) := by
  intro standardFrame s hs
  exact (congrArg SSet.π₀.mk (X.toStructuredTuple_cone x)).trans
    (X.toStructured.mk_cone_eq (p := X.linkFrame x) (q := s) hs.symm)

/-- The map to the structured bordisms sends the cones on the links to the cones there. -/
theorem sendsConesToCones_toStructuredBord :
    SendsConesToCones X (𝟙 X.bord) X.toStructuredBord :=
  fun x => ⟨X.exists_forgetSmoothing_eq x, X.cone x, rfl, X.mk_toStructuredBord_cone x⟩

end SingularityDatum

end CobordismSingularities
