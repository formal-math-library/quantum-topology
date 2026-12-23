/-
What split diagrams and shells are determined by.
-/
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre

/-!
# Split diagrams and shells

A split diagram lies on two sides of a hyperplane, with one ball and the surface of one link on
each side.  Its balls and the points of its surface are determined by the two input links, so that
there is only one split union of two links; and those of a shell are determined by the cobordism.
For `gl₂` Khovanov–Rozansky homology, the product of two classes on a split union vanishes only if
their tensor product does.

## Main statements

* `Checks.SplitDiagrams.separated`: the two sides.
* `Checks.SplitDiagrams.carrier_eq`: the split union of two links.
* `Checks.SplitDiagrams.shell_eq`: the shell of a cobordism.
* `Checks.SplitDiagrams.evaluate_eq_zero_iff`: products on a split union.
-/

open Lasagna Metric Set
open scoped DirectSum Manifold TensorProduct

namespace Checks.SplitDiagrams

section Split

variable {L : Bool → SphereLink} {T T' : SphereLink} {E : Diagram L T} {E' : Diagram L T'}

/-- Each ball of a split diagram lies on its own side of the middle hyperplane, and the surface
does not meet that hyperplane. -/
theorem separated (hE : E.IsSplit) :
    (∀ b, ∀ x ∈ (E.ball b).image, InSplitHemisphere b x) ∧
      ∀ x ∈ E.surface.carrier, ∃ b, InSplitHemisphere b x := by
  refine ⟨?_, fun x hx => ?_⟩
  · rintro b _ ⟨p, hp, rfl⟩
    rw [hE.1 b p hp]
    exact inSplitHemisphere_of_mem_ball (mem_closedBall_zero_iff.1 hp)
  · rw [hE.2.2] at hx
    obtain ⟨b, p, hp, h⟩ := hx
    exact ⟨b, inSplitHemisphere_of_mem_splitRay (hE.2.1 b p hp) h⟩

/-- Two split diagrams with the same input links have the same balls and surfaces, hence output
links with the same points. -/
theorem carrier_eq (hE : E.IsSplit) (hE' : E'.IsSplit) :
    (∀ b, EqOn (E.ball b).toFun (E'.ball b).toFun (closedBall 0 1)) ∧
      E.surface.carrier = E'.surface.carrier ∧ T.carrier = T'.carrier := by
  have h : E.surface.carrier = E'.surface.carrier := hE.2.2.trans hE'.2.2.symm
  refine ⟨fun b p hp => (hE.1 b p hp).trans (hE'.1 b p hp).symm, h, ?_⟩
  exact Subtype.val_injective.image_injective
    (E.crosses_standard'.1.symm.trans (h ▸ E'.crosses_standard'.1))

/-- The product of classes on the two links of a split union vanishes only if their tensor product
does. -/
theorem evaluate_eq_zero_iff {k : Type} [CommRing k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    (hE : E.IsSplit) (hL : ∀ b p, Module.Projective k (A.space (L b) p)) (d : Bool → ℤ × ℤ)
    (v : ∀ b, A.space (L b) (d b)) :
    A.evaluate E d v = 0 ↔ PiTensorProduct.tprod k v = 0 := by
  have h : A.totalEvaluate E (DirectSum.lof k _ _ d (PiTensorProduct.tprod k v)) =
      DirectSum.lof k (ℤ × ℤ) (fun q => A.space T q) _ (A.evaluate E d v) := by
    simp [Theory.totalEvaluate]
  have hl : Function.Injective (DirectSum.lof k (ℤ × ℤ) (fun q => A.space T q)
      (E.surface.degree 2 d)) := DirectSum.of_injective _
  have hd : Function.Injective (DirectSum.lof k _
      (fun d : Bool → ℤ × ℤ => ⨂[k] b, A.space (L b) (d b)) d) := DirectSum.of_injective d
  rw [← map_eq_zero_iff _ hl, ← h, map_eq_zero_iff _ (hA.2.2.2 L T E hE hL).1, map_eq_zero_iff _ hd]

end Split

/-- Two shells of one cobordism have the same ball and the same surface. -/
theorem shell_eq {K K' : SphereLink} {D D' : Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    (hD : D.IsShellOf S) (hD' : D'.IsShellOf S) :
    EqOn (D.ball ()).toFun (D'.ball ()).toFun (closedBall 0 1) ∧
      D.surface.carrier = D'.surface.carrier :=
  ⟨fun p hp => (hD.1 p hp).trans (hD'.1 p hp).symm, hD.2.trans hD'.2.symm⟩

end Checks.SplitDiagrams
