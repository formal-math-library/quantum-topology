/-
The saddle relation for all tubes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Space
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleTransport

/-!
# The saddle relation for all tubes

Every tube is carried to one in space, so the relation there gives it everywhere.

## Main results

* `FoamCat.KirbyColour.hasSaddleRelation_of_neck`: the relation from the neck of two parallels.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {F : Type} [Field F] {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}
  {A : Lasagna.Theory.{0} F 2} {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The saddle relation from the neck of two parallels**, given swept fields, unique
generators and the action of braids. -/
theorem hasSaddleRelation_of_neck
    (hF : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      A.IgnoresSweptFields S.toSphere)
    (hU : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      HasUniqueGeneratorShells A S)
    (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) l,
      A.FactorsThroughSymmetricGroups S.toSphere l)
    (hneck : ∀ (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)),
      A.IsDot x → ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K)
      (m : Fin M → ℕ) (i : Fin M) (a : ℕ) (ha : a < m i),
      parallelDot S A (pairParallel ha.le false) x + parallelDot S A (pairParallel ha.le true) x =
        (birthMap A S ha.le rfl ∘ₗ deathMap A S ha.le rfl) ∘ₗ
            parallelDot S A (pairParallel ha.le false) x +
          parallelDot S A (pairParallel ha.le false) x ∘ₗ
            (birthMap A S ha.le rfl ∘ₗ deathMap A S ha.le rfl))
    (hx : A.IsDot x) (T : Knot.Tube L) :
    Lasagna.HasSaddleRelation A T x :=
  Lasagna.hasSaddleRelation_of_spaceTubes (fun T₀ y hy =>
    hasSaddleRelation_toSphere hF hU hfac (hneck y hy) T₀) hx

end FoamCat.KirbyColour

end
