/-
Lemmas only: finitely many loops decide whether two systems of orientations differ by signs of the
generators.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.LoopCharacter
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.RatioFinite
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix

/-!
# Finitely many loops decide the gauge of a system

On a pointed diagram there are finitely many classes of discs from a generator to itself such that
two systems of orientations with ratio one over each differ by signs of the generators over every
class: up to ratio one there are finitely many systems, and for each two of them that have another
ratio over some class from a generator to itself one such class is enough (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, §3.6).

## Main results

* `FarFloer.Signs.exists_finite_loops`: the classes.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
open HeegaardFloer.SignedStages FloerTheory.TwistedInfinity

namespace FarFloer.Signs

/-- **Finitely many loops decide the gauge**: two systems with ratio one over finitely many classes
from the generators to themselves differ by signs of the generators. -/
theorem exists_finite_loops (P : PointedDiagram) :
    ∃ Λ : ∀ x : P.Generator, Set (Cls P.lower P.upper x x), (∀ x, (Λ x).Finite) ∧
      ∀ o o' : TamedSystem P, (∀ x, ∀ φ ∈ Λ x, HasSignRatio (x := x) (y := x) o o' φ 1) →
        ∃ μ : P.Generator → ℤˣ, ∀ (x y : P.Generator) (φ : Cls P.lower P.upper x y),
          HasSignRatio (x := x) (y := y) o o' φ (μ x * μ y) := by
  obtain ⟨ι, key, _, hkey⟩ := exists_finite_key_systems P
  -- for each two keys one loop over which their systems have ratio minus one, if there is any
  let B : Set (ι × ι) := {k | ∃ (o o' : TamedSystem P) (p : Σ x : P.Generator,
    Cls P.lower P.upper x x), key o = k.1 ∧ key o' = k.2 ∧
      HasSignRatio (x := p.1) (y := p.1) o o' p.2 (-1)}
  choose O O' q hO hO' hq using fun k : B => k.2
  have hfin := fun x => (finite_range q).preimage (f := Sigma.mk x) sigma_mk_injective.injOn
  refine ⟨_, hfin, fun o o' ho => ?_⟩
  obtain ⟨χ, hr, hmul, -⟩ := exists_tamedRatioCharacter o o'
  obtain ⟨μ, hμ⟩ := exists_signs_of_loops hmul fun x φ => by
    refine (Int.units_eq_one_or _).resolve_right fun h => ?_
    let k : B := ⟨(key o, key o'), o, o', ⟨x, φ⟩, rfl, rfl, h ▸ hr x x φ⟩
    have h₁ := hasSignRatio_mul (ho (q k).1 (q k).2 ⟨k, rfl⟩) (hkey o (O k) (hO k).symm _ _ (q k).2)
    exact absurd (hasSignRatio_tamed_unique (hq k)
      (hasSignRatio_mul h₁ (hkey o' (O' k) (hO' k).symm _ _ (q k).2))) (by decide)
  exact ⟨μ, fun x y φ => hμ x y φ ▸ hr x y φ⟩

end FarFloer.Signs
