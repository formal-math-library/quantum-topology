/-
Statement: Seifert-framed tubes about one knot have homeomorphic exteriors, slope for slope.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Knot.Peripheral
import Canon.Knot.Quandle
import Canon.Manifold3.SlopeCurve

/-!
# Uniqueness of Seifert-framed tubes

Two orientation-preserving Seifert-framed tubular neighbourhoods of one knot in the 3-sphere have
exteriors that are homeomorphic by a map preserving every slope of the boundary torus.
-/

open Metric

namespace Export

/-- Let `ν` and `ν'` be orientation-preserving tubular neighbourhoods of one knot in the 3-sphere
that are Seifert framed: the circle `ν (S¹ × {1})` is the longitude of its tube up to free
homotopy off the knot, and so is `ν' (S¹ × {1})`.  There are a
homeomorphism `e` of the exteriors and a homeomorphism `ψ` of the torus, keeping every slope, with
`e ∘ ∂ν = ∂ν' ∘ ψ` on the boundary torus.

Catalogue: qt-thm-w-export-exists-homeomorph-knotexterior
Convention: a tube is the closed unit disc bundle of an open topological embedding of S¹ × ℂ, so it has a collar, without which our formalisation of the text fails in Lean; homology is the abelianised fundamental group; the slope p/q is the class of z ↦ (z^q, z^p), first coordinate along the knot. -/
theorem exists_homeomorph_knotExterior
    {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : Knot.IsOrientedNeighbourhood k ν) (hν' : Knot.IsOrientedNeighbourhood k' ν')
    (hcore : Set.range k' = Set.range k)
    (hS : ∀ h : Knot.IsTube (Set.range k)
        fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1, (x.2 : ℂ)),
      FundamentalGroup.RepresentsLoop (h.longitude (1, 1))
        (h.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩))
    (hS' : ∀ h : Knot.IsTube (Set.range k')
        fun x : Circle × closedBall (0 : ℂ) 1 => ν' (x.1, (x.2 : ℂ)),
      FundamentalGroup.RepresentsLoop (h.longitude (1, 1))
        (h.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩)) :
    ∃ (e : Knot.neighbourhoodExterior ν ≃ₜ Knot.neighbourhoodExterior ν')
      (ψ : Circle × Circle ≃ₜ Circle × Circle),
      (∀ (p q : ℤ), IsCoprime p q →
        ∀ α : FundamentalGroup (Circle × Circle) (1, 1),
          FundamentalGroup.RepresentsLoop α
              ⟨fun z : Circle => (z ^ q, z ^ p), (continuous_zpow q).prodMk (continuous_zpow p)⟩ →
            ∀ C : Set (Circle × Circle), Manifold3.IsCurveOfSlope α C →
              Manifold3.IsCurveOfSlope α (ψ '' C)) ∧
      ∀ (t : Circle × Circle) (h : ν (t.1, (t.2 : ℂ)) ∈ Knot.neighbourhoodExterior ν),
        (e ⟨ν (t.1, (t.2 : ℂ)), h⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          ν' ((ψ t).1, ((ψ t).2 : ℂ)) :=
  sorry

end Export
