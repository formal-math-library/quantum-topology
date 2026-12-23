/-
The companion statement and non-sliceness from a chain of dual handles.
-/
import Canon.Knot.ConwayKnot.Proofs.Model
import Canon.Knot.ConwayKnot.Proofs.NotSlice
import Canon.Lemmas.Kirby.DualHandles.Certificate
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# From a chain to the statements

A chain of ring maps with the Conway knot as a component beside the meridians at one end and a
knot of nonzero Rasmussen invariant at the other gives the companion of every Conway knot.

* `Knot.exists_trace_companion_of_chain`: the companion, for every Conway knot.
-/

open scoped Manifold ContDiff
open Kirby.DualHandles

namespace Knot

/-- **The companion from a chain.**  For related links `L`, `L'` round polygons in end position as
in `Kirby.DualHandles.exists_diffeomorphic_zeroTraces_of_isMeridians`, if the component `f 0` of
`L` is a Conway knot and the component `a` of `L'` has nonzero Rasmussen invariant, then every
Conway knot has a companion. -/
theorem exists_trace_companion_of_chain {n : ℕ} {u u' : Fin (n + 1) → List IntPoint}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {a : Fin n} {f : Fin 2 ↪ Fin n}
    {k : ℕ} {k' : Fin 2 → ℕ} {s s' : Bool} (hu : IsMeridians u [(a, k, s)])
    (hu' : IsMeridians u' [(f 0, k' 0, s'), (f 1, k' 1, s')]) (ha : ∀ j, f j ≠ a)
    (hP : (realLink u).Embedded) (hP' : (realLink u').Embedded)
    (hL : IsRoundedBy (realLink u) L) (hL' : IsRoundedBy (realLink u') L')
    (h : IsRingRelated L L') (hlk : L.linkingNumber (f 0).succ (f 1).succ = 0)
    (hC : IsConwayKnot (L.component (f 0).succ).toSphere)
    (hK : rasmussenInvariant (L'.component a.succ).toSphere ≠ 0) :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o' := by
  obtain ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o', ho, ho', F, hF⟩ :=
    exists_diffeomorphic_zeroTraces_of_isMeridians hu hu' ha hP hP' hL hL' h hlk
  exact conwayKnot_exists_trace_companion_of_model hC hK
    ⟨W', i₂, i₄, i₆, o', W, i₁, i₃, i₅, o, ho', ho, F.symm, hF.diffeomorph_symm⟩

end Knot
