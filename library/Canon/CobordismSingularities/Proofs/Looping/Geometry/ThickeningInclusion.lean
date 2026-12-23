import Canon.CobordismSingularities.Proofs.Looping.Geometry.BoundaryThickening
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Thickening

/-!
# The thickening and the inclusion of the framed bordisms

Moving the bordisms off the hyperplane leaves the times alone, so the thickening of the
suspension commutes with the inclusion of the framed bordisms among those with free boundary, and
with the inclusion in those with an exact collar and a supported boundary.

## Main results

* `CobordismSingularities.Looping.arrowSusp_map_inclusion_suspBdry`
* `CobordismSingularities.Looping.arrowSusp_map_toSource_suspSource`
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
open CobordismSingularities.Collar (toSource toSource_ι sourceSub thickenGraph)
open CobordismSingularities.Test (bdryDiagram)

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l q : ℕ} {k : Fin (d + 1) → ℕ}

/-- The tuple with free boundary over a head of an included framed tuple is the included one. -/
theorem headTuple_toFrBdry (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d q (fun i => k i.succ) l) :
    headTuple φ p.toFrBdry = (thickenHead φ p).toFrBdry := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_)))
  constructor
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩
    exact ⟨thickenGraph w, ⟨⟨w, hw, rfl⟩, h⟩, rfl⟩
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨GraphInf.shift 1 w, ⟨w, hw, rfl⟩, rfl⟩, h⟩

variable (n d)

/-- **The thickening commutes with the inclusion of the framed bordisms.** -/
theorem arrowSusp_map_inclusion_suspBdry :
    (arrowSusp d).map (Functor.uncurry.map (PBordFrBdryGamma.inclusion n d)) ≫ suspBdry n d =
      thickenSuspFr (n + 1) d ≫
        Functor.uncurry.map (PBordFrBdryGamma.inclusion n (d + 1)) :=
  NatTrans.ext (funext fun X => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p : HeadPair (Functor.uncurry.obj (PBordFrGamma (n + 1) d)) X L =>
      headTuple_toFrBdry (k := fun i => (X.2.unop i).len) p.1.1.toOrderHom p.1.2)

/-- The thickening commutes with the inclusion of the framed bordisms in the bordisms with an
exact collar and a supported boundary. -/
theorem arrowSusp_map_toSource_suspSource :
    (arrowSusp d).map (toSource n d) ≫ suspSource n d =
      thickenSuspFr (n + 1) d ≫
        toSource n (d + 1) := by
  rw [← cancel_mono (sourceSub n (d + 1)).ι, Category.assoc, Category.assoc, suspSource_ι,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, toSource_ι, toSource_ι,
    arrowSusp_map_inclusion_suspBdry]

end CobordismSingularities.Looping
