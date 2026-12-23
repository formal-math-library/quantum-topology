/-
Maps to the circle with a prescribed degree on the first homology.
-/
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Maps to the circle with a prescribed degree

A map to the circle has a degree on the first homology.  On a path connected, locally path connected
space two maps of the same degree differ by a factor with a continuous logarithm, and if the space
is also semilocally simply connected and paracompact, every homomorphism of the first homology to
the integers is the degree of a map.

## Main results

* `Bruschlinsky.isNull_div_of_map_eq`: maps of the same degree.
* `Bruschlinsky.exists_circleHomologyOneEquiv_map_eq`: the map of a given degree.
-/

open AlgebraicTopology SingularHomology

noncomputable section

namespace Bruschlinsky

variable {N : Type} [TopologicalSpace N]

/-- The degree of a map to the circle on the class of a loop is its winding number there. -/
theorem circleHomologyOneEquiv_map_loopClass (x₀ : N) (u : C(N, Circle))
    (γ : FundamentalGroup N x₀) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map u
      (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀ (Additive.ofMul γ))) =
        Multiplicative.toAdd (loopDegree x₀ u γ) := by
  rw [loopDegree_apply]
  refine (congrArg _ (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul γ))).trans ?_
  exact (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (u x₀) _).trans Int.cast_id

variable [PathConnectedSpace N] [LocallyPathConnectedSpace N]

/-- **Maps to the circle of the same degree** on the first homology differ by a factor with a
continuous logarithm. -/
theorem isNull_div_of_map_eq {u v : C(N, Circle)} (h : integralH1.map u = integralH1.map v) :
    IsNull (u / v) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  refine isNull_of_loopDegree_eq_one x₀ ?_
  have h1 := loopDegree_mul x₀ (u / v) v
  rw [div_mul_cancel] at h1
  refine mul_eq_right.1 (h1.symm.trans (MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_))
  rw [← circleHomologyOneEquiv_map_loopClass, ← circleHomologyOneEquiv_map_loopClass, h]

/-- **Maps to the circle of a given degree.**  Every homomorphism of the first homology to the
integers is the degree of a map to the circle. -/
theorem exists_circleHomologyOneEquiv_map_eq [ParacompactSpace N] [T2Space N]
    (hN : SemilocallySimplyConnected N) (δ : integralH1 N →+ ℤ) :
    ∃ F : C(N, Circle), ∀ c,
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map F c) = δ c := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨F, hF⟩ := Circle.exists_fundamentalGroupEquiv_map_eq hN
    (AddMonoidHom.toMultiplicativeRight (δ.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀)))
  refine ⟨F, fun c => ?_⟩
  obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x₀ c
  exact (circleHomologyOneEquiv_map_loopClass x₀ F γ.toMul).trans
    (congrArg Multiplicative.toAdd (hF γ.toMul))

end Bruschlinsky
