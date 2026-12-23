/-
The order of the components of a linear map of graded spaces.
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# The order of components

The components of a linear map of graded spaces are given in a list.  Substituting the map into a
formal function does not depend on their order; so the numbering of coordinates that enters the
reduction of residual fields is harmless.

## Main results

* `BVBFV.GradedMap.comap_eq_of_perm`
* `BVBFV.comap_reductionMap_eq_of_perm`
-/

universe u u' w

namespace BVBFV

/-- Substitutions by maps whose components differ in their order agree. -/
theorem GradedMap.comap_eq_of_perm {W' : GradedSpace.{u'}} {W : GradedSpace.{u}} {R : Type w}
    [CommRing R] {L L' : GradedMap W' W 0} (h : ∀ i, (L.components i).Perm (L'.components i))
    (f : List W.Point → R) : comap L f = comap L' f := by
  funext l
  induction l generalizing f with
  | nil => rw [comap_nil, comap_nil]
  | cons x l ih =>
    rw [comap_cons, comap_cons]
    simp only [ih]
    exact (((h x.1).map _).map _).sum_eq

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) (ι : Type) [Fintype ι]

/-- **The numbering of the residual coordinates is harmless**: a map with the components of the
reduction of residual fields in another order gives the same functionals. -/
theorem comap_reductionMap_eq_of_perm {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (L : GradedMap ((c.gaugeData.variables ι).prod (lineSpace de)) (gluedVariables c₁ c₂ G ι) 0)
    (h : ∀ i, ((reductionMap G c₁ c₂ c ι de e M).components i).Perm (L.components i))
    (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing) :
    comap (reductionMap G c₁ c₂ c ι de e M) F = comap L F :=
  GradedMap.comap_eq_of_perm h F

end BVBFV
