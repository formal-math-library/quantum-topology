import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal.Sanity

universe u

open CategoryTheory Limits FinBasedSet

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

/-- The clause of a remark in the source, for every `m ≥ 0`: any two based
maps `⟨0⟩ → ⟨m⟩` are equal. At `m = 1` the map that any such map induces on any Γ-object `A` is
`monoidalUnit A`. -/
theorem monoidalUnit_eq_map_of_plus_zero
    (A : FinBasedSet ⥤ NFoldSimplicialObject n DeltaGenerated.{u}) :
    (∀ (m : ℕ) (v w : plus 0 ⟶ plus m), v = w) ∧
      ∀ v : plus 0 ⟶ plus 1, monoidalUnit A = A.map v := by
  have key : ∀ (m : ℕ) (v w : plus 0 ⟶ plus m), v = w := fun m v w =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
      rcases x with _ | i
      · exact v.hom.map_point.trans w.hom.map_point.symm
      · exact i.elim0))
  exact ⟨key, fun v => congrArg A.map (key 1 _ v)⟩

/-- Off the regime: on the constant Γ-object at any n-fold simplicial space `X`, the formula still
gives a map,
the identity of `X`. -/
theorem monoidalUnit_const (X : NFoldSimplicialObject n DeltaGenerated.{u}) :
    monoidalUnit ((Functor.const FinBasedSet).obj X) = 𝟙 X :=
  rfl

end CategoryTheory.NFoldSimplicialObject
