import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup.Sanity

noncomputable section

universe u

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.ComplexOriented.QuillenFormalGroup

/-- Obstruction: if a classical Quillen formal group of `T` has a nontrivial value `Ĝ(B)`, then
`π₀A = A⁰(∗)` is nontrivial; over the zero theory every value is a point. -/
theorem nontrivial_coeff_of_nontrivial (T : MultiplicativeCohomologyTheory.{u})
    {μ : TopCat.of (TopCat.infiniteComplexProjectiveSpace.{u} ×
      TopCat.infiniteComplexProjectiveSpace.{u}) ⟶ TopCat.infiniteComplexProjectiveSpace.{u}}
    (G : T.ClassicalQuillenFormalGroup μ) (B : CommAlgCat.{u} (T.coeff 0))
    [Nontrivial (G.toFunctor.obj B)] : Nontrivial (T.coeff 0) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h01 : (0 : B) = 1 := by
    rw [← map_zero (algebraMap (T.coeff 0) B), ← map_one (algebraMap (T.coeff 0) B)]
    exact congrArg _ (Subsingleton.elim _ _)
  have := subsingleton_of_zero_eq_one h01
  have : Subsingleton (G.toFunctor.obj B) := ⟨fun g h => (G.iso.app B).toEquiv.injective
    (Subtype.ext (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩
  exact false_of_nontrivial_of_subsingleton (G.toFunctor.obj B)

/-- The path components of the discrete ring `ℤ` (the carrier of `ofCommRing _ ℤ`) are
its points, so there are at least two. -/
theorem nontrivial_zerothHomotopy_int :
    Nontrivial (ZerothHomotopy
      (EInfinityRingSpace.ofCommRing QuillenFormalGroupSanity.pair ℤ).carrier) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hf : ∀ ⦃x y : ℤ⦄, Path x y → x = y := fun x y p => by
    simpa using PreconnectedSpace.constant inferInstance p.continuous (x := 0) (y := 1)
  exact Function.Surjective.nontrivial (f := ZerothHomotopy.lift (fun x : ℤ => x) hf)
    fun n => ⟨ZerothHomotopy.mk n, rfl⟩

/-- Obstruction: a homology coalgebra functor over the discrete ring `ℤ` yields a nontrivial
infinite loop sequence: `C_*(∗; ℤ) = ℤ` forces `π₀` of its zeroth space to be `π₀ ℤ = ℤ`. -/
theorem nontrivial_zerothHomotopy_of_homologyCoalgebraFunctor
    (H : (EInfinityRingSpace.ofCommRing QuillenFormalGroupSanity.pair ℤ).HomologyCoalgebraFunctor) :
    ∃ Y : InfiniteLoopSequence.{0}, Nontrivial (ZerothHomotopy (Y.space 0)) := by
  obtain ⟨e, -, he, -⟩ := H.unit
  have := nontrivial_zerothHomotopy_int
  exact ⟨_, he.1.injective.nontrivial⟩

end HT.Witnesses.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
