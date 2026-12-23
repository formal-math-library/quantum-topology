import Canon.Lemmas.ComplementaryLemmas.LinearSphere.MapCocycle
import Canon.Lemmas.ComplementaryLemmas.RealizedMap.Represented
import Canon.Lemmas.FurtherTheory.StolzTeichner.CocycleClasses

/-!
# Singular cohomology of CW complexes by maps to linear combinations of points of a sphere

On a space of the homotopy type of a CW complex every singular cocycle of degree `n` is cohomologous
to the cocycle of a map to the linear combinations of points of the `n`-sphere, and maps with
cohomologous cocycles are homotopic.

## Main results

* `ComplementaryLemmas.LinearSphere.exists_isCoboundary_mapCocycle_sub`
* `ComplementaryLemmas.LinearSphere.homotopic_of_isCoboundary`
-/

open CategoryTheory HigherCat Simplicial

noncomputable section

namespace ComplementaryLemmas.LinearSphere

variable {A : Type} [AddCommGroup A] {X : TopCat.{0}} {n : ℕ}

variable (hX : Topology.HasCWHomotopyType X)
include hX

/-- Every cocycle is cohomologous to the cocycle of a map. -/
theorem exists_isCoboundary_mapCocycle_sub {c : (TopCat.toSSet.obj X) _⦋n⦌ → A}
    (hc : SSet.coboundary c = 0) :
    ∃ f : C(X, LinearSphere A n), StableMappingClass.IsCoboundary (mapCocycle f - c) := by
  have := SSet.cocycleSpace.kanComplex A n
  obtain ⟨g, hg⟩ := RealizedMap.exists_mk_comp_eq hX (isWeakEquivalence_classify A n)
    (SSet.cocycleSpace.lift c hc)
  have h := StableMappingClass.isCoboundary_pull_sub_of_mk_eq hg.symm
    (SSet.cocycleSpace.coboundary_gen (A := A) (n := n))
  rw [SSet.cocycleSpace.pullCochain_lift] at h
  exact ⟨g.hom, h⟩

/-- Maps with cohomologous cocycles are homotopic. -/
theorem homotopic_of_isCoboundary {f g : C(X, LinearSphere A n)}
    (h : StableMappingClass.IsCoboundary (mapCocycle f - mapCocycle g)) : f.Homotopic g := by
  have := SSet.cocycleSpace.kanComplex A n
  refine .symm (RealizedMap.homotopic_of_mk_comp_eq hX (isWeakEquivalence_classify A n)
    (f := TopCat.ofHom g) (g := TopCat.ofHom f) ?_)
  cases n with
  | zero => exact congrArg _ (SSet.cocycleSpace.hom_ext (sub_eq_zero.1 h).symm)
  | succ n =>
    have e (f : C(X, LinearSphere A (n + 1))) :
        TopCat.toSSet.map (TopCat.ofHom f) ≫ classify A (n + 1) =
          SSet.cocycleSpace.lift (mapCocycle f) (coboundary_mapCocycle f) :=
      SSet.cocycleSpace.hom_ext (SSet.cocycleSpace.pullCochain_lift _ _).symm
    rw [e, e, SSet.cocycleSpace.mk_lift_eq_mk_lift_iff]
    exact h

end ComplementaryLemmas.LinearSphere
