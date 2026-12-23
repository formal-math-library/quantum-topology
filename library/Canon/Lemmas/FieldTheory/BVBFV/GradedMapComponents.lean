/-
Every linear map of graded spaces is given by components.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap

/-!
# The components of a linear map of graded spaces

If the target has finitely many homogeneous parts in each degree, a linear map of graded spaces is
given by components.  So the maps given by components, up to equal sums, are the linear maps of
graded spaces.

## Main results

* `BVBFV.GradedMap.surjective_linear`
-/

universe u u'

open scoped DirectSum

namespace BVBFV

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {s : ℤ}

open Classical in
/-- **Every linear map of graded spaces is given by components**, if the target has finitely many
homogeneous parts in each degree. -/
theorem GradedMap.surjective_linear [∀ m, Finite {j // W.degree j = m}] :
    Function.Surjective (GradedMap.linear : GradedMap W' W s → GradedLinearMap W' W s) := by
  rintro ⟨L⟩
  have (m : ℤ) : Fintype {j // W.degree j = m} := Fintype.ofFinite _
  let c (i : W'.Index) (j : {j // W.degree j = W'.degree i + s}) : W'.space i →ₗ[ℝ] W.space j :=
    DirectSum.component ℝ _ (fun j : {j // W.degree j = W'.degree i + s} => W.space j) j ∘ₗ L i
  have hc (i) (d : Σ j, W'.space i →ₗ[ℝ] W.space j)
      (hd : d ∈ Finset.univ.toList.map fun j => ⟨j.1, c i j⟩) : W.degree d.1 = W'.degree i + s := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact j.2
  refine ⟨⟨fun i => Finset.univ.toList.map fun j => ⟨j.1, c i j⟩, hc⟩,
    congrArg GradedLinearMap.mk (funext fun i => ?_)⟩
  have h := List.pmap_eq_map_attach (f := fun (d : Σ j, W'.space i →ₗ[ℝ] W.space j)
    (h : W.degree d.1 = W'.degree i + s) => toDegreePart d.1 h d.2) (hc i)
  rw [List.pmap_map, List.pmap_congr_left (q := fun _ => True)
    (g := fun j _ => toDegreePart j.1 j.2 (c i j)) (H₂ := fun _ _ => trivial) _
    fun _ _ _ _ => rfl, List.pmap_eq_map] at h
  refine (congrArg List.sum h).symm.trans ?_
  rw [Finset.sum_map_toList]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply]
  exact DirectSum.sum_univ_of (L i v)

end BVBFV
