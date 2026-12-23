/-
A closed component of a link into which a pure braid is inserted leaves the cylinder of the
braid, so that the link and the link obtained from it share a point.
-/
import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Clasper.PureBraidInsertion

/-!
# A link and the link obtained from it by the insertion of a pure braid share a point

A link is obtained from another one by the insertion of a pure braid when the two coincide
outside an embedded cylinder that meets the first in vertical segments and the second in a
braid. A closed component of the first link cannot lie inside the cylinder, since a closed curve
is not an injective continuous image of a subset of the vertical segments; at a parameter at
which it is outside, the two links are at the same point. Hence a link with a closed component
is never obtained by the insertion of a pure braid from a link with a disjoint image, whatever
the number of strands, the braid and the cylinder.

## Main results

* `Clasper.Link.IsBraidInsertion.exists_circle_eq`: a link and the link obtained from it by the
  insertion of a pure braid share a point of each closed component.
* `Clasper.Link.IsBraidInsertion.not_disjoint_carrier`: a link with a closed component and the
  link obtained from it by the insertion of a pure braid do not have disjoint images.
-/

open scoped Manifold ContDiff
open Set

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}
  {o : Manifold.Orientation I M}

/-- **A link and the link obtained from it by the insertion of a pure braid share a point of
each closed component.** A closed component of the first link is not contained in the cylinder
of the braid, and at a parameter at which it is outside the cylinder the corresponding component
of the second link is at the same point. -/
theorem IsBraidInsertion.exists_circle_eq {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) (j : Fin c) :
    ∃ s t, γ'.toFun j s = γ.toFun j t := by
  obtain ⟨β, i, -, hi, -, hinj, hγ, -, -, hcirc⟩ := h
  obtain ⟨φ, -, hφ⟩ := hcirc j
  obtain ⟨t₀, ht₀⟩ := Braid.exists_notMem_image_braidBox hi.continuous.continuousOn hinj
    (γ.toLink.contMDiff j).continuous (γ.toLink.periodic j)
    (fun s t e => (γ.toLink.injective e).2)
    (fun t ht => by
      rw [← hγ]
      exact ⟨γ.circle_mem_carrier j t, ht⟩)
  refine ⟨φ.symm t₀, φ (φ.symm t₀), hφ (φ.symm t₀) (Or.inl ?_)⟩
  rw [φ.apply_symm_apply]
  exact ht₀

/-- A link with a closed component and the link obtained from it by the insertion of a pure
braid do not have disjoint images. -/
theorem IsBraidInsertion.not_disjoint_carrier {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) (j : Fin c) :
    ¬ Disjoint γ.carrier γ'.carrier := by
  obtain ⟨s, t, e⟩ := h.exists_circle_eq j
  exact Set.not_disjoint_iff.2 ⟨γ.toFun j t, γ.circle_mem_carrier j t,
    e ▸ γ'.circle_mem_carrier j s⟩

end Link

end Clasper
