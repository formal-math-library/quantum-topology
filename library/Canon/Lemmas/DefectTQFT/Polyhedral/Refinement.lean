/-
Triangulations that refine a triangulation of a part of the space.
-/
import Canon.AlgebraicTopology.SimplicialComplex.Constructible
import Canon.Triangulation.Basic

/-!
# Refining the triangulation of a part

A triangulation `T` of `X` refines a triangulation of a part of `X` when that part is a subcomplex
of `T` whose simplices lie linearly in the given ones.

## Main definitions

* `TriangulationB.InStrata T S`: each open simplex of `T` lies in one of the strata `S i`.
* `TriangulationB.Refines j T T'`: the part is the image of the embedding `j`.

## Main result

* `TriangulationB.Refines.trans`
-/

open Set AbstractSimplicialComplex

namespace TriangulationB

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Each open simplex of the triangulation `T` lies in one of the strata `S i`. -/
def InStrata {σ : Type*} (T : TriangulationB X) (S : σ → Set X) : Prop :=
  ∀ s ∈ T.faces, ∃ i, ∀ x, (T.toHomeomorph.symm x).1 ∈ openSimplex s → x ∈ S i

/-- The triangulation `T` of `X` refines the triangulation `T'` of a part of `X`, the image of `j`:
each open simplex of `T` lies outside this part, or in an open simplex of `T'` whose coordinates are
affine on it. -/
def Refines (j : Y → X) (T : TriangulationB X) (T' : TriangulationB Y) : Prop :=
  ∃ w : Fin T.numVertices → Fin T'.numVertices → ℝ, ∀ s ∈ T.faces,
    (∀ x, (T.toHomeomorph.symm x).1 ∈ openSimplex s → x ∉ range j) ∨
      ∃ s' ∈ T'.faces, ∀ x, (T.toHomeomorph.symm x).1 ∈ openSimplex s →
        ∃ y, j y = x ∧ (T'.toHomeomorph.symm y).1 ∈ openSimplex s' ∧
          (T'.toHomeomorph.symm y).1 = Fintype.linearCombination ℝ w (T.toHomeomorph.symm x).1

/-- Refinements are carried along homeomorphisms of the space and of the part. -/
theorem Refines.trans_homeomorph {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    {j : Y → X} {T : TriangulationB X} {T' : TriangulationB Y'} {e' : Y' ≃ₜ Y}
    (h : Refines j T (.ofHomeomorph T'.complex (T'.toHomeomorph.trans e'))) (e : X ≃ₜ X') :
    Refines (e ∘ j ∘ e') (.ofHomeomorph T.complex (T.toHomeomorph.trans e)) T' := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun s hs => (hw s hs).imp (fun h x hx => ?_) fun ⟨s', hs', h⟩ =>
    ⟨s', hs', fun x hx => ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact h _ hx ⟨e' y, (e.symm_apply_apply _).symm⟩
  · obtain ⟨y, hy, hys, hyx⟩ := h _ hx
    refine ⟨e'.symm y, ?_, hys, hyx⟩
    rw [Function.comp_apply, Function.comp_apply, e'.apply_symm_apply, hy]
    exact e.apply_symm_apply x

/-- Refinements of refinements. -/
theorem Refines.trans {j : Y → X} {k : Z → Y} {T : TriangulationB X} {T' : TriangulationB Y}
    {T'' : TriangulationB Z} (h : Refines j T T') (h' : Refines k T' T'')
    (hj : Function.Injective j) : Refines (j ∘ k) T T'' := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨fun i => Fintype.linearCombination ℝ w' (w i), fun s hs => ?_⟩
  rcases hw s hs with h | ⟨s', hs', h⟩
  · exact Or.inl fun x hx ⟨z, hz⟩ => h x hx ⟨k z, hz⟩
  rcases hw' s' hs' with h' | ⟨s'', hs'', h'⟩
  · refine Or.inl fun x hx ⟨z, hz⟩ => ?_
    obtain ⟨y, rfl, hy, -⟩ := h x hx
    exact h' y hy ⟨z, hj hz⟩
  · refine Or.inr ⟨s'', hs'', fun x hx => ?_⟩
    obtain ⟨y, rfl, hy, hyx⟩ := h x hx
    obtain ⟨z, rfl, hz, hzy⟩ := h' y hy
    refine ⟨z, rfl, hz, ?_⟩
    rw [hzy, hyx]
    simp only [Fintype.linearCombination_apply, map_sum, map_smul]

end TriangulationB
