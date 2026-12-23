/-
The monochrome and bichrome surfaces of a coloured foam are closed orientable surfaces.
-/
import Canon.Lemmas.Checks.FoamSurfaces.TrianglePolyhedron
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# The surfaces of a coloured foam as topological surfaces

The facets of a closed foam that carry a pigment, and those that carry exactly one of two pigments,
make up subspaces of the polyhedron of the foam.  Both are closed orientable surfaces, the second is
the closure of the symmetric difference of two surfaces of the first kind, and the numbers that
enter the evaluation are their topological Euler characteristics.

## Main results

* `Checks.FoamSurfaces.monochrome_surface`, `Checks.FoamSurfaces.bichrome_surface`: the surfaces.
* `Checks.FoamSurfaces.closure_symmDiff_monochrome`: the symmetric difference.
* `Checks.FoamSurfaces.denominator_eq_prod_eulerCharacteristic`: the denominator of the evaluation.
-/

open Set GlFoam GlFoam.Triangulation GlFoam.Foam GlFoam.Foam.IsUnitCycle LinkPoly.FoamEvaluation
open Checks.TriangleSurface
open scoped symmDiff

namespace Checks.FoamSurfaces

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The union of some triangles of a foam in its polyhedron. -/
def space (F : Foam α) (A : Finset (Fin F.numTriangles)) : Set (α → ℝ) :=
  ⋃ t ∈ A, convexHull ℝ (range fun k => Pi.single (F.vertex t k) (1 : ℝ))

/-- The points of such a union. -/
theorem mem_space_iff {A : Finset (Fin F.numTriangles)} {x : α → ℝ} :
    x ∈ space F A ↔ ∃ t ∈ A, ∃ y ∈ stdSimplex ℝ (Fin 3), trianglePoint (F.vertex t) y = x := by
  simp only [space, mem_iUnion, mem_triangle_iff, exists_prop]

/-- The oriented triangles have the vertices of the triangles. -/
theorem range_orientedVertex {w : Fin F.numTriangles → ℤ} (t : {t // w t ≠ 0}) :
    range (orientedVertex F w t) = range (F.vertex t.1) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨if 0 < w t.1 then k else -k, ?_⟩
    unfold orientedVertex
    split_ifs <;> simp

/-- The triangles of a unit cycle make up the polyhedron of its surface. -/
theorem space_selection (w : Fin F.numTriangles → ℤ) :
    space F (selection F w) = polyhedron (orientedVertex F w) := by
  have h : ∀ q : Fin 3 → α, (range fun k => (Pi.single (q k) (1 : ℝ) : α → ℝ)) =
      (fun v => Pi.single v 1) '' range q := fun q => by
    rw [← range_comp]
    rfl
  ext x
  simp only [space, polyhedron, mem_iUnion, selection, Finset.mem_filter, Finset.mem_univ,
    true_and, exists_prop, Subtype.exists, h, range_orientedVertex]

/-- Triangles with the same vertices are equal. -/
theorem eq_of_range_eq {s t : Fin F.numTriangles}
    (h : range (F.vertex s) = range (F.vertex t)) : s = t :=
  F.triangle_injective (by
    rw [← Finset.coe_inj]
    simpa using h)

/-- An inner point of a triangle is in no other triangle. -/
theorem eq_of_inner {s t : Fin F.numTriangles} {y z : Fin 3 → ℝ} (hy : ∀ k, 0 < y k)
    (h : trianglePoint (F.vertex s) z = trianglePoint (F.vertex t) y) : s = t := by
  have hsub : range (F.vertex t) ⊆ range (F.vertex s) := by
    rintro _ ⟨k, rfl⟩
    exact exists_vertex_eq (F.vertex_injective t) h (hy k).ne'
  refine (eq_of_range_eq (Set.eq_of_subset_of_ncard_le hsub ?_)).symm
  rw [← image_univ, ← image_univ, ncard_image_of_injective _ (F.vertex_injective t),
    ncard_image_of_injective _ (F.vertex_injective s)]

/-- The surface of a unit cycle is a closed triangulation. -/
theorem isClosedTriangulation (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ}
    (hw : F.IsUnitCycle w) : IsClosedTriangulation (orientedVertex F w) where
  toIsTriangleSurface := (isTriangleSurface hF hw).1
  closed := (isTriangleSurface hF hw).2
  range_injective s t h := Subtype.ext (eq_of_range_eq (by
    rwa [range_orientedVertex, range_orientedVertex] at h))

/-- **The surface of a unit cycle** is a closed orientable surface, and its Euler characteristic is
that of the evaluation. -/
theorem surface_of_isUnitCycle (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ}
    (hw : F.IsUnitCycle w) :
    TopManifold.IsClosedManifold 2 (space F (selection F w)) ∧
      Nonempty (TopManifold.Orientation 2 (space F (selection F w))) ∧
        AlgebraicTopology.eulerCharacteristic (space F (selection F w)) =
          eulerChar F.vertex (selection F w) := by
  have h := isClosedTriangulation hF hw
  rw [eulerChar_eq_natCard (selection F w) {t // w t ≠ 0} id Function.injective_id
    (by simp [selection]), space_selection]
  exact ⟨h.isClosedManifold, h.nonempty_orientation, h.eulerCharacteristic_polyhedron⟩

variable {N : ℕ} (c : Colouring N F)

/-- **The monochrome surfaces** of a closed foam are closed orientable surfaces with the Euler
characteristics of the evaluation. -/
theorem monochrome_surface (hF : F.IsClosed) (i : Fin N) :
    TopManifold.IsClosedManifold 2 (space F (c.monochrome i)) ∧
      Nonempty (TopManifold.Orientation 2 (space F (c.monochrome i))) ∧
        AlgebraicTopology.eulerCharacteristic (space F (c.monochrome i)) =
          eulerChar F.vertex (c.monochrome i) := by
  rw [← c.selection_indicator]
  exact surface_of_isUnitCycle hF (c.isUnitCycle_indicator i)

/-- **The bichrome surfaces** of a closed foam are closed orientable surfaces with the Euler
characteristics of the evaluation. -/
theorem bichrome_surface (hF : F.IsClosed) (i j : Fin N) :
    TopManifold.IsClosedManifold 2 (space F (c.bichrome i j)) ∧
      Nonempty (TopManifold.Orientation 2 (space F (c.bichrome i j))) ∧
        AlgebraicTopology.eulerCharacteristic (space F (c.bichrome i j)) =
          eulerChar F.vertex (c.bichrome i j) := by
  rw [← Colouring.selection_pairWeight]
  exact surface_of_isUnitCycle hF (c.isUnitCycle_sub i j)

/-- A union of triangles is closed. -/
theorem isClosed_space (A : Finset (Fin F.numTriangles)) : IsClosed (space F A) :=
  (A.finite_toSet.isCompact_biUnion fun _ _ => (finite_range _).isCompact_convexHull ℝ).isClosed

/-- **The bichrome surface is the symmetric difference of the two monochrome ones**, with the
circles along which they part. -/
theorem closure_symmDiff_monochrome (i j : Fin N) :
    closure (space F (c.monochrome i) ∆ space F (c.monochrome j)) = space F (c.bichrome i j) := by
  refine subset_antisymm (closure_minimal ?_ (isClosed_space _)) fun x hx => ?_
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    all_goals
      obtain ⟨t, ht, hx⟩ := mem_space_iff.1 h1
      refine mem_space_iff.2 ⟨t, ?_, hx⟩
      have h3 := fun h => h2 (mem_space_iff.2 ⟨t, h, hx⟩)
      simp only [Colouring.monochrome, Colouring.bichrome, Finset.mem_filter, Finset.mem_univ,
        true_and] at *
      tauto
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_space_iff.1 hx
    let f : ℝ → Fin 3 → ℝ := fun r k => (1 - r) * y k + r * (1 / 3)
    have hf : ∀ r ∈ Ioo (0 : ℝ) 1, (∀ k, 0 < f r k) ∧ f r ∈ stdSimplex ℝ (Fin 3) := by
      intro r hr
      have hpos : ∀ k, 0 < f r k := fun k =>
        add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) (hy.1 k)) (by linarith [hr.1])
      refine ⟨hpos, fun k => (hpos k).le, ?_⟩
      simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2]
      simp
    have h0 : trianglePoint (F.vertex t) y = trianglePoint (F.vertex t) (f 0) := by simp [f]
    rw [h0]
    refine map_mem_closure (f := fun r => trianglePoint (F.vertex t) (f r)) (s := Ioo 0 1)
      ((continuous_trianglePoint _).comp (by fun_prop))
      (by rw [closure_Ioo zero_ne_one]; simp) fun r hr => ?_
    obtain ⟨hpos, hmem⟩ := hf r hr
    have key : ∀ A : Finset (Fin F.numTriangles),
        trianglePoint (F.vertex t) (f r) ∈ space F A ↔ t ∈ A := fun A => by
      refine ⟨fun h => ?_, fun h => mem_space_iff.2 ⟨t, h, _, hmem, rfl⟩⟩
      obtain ⟨s, hs, z, -, hz⟩ := mem_space_iff.1 h
      rwa [← eq_of_inner hpos hz]
    rw [mem_symmDiff, key, key]
    simp only [Colouring.monochrome, Colouring.bichrome, Finset.mem_filter, Finset.mem_univ,
      true_and] at *
    tauto

/-- **The denominator of the evaluation** has half the Euler characteristics of the bichrome
surfaces as exponents, and these are even. -/
theorem denominator_eq_prod_eulerCharacteristic (hF : F.IsClosed) :
    (∀ i j, Even (AlgebraicTopology.eulerCharacteristic (space F (c.bichrome i j)))) ∧
    c.denominator = ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^
          (AlgebraicTopology.eulerCharacteristic (space F (c.bichrome p.1 p.2)) / 2) := by
  simp only [(bichrome_surface c hF _ _).2.2]
  exact ⟨fun i j => Colouring.even_eulerChar_bichrome hF c i j, rfl⟩

end Checks.FoamSurfaces
