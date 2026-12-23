/-
The Klein bottle has no orientation in local homology.
-/
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# The Klein bottle as a topological surface

## Main results

* `ComparisonTheorems.ThurstonNorm.isTopologicalManifold_kleinBottle`: the Klein bottle is a surface.
* `ComparisonTheorems.ThurstonNorm.isEmpty_rOrientation_of_homeomorph`: a copy of it has no orientation in
  local homology.
* `ComparisonTheorems.ThurstonNorm.nonempty_rOrientation_three_of_homeomorph`: in degree three, where its
  local homology vanishes, it has one.
-/

open AlgebraicTopology CategoryTheory.Limits Set TopManifold Topology
open scoped Manifold ContDiff

namespace ComparisonTheorems.ThurstonNorm

open Manifold (KleinBottle)

/-- The Klein bottle is a topological surface. -/
theorem isTopologicalManifold_kleinBottle : IsTopologicalManifold 2 KleinBottle :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩

/-- The slice `{p} × K` of the product of the circle with the Klein bottle `K` is a copy of `K`. -/
def kleinBottleSlice (p : Circle) : KleinBottle ≃ₜ ↥{q : Circle × KleinBottle | q.1 = p} where
  toFun y := ⟨(p, y), rfl⟩
  invFun q := q.1.2
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext q.2.symm rfl)

/-- A copy of the Klein bottle has no boundary. -/
theorem boundary_eq_empty_of_homeomorph {S : Type} [TopologicalSpace S] (e : KleinBottle ≃ₜ S) :
    boundary 2 S = ∅ := by
  rw [← image_boundary e, boundary_eq_modelBoundary, KleinBottle.boundary_eq_empty, image_empty]

/-- The complement of the boundary of a copy of the Klein bottle is a copy too. -/
noncomputable def complBoundaryHomeomorph {S : Type} [TopologicalSpace S] (e : KleinBottle ≃ₜ S) :
    KleinBottle ≃ₜ ↥(boundary 2 S)ᶜ :=
  e.trans ((Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr (by
    rw [boundary_eq_empty_of_homeomorph e, compl_empty])))

/-- A copy of the Klein bottle has no orientation in local homology. -/
theorem isEmpty_rOrientation_of_homeomorph {S : Type} [TopologicalSpace S] (e : KleinBottle ≃ₜ S) :
    IsEmpty (ROrientation ℤ 2 ↥(boundary 2 S)ᶜ) := ⟨fun ν => by
  have : BoundarylessManifold (𝓡∂ 2) KleinBottle :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 KleinBottle.boundary_eq_empty
  exact KleinBottle.not_isOrientable (Manifold.isOrientableB_iff_nonempty_rOrientation.2 (by
    rw [finrank_euclideanSpace_fin]
    exact ROrientation.nonempty_of_homeomorph (complBoundaryHomeomorph e).symm ν))⟩

/-- A copy of the Klein bottle has no local homology in degree three, so that the zero family is an
orientation in this degree. -/
theorem nonempty_rOrientation_three_of_homeomorph {S : Type} [TopologicalSpace S]
    (e : KleinBottle ≃ₜ S) : Nonempty (ROrientation ℤ 3 ↥(boundary 2 S)ᶜ) := by
  have hS := isTopologicalManifold_kleinBottle.of_homeomorph (complBoundaryHomeomorph e)
  have := hS.t2Space
  have h0 : ∀ x : ↥(boundary 2 S)ᶜ,
      Subsingleton (homologyAlong ℤ ({x} : Set ↥(boundary 2 S)ᶜ) 3) := fun x => by
    obtain ⟨Φ, hx⟩ := (hS.exists_chart x).resolve_right
      (eq_empty_iff_forall_notMem.1 (boundary_eq_empty_of_homeomorph (complBoundaryHomeomorph e)) x)
    have := ModuleCat.isZero_iff_subsingleton.1
      (homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank (R := ℤ) (i := 3) _
        Φ.isOpenEmbedding_restrict ⟨x, hx⟩ (by simp))
    exact (homologyAlong.bijective_map ℤ _ Φ.open_source.isOpenEmbedding_subtypeVal ⟨x, hx⟩
      3).2.subsingleton
  exact ⟨⟨fun x => ⟨0, Subsingleton.elim _ _⟩, fun x => ⟨univ, isOpen_univ, mem_univ x, 0,
    fun y _ => Subsingleton.elim _ _, fun y _ => Subsingleton.elim _ _⟩⟩⟩

end ComparisonTheorems.ThurstonNorm
