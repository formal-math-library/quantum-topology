import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The closed points of a scheme in a category of schemes

Let `k` be algebraically closed. In a category of schemes of finite type over `k` that contains the
point, the closed points of a scheme are the images of the morphisms from the point, and they are
dense. Different morphisms from the point have different images.
-/

universe v u w

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.Perverse.SchemeCategory

variable {C : Type u} [Category.{v} C] (S : SchemeCategory.{v, u, w} C) {X : C}

/-- Each closed point is the image of a morphism from the point. -/
theorem exists_mem_range {p : (S.scheme.obj X).left} (hp : IsClosed {p}) :
    ∃ x : S.point ⟶ X, p ∈ Set.range (S.scheme.map x).left := by
  let f : S.scheme.obj S.point ⟶ S.scheme.obj X :=
    Over.homMk ((S.scheme.obj S.point).hom ≫ pointOfClosedPoint (S.scheme.obj X).hom p hp)
      (by rw [Category.assoc, pointOfClosedPoint_comp, Category.comp_id])
  obtain ⟨x, hx⟩ := S.scheme.map_surjective f
  refine ⟨x, inv (S.scheme.obj S.point).hom (IsLocalRing.closedPoint S.k), ?_⟩
  rw [hx]
  simp [f]

variable (X) in
/-- The images of the morphisms from the point are dense. -/
theorem dense_iUnion_range : Dense (⋃ x : S.point ⟶ X, Set.range (S.scheme.map x).left) := by
  have : JacobsonSpace (S.scheme.obj X).left :=
    LocallyOfFiniteType.jacobsonSpace (S.scheme.obj X).hom
  exact (dense_iff_closure_eq.2 closure_closedPoints).mono
    fun p hp => Set.mem_iUnion.2 (S.exists_mem_range hp)

instance : Subsingleton (S.scheme.obj S.point).left :=
  ⟨fun _ _ => (Scheme.homeoOfIso (asIso (S.scheme.obj S.point).hom)).injective
    (Subsingleton.elim (α := PrimeSpectrum S.k) _ _)⟩

/-- Different morphisms from the point have disjoint images. -/
theorem disjoint_range {x y : S.point ⟶ X} (h : x ≠ y) :
    Disjoint (Set.range (S.scheme.map x).left) (Set.range (S.scheme.map y).left) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine h (S.scheme.map_injective (Over.OverMorphism.ext
    ((cancel_epi (inv (S.scheme.obj S.point).hom)).1
      (ext_of_apply_closedPoint_eq (S.scheme.obj X).hom (by simp) (by simp) ?_))))
  have hp (r : (S.scheme.obj S.point).left) :
      (S.scheme.map x).left r = (S.scheme.map y).left r := by
    rw [Subsingleton.elim r p, ← hq, Subsingleton.elim p q]
  exact hp _

/-- The images of two morphisms meet if they take points to the same point. -/
theorem not_disjoint_range {Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (x : S.point ⟶ X) (y : S.point ⟶ Y)
    (h : x ≫ f = y ≫ g) :
    ¬ Disjoint (Set.range (S.scheme.map f).left) (Set.range (S.scheme.map g).left) := by
  have p : (S.scheme.obj S.point).left :=
    inv (S.scheme.obj S.point).hom (IsLocalRing.closedPoint S.k)
  have hp : (S.scheme.map f).left ((S.scheme.map x).left p) =
      (S.scheme.map g).left ((S.scheme.map y).left p) := by
    have := congrArg (fun u => (S.scheme.map u).left p) h
    simpa using this
  exact Set.not_disjoint_iff.2 ⟨_, ⟨_, rfl⟩, _, hp.symm⟩

end ComplementaryLemmas.Perverse.SchemeCategory
