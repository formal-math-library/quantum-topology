/-
Spatial refinements on the cube `2^(n+1)` that interpolate two spatial refinements on `2^n`.
-/
import Canon.Lemmas.Burnside.RefinementGlue
import Canon.Lemmas.Burnside.RefinementPullback

/-!
# Interpolating two spatial refinements over a cube of one more dimension

The functor `Burnside.Cube.dropLast n` from the cube category `2^(n+1)` to `2^n` forgets the
last coordinate. The pullback along it of a diagram `F` on `2^n` in the Burnside category is
the diagram on `2^(n+1)` with `F` on the face where the last coordinate is `1`, with `F` on the
face where it is `0`, and with identity correspondences on the morphisms between the two faces
that change the last coordinate only.

For two spatial refinements of `F` of the same dimension `k ≥ n + 1` there is a spatial
refinement of this diagram that is the first one on the face `1` and the second one on the face
`0`, and that has the full boxes on the morphisms that change the last coordinate only: this is
Proposition 5.22 (2) of Lawson, Lipshitz and Sarkar, *Khovanov homotopy type, Burnside
category, and products*, in the form of a diagram on the cube of one more dimension.

## Main definitions

* `Burnside.Cube.dropLast n`: the functor `2^(n+1) ⥤ 2^n` that forgets the last coordinate.

## Main results

* `Burnside.Cube.pullback_dropLast_boxes_lower_upper`: the pullback of a spatial refinement
  has the full boxes on the morphisms that change the last coordinate only.
* `Burnside.Cube.exists_spatialRefinement_interpolation`: the interpolating spatial refinement,
  with its collections of little boxes on the two faces and between them.
* `Burnside.Cube.exists_spatialRefinement_interpolation_map`: the same, with its maps on the
  two faces.
-/

universe u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

namespace Cube

/-- The functor from the cube category `2^(n+1)` to the cube category `2^n` that forgets the
last coordinate of a vertex. -/
def dropLast (n : ℕ) : Cube (n + 1) ⥤ Cube n where
  obj v := ⟨fun i => v.vertex i.castSucc⟩
  map f := ⟨⟨fun i => f.down.down i.castSucc⟩⟩

/-- The last coordinate of the source of a morphism of the cube category is `1` if that of its
target is. -/
theorem last_eq_true_of_hom {n : ℕ} {x y : Cube (n + 1)} (f : x ⟶ y)
    (hy : y.vertex (Fin.last n) = true) : x.vertex (Fin.last n) = true := by
  have h := f.down.down (Fin.last n)
  rw [hy] at h
  exact top_le_iff.1 h

/-- A sequence of composable morphisms of the cube category between two vertices that differ
at most in the last coordinate becomes a sequence of identities when the last coordinates are
forgotten. -/
theorem length_red_mapPath_dropLast {n : ℕ} {x y : Cube (n + 1)} (P : Quiver.Path x y)
    (h : (dropLast n).obj x = (dropLast n).obj y) :
    (red (mapPath (dropLast n) P)).length = 0 := by
  have h₁ := Cube.weight_add_length_le (red (mapPath (dropLast n) P)) (noIdentity_red _)
  have h₂ := congrArg Cube.weight h
  omega

/-- Two vertices of the cube that differ at most in the last coordinate have numbers of
coordinates `1` that differ by at most one. -/
theorem weight_le_weight_succ_of_dropLast_eq {n : ℕ} {x y : Cube (n + 1)}
    (h : (dropLast n).obj x = (dropLast n).obj y) : x.weight ≤ y.weight + 1 := by
  have hsub : (Finset.univ.filter fun i => x.vertex i = true) ⊆
      insert (Fin.last n) (Finset.univ.filter fun i => y.vertex i = true) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    refine Fin.lastCases (motive := fun i => x.vertex i = true → i ∈ insert (Fin.last n)
      (Finset.univ.filter fun i => y.vertex i = true)) (fun _ => Finset.mem_insert_self _ _)
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)) i hi.2
    have hi' := congrArg (fun v : Cube n => v.vertex i) h
    exact hi'.symm.trans hi
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The pullback of a spatial refinement along the functor that forgets the last coordinate
has the full boxes on the sequences of composable morphisms between two vertices that differ
at most in the last coordinate. -/
theorem pullback_dropLast_boxes_lower_upper (R : SpatialRefinement F k) {x y : Cube (n + 1)}
    (P : Quiver.Path x y) (h : (dropLast n).obj x = (dropLast n).obj y)
    (t : Fin (P.length - 1) → unitInterval)
    (a : ((pullback (dropLast n) F).map (composePath P).toLoc).carrier) :
    ((R.pullback (dropLast n)).boxes P t).lower a = 0 ∧
      ((R.pullback (dropLast n)).boxes P t).upper a = 1 :=
  R.boxes_lower_upper_of_length_red_eq_zero (mapPath (dropLast n) P)
    (length_red_mapPath_dropLast P h) _ _

/-- **Interpolation of two spatial refinements.** Let `F` be a diagram on the cube `2^n` in the
Burnside category and let `R₁` and `R₀` be two spatial refinements of `F` of the same dimension
`k ≥ n + 1`. The pullback of `F` to the cube `2^(n+1)` along the functor that forgets the last
coordinate has a `k`-dimensional spatial refinement whose collections of little boxes are those
of the pullback of `R₁` on the sequences of composable morphisms that end at a vertex with last
coordinate `1`, those of the pullback of `R₀` on the sequences that start at a vertex with last
coordinate `0`, and the full boxes on the sequences between two vertices that differ at most
in the last coordinate. -/
theorem exists_spatialRefinement_interpolation (hk : n + 1 ≤ k) (R₁ R₀ : SpatialRefinement F k) :
    ∃ R : SpatialRefinement (pullback (dropLast n) F) k,
      (∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), y.vertex (Fin.last n) = true →
        R.boxes P = (R₁.pullback (dropLast n)).boxes P) ∧
      (∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), x.vertex (Fin.last n) = false →
        R.boxes P = (R₀.pullback (dropLast n)).boxes P) ∧
      ∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), (dropLast n).obj x = (dropLast n).obj y →
        ∀ (t : Fin (P.length - 1) → unitInterval)
          (a : ((pullback (dropLast n) F).map (composePath P).toLoc).carrier),
          (R.boxes P t).lower a = 0 ∧ (R.boxes P t).upper a = 1 := by
  have hmid : ∀ ⦃x y z : Cube (n + 1)⦄, (x ⟶ y) → (y ⟶ z) →
      (dropLast n).obj x = (dropLast n).obj z →
      (dropLast n).obj x = (dropLast n).obj y ∧ (dropLast n).obj y = (dropLast n).obj z := by
    intro x y z f g h
    have hy : ∀ i : Fin n, y.vertex i.castSucc = x.vertex i.castSucc := fun i =>
      le_antisymm (f.down.down i.castSucc)
        ((congrArg (fun v : Cube n => v.vertex i) h).le.trans (g.down.down i.castSucc))
    have hxy : (dropLast n).obj x = (dropLast n).obj y :=
      congrArg Cube.mk (funext fun i => (hy i).symm)
    exact ⟨hxy, hxy.symm.trans h⟩
  obtain ⟨R, h₁, h₀, hv⟩ := exists_spatialRefinement_glue (chainLengthLE_cube (n + 1)) hk
    (fun v : Cube (n + 1) => v.vertex (Fin.last n) = true)
    (fun x y f hy => last_eq_true_of_hom f hy)
    (fun x y : Cube (n + 1) => (dropLast n).obj x = (dropLast n).obj y ∧
      x.vertex (Fin.last n) = true ∧ y.vertex (Fin.last n) = false)
    (fun x y h => ⟨h.2.1, by rw [h.2.2]; exact Bool.false_ne_true⟩)
    (fun x y z f g h hy => ⟨(hmid f g h.1).1, h.2.1, Bool.eq_false_iff.2 hy⟩)
    (fun x y z f g h hy => ⟨(hmid f g h.1).2, hy, h.2.2⟩)
    (fun x y p hp h => by
      have h₁ := Cube.weight_add_length_le p hp
      have h₂ := weight_le_weight_succ_of_dropLast_eq h.1
      omega)
    (R₁.pullback (dropLast n)) (R₀.pullback (dropLast n)) (R₁.pullback (dropLast n))
  refine ⟨R, h₁, fun x y P hx => h₀ P (by rw [hx]; exact Bool.false_ne_true),
    fun x y P h t a => ?_⟩
  by_cases hy : y.vertex (Fin.last n) = true
  · rw [h₁ P hy]
    exact pullback_dropLast_boxes_lower_upper R₁ P h t a
  · by_cases hx : x.vertex (Fin.last n) = true
    · rw [hv P ⟨h, hx, Bool.eq_false_iff.2 hy⟩]
      exact pullback_dropLast_boxes_lower_upper R₁ P h t a
    · rw [h₀ P hx]
      exact pullback_dropLast_boxes_lower_upper R₀ P h t a

/-- **Interpolation of two spatial refinements, on the maps.** In the situation of
`Burnside.Cube.exists_spatialRefinement_interpolation`, the maps of the interpolating spatial
refinement on a sequence of composable morphisms that ends at a vertex with last coordinate `1`
are the maps of `R₁` on the sequence without the last coordinates, and its maps on a sequence
that starts at a vertex with last coordinate `0` are those of `R₀`. -/
theorem exists_spatialRefinement_interpolation_map (hk : n + 1 ≤ k)
    (R₁ R₀ : SpatialRefinement F k) :
    ∃ R : SpatialRefinement (pullback (dropLast n) F) k,
      (∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), y.vertex (Fin.last n) = true →
        ∀ (t : Fin (P.length - 1) → unitInterval)
          (a : Wedge (F.obj ⟨(dropLast n).obj x⟩).carrier k),
          R.diagram.map P (t, a) = R₁.diagram.map (mapPath (dropLast n) P)
            (fun j => t (Fin.cast (congrArg (· - 1) (length_mapPath (dropLast n) P)) j), a)) ∧
      (∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), x.vertex (Fin.last n) = false →
        ∀ (t : Fin (P.length - 1) → unitInterval)
          (a : Wedge (F.obj ⟨(dropLast n).obj x⟩).carrier k),
          R.diagram.map P (t, a) = R₀.diagram.map (mapPath (dropLast n) P)
            (fun j => t (Fin.cast (congrArg (· - 1) (length_mapPath (dropLast n) P)) j), a)) ∧
      ∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), (dropLast n).obj x = (dropLast n).obj y →
        ∀ (t : Fin (P.length - 1) → unitInterval)
          (a : ((pullback (dropLast n) F).map (composePath P).toLoc).carrier),
          (R.boxes P t).lower a = 0 ∧ (R.boxes P t).upper a = 1 := by
  obtain ⟨R, h₁, h₀, hv⟩ := exists_spatialRefinement_interpolation hk R₁ R₀
  refine ⟨R, fun x y P hy t a => ?_, fun x y P hx t a => ?_, hv⟩
  · rw [R.map_eq P t a, h₁ P hy, ← (R₁.pullback (dropLast n)).map_eq P t a]
    exact R₁.pullback_map (dropLast n) P t a
  · rw [R.map_eq P t a, h₀ P hx, ← (R₀.pullback (dropLast n)).map_eq P t a]
    exact R₀.pullback_map (dropLast n) P t a

end Cube

end Burnside
