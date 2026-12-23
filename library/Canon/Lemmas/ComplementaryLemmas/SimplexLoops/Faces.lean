/-
The map on a simplex that loops of maps on its faces define.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Product
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Sign
import Mathlib.GroupTheory.Perm.Fin

/-!
# The map on a simplex that loops of maps on its faces define

Let `S(m)` be the space of maps `Δᵐ → Z` that send the boundary to the base point. Loops `pᵢ` of
`S(m)`, one for each face of `Δᵐ⁺¹`, define a point of `S(m + 1)`: at the point
`t dⁱ(z) + (1 - t) c`, where `c` is the centre, its value is that of `pᵢ(t)` at `z`.

## Main definitions

* `ComplementaryLemmas.faceLoops`: this map from families of loops of `S(m)` to `S(m + 1)`.
-/

universe u

open CategoryTheory unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The segments from the points of the boundary to the centre begin at the boundary. -/
theorem towardsCentre_zero {m : ℕ} (z : SimplexBoundary m) : towardsCentre (0, z) = z.1 :=
  stdSimplex.ext (funext fun i => by
    show (1 - ((0 : I) : ℝ)) * z.1 i + ((0 : I) : ℝ) * _ = z.1 i
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero])

/-- The inclusion of the `i`-th face in the boundary. -/
def faceInclusion {m : ℕ} (i : Fin (m + 2)) :
    C(stdSimplex ℝ (Fin (m + 1)), SimplexBoundary (m + 1)) :=
  ⟨fun z => ⟨stdSimplex.map i.succAbove z, i, map_succAbove_self i z⟩,
    (stdSimplex.continuous_map _).subtype_mk _⟩

/-- The point `t dⁱ(z) + (1 - t) c` of `Δᵐ⁺¹`, where `c` is the centre. -/
def facePoint (m : ℕ) :
    C(Fin (m + 2) × I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2))) where
  toFun x := towardsCentre (σ x.2.1, faceInclusion x.1 x.2.2)
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact towardsCentre.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      ((faceInclusion i).continuous.comp continuous_snd))

variable {m : ℕ}

/-- A point of a face, without its zero coordinate. -/
theorem facePoint_one (i : Fin (m + 2)) (w : stdSimplex ℝ (Fin (m + 2))) (hw : w i = 0) :
    facePoint m (i, 1, removeCoordinate i w hw) = w := by
  refine (congrArg (fun t => towardsCentre (t, _)) symm_one).trans ((towardsCentre_zero _).trans ?_)
  exact map_succAbove_removeCoordinate i w hw

/-- The segments from the faces to the centre cover the simplex. -/
theorem surjective_facePoint : Function.Surjective (facePoint m) := by
  intro w
  obtain ⟨⟨s, w', i, hi⟩, rfl⟩ := surjective_towardsCentre w
  refine ⟨(i, σ s, removeCoordinate i w' hi), congrArg towardsCentre (Prod.ext (symm_symm s)
    (Subtype.ext (map_succAbove_removeCoordinate i w' hi)))⟩

/-- If points of two different faces agree, they lie on the boundaries of the faces. -/
theorem exists_eq_zero_of_map_eq {i j : Fin (m + 2)} (hij : i ≠ j)
    {z z' : stdSimplex ℝ (Fin (m + 1))}
    (h : stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove z') : ∃ k, z k = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  exact ⟨k, by rw [← map_succAbove_apply i z k, h, map_succAbove_self]⟩

variable (Z : PointedTop.{u})

/-- A family of loops of maps on the faces, as a map on the disjoint union of the prisms over the
faces. -/
def uncurryFaces : C(basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z),
    C(Fin (m + 2) × I × stdSimplex ℝ (Fin (m + 1)), Z)) :=
  ContinuousMap.curry ⟨fun p => IsPrism.uncurryLoop (p.1 p.2.1) p.2.2, by
    have h : Continuous fun q : Fin (m + 2) ×
        (∀ _ : Fin (m + 2), pointedLoops (simplexLoops m Z)) × I × stdSimplex ℝ (Fin (m + 1)) =>
          IsPrism.uncurryLoop (q.2.1 q.1) q.2.2 :=
      continuous_prod_of_discrete_left.2 fun i => continuous_eval.comp
        ((IsPrism.uncurryLoop.continuous.comp ((continuous_apply i).comp continuous_fst)).prodMk
          continuous_snd)
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- A family of loops of maps on the faces, as a map on the prisms, factors through the simplex. -/
theorem factorsThrough_facePoint
    (p : basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)) :
    Function.FactorsThrough (uncurryFaces Z p) (facePoint m) := by
  rintro ⟨i, t, z⟩ ⟨j, s, w⟩ h
  obtain ⟨ht, h⟩ := towardsCentre_eq h
  obtain rfl : t = s := symm_bijective.injective ht
  rcases h with h | h
  · obtain rfl : t = 0 := symm_bijective.injective (h.trans symm_zero.symm)
    exact (IsPrism.uncurryLoop_of_boundary (p i) (0, z) (Or.inl rfl)).trans
      (IsPrism.uncurryLoop_of_boundary (p j) (0, w) (Or.inl rfl)).symm
  · have h' : stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove w := congrArg Subtype.val h
    by_cases hij : i = j
    · subst hij
      rw [map_succAbove_injective i h']
    · have hz := exists_eq_zero_of_map_eq hij h'
      have hw := exists_eq_zero_of_map_eq (Ne.symm hij) h'.symm
      exact (IsPrism.uncurryLoop_of_boundary (p i) (t, z) (Or.inr (Or.inr hz))).trans
        (IsPrism.uncurryLoop_of_boundary (p j) (t, w) (Or.inr (Or.inr hw))).symm

/-- The maps on the simplex that families of loops of maps on the faces define. -/
def descendFaces : C(basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z),
    C(stdSimplex ℝ (Fin (m + 2)), Z)) :=
  descend (facePoint m) surjective_facePoint (uncurryFaces Z) (factorsThrough_facePoint Z)

/-- The values of the maps that families of loops of maps on the faces define. -/
theorem descendFaces_apply (p : basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z))
    (i : Fin (m + 2)) (t : I) (z : stdSimplex ℝ (Fin (m + 1))) :
    descendFaces Z p (facePoint m (i, t, z)) = (loopPath (p i) t).1 z :=
  descend_apply (facePoint m) surjective_facePoint (uncurryFaces Z) (factorsThrough_facePoint Z) p
    (i, t, z)

/-- The point of `S(m + 1)` that a family of loops of `S(m)`, one for each face of `Δᵐ⁺¹`, defines:
at `t dⁱ(z) + (1 - t) c` its value is that of the `i`-th loop, at time `t`, at `z`. -/
def faceLoops (m : ℕ) :
    (basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)) ⟶ simplexLoops (m + 1) Z :=
  ⟨⟨fun p => ⟨descendFaces Z p, fun w ⟨i, hw⟩ => by
      rw [← facePoint_one i w hw, descendFaces_apply, Path.target]
      rfl⟩, (descendFaces Z).continuous.subtype_mk _⟩, by
    refine Subtype.ext (ContinuousMap.ext fun w => ?_)
    obtain ⟨⟨i, t, z⟩, rfl⟩ := surjective_facePoint w
    exact descendFaces_apply Z (basedPi _).base i t z⟩

/-- The value of the map that a family of loops of maps on the faces defines. -/
theorem faceLoops_apply (p : basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z))
    (i : Fin (m + 2)) (t : I) (z : stdSimplex ℝ (Fin (m + 1))) :
    ((faceLoops Z m).1 p).1 (facePoint m (i, t, z)) = (loopPath (p i) t).1 z :=
  descendFaces_apply Z p i t z

end ComplementaryLemmas
