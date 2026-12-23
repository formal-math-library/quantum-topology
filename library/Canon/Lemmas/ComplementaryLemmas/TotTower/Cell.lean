import Canon.Lemmas.ComplementaryLemmas.SequentialTower.Additivity
import Canon.Lemmas.ComplementaryLemmas.TotTower.BoundaryRestriction

/-!
# Maps from a simplex that are trivial on its boundary

For a spectrum `B` the maps from the simplex `Δᵐ` to `B` that are constant on the boundary form a
spectrum. A map of this kind on one face of `Δᵐ⁺¹` extends by the base point to the boundary of
`Δᵐ⁺¹`.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SimplexMaps

open SimplexFace SimplexCylinder SequentialTower

variable (m : ℕ) {B B' : SequentialSpectrum.{u}}

/-- The spectrum of maps from the simplex `Δᵐ` to a spectrum `B` that are constant at the base point
on the boundary of `Δᵐ`. -/
abbrev cellMaps (B : SequentialSpectrum.{u}) : SequentialSpectrum.{u} where
  space n := {f : C(stdSimplex ℝ (Fin (m + 1)), B.space n) // ∀ z i, z i = 0 → f z = B.base n}
  base n := ⟨ContinuousMap.const _ (B.base n), fun _ _ _ => rfl⟩
  structMap n := ⟨fun q => ⟨(simplexMaps m B).structMap n (q.1, q.2.1), fun z i h =>
      (congrArg (fun b => B.structMap n (q.1, b)) (q.2.2 z i h)).trans (B.structMap_base n q.1)⟩,
    Continuous.subtype_mk (((simplexMaps m B).structMap n).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  structMap_zero n f := Subtype.ext ((simplexMaps m B).structMap_zero n f.1)
  structMap_one n f := Subtype.ext ((simplexMaps m B).structMap_one n f.1)
  structMap_base n t := Subtype.ext ((simplexMaps m B).structMap_base n t)

/-- A map of spectra, applied to the maps from a simplex that are constant on the boundary. -/
def cellMap (g : B ⟶ B') : cellMaps m B ⟶ cellMaps m B' where
  app n := ⟨fun f => ⟨(Hom.app g n).comp f.1, fun z i h =>
      (congrArg (Hom.app g n) (f.2 z i h)).trans (g.app_base n)⟩,
    Continuous.subtype_mk ((ContinuousMap.continuous_postcomp (Hom.app g n)).comp
      continuous_subtype_val) _⟩
  app_base n := Subtype.ext (ContinuousMap.ext fun _ => g.app_base n)
  app_structMap n t f := Subtype.ext (ContinuousMap.ext fun z => g.app_structMap n t (f.1 z))

/-- If two faces of a simplex meet in a point, then this point has weight `0` at some vertex of the
first face. -/
theorem exists_eq_zero {i j : Fin (m + 2)} (h : i ≠ j) {y y' : stdSimplex ℝ (Fin (m + 1))}
    (e : face i y = face j y') : ∃ l, y l = 0 := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h.symm
  refine ⟨l, ?_⟩
  rw [← face_apply_succAbove i l y, hl, e, face_apply_self]

/-- Maps on all the faces of a simplex that are constant on the boundaries of the faces form a map
on the boundary of the simplex. -/
def gather (B : SequentialSpectrum.{u}) :
    pi (fun _ : Fin (m + 2) => cellMaps m B) ⟶ boundaryMaps m B where
  app n := ⟨fun g => ⟨fun i => (g i).1, fun i j y y' h => by
      by_cases e : i = j
      · subst e
        rw [face_injective i h]
      · obtain ⟨l, hl⟩ := exists_eq_zero m e h
        obtain ⟨l', hl'⟩ := exists_eq_zero m (Ne.symm e) h.symm
        exact ((g i).2 y l hl).trans ((g j).2 y' l' hl').symm⟩,
    Continuous.subtype_mk (continuous_pi fun i => continuous_subtype_val.comp
      (continuous_apply i)) _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- A map on a simplex that is constant on the boundary, extended to a simplex of one dimension more
by identifying the vertices `i` and `i + 1`. -/
def extend (B : SequentialSpectrum.{u}) (i : Fin (m + 1)) :
    cellMaps m B ⟶ simplexMaps (m + 1) B where
  app _ := ⟨fun f => f.1.comp (degenerate i),
    (ContinuousMap.continuous_precomp (degenerate i)).comp continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- On the boundary, the extended map is the given one on the faces opposite to `i` and `i + 1`, and
constant on the other faces. -/
theorem extend_boundaryRestriction (B : SequentialSpectrum.{u}) (i : Fin (m + 1)) :
    extend m B i ≫ boundaryRestriction m B =
      piLift (fun j => if j = i.castSucc ∨ j = i.succ then 𝟙 _ else 0) ≫ gather m B := by
  refine hom_ext fun n f => Subtype.ext (funext fun j => ContinuousMap.ext fun y => ?_)
  by_cases h : j = i.castSucc ∨ j = i.succ
  · refine Eq.trans ?_ (congrArg (fun φ : cellMaps m B ⟶ cellMaps m B => (Hom.app φ n f).1 y)
      (if_pos h)).symm
    rcases h with rfl | rfl
    · exact congrArg f.1 (degenerate_face_castSucc i y)
    · exact congrArg f.1 (degenerate_face_succ i y)
  · refine Eq.trans ?_ (congrArg (fun φ : cellMaps m B ⟶ cellMaps m B => (Hom.app φ n f).1 y)
      (if_neg h)).symm
    exact f.2 _ _ (degenerate_face_apply (fun e => h (Or.inl e)) (fun e => h (Or.inr e)) y)

variable (B : SequentialSpectrum.{u}) (k k' : ℤ) (h : 1 + k' = k)

/-- The connecting homomorphism of the restriction of maps from a simplex to its boundary. -/
def edge : (group k).obj (boundaryMaps m B) ⟶
    (group k').obj (fiber (boundaryRestriction m B)) :=
  boundary k k' h (Arrow.mk (boundaryRestriction m B))

/-- The connecting homomorphism vanishes on maps that extend to the simplex. -/
theorem map_boundaryRestriction_edge {A : SequentialSpectrum.{u}} (f : A ⟶ simplexMaps (m + 1) B) :
    (group k).map (f ≫ boundaryRestriction m B) ≫ edge m B k k' h = 0 := by
  ext x
  rw [Functor.map_comp]
  exact (fibers.exact_boundary k k' h (Arrow.mk (boundaryRestriction m B))).apply_apply_eq_zero _

/-- The connecting homomorphism on maps that are constant on all faces but the one opposite to the
vertex `i`. -/
def faceEdge (i : Fin (m + 2)) : (group k).obj (cellMaps m B) ⟶
    (group k').obj (fiber (boundaryRestriction m B)) :=
  (group k).map (single _ i ≫ gather m B) ≫ edge m B k k' h

/-- The connecting homomorphism on maps that are constant on the boundaries of all faces is the sum
of the contributions of the faces. -/
theorem map_gather_edge {A : SequentialSpectrum.{u}} (φ : Fin (m + 2) → (A ⟶ cellMaps m B)) :
    (group k).map (piLift φ ≫ gather m B) ≫ edge m B k k' h =
      ∑ i, (group k).map (φ i) ≫ faceEdge m B k k' h i := by
  rw [Functor.map_comp, group_map_piLift, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [faceEdge, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]

/-- The contributions of neighbouring faces cancel, because a map that is the same on both extends
to the simplex. -/
theorem faceEdge_castSucc_add_succ (i : Fin (m + 1)) :
    faceEdge m B k k' h i.castSucc + faceEdge m B k k' h i.succ = 0 := by
  have e := map_boundaryRestriction_edge m B k k' h (extend m B i)
  rw [extend_boundaryRestriction, map_gather_edge] at e
  rw [← e, Fintype.sum_eq_add i.castSucc i.succ Fin.castSucc_lt_succ.ne]
  · rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp]
  · intro j hj
    rw [if_neg (not_or.2 hj), group_map_zero, Limits.zero_comp]

/-- The contributions of the faces alternate. -/
theorem faceEdge_eq (i : Fin (m + 2)) :
    faceEdge m B k k' h i = (-1 : ℤ) ^ (i : ℕ) • faceEdge m B k k' h 0 := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, pow_zero, one_smul]
  | succ i ih =>
    rw [eq_neg_of_add_eq_zero_right (faceEdge_castSucc_add_succ m B k k' h i), ih, Fin.val_castSucc,
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

end ComplementaryLemmas.SimplexMaps
