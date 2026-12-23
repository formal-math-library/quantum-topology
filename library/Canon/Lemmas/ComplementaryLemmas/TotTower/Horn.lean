import Canon.Lemmas.ComplementaryLemmas.TotTower.Cell
import Canon.Lemmas.StableHomotopy.LevelHomotopy

/-!
# Maps from a simplex that are trivial on all faces but one

The maps from `Δᵐ⁺¹` to a spectrum that are constant on all faces but the one opposite to the first
vertex can be contracted. Hence the contribution of this face to the connecting homomorphism is an
isomorphism.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SimplexMaps

open SimplexFace SimplexCylinder SequentialTower

variable (m : ℕ) (B : SequentialSpectrum.{u})

/-- The spectrum of maps from the simplex `Δᵐ⁺¹` to a spectrum `B` that are constant at the base
point on all faces but the one opposite to the first vertex. -/
abbrev hornMaps : SequentialSpectrum.{u} where
  space n := {f : C(stdSimplex ℝ (Fin (m + 2)), B.space n) //
    ∀ z (i : Fin (m + 1)), z i.succ = 0 → f z = B.base n}
  base n := ⟨ContinuousMap.const _ (B.base n), fun _ _ _ => rfl⟩
  structMap n := ⟨fun q => ⟨(simplexMaps (m + 1) B).structMap n (q.1, q.2.1), fun z i h =>
      (congrArg (fun b => B.structMap n (q.1, b)) (q.2.2 z i h)).trans (B.structMap_base n q.1)⟩,
    Continuous.subtype_mk (((simplexMaps (m + 1) B).structMap n).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  structMap_zero n f := Subtype.ext ((simplexMaps (m + 1) B).structMap_zero n f.1)
  structMap_one n f := Subtype.ext ((simplexMaps (m + 1) B).structMap_one n f.1)
  structMap_base n t := Subtype.ext ((simplexMaps (m + 1) B).structMap_base n t)

/-- The inclusion in the maps from the simplex. -/
def hornIncl : hornMaps m B ⟶ simplexMaps (m + 1) B where
  app _ := ⟨fun f => f.1, continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The restriction to the face opposite to the first vertex. -/
def hornFace : hornMaps m B ⟶ cellMaps m B where
  app _ := ⟨fun f => ⟨f.1.comp (face 0), fun y i h => f.2 _ i
      ((face_apply_succAbove 0 i y).trans h)⟩,
    Continuous.subtype_mk ((ContinuousMap.continuous_precomp (face 0)).comp
      continuous_subtype_val) _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable {m B} in
/-- A map on the face opposite to the first vertex, extended to the boundary, on that face. -/
theorem single_gather_zero {n : ℕ} (f : (cellMaps m B).space n) :
    (Hom.app (single _ 0 ≫ gather m B) n f).1 0 = f.1 :=
  congrArg Subtype.val (single_app_self _ f 0)

variable {m B} in
/-- A map on the face opposite to the first vertex, extended to the boundary, is constant on the
other faces. -/
theorem single_gather_succ {n : ℕ} (f : (cellMaps m B).space n) (i : Fin (m + 1)) :
    (Hom.app (single _ 0 ≫ gather m B) n f).1 i.succ = ContinuousMap.const _ (B.base n) :=
  congrArg Subtype.val (single_app_of_ne _ f (Fin.succ_ne_zero i))

/-- The maps on the simplex that are constant on all faces but the first one are the pairs of a map
on the simplex and a map on the first face with the same restrictions to the boundary. -/
def hornPullback : LevelPullback (hornFace m B) (boundaryRestriction m B) (hornIncl m B)
    (single _ 0 ≫ gather m B) where
  w := hom_ext fun n f => Subtype.ext (funext fun i => by
    induction i using Fin.cases with
    | zero => exact single_gather_zero _
    | succ i => exact (single_gather_succ _ i).trans (ContinuousMap.ext fun y =>
        (f.2 _ i (face_apply_self i.succ y)).symm))
  pair n := ⟨fun x => ⟨x.1.2, fun z i h => by
      have e := congrArg (fun g : (boundaryMaps m B).space n => g.1 i.succ (collapse i.succ z)) x.2
      rw [← face_collapse h]
      exact e.symm.trans (congrArg (fun g : C(stdSimplex ℝ (Fin (m + 1)), B.space n) =>
        g (collapse i.succ z)) (single_gather_succ x.1.1 i))⟩,
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
  fst n x := Subtype.ext ((congrArg (fun g : (boundaryMaps m B).space n => g.1 0) x.2).symm.trans
    (single_gather_zero x.1.1))
  snd _ _ := rfl
  ext _ _ _ _ h := Subtype.ext h

/-- The value of a map at the time `u` of the contraction of the simplex. -/
def hornSlide (n : ℕ) : C(((hornMaps m B).space n × I) × stdSimplex ℝ (Fin (m + 2)), B.space n) :=
  ⟨fun x => x.1.1.1 (slide (x.2, x.1.2)), continuous_eval.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (slide.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩

/-- The contraction of the maps that are constant on all faces but the first one. -/
def hornContraction (n : ℕ) : C((hornMaps m B).space n × I, (hornMaps m B).space n) :=
  ⟨fun x => ⟨(hornSlide m B n).curry x, fun _ i h => x.1.2 _ i (slide_apply_eq_zero h x.2)⟩,
    Continuous.subtype_mk (hornSlide m B n).curry.continuous _⟩

/-- The maps that are constant on all faces but the first one have trivial homotopy groups. -/
theorem group_hornMaps_eq_zero (k : ℤ) (x : (group k).obj (hornMaps m B)) : x = 0 := by
  have h := homotopyGroupMap_eq_of_levelHomotopy (f := 𝟙 (hornMaps m B)) (g := 0)
    (hornContraction m B) (fun n f => Subtype.ext (ContinuousMap.ext fun z =>
      congrArg f.1 (slide_zero z))) (fun n f => Subtype.ext (ContinuousMap.ext fun z =>
        f.2 _ 0 (slide_one_apply z 0))) (fun n t => rfl) k
  have e : 𝟙 ((group k).obj (hornMaps m B)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← group_map_zero]
    ext y
    exact DFunLike.congr_fun h y
  exact ConcreteCategory.congr_hom e x

/-- The contribution of the face opposite to the first vertex is an isomorphism. -/
theorem isIso_faceEdge_zero (k k' : ℤ) (h : 1 + k' = k) : IsIso (faceEdge m B k k' h 0) := by
  let φ : Arrow.mk (hornFace m B) ⟶ Arrow.mk (boundaryRestriction m B) :=
    Arrow.homMk (hornIncl m B) (single _ 0 ≫ gather m B) (hornPullback m B).w.symm
  have h₁ := Tower.isIso_boundary fibers k k' h (Arrow.mk (hornFace m B))
    (group_hornMaps_eq_zero m B k) (group_hornMaps_eq_zero m B k')
  have h₂ : IsIso ((group k').map (fiberFunctor.map φ)) :=
    isIso_group_map k' ((hornPullback m B).weakEquivalences_fiberMap (boundaryLifting m B))
  have e : faceEdge m B k k' h 0 = (fibers.boundary k k' h).app (Arrow.mk (hornFace m B)) ≫
      (group k').map (fiberFunctor.map φ) := (fibers.boundary k k' h).naturality φ
  rw [e]
  exact IsIso.comp_isIso' h₁ h₂

end ComplementaryLemmas.SimplexMaps
