import Canon.Lemmas.ComplementaryLemmas.TotTower.Horn

/-!
# Homotopy groups of maps from a simplex that are trivial on the boundary

For a spectrum `B` the homotopy group `π_k` of the spectrum of maps from `Δᵐ` to `B` that are
constant on the boundary is `π_{k+m} B`, naturally in `B`.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SimplexMaps

open SimplexFace SimplexCylinder SequentialTower

variable (m : ℕ) (B : SequentialSpectrum.{u})

/-- The maps from `Δᵐ⁺¹` that are constant on the boundary are the strict fibre of the restriction
to the boundary. -/
def cellStrictFiberIso : cellMaps (m + 1) B ≅ strictFiber (boundaryRestriction m B) where
  hom :=
    { app n := ⟨fun f => ⟨f.1, Subtype.ext (funext fun i => ContinuousMap.ext fun y =>
          f.2 _ i (face_apply_self i y))⟩, Continuous.subtype_mk continuous_subtype_val _⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  inv :=
    { app n := ⟨fun f => ⟨f.1, fun z i h => by
          rw [← face_collapse h]
          exact congrArg (fun g : (boundaryMaps m B).space n => g.1 i (collapse i z)) f.2⟩,
        Continuous.subtype_mk continuous_subtype_val _⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The maps from `Δᵐ⁺¹` that are constant on the boundary as a part of the homotopy fibre of the
restriction to the boundary. -/
def cellToFiber : cellMaps (m + 1) B ⟶ fiber (boundaryRestriction m B) :=
  (cellStrictFiberIso m B).hom ≫ strictFiberToFiber _

/-- The maps from `Δᵐ⁺¹` that are constant on the boundary are weakly equivalent to the homotopy
fibre of the restriction to the boundary. -/
theorem weakEquivalences_cellToFiber : weakEquivalences (cellToFiber m B) :=
  weakEquivalences.comp_mem _ _ (weakEquivalences_of_isIso _)
    (boundaryLifting m B).weakEquivalences_strictFiberToFiber

section Naturality

variable {B} {B' : SequentialSpectrum.{u}} (g : B ⟶ B')

/-- A map of spectra, applied to the maps from a simplex. -/
def simplexMap : simplexMaps m B ⟶ simplexMaps m B' where
  app n := ⟨(Hom.app g n).comp, ContinuousMap.continuous_postcomp (Hom.app g n)⟩
  app_base n := ContinuousMap.ext fun _ => g.app_base n
  app_structMap n t f := ContinuousMap.ext fun z => g.app_structMap n t (f z)

/-- A map of spectra, applied to the maps from the boundary of a simplex. -/
def boundaryMap : boundaryMaps m B ⟶ boundaryMaps m B' where
  app n := ⟨fun f => ⟨fun i => (Hom.app g n).comp (f.1 i), fun i j y y' h =>
      congrArg (Hom.app g n) (f.2 i j y y' h)⟩,
    Continuous.subtype_mk (continuous_pi fun i => (ContinuousMap.continuous_postcomp
      (Hom.app g n)).comp ((continuous_apply i).comp continuous_subtype_val)) _⟩
  app_base n := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => g.app_base n)
  app_structMap n t f := Subtype.ext (funext fun i => ContinuousMap.ext fun y =>
    g.app_structMap n t (f.1 i y))

/-- The restriction to the boundary is natural in the spectrum. -/
def restrictionMap : Arrow.mk (boundaryRestriction m B) ⟶ Arrow.mk (boundaryRestriction m B') :=
  Arrow.homMk (simplexMap (m + 1) g) (boundaryMap m g) rfl

/-- The extension of a map on the first face to the boundary is natural in the spectrum. -/
theorem single_gather_boundaryMap : (single _ 0 ≫ gather m B) ≫ boundaryMap m g =
    cellMap m g ≫ single _ 0 ≫ gather m B' := by
  refine hom_ext fun n f => Subtype.ext (funext fun i => ?_)
  induction i using Fin.cases with
  | zero =>
    exact (congrArg (Hom.app g n).comp (single_gather_zero f)).trans
      (single_gather_zero (Hom.app (cellMap m g) n f)).symm
  | succ i =>
    have e : (Hom.app g n).comp (ContinuousMap.const (stdSimplex ℝ (Fin (m + 1))) (B.base n)) =
        ContinuousMap.const _ (B'.base n) := ContinuousMap.ext fun _ => g.app_base n
    exact ((congrArg (Hom.app g n).comp (single_gather_succ f i)).trans e).trans
      (single_gather_succ (Hom.app (cellMap m g) n f) i).symm

/-- The maps from `Δᵐ⁺¹` that are constant on the boundary lie naturally in the homotopy fibre of
the restriction to the boundary. -/
theorem cellToFiber_naturality :
    cellToFiber m B ≫ fiberMap (simplexMap (m + 1) g) (boundaryMap m g) rfl =
      cellMap (m + 1) g ≫ cellToFiber m B' :=
  hom_ext fun n _ => ContinuousMap.MappingFiber.ext rfl fun _ => (boundaryMap m g).app_base n

end Naturality

section Shift

variable (k k' : ℤ) (h : 1 + k' = k)

/-- The isomorphism of `π_k` of the maps from `Δᵐ` with `π_{k-1}` of the maps from `Δᵐ⁺¹`, constant
on the boundaries. -/
def cellShiftIso : (group k).obj (cellMaps m B) ≅ (group k').obj (cellMaps (m + 1) B) :=
  @asIso _ _ _ _ (faceEdge m B k k' h 0) (isIso_faceEdge_zero m B k k' h) ≪≫
    (@asIso _ _ _ _ ((group k').map (cellToFiber m B))
      (isIso_group_map k' (weakEquivalences_cellToFiber m B))).symm

/-- The isomorphism is the contribution of the first face to the connecting homomorphism. -/
theorem cellShiftIso_hom_comp : (cellShiftIso m B k k' h).hom ≫ (group k').map (cellToFiber m B) =
    faceEdge m B k k' h 0 := by
  have i := isIso_group_map k' (weakEquivalences_cellToFiber m B)
  exact (Category.assoc _ _ _).trans ((congrArg _ (IsIso.inv_hom_id _)).trans (Category.comp_id _))

variable {B} in
/-- The isomorphism is natural in the spectrum. -/
theorem cellShiftIso_naturality {B' : SequentialSpectrum.{u}} (g : B ⟶ B') :
    (group k).map (cellMap m g) ≫ (cellShiftIso m B' k k' h).hom =
      (cellShiftIso m B k k' h).hom ≫ (group k').map (cellMap (m + 1) g) := by
  have i := isIso_group_map k' (weakEquivalences_cellToFiber m B')
  rw [← cancel_mono ((group k').map (cellToFiber m B')), Category.assoc, cellShiftIso_hom_comp,
    Category.assoc, ← Functor.map_comp, ← cellToFiber_naturality, Functor.map_comp,
    ← Category.assoc, cellShiftIso_hom_comp, faceEdge, faceEdge, ← Category.assoc,
    ← Functor.map_comp, ← single_gather_boundaryMap, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg _ ((fibers.boundary k k' h).naturality (restrictionMap m g))

end Shift

/-- A map from the simplex `Δ⁰` is a point. -/
def cellPointIso : B ≅ cellMaps 0 B where
  hom :=
    { app _ := ⟨fun b => ⟨ContinuousMap.const _ b, fun z i h =>
          (one_ne_zero ((stdSimplex.eq_one_of_unique (X := Fin 1) z i).symm.trans h)).elim⟩,
        Continuous.subtype_mk ContinuousMap.continuous_const' _⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  inv :=
    { app _ := ⟨fun f => f.1 (default : stdSimplex ℝ (Fin 1)),
        (continuous_eval_const (default : stdSimplex ℝ (Fin 1))).comp continuous_subtype_val⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := hom_ext fun _ f => Subtype.ext (ContinuousMap.ext fun _ =>
    congrArg f.1 (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _))

/-- The homotopy group `π_k` of the maps from `Δᵐ` that are constant on the boundary is `π_{k+m}` of
the spectrum. -/
def cellIso : (m : ℕ) → (k t : ℤ) → k + m = t → ((group t).obj B ≅ (group k).obj (cellMaps m B))
  | 0, k, t, h => eqToIso (congrArg (fun n => (group n).obj B) (show t = k by omega)) ≪≫
      (group k).mapIso (cellPointIso B)
  | m + 1, k, t, h => cellIso m (1 + k) t (by omega) ≪≫ cellShiftIso m B (1 + k) k rfl

variable {B} in
/-- The isomorphism of homotopy groups is natural in the spectrum. -/
theorem cellIso_naturality {B' : SequentialSpectrum.{u}} (g : B ⟶ B') (m : ℕ) (k t : ℤ)
    (h : k + m = t) : (group t).map g ≫ (cellIso B' m k t h).hom =
      (cellIso B m k t h).hom ≫ (group k).map (cellMap m g) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : t = k := by omega
    rw [cellIso, cellIso, eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans,
      Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  | succ m ih =>
    rw [cellIso, cellIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ih, Category.assoc,
      Category.assoc, cellShiftIso_naturality]

end ComplementaryLemmas.SimplexMaps
