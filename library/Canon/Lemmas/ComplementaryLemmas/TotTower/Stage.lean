import Canon.Lemmas.ComplementaryLemmas.TotTower.CellHomotopy
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction
import Canon.Lemmas.ComplementaryLemmas.TotTower.Spectrum

/-!
# The fibres of the tower of total spectra

The map between two stages of the tower of total spectra of a cosimplicial spectrum `Y` is a
pullback of the restriction of maps `Δᵐ → Yᵐ` to the boundary of `Δᵐ`. Hence its homotopy fibre
consists, up to weak equivalence, of the maps `Δᵐ → Yᵐ` that are constant on the boundary.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas.TotStage

open SimplexFace SimplexMaps SequentialTower

/-- The maps of a family depend continuously on the family. -/
theorem continuous_level {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞}
    (k : {k : ℕ // (k : ℕ∞) < N}) : Continuous fun f : TotFamily Y N => f.1 k :=
  (continuous_apply (A := fun k : {k : ℕ // (k : ℕ∞) < N} =>
    C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) k).comp continuous_subtype_val

variable (Y : CosimplicialObject SequentialSpectrum.{u}) (m : ℕ)

/-- The map from the `m`-th stage to the stage before it. -/
abbrev stageMap : totSpectrum Y (m + 1 : ℕ) ⟶ totSpectrum Y m :=
  totSpectrumMap Y (Nat.cast_le.2 m.le_succ)

/-- The last map of a family, as a map of spectra. -/
def lastMap : totSpectrum Y (m + 1 : ℕ) ⟶ simplexMaps m (Y.obj ⦋m⦌) where
  app n := ⟨TotFamily.last (Y := cosimplicialLevel Y n), TotFamily.continuous_last⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- Leaving out the coordinate of a face recovers the point of the face. -/
theorem removeCoordinate_face {i : Fin (m + 2)} (y : stdSimplex ℝ (Fin (m + 1)))
    (h : face i y i = 0) : removeCoordinate i (face i y) h = y :=
  face_injective i (map_succAbove_removeCoordinate i _ h)

/-- The map from a stage to the maps from the boundary of the next simplex: on the face opposite to
the vertex `i` it is the last map of a family, followed by the coface `i`. -/
def toBoundary : totSpectrum Y (m + 1 : ℕ) ⟶ boundaryMaps m (Y.obj ⦋m + 1⦌) where
  app n := ⟨fun f => ⟨fun i => (Hom.app (Y.δ i) n).comp (TotFamily.last f), fun i j y y' h => by
      have e := TotFamily.δ_last_eq f (face i y) (face_apply_self i y)
        ((congrArg (fun z => z j) h).trans (face_apply_self j y'))
      rw [removeCoordinate_face] at e
      refine e.trans (congrArg (fun z => Hom.app (Y.δ j) n (TotFamily.last f z)) ?_)
      exact face_injective j ((map_succAbove_removeCoordinate j _ _).trans h)⟩,
    Continuous.subtype_mk (continuous_pi fun i => (ContinuousMap.continuous_postcomp
      (Hom.app (Y.δ i) n)).comp (TotFamily.continuous_last (Y := cosimplicialLevel Y n))) _⟩
  app_base n := Subtype.ext (funext fun i => ContinuousMap.ext fun _ => (Y.δ i).app_base n)
  app_structMap n t f := Subtype.ext (funext fun i => ContinuousMap.ext fun y =>
    (Y.δ i).app_structMap n t _)

/-- A family for the levels up to `m + 1` is the same as a family for the levels up to `m` with a
map `Δᵐ⁺¹ → Yᵐ⁺¹` that restricts on the boundary to the map given by the family. -/
def stagePullback : LevelPullback (stageMap Y (m + 1)) (boundaryRestriction m (Y.obj ⦋m + 1⦌))
    (lastMap Y (m + 1)) (toBoundary Y m) where
  w := hom_ext fun n f => Subtype.ext (funext fun i => ContinuousMap.ext fun y =>
    (f.2 m (Nat.cast_lt.2 (m + 1).lt_succ_self) i y).symm)
  pair n := ⟨fun x => TotFamily.extend x.1.1 x.1.2 fun i w =>
      (congrArg (fun g : (boundaryMaps m (Y.obj ⦋m + 1⦌)).space n => g.1 i w) x.2).symm,
    Continuous.subtype_mk (continuous_pi fun ⟨k, hk⟩ => by
      rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)).lt_or_eq with h | rfl
      · refine Continuous.congr ?_ fun x => (TotFamily.extendMap_of_lt x.1.1 x.1.2 h).symm
        exact (continuous_level (Y := cosimplicialLevel Y n) ⟨k, Nat.cast_lt.2 h⟩).comp
          (continuous_fst.comp continuous_subtype_val)
      · refine Continuous.congr ?_ fun x => (TotFamily.extendMap_last x.1.1 x.1.2).symm
        exact continuous_snd.comp continuous_subtype_val) _⟩
  fst n x := Subtype.ext (funext fun k =>
    TotFamily.extendMap_of_lt x.1.1 x.1.2 (Nat.cast_lt.1 k.2))
  snd n x := TotFamily.extendMap_last x.1.1 x.1.2
  ext n f g h h' := Subtype.ext (funext fun ⟨k, hk⟩ => by
    rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)).lt_or_eq with hk' | rfl
    · exact congrFun (congrArg Subtype.val h) ⟨k, Nat.cast_lt.2 hk'⟩
    · exact h')

/-- For a map `Δᵐ → Yᵐ` that is constant on the boundary, the map `Δᵏ → Yᵏ` that is the given one
for `k = m` and constant for `k ≠ m`. -/
def cellLevel (k : ℕ) : cellMaps m (Y.obj ⦋m⦌) ⟶ simplexMaps k (Y.obj ⦋k⦌) :=
  if h : k = m then h ▸
    { app _ := ⟨fun f => f.1, continuous_subtype_val⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  else 0

variable {Y m}

/-- At the level `m` the map is the given one. -/
theorem cellLevel_self {n : ℕ} (f : (cellMaps m (Y.obj ⦋m⦌)).space n) :
    Hom.app (cellLevel Y m m) n f = f.1 :=
  congrArg (fun φ : cellMaps m (Y.obj ⦋m⦌) ⟶ simplexMaps m (Y.obj ⦋m⦌) => Hom.app φ n f)
    (dif_pos rfl)

/-- At the levels `k ≠ m` the map is constant. -/
theorem cellLevel_of_ne {n : ℕ} (f : (cellMaps m (Y.obj ⦋m⦌)).space n) {k : ℕ} (h : k ≠ m) :
    Hom.app (cellLevel Y m k) n f = .const _ ((Y.obj ⦋k⦌).base n) :=
  congrArg (fun φ : cellMaps m (Y.obj ⦋m⦌) ⟶ simplexMaps k (Y.obj ⦋k⦌) => Hom.app φ n f)
    (dif_neg h)

/-- The maps agree along the cofaces. -/
theorem cellLevel_face {n : ℕ} (f : (cellMaps m (Y.obj ⦋m⦌)).space n) {k : ℕ} (hk : k < m)
    (i : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))) :
    Hom.app (cellLevel Y m (k + 1)) n f (face i z) =
      Hom.app (Y.δ i) n (Hom.app (cellLevel Y m k) n f z) := by
  have e : Hom.app (cellLevel Y m (k + 1)) n f (face i z) = (Y.obj ⦋k + 1⦌).base n := by
    rcases hk.nat_succ_le.eq_or_lt with rfl | h
    · rw [cellLevel_self]
      exact f.2 _ i (face_apply_self i z)
    · rw [cellLevel_of_ne f h.ne]
      rfl
  rw [e, cellLevel_of_ne f hk.ne]
  exact ((Y.δ i).app_base n).symm

variable (Y m)

/-- A map `Δᵐ → Yᵐ` that is constant on the boundary as a point of the `m`-th stage. -/
def ofCell : cellMaps m (Y.obj ⦋m⦌) ⟶ totSpectrum Y (m + 1 : ℕ) where
  app n := ⟨fun f => ⟨fun k => Hom.app (cellLevel Y m k.1) n f, fun _ h i z =>
      cellLevel_face f (Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 h)) i z⟩,
    Continuous.subtype_mk (continuous_pi fun k => (Hom.app (cellLevel Y m k.1) n).continuous) _⟩
  app_base n := Subtype.ext (funext fun k => (cellLevel Y m k.1).app_base n)
  app_structMap n t f := Subtype.ext (funext fun k => (cellLevel Y m k.1).app_structMap n t f)

/-- The last map of the family of a map `Δᵐ → Yᵐ` that is constant on the boundary. -/
theorem last_ofCell {n : ℕ} (f : (cellMaps m (Y.obj ⦋m⦌)).space n) :
    TotFamily.last (Hom.app (ofCell Y m) n f) = f.1 :=
  cellLevel_self f

/-- The family of a map `Δᵐ → Yᵐ` that is constant on the boundary gives on each face of `Δᵐ⁺¹` the
image of the map under a coface. -/
theorem ofCell_toBoundary : ofCell Y m ≫ toBoundary Y m =
    piLift (fun i => cellMap m (Y.δ i)) ≫ gather m (Y.obj ⦋m + 1⦌) :=
  hom_ext fun n f => Subtype.ext (funext fun i =>
    congrArg (Hom.app (Y.δ i) n).comp (last_ofCell Y m f))

/-- A map `Δᵐ → Yᵐ` that is constant on the boundary as a point of the homotopy fibre of the map
from the `m`-th stage to the stage before it. -/
def cellToStageFiber : cellMaps m (Y.obj ⦋m⦌) ⟶ fiber (stageMap Y m) where
  app n := ⟨fun f => ⟨(Hom.app (ofCell Y m) n f, .const _ ((totSpectrum Y m).base n)),
      Subtype.ext (funext fun k => (cellLevel_of_ne f (Nat.cast_lt.1 k.2).ne).symm), rfl⟩,
    Continuous.subtype_mk ((Hom.app (ofCell Y m) n).continuous.prodMk continuous_const) _⟩
  app_base n := ContinuousMap.MappingFiber.ext ((ofCell Y m).app_base n) fun _ => rfl
  app_structMap n t f := ContinuousMap.MappingFiber.ext ((ofCell Y m).app_structMap n t f)
    fun _ => ((totSpectrum Y m).structMap_base n t).symm

/-- Over the restriction of maps from `Δᵐ⁺¹` to the boundary, a map that is constant on the boundary
gives the point of the homotopy fibre with the constant path. -/
theorem cellToStageFiber_fiberMap : cellToStageFiber Y (m + 1) ≫
    fiberMap (lastMap Y (m + 1)) (toBoundary Y m) (stagePullback Y m).w =
      cellToFiber m (Y.obj ⦋m + 1⦌) :=
  hom_ext fun n f => ContinuousMap.MappingFiber.ext (last_ofCell Y (m + 1) f)
    fun _ => (toBoundary Y m).app_base n

/-- The `0`-th stage is the spectrum `Y⁰`, and the stage before it is a point. -/
def zeroStageIso : cellMaps 0 (Y.obj ⦋0⦌) ≅ fiber (stageMap Y 0) where
  hom := cellToStageFiber Y 0
  inv :=
    { app n := ⟨fun q => ⟨Hom.app (fiberProj _ ≫ lastMap Y 0) n q, fun z i h =>
          (one_ne_zero ((stdSimplex.eq_one_of_unique (X := Fin 1) z i).symm.trans h)).elim⟩,
        Continuous.subtype_mk (Hom.app (fiberProj _ ≫ lastMap Y 0) n).continuous _⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  hom_inv_id := hom_ext fun n f => Subtype.ext (last_ofCell Y 0 f)
  inv_hom_id := hom_ext fun n q => ContinuousMap.MappingFiber.ext
    (Subtype.ext (funext fun ⟨k, hk⟩ => by
      obtain rfl : k = 0 := Nat.lt_one_iff.1 (Nat.cast_lt.1 hk)
      exact cellLevel_self _))
    fun _ => Subtype.ext (funext fun k => (not_lt_zero k.2).elim)

/-- The maps `Δᵐ → Yᵐ` that are constant on the boundary are weakly equivalent to the homotopy fibre
of the map from the `m`-th stage to the stage before it. -/
theorem weakEquivalences_cellToStageFiber : weakEquivalences (cellToStageFiber Y m) := by
  cases m with
  | zero => exact weakEquivalences_of_isIso (zeroStageIso Y).hom
  | succ m =>
    have h₁ := (stagePullback Y m).weakEquivalences_fiberMap (boundaryLifting m (Y.obj ⦋m + 1⦌))
    have h₂ := weakEquivalences_cellToFiber m (Y.obj ⦋m + 1⦌)
    rw [← cellToStageFiber_fiberMap] at h₂
    exact weakEquivalences.of_postcomp _ _ h₁ h₂

end ComplementaryLemmas.TotStage
