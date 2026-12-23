/-
The oriented surface with one marked boundary interval that a gluing pattern describes.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.EMetricSpace.Paracompact
import Canon.Surface.GluingPattern
import Canon.FactorizationHomology.Collar
import Canon.Lemmas.FactorizationHomology.BandSheets
import Canon.Lemmas.FactorizationHomology.EtalePlaneMap

/-!
# The surface of a gluing pattern

A gluing pattern `P` of rank `n` describes an oriented surface `Σ(P)` with one marked boundary
interval: a disc whose boundary carries the intervals `0, 1, …, 2 n` in this order, and `n`
handles, the `i`-th a band whose two ends are glued to the intervals `P(i)` and `P(i')`; the
interval `0` is marked.

The surface is built spread over the plane.  The disc is the strip `0 < y < 1`; its upper edge
is the marked interval and its lower edge carries the interval `k`, for `1 ≤ k ≤ 2 n`, over
`k - 3/4 < x < k - 1/4`, so that the intervals `0, 1, …, 2 n` follow one another
counterclockwise.  The handle `H_i` hangs under the strip: two legs under the intervals `P(i)`
and `P(i')`, joined by a bar at depth between `1` and `2`.  Bands of different handles may lie
over one another in the plane; they are kept apart by a third coordinate, so that the surface
is a subset of `ℝ² × ℝ` whose projection to the plane is a local homeomorphism.  The charts are
the restrictions of this projection, and the orientation is that of the plane.

## Main definitions

* `GluingPattern.markedInterval P`: the surface `Σ(P)` with its marked boundary interval: the
  oriented surface `GluingPattern.markedInterval.surface P`, without its boundary, and the collar
  `GluingPattern.collarHom P` of the marked interval, an oriented embedding of the plane.
-/

universe u

open scoped Manifold ContDiff
open FactorizationHomology

noncomputable section

namespace GluingPattern

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The part of the plane that the handle `H_i` of the surface of a gluing pattern lies over:
the legs `P(i) - 3/4 < x < P(i) - 1/4` and `P(i') - 3/4 < x < P(i') - 1/4`, for `-2 < y < 1`,
and the bar `P(i) - 3/4 < x < P(i') - 1/4`, for `-2 < y < -1`.  Above the line `y = 0` the legs
lie in the strip, so the handle itself is the part `y ≤ 0`. -/
def markedInterval.band (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -2 < q 1 ∧
    ((q 1 < 1 ∧
        (q 0 ∈ Set.Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inl i) : ℕ) + 3 / 4) ∨
          q 0 ∈ Set.Ioo ((P.toEquiv (.inr i) : ℕ) + 1 / 4 : ℝ)
            ((P.toEquiv (.inr i) : ℕ) + 3 / 4))) ∨
      (q 1 < -1 ∧
        q 0 ∈ Set.Ioo ((P.toEquiv (.inl i) : ℕ) + 1 / 4 : ℝ) ((P.toEquiv (.inr i) : ℕ) + 3 / 4)))}

/-- The points of the surface of a gluing pattern, as a subset of `ℝ² × ℝ`: the strip
`0 < y < 1` at height `0`, and for each handle `H_i` the part of the plane
`markedInterval.band i` at the height `(i + 1) * min y 0`, which is `0` where the handle meets
the strip and separates the handles below it. -/
def points : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (0 < p.1 1 ∧ p.1 1 < 1 ∧ p.2 = 0) ∨
    ∃ i : Fin n, p.1 ∈ markedInterval.band P i ∧ p.2 = ((i : ℕ) + 1 : ℝ) * min (p.1 1) 0}

/-- The set of points of the surface of a gluing pattern, in the universe `u`. -/
def Carrier : Type u :=
  ULift.{u} ↥(points P)

instance : TopologicalSpace (Carrier.{u} P) :=
  inferInstanceAs (TopologicalSpace (ULift.{u} ↥(points P)))

instance : T2Space (Carrier.{u} P) :=
  inferInstanceAs (T2Space (ULift.{u} ↥(points P)))

instance : ParacompactSpace (Carrier.{u} P) :=
  inferInstanceAs (ParacompactSpace (ULift.{u} ↥(points P)))

/-- The projection of the surface of a gluing pattern to the plane. -/
def proj (m : Carrier.{u} P) : Orthant ∅ :=
  ⟨m.down.1.1, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem isOpen_band (i : Fin n) : IsOpen (markedInterval.band P i) := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have hIoo : ∀ a b : ℝ, IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Ioo a b} := fun a b =>
    isOpen_Ioo.preimage h0
  exact (isOpen_lt continuous_const h1).inter
    (((isOpen_lt h1 continuous_const).inter ((hIoo _ _).union (hIoo _ _))).union
      ((isOpen_lt h1 continuous_const).inter (hIoo _ _)))

/-- The bands of two handles do not meet above the line `y = -1`: there each is made of the
legs under its own two intervals. -/
theorem eq_of_mem_band {i j : Fin n} {q : EuclideanSpace ℝ (Fin 2)}
    (hi : q ∈ markedInterval.band P i) (hj : q ∈ markedInterval.band P j) (hq : -1 < q 1) :
    i = j := by
  have key : ∀ e e' : Fin n ⊕ Fin n,
      q 0 ∈ Set.Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4) →
      q 0 ∈ Set.Ioo ((P.toEquiv e' : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e' : ℕ) + 3 / 4) → e = e' := by
    intro e e' h h'
    have h1 : ((P.toEquiv e : ℕ) : ℝ) < (P.toEquiv e' : ℕ) + 1 := by linarith [h.1, h'.2]
    have h2 : ((P.toEquiv e' : ℕ) : ℝ) < (P.toEquiv e : ℕ) + 1 := by linarith [h'.1, h.2]
    have h3 : (P.toEquiv e : ℕ) < (P.toEquiv e' : ℕ) + 1 := by exact_mod_cast h1
    have h4 : (P.toEquiv e' : ℕ) < (P.toEquiv e : ℕ) + 1 := by exact_mod_cast h2
    exact P.toEquiv.injective (Fin.ext (by omega))
  rcases hi.2 with ⟨_, hi⟩ | ⟨hi, _⟩
  · rcases hj.2 with ⟨_, hj⟩ | ⟨hj, _⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj <;> have h := key _ _ hi hj <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> exact h
    · linarith
  · linarith

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj.{u} P : Carrier.{u} P → Orthant ∅) :=
  isLocalHomeomorph_bandSheets.{u} (isOpen_band P) fun _ _ _ hi hj hq => (eq_of_mem_band P) hi hj hq

/-- The charts of the surface of a gluing pattern: the local homeomorphisms to the plane that
the projection restricts to. -/
instance : ChartedSpace (Orthant ∅) (Carrier.{u} P) :=
  (isLocalHomeomorph_proj.{u} P).etaleChartedSpace

theorem atlas_eq_proj :
    ∀ e ∈ atlas (Orthant ∅) (Carrier.{u} P), ⇑e = (proj.{u} P : Carrier.{u} P → Orthant ∅) :=
  fun _ h => h

instance : IsManifold (orthantCorners ∅) ∞ (Carrier.{u} P) :=
  Manifold.isManifold_of_atlas_eq (atlas_eq_proj.{u} P) _ _

/-- The surface `Σ(P)` of a gluing pattern `P` of rank `n`, oriented and without its boundary:
the disc `0 < y < 1`, whose upper edge is the marked boundary interval `0` and whose lower edge
carries the boundary intervals `1, …, 2 n` from left to right, the interval `k` over
`k - 3/4 < x < k - 1/4`, together with a band `H_i` for each `i`, which leaves the disc
through the interval `P(i)`, returns through the interval `P(i')`, and meets no other band.
The surface is spread over the plane by `GluingPattern.proj`, a local homeomorphism whose
restrictions are the charts, and its orientation is the standard orientation of the plane. -/
def markedInterval.surface : FactorizationHomology.Surface.{u} false where
  carrier := Carrier.{u} P
  model := Orthant ∅
  corners := orthantCorners ∅
  range_corners := ⟨∅, range_orthantCorners ∅⟩
  tangential := Manifold.orientationOfAtlasEq (atlas_eq_proj.{u} P)
    ((Manifold.Orientation.euclidean 2).toFun 0)

/-- The depth function of the collar of the marked interval: `σ(x) = 1 / (1 + e^(-x))`
rescaled to an increasing diffeomorphism of the line onto the interval `1/2 < y < 1`. -/
def collarHeight (x : ℝ) : ℝ :=
  (1 + Real.sigmoid x) / 2

theorem collarHeight_pos (x : ℝ) : 0 < collarHeight x := by
  have h := Real.sigmoid_pos x
  unfold collarHeight
  linarith

theorem collarHeight_lt_one (x : ℝ) : collarHeight x < 1 := by
  have h := Real.sigmoid_lt_one x
  unfold collarHeight
  linarith

theorem half_lt_collarHeight (x : ℝ) : 1 / 2 < collarHeight x := by
  have h := Real.sigmoid_pos x
  unfold collarHeight
  linarith

theorem collarHeight_le_iff {x y : ℝ} : collarHeight x ≤ collarHeight y ↔ x ≤ y := by
  unfold collarHeight
  rw [← Real.sigmoid_le_iff (a := x) (b := y)]
  constructor <;> intro h <;> linarith

theorem exists_collarHeight_eq {t y : ℝ} (h : collarHeight t ≤ y) (h1 : y < 1) :
    ∃ x, collarHeight x = y := by
  have h0 := Real.sigmoid_pos t
  unfold collarHeight at h ⊢
  obtain ⟨x, hx⟩ : 2 * y - 1 ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    constructor <;> linarith
  exact ⟨x, by rw [hx]; ring⟩

theorem contDiff_collarHeight : ContDiff ℝ ∞ collarHeight :=
  (contDiff_const.add (contDiff_sigmoid.of_le le_top)).div_const 2

theorem deriv_collarHeight_pos (x : ℝ) : 0 < deriv collarHeight x := by
  have h : HasDerivAt collarHeight (Real.sigmoid x * (1 - Real.sigmoid x) / 2) x :=
    ((Real.hasDerivAt_sigmoid x).const_add 1).div_const 2
  rw [h.deriv]
  have h0 := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  nlinarith [mul_pos h0 (sub_pos.2 h1)]

/-- The collar of the marked interval in the coordinates of the plane: the diffeomorphism
`(x, y) ↦ (-y, (1 + σ(x)) / 2)` of the plane onto the part `1/2 < y < 1` of the strip, a quarter
turn followed by the depth function. -/
def collarMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-p 1, collarHeight (p 0)]

theorem collarMap_mem (p : EuclideanSpace ℝ (Fin 2)) : (collarMap p, (0 : ℝ)) ∈ points P :=
  Or.inl ⟨collarHeight_pos (p 0), collarHeight_lt_one (p 0), rfl⟩

/-- The collar of the marked interval, as a map from the plane to the surface. -/
def collar (x : ModelDisk.{u} (Orthant ∅)) : Carrier.{u} P :=
  ULift.up ⟨(collarMap (ModelDisk.toPlane x), 0), collarMap_mem P _⟩

theorem collarMap_eq :
    collarMap = PlaneMap.prod id collarHeight ∘ PlaneMap.rot (Real.pi / 2) := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change -p 1 = Real.cos (Real.pi / 2) * p 0 - Real.sin (Real.pi / 2) * p 1
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · change collarHeight (p 0) =
      collarHeight (Real.sin (Real.pi / 2) * p 0 + Real.cos (Real.pi / 2) * p 1)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring_nf

theorem contDiff_collarMap : ContDiff ℝ ∞ collarMap := by
  rw [collarMap_eq]
  exact (PlaneMap.contDiff_prod contDiff_id contDiff_collarHeight).comp (PlaneMap.contDiff_rot _)

theorem injective_collarMap : Function.Injective collarMap := by
  rw [collarMap_eq]
  exact (PlaneMap.injective_prod Function.injective_id fun x y h =>
    le_antisymm (collarHeight_le_iff.1 h.le) (collarHeight_le_iff.1 h.ge)).comp
      (PlaneMap.injective_rot _)

theorem det_fderiv_collarMap_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ collarMap p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd : Differentiable ℝ collarHeight := contDiff_collarHeight.differentiable (by simp)
  have hprod : Differentiable ℝ (PlaneMap.prod id collarHeight) :=
    (PlaneMap.contDiff_prod (n := ∞) contDiff_id contDiff_collarHeight).differentiable (by simp)
  have hrot : Differentiable ℝ (PlaneMap.rot (Real.pi / 2)) :=
    (PlaneMap.contDiff_rot (n := ∞) _).differentiable (by simp)
  rw [collarMap_eq, fderiv_comp p (hprod _) (hrot _), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, PlaneMap.det_fderiv_rot, PlaneMap.det_fderiv_prod differentiable_id hd,
    mul_one]
  simpa using deriv_collarHeight_pos _

theorem continuous_collar :
    Continuous (collar.{u} P : ModelDisk.{u} (Orthant ∅) → Carrier.{u} P) :=
  continuous_uliftUp.comp (Continuous.subtype_mk
    ((contDiff_collarMap.continuous.comp ModelDisk.continuous_toPlane).prodMk
      continuous_const) _)

theorem proj_collar (x : ModelDisk.{u} (Orthant ∅)) :
    (proj.{u} P (collar.{u} P x)).val = collarMap (ModelDisk.toPlane x) :=
  rfl

theorem injective_collar :
    Function.Injective (collar.{u} P : ModelDisk.{u} (Orthant ∅) → Carrier.{u} P) :=
  fun _ _ h => congrArg ModelDisk.ofPlane
    (injective_collarMap (congrArg (fun m : Carrier.{u} P => m.down.1.1) h))

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞
      (collar.{u} P : ModelDisk.{u} (Orthant ∅) → Carrier.{u} P) :=
  isLocalDiffeomorph_of_proj_eq_planeMap (atlas_eq_proj.{u} P) (continuous_collar P)
    contDiff_collarMap (proj_collar P) fun p => (det_fderiv_collarMap_pos p).ne'

theorem preserves_collar :
    (ModelDisk.orientation.{u} (orthantCorners ∅)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (atlas_eq_proj.{u} P)
        ((Manifold.Orientation.euclidean 2).toFun 0))
      (collar.{u} P) :=
  preserves_of_proj_eq_planeMap (atlas_eq_proj.{u} P) (continuous_collar P)
    (contDiff_collarMap.of_le (by simp)) (proj_collar P) det_fderiv_collarMap_pos _

/-- The collar of the marked boundary interval `0` of the surface of a gluing pattern: the
orientation preserving embedding of the plane onto the part `1/2 < y < 1` of the disc,
`(x, y) ↦ (-y, (1 + σ(x)) / 2)` with `σ(x) = 1 / (1 + e^(-x))`.  As `x` tends to `+∞` the
point tends to the upper edge of the disc, which is the marked interval. -/
def collarHom :
    FactorizationHomology.Surface.plane.{u} false ⟶ markedInterval.surface.{u} P :=
  (⟨⟨collar.{u} P, continuous_collar P⟩, ⟨injective_collar P, isLocalDiffeomorph_collar P⟩,
    preserves_collar P⟩ :
    FactorizationHomology.Surface.OrientedEmbedding (FactorizationHomology.Surface.plane.{u} false)
      (markedInterval.surface.{u} P))

/-- A point of the surface of a gluing pattern above the line `y = 1/2` lies on the disc. -/
theorem height_eq_zero_of_half_lt {m : Carrier.{u} P} (hm : 1 / 2 < m.down.1.1 1) :
    m.down.1.1 1 < 1 ∧ m.down.1.2 = 0 := by
  rcases m.down.2 with ⟨_, h1, h2⟩ | ⟨i, hi, hz⟩
  · exact ⟨h1, h2⟩
  · rcases hi.2 with ⟨h, _⟩ | ⟨h, _⟩
    · change m.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (m.down.1.1 1) 0 at hz
      exact ⟨by linarith, by rw [hz, min_eq_right (by linarith), mul_zero]⟩
    · linarith

/-- The image in `Σ(P)` of the half-plane `t ≤ x` of the collar of the marked interval is the
part of the surface at or above the height of `t`. -/
theorem image_collarHom (t : ℝ) :
    FactorizationHomology.Surface.Hom.toContinuousMap (collarHom.{u} P) ''
        {p | t ≤ ModelDisk.toPlane p 0} =
      {m : Carrier.{u} P | collarHeight t ≤ m.down.1.1 1} := by
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact collarHeight_le_iff.2 hx
  · intro hm
    have hm' : collarHeight t ≤ m.down.1.1 1 := hm
    obtain ⟨h1, hz⟩ := height_eq_zero_of_half_lt P (lt_of_lt_of_le (half_lt_collarHeight t) hm')
    obtain ⟨x, hx⟩ := exists_collarHeight_eq hm' h1
    refine ⟨ModelDisk.ofPlane !₂[x, -(m.down.1.1 0)], collarHeight_le_iff.1 (hx ▸ hm'), ?_⟩
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (PiLp.ext fun i => ?_) hz.symm))
    fin_cases i
    · exact neg_neg (m.down.1.1 0)
    · exact hx

/-- The collar of the marked interval of the surface of a gluing pattern is proper at its end
(`FactorizationHomology.Surface.IsProperAtEnd`): the images of the half-planes `t ≤ x` are
closed in `Σ(P)`. -/
theorem isProperAtEnd_collarHom :
    FactorizationHomology.Surface.IsProperAtEnd (collarHom.{u} P) := fun t => by
  have hc : Continuous fun m : Carrier.{u} P => m.down.1.1 1 :=
    (continuous_coord 1).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  rw [image_collarHom]
  exact isClosed_le continuous_const hc

/-- The surface `Σ(P)` of a gluing pattern `P` of rank `n`, with its marked boundary interval:
the oriented surface `GluingPattern.markedInterval.surface P` and the collar
`GluingPattern.collarHom P` of its marked interval.  The surface is a disc with the boundary
intervals `0, 1, …, 2 n` in this order, counterclockwise, and a band `H_i` for each `i`, an
untwisted handle whose two ends are glued to the intervals `P(i)` and `P(i')`.  It is built
spread over the plane: the disc is the strip `0 < y < 1`, with the interval `0` as its upper edge
and the interval `k ≥ 1` on its lower edge over `k - 3/4 < x < k - 1/4`; the band `H_i` hangs
under the strip, two legs under the intervals `P(i)` and `P(i')` joined by a bar, and bands that
cross in the plane are kept apart; the charts are the restrictions of the projection to the plane
and the orientation is that of the plane.  The interval `0` is marked by its collar, the oriented
embedding `(x, y) ↦ (-y, (1 + σ(x)) / 2)` of the plane onto the part `1/2 < y < 1` of the disc.
Every chart of `Σ(P)` is onto an open set of the plane.  The embeddings of open discs into
`Σ(P)` and their stacking along the collar are what the factorization homology of `Σ(P)` and its
module structure use (`FactorizationHomology.IsIntervalModuleOf`).

See more: bzbj-integrating-quantum-groups p.35
Convention: the surface with its marked boundary interval `0` is given in the equivalent form that factorization homology uses (a collared boundary, BZBJ p.4 l.31-33): its interior and the collar of the interval, proper at the end `x → +∞`, where the interval lies; `0, 1, …, 2n` follow counterclockwise. -/
def markedInterval :
    Σ S : FactorizationHomology.Surface.{u} false,
      (FactorizationHomology.Surface.plane.{u} false ⟶ S) :=
  ⟨markedInterval.surface.{u} P, collarHom.{u} P⟩

end GluingPattern
