import Canon.CobordismProgram.Collapse.Proofs.FrameTurn
import Canon.CobordismProgram.Collapse.Proofs.PointBase
import Canon.CobordismProgram.Collapse.Proofs.SpectrumMap

/-!
# The collapse of the unit of the Thom spectrum over a point

At a point `x` whose plane lies in `ℝ^N`, the unit of the Madsen–Tillmann spectrum is the loop
running once around the complement of the plane in `ℝ^(2d+N)`: the iterated suspension of the
origin of `ℝ^d`, carried over by an isometry which carries the first `d` axes to a frame of the
plane.  That isometry being joined to the identity, the collapse carries the unit into the
component of the plane with the value of the frame.

## Main definitions

* `CobordismProgram.Collapse.raisedVector q y`: the iterated suspension of the origin.
* `CobordismProgram.Collapse.frameTurn p N t`: the isometries joining the identity to one carrying
  the first axes to the frame.
* `CobordismProgram.Collapse.thomVertex p hp hN`: the unit, as a vertex over a set.

## Main results

* `CobordismProgram.Collapse.π₀_mk_collapseMap_thomVertex`
* `CobordismProgram.Collapse.isGroupLocal_bordismToLoops_of_thomVertex`
-/

open CategoryTheory Limits Opposite Set Bundle Canon Canon.Bordism CobordismLow
  CobordismProgram.Submanifolds CobordismProgram.Stages CobordismProgram.MadsenTillmann
  CobordismProgram.StableGluing CobordismProgram.Excision
open CobordismLow.Slices (elementMap)
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-! ### Suspensions of the origin -/

/-- The iterated suspension of the origin of `ℝ^d` at a point of the cube. -/
def raisedVector : ∀ q : ℕ, (Fin q → I) → EuclideanSpace ℝ (Fin (d + q))
  | 0, _ => 0
  | q + 1, y => raiseVector (y 0) (raisedVector q fun j ↦ y j.succ)

/-- It lies in the unit ball. -/
theorem norm_raisedVector_le (q : ℕ) (y : Fin q → I) : ‖raisedVector (d := d) q y‖ ≤ 1 := by
  induction q with
  | zero => simp [raisedVector]
  | succ q ih => exact (norm_raiseVector_le _ (ih _)).1

/-- On the boundary of the cube it has length one. -/
theorem norm_raisedVector_eq_one {q : ℕ} {y : Fin q → I} (hy : y ∈ Cube.boundary (Fin q)) :
    ‖raisedVector (d := d) q y‖ = 1 := by
  induction q with
  | zero => exact hy.choose.elim0
  | succ q ih =>
    refine (norm_raiseVector_le _ (norm_raisedVector_le q _)).2 ?_
    obtain ⟨i, hi⟩ := hy
    induction i using Fin.cases with
    | zero => exact Or.inr hi
    | succ j => exact Or.inl (ih ⟨j, hi⟩)

/-- It depends continuously on the point. -/
theorem continuous_raisedVector (q : ℕ) : Continuous (raisedVector (d := d) q) := by
  induction q with
  | zero => exact continuous_const
  | succ q ih =>
    show Continuous fun y : Fin (q + 1) → I ↦
      raiseVector (y 0) (raisedVector (d := d) q fun j ↦ y j.succ)
    have h : Continuous fun (y : Fin (q + 1) → I) (j : Fin q) ↦ y j.succ :=
      continuous_pi fun j ↦ continuous_apply j.succ
    exact continuous_raiseVector.comp ((continuous_apply 0).prodMk (ih.comp h))

/-- Its first `d` coordinates vanish. -/
theorem raisedVector_castAdd (q : ℕ) (y : Fin q → I) (i : Fin d) :
    raisedVector q y (Fin.castAdd q i) = 0 := by
  induction q with
  | zero => simp [raisedVector]
  | succ q ih =>
    show raiseVector (y 0) (raisedVector q _) (Fin.castAdd q i).castSucc = 0
    simp [raiseVector, ih]

/-- A vector orthogonal to the columns is orthogonal to the plane of a value. -/
theorem planeMap_apply_eq_zero {N : ℕ} {θ : C(X, TopCat.infiniteGrassmannian d)}
    (v : PlaneValue (kind θ N) d) {w : EuclideanSpace ℝ (Fin N)}
    (h : ∀ m, ⟪(v.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).2 m, w⟫ = 0) :
    (euclideanPlaneMap θ N v).1 w = 0 := by
  show (Submodule.span ℝ (range _)).starProjection w = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨m, rfl⟩ := hu; exact h m
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]

variable (p₀ : Frames θ)

/-- The value of the frame at the plane of the first `d` axes. -/
def frameAt : ∀ q : ℕ, PlaneValue (kind (colours θ 1) (d + q)) d
  | 0 => ⟨frameValue p₀, ⊤, by simp, isAdmissible_frameValue p₀⟩
  | q + 1 => planeValueSucc (colours θ 1) (d + q) (frameAt q)

/-- Its columns are the coordinates of the frame on the first `d` axes. -/
theorem frameAt_val (q : ℕ) : (frameAt p₀ q).1 =
    ((p₀.proj, 0), fun m ↦ ∑ i, frameCoord p₀ i m • axis (Fin.castAdd q i)) := by
  induction q with
  | zero =>
    refine Prod.ext rfl (funext fun m ↦ ?_)
    show ∑ i, frameCoord p₀ i m • toCoords d 0 (0, Pi.single i 1) =
      ∑ i, frameCoord p₀ i m • axis (Fin.castAdd 0 i)
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (frameCoord p₀ i m • ·) ?_
    have h : ((0, Pi.single i 1) : Ambient d) = inclLinear d 0 (0, Pi.single i 1) :=
      Prod.ext (funext fun j ↦ by simp [inclLinear]) rfl
    show toCoords d 0 (0, Pi.single i 1) = _
    rw [h, toCoords_inclLinear, ContinuousLinearEquiv.symm_apply_eq]
    refine Prod.ext (funext fun j ↦ j.elim0) (funext fun k ↦ ?_)
    show _ = EuclideanSpace.single (Fin.castAdd 0 i) (1 : ℝ) (Fin.castAdd 0 k)
    simp [Pi.single_apply, PiLp.single_apply, Fin.ext_iff]
  | succ q ih =>
    show stabValue (colours θ 1) (d + q) (frameAt p₀ q).1 = _
    rw [ih]
    refine Prod.ext rfl (funext fun m ↦ ?_)
    show inclSucc (d + q) (∑ i, frameCoord p₀ i m • axis (Fin.castAdd q i)) = _
    simp [map_sum, map_smul, inclSucc_axis, Fin.castSucc_castAdd]

/-- The suspensions of the origin are orthogonal to the plane of the frame. -/
theorem inner_frameAt_raisedVector (q : ℕ) (y : Fin q → I) (m : ℕ) :
    ⟪((frameAt p₀ q).1 : (X × Fin 1) × (ℕ → EuclideanSpace ℝ (Fin (d + q)))).2 m,
      raisedVector q y⟫ = 0 := by
  rw [frameAt_val]
  simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left, raisedVector_castAdd]

/-- The iterated suspension of the origin of the plane of the frame. -/
def raisedPoint (q : ℕ) (y : Fin q → I) :
    ThomPlanes (euclideanPlaneMap (colours θ 1) (d + q)) :=
  thomMk _ ⟨(frameAt p₀ q, raisedVector q y),
    planeMap_apply_eq_zero _ (inner_frameAt_raisedVector p₀ q y), norm_raisedVector_le q y⟩

/-- It depends continuously on the point. -/
theorem continuous_raisedPoint (q : ℕ) : Continuous (raisedPoint p₀ q) :=
  (continuous_thomMk _).comp ((continuous_const.prodMk (continuous_raisedVector q)).subtype_mk _)

/-- On the boundary of the cube it is the base point. -/
theorem raisedPoint_eq_base {q : ℕ} {y : Fin q → I} (hy : y ∈ Cube.boundary (Fin q)) :
    raisedPoint p₀ q y = thomBase _ :=
  thomMk_eq_base _ (norm_raisedVector_eq_one (d := d) hy)

/-- The suspensions as loops of closed submanifolds. -/
def raisedLoop (q : ℕ) (a : SimplexCategoryᵒᵖ) : (closedStage (colours θ 1) q).obj a :=
  ⟨fun _ y ↦ collapseAt (colours θ 1) 1 (raisedPoint p₀ q y),
    (isMember_collapseAt (θ := colours θ 1) (N := d + q) (τ := fun _ ↦ 1)
      (f := fun p : TopologicalSimplex a.unop.len × (Fin q → I) ↦ raisedPoint p₀ q p.2)
      ((continuous_raisedPoint p₀ q).comp continuous_snd) continuous_const).1,
    fun _ _ hy ↦ (congrArg (collapseAt (colours θ 1) (N := d + q) 1)
      (raisedPoint_eq_base p₀ hy)).trans (collapseAt_base (colours θ 1) 1)⟩

/-- They give the plane with the value of the frame. -/
theorem stageIncl_raisedLoop (q : ℕ) (a : SimplexCategoryᵒᵖ) :
    (stageIncl θ 1 q).app a (raisedLoop p₀ q a) = (stageIncl θ 1 0).app a (frameLoop p₀ a) := by
  induction q with
  | zero =>
    refine congrArg _ (Subtype.ext (funext fun _ ↦ funext fun y ↦ funext fun e ↦ ?_))
    show toMember _ ((thomKey _ (thomMk _ _)).map _) e = some (frameValue p₀)
    rw [thomKey_thomMk, if_pos (by simp [raisedVector])]
    refine if_pos ?_
    have hL : ∀ z, (euclideanPlaneMap (colours θ 1) (d + 0) (frameAt p₀ 0)).1 z = z := fun z ↦ by
      refine (mem_toSubmodule_iff _ _).1 ?_
      rw [isPlaneMap_planeMap (colours θ 1) _ (frameAt p₀ 0) ⊤ (by simp)
        (isAdmissible_frameValue p₀)]
      trivial
    simp only [hL, footAt, Icc.coe_one, sub_self, sub_zero]
  | succ q ih =>
    refine Eq.trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (closedStep_stageIncl θ 1 q) a) (raisedLoop p₀ q a))) ih
    refine congrArg ((stageIncl θ 1 (q + 1)).app a) (Subtype.ext (funext fun _ ↦ funext fun y ↦ ?_))
    exact collapseAt_one_thomRaise (colours θ 1) (y 0) (raisedPoint p₀ q fun j ↦ y j.succ)

/-! ### Turning to a point of the stage -/

variable (N : ℕ)

/-- The axes beyond the stage and the plane. -/
def beyondAxis (i : Fin d) : EuclideanSpace ℝ (Fin (d + (d + N))) :=
  axis ⟨d + N + i, by omega⟩

/-- The first axes and those beyond are orthonormal. -/
theorem orthonormal_axes :
    Orthonormal ℝ (Sum.elim (fun i ↦ axis (Fin.castAdd (d + N) i)) (beyondAxis (d := d) N)) := by
  classical
  refine orthonormal_iff_ite.2 ?_
  rintro (i | i) (k | k) <;> have := i.2 <;> have := k.2 <;>
    simp [beyondAxis, EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff] <;> omega

variable {N} (hN : p₀.proj ∈ stage θ N)
include hN

/-- The point lies in the bigger stage. -/
theorem stage_mem_add : p₀.proj ∈ stage θ (d + (d + N)) := stage_mono θ (by omega) hN

/-- The frame and the axes beyond it are orthonormal. -/
theorem orthonormal_stageFrame_beyondAxis :
    Orthonormal ℝ (Sum.elim (stageFrame p₀ (d + (d + N))) (beyondAxis N)) := by
  classical
  have hzero : ∀ i k, ⟪stageFrame p₀ (d + (d + N)) i, beyondAxis N k⟫ = (0 : ℝ) := fun i k ↦ by
    obtain ⟨u, hu⟩ := hN (TangentialFibre.vec_mem (p₀.basis i))
    simp [beyondAxis, EuclideanSpace.inner_single_right, stageFrame, ← hu,
      TopCat.finiteCoordinates_apply]
    intro h
    omega
  refine orthonormal_iff_ite.2 ?_
  rintro (i | i) (k | k)
  · simpa using orthonormal_iff_ite.1 (orthonormal_stageFrame (stage_mem_add p₀ hN)) i k
  · simpa using hzero i k
  · simpa using (real_inner_comm _ _).trans (hzero k i)
  · simpa using orthonormal_iff_ite.1 (orthonormal_axes N) (Sum.inr i) (Sum.inr k)

omit hN in
variable (N) in
/-- The isometries joining the identity to one which carries the first axes to the frame. -/
def frameTurn (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + (d + N))) →L[ℝ] EuclideanSpace ℝ (Fin (d + (d + N))) :=
  (turn (stageFrame p₀ (d + (d + N))) (beyondAxis N) (-(t * (Real.pi / 2)))).comp
    (turn (fun i ↦ axis (Fin.castAdd (d + N) i)) (beyondAxis N) (t * (Real.pi / 2)))

omit hN in
variable (N) in
/-- The turns depend continuously on time. -/
theorem continuous_frameTurn : Continuous (frameTurn p₀ N) :=
  ((continuous_turn _ _).comp (by fun_prop)).clm_comp ((continuous_turn _ _).comp (by fun_prop))

/-- The turns keep lengths. -/
theorem norm_frameTurn (t : ℝ) (u : EuclideanSpace ℝ (Fin (d + (d + N)))) :
    ‖frameTurn p₀ N t u‖ = ‖u‖ :=
  (norm_turn (orthonormal_stageFrame_beyondAxis p₀ hN) _ _).trans
    (norm_turn (orthonormal_axes N) _ _)

/-- The last turn carries the first axes to the frame. -/
theorem frameTurn_one_axis (i : Fin d) :
    frameTurn p₀ N 1 (axis (Fin.castAdd (d + N) i)) = stageFrame p₀ (d + (d + N)) i := by
  rw [frameTurn, one_mul, ContinuousLinearMap.comp_apply,
    turn_apply_fst (orthonormal_axes N), turn_apply_snd (orthonormal_stageFrame_beyondAxis p₀ hN)]

/-- The turns keep inner products. -/
theorem inner_frameTurn (t : ℝ) (u v : EuclideanSpace ℝ (Fin (d + (d + N)))) :
    ⟪frameTurn p₀ N t u, frameTurn p₀ N t v⟫ = ⟪u, v⟫ :=
  (⟨(frameTurn p₀ N t).toLinearMap, norm_frameTurn p₀ hN t⟩ :
    EuclideanSpace ℝ (Fin (d + (d + N))) →ₗᵢ[ℝ] _).inner_map_map u v

/-- A turned value is admissible at a plane. -/
theorem isAdmissible_turned (t : ℝ) : ∃ W : Submodule ℝ _, Module.finrank ℝ W = d ∧
    (kind (colours θ 1) (d + (d + N))).IsAdmissible W
      ((kind (colours θ 1) (d + (d + N))).map (frameTurn p₀ N t) (frameAt p₀ (d + N)).1) := by
  obtain ⟨W, -, hW⟩ := (frameAt p₀ (d + N)).2
  have h := (kind (colours θ 1) (d + (d + N))).isAdmissible_map hW (L := frameTurn p₀ N t)
    (Function.Injective.injOn (⟨(frameTurn p₀ N t).toLinearMap, norm_frameTurn p₀ hN t⟩ :
      EuclideanSpace ℝ (Fin (d + (d + N))) →ₗᵢ[ℝ] _).injective)
  exact ⟨_, IsThetaValue.finrank_eq h, h⟩

/-- The turned suspensions. -/
def turnedPoint (q : ℝ × (Fin (d + N) → I)) :
    ThomPlanes (euclideanPlaneMap (colours θ 1) (d + (d + N))) :=
  thomMk _ ⟨(⟨(kind (colours θ 1) _).map (frameTurn p₀ N q.1) (frameAt p₀ (d + N)).1,
      isAdmissible_turned p₀ hN q.1⟩, frameTurn p₀ N q.1 (raisedVector (d + N) q.2)),
    planeMap_apply_eq_zero _ fun m ↦
      (inner_frameTurn p₀ hN _ _ _).trans (inner_frameAt_raisedVector p₀ _ q.2 m),
    (norm_frameTurn p₀ hN _ _).trans_le (norm_raisedVector_le _ q.2)⟩

/-- It depends continuously on time and point. -/
theorem continuous_turnedPoint : Continuous (turnedPoint p₀ hN) := by
  refine (continuous_thomMk _).comp
    ((Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_).subtype_mk _)
  · exact (kind (colours θ 1) (d + (d + N))).continuous_map.comp
      (((continuous_frameTurn p₀ N).comp continuous_fst).prodMk continuous_const)
  · exact ((continuous_frameTurn p₀ N).comp continuous_fst).clm_apply
      ((continuous_raisedVector (d + N)).comp continuous_snd)

/-- On the boundary of the cube it is the base point. -/
theorem turnedPoint_eq_base (t : ℝ) {y : Fin (d + N) → I} (hy : y ∈ Cube.boundary (Fin (d + N))) :
    turnedPoint p₀ hN (t, y) = thomBase _ :=
  thomMk_eq_base _ ((norm_frameTurn p₀ hN t _).trans (norm_raisedVector_eq_one (d := d) hy))

/-- The turned suspensions are orthogonal to the plane of the point. -/
theorem frameTurn_one_raisedVector_orthogonal (y : Fin (d + N) → I) :
    ∀ w ∈ (θ p₀.proj).1,
      ∑ j : Fin (d + (d + N)), frameTurn p₀ N 1 (raisedVector (d + N) y) j * w j = 0 := by
  intro w hw
  let w' : TangentialFibre θ p₀.proj := ⟨w, hw⟩
  have h : ∀ i, ⟪stageFrame p₀ (d + (d + N)) i,
      frameTurn p₀ N 1 (raisedVector (d + N) y)⟫ = 0 := fun i ↦ by
    rw [← frameTurn_one_axis p₀ hN i, inner_frameTurn p₀ hN]
    simp [EuclideanSpace.inner_single_left, raisedVector_castAdd]
  have hw' : ∀ j : ℕ, w j = ∑ i, ⟪p₀.basis i, w'⟫ * TangentialFibre.vec (p₀.basis i) j := fun j ↦ by
    have h := congrFun (congrArg (TangentialFibre.coords p₀.proj) (p₀.basis.sum_repr' w')) j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] at h
    exact h.symm
  simp_rw [hw', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc _ = ⟪p₀.basis i, w'⟫ *
        ⟪stageFrame p₀ (d + (d + N)) i, frameTurn p₀ N 1 (raisedVector (d + N) y)⟫ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [stageFrame]; ring
    _ = 0 := by rw [h, mul_zero]

/-- A point of the unit over the point of the frame. -/
def thomPoint (y : Fin (d + N) → I) : Disc θ (d + (d + N)) :=
  ⟨(p₀.proj, frameTurn p₀ N 1 (raisedVector (d + N) y)), stage_mem_add p₀ hN,
    frameTurn_one_raisedVector_orthogonal p₀ hN y,
    (norm_frameTurn p₀ hN _ _).trans_le (norm_raisedVector_le _ y)⟩

/-- The unit as a loop of the wedge. -/
def thomGenLoop : GenLoop (Fin (d + N)) (WedgeSpace θ 1 (d + N))
    (((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ)).base (d + N)) :=
  ⟨⟨fun y ↦ Quot.mk _ (ThomSpace.mk θ (thomPoint p₀ hN y), 1),
    continuous_quot_mk.comp (((show Continuous (ThomSpace.mk θ (n := d + (d + N))) from
      continuous_quot_mk.comp continuous_inl).comp
      ((continuous_const.prodMk ((frameTurn p₀ N 1).continuous.comp
        (continuous_raisedVector (d + N)))).subtype_mk _)).prodMk continuous_const)⟩,
    fun _ hy ↦ Quot.sound ⟨.inl (ThomSpace.mk_eq_base θ
      ((norm_frameTurn p₀ hN _ _).trans (norm_raisedVector_eq_one hy))), .inl rfl⟩⟩

open Simplicial in
/-- The unit over the point of a frame, as a vertex of the part over a set. -/
def thomVertex {T : Set X} (hp : p₀.proj ∈ T) :
    ((thomFamily θ d T).toDiagram.obj (objectIndex 0)) _⦋0⦌ :=
  ⟨(colimit.ι (loopSystem ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ)))
      (d + N)).app _ (TopCat.toSSetObj₀Equiv.symm (thomGenLoop p₀ hN)),
    (mem_gammaPart_iff _).2 ⟨d + N, TopCat.toSSetObj₀Equiv.symm (thomGenLoop p₀ hN), rfl,
      fun _ _ ↦ (mk_mem_range_smashRestrict _ _).2 (.inl (Or.inl hp))⟩⟩

open Simplicial in
/-- **The unit collapses into the component of the plane with the value of its frame.** -/
theorem π₀_mk_collapseMap_thomVertex {T : Set X} (hp : p₀.proj ∈ T) :
    SSet.π₀.mk (((Local.Sub.restrictMap _ _ _ (mapsInto_collapseMap θ T)).app (objectIndex 0)).app
      (op ⦋0⦌) (thomVertex p₀ hN hp)) = SSet.π₀.mk (frameVertex p₀ hp) := by
  let L : (closedStage (colours θ 1) (d + N)).obj (op ⦋1⦌) :=
    ⟨fun t y ↦ collapseAt (colours θ 1) 1 (turnedPoint p₀ hN (t 1, y)),
      (isMember_collapseAt (θ := colours θ 1) (N := d + (d + N)) (τ := fun _ ↦ 1)
        (f := fun p : TopologicalSimplex 1 × (Fin (d + N) → I) ↦
          turnedPoint p₀ hN (p.1 1, p.2))
        ((continuous_turnedPoint p₀ hN).comp ((((continuous_apply 1).comp
          continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)) continuous_const).1,
      fun _ _ hy ↦ (congrArg (collapseAt (colours θ 1) (N := d + (d + N)) 1)
        (turnedPoint_eq_base p₀ hN _ hy)).trans (collapseAt_base (colours θ 1) 1)⟩
  have hL : ∀ s y, ValuesIn (Prod.fst ⁻¹' T) (L.1 s y) := fun s y ↦
    valuesIn_collapseAt 1 fun b hb ↦ by
      change thomKey _ (thomMk _ _) = some b at hb
      rw [thomKey_thomMk] at hb
      split_ifs at hb
      obtain rfl := Option.some.inj hb
      show ((kind (colours θ 1) _).map _ (frameAt p₀ (d + N)).1).1 ∈ Prod.fst ⁻¹' T
      rw [frameAt_val]
      exact hp
  let e : ((overSub θ T).toDiagram.obj (objectIndex 0)) _⦋1⦌ :=
    ⟨(stageIncl θ 1 (d + N)).app _ L, d + N, L, fun s y e v h ↦ hL s y e v h, rfl⟩
  have hδ : ∀ (j : Fin 2) (v : TopologicalSimplex 0),
      TopologicalSimplex.map (SimplexCategory.δ j) v 1 = if j = 0 then 1 else 0 := fun j v ↦ by
    have hj : SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (if j = 0 then 1 else 0) := by
      fin_cases j <;> decide
    rw [hj]
    exact (congrArg (fun w : TopologicalSimplex 1 ↦ w 1)
      (TopologicalSimplex.map_const_apply _ v)).trans (by fin_cases j <;> simp)
  refine (SSet.π₀.sound (SSet.Edge.mk e (x₀ := frameVertex p₀ hp) ?_ ?_)).symm
  · refine Subtype.ext ((NatTrans.naturality_apply (stageIncl θ 1 (d + N)) _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (stageIncl_raisedLoop p₀ (d + N) _)))
    refine Subtype.ext (funext fun v ↦ funext fun y ↦ congrArg (collapseAt (colours θ 1) 1) ?_)
    show turnedPoint p₀ hN (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) v 1, y) = _
    have h : frameTurn p₀ N (0 : ℝ) = 1 := by simp [frameTurn, turn_zero]; rfl
    refine congrArg (thomMk _) (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
    · show (kind (colours θ 1) _).map (frameTurn p₀ N _) _ = _
      rw [hδ, if_neg (by decide), h]
      exact (kind (colours θ 1) _).map_id _
    · show frameTurn p₀ N _ _ = _
      rw [hδ, if_neg (by decide), h]
      rfl
  · refine Subtype.ext ?_
    refine ((NatTrans.naturality_apply (stageIncl θ 1 (d + N)) _ _).symm.trans ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (ι_colimMap (colouredCollapse θ 1) (d + N)) (op ⦋0⦌))
          (TopCat.toSSetObj₀Equiv.symm (thomGenLoop p₀ hN))).symm
    refine congrArg _ (Subtype.ext (funext fun v ↦ funext fun y ↦
      congrArg (collapseAt (colours θ 1) 1) ?_))
    show turnedPoint p₀ hN (TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v 1, y) =
      thomMk _ (stageNormalDisc (colours θ 1) _ ⟨((p₀.proj, 0), _), _⟩)
    refine congrArg (thomMk _) (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
    · show (kind (colours θ 1) _).map (frameTurn p₀ N _) _ = _
      rw [hδ, if_pos rfl, frameAt_val]
      refine Prod.ext rfl (funext fun m ↦ ?_)
      show frameTurn p₀ N 1 (∑ i, frameCoord p₀ i m • axis (Fin.castAdd (d + N) i)) =
        stageColumns θ (d + (d + N)) p₀.proj m
      simp [stageColumns_eq_sum, map_sum, map_smul, frameTurn_one_axis p₀ hN]
    · show frameTurn p₀ N _ _ = _
      rw [hδ, if_pos rfl]
      rfl

/-- Over a contractible set with a section the collapse of bordisms is group-local when the unit
over a point of the set generates the part of the Madsen–Tillmann spectrum over it. -/
theorem isGroupLocal_bordismToLoops_of_thomVertex
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ)
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)))
    {T : Set X} [ContractibleSpace T]
    (hsec : ∃ s : T → Frames θ, Continuous s ∧ ∀ x, (s x).proj = x) (hp : p₀.proj ∈ T)
    (hgen : IsGroupLocal (elementMap (thomVertex p₀ hN hp))) :
    IsGroupLocal (Local.Sub.restrictMap (bordismToLoops θ) _ _ (mapsInto_bordismToLoops θ T)) := by
  refine isGroupLocal_bordismToLoops_of_frameVertex h hsec hp
    (isGroupLocal_elementMap_of_π₀_mk_eq (π₀_mk_collapseMap_thomVertex p₀ hN hp) ?_)
  rw [← CobordismGeneral.Slices.elementMap_comp]
  exact hgen.comp (isGroupLocal_of_isLocal (isLocal_restrictMap_collapseMap θ T))

end CobordismProgram.Collapse
