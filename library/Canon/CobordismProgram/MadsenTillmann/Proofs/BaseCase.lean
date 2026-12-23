import Canon.CobordismProgram.Collapse.Proofs.PointUnit
import Canon.CobordismProgram.MadsenTillmann.Proofs.PointTransport
import Canon.CobordismProgram.MadsenTillmann.Proofs.StandardSphere
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible

/-!
# The base case of the collapse from the standard point

A frame of a plane of `ℝ^∞` is joined to the first `d` axes by turning.  Along this path of
planes the unit of the part over a point with the plane `ℝ^d` moves to the unit over the point of
the frame, so over a contractible set with a section the collapse of bordisms is group-local as
soon as the unit generates at the standard point.

## Main definitions

* `CobordismProgram.MadsenTillmann.centreVertex hx`: the unit at the standard point.
* `CobordismProgram.MadsenTillmann.turnPlane p N`: the path of planes of a frame.

## Main results

* `CobordismProgram.MadsenTillmann.isGroupLocal_elementMap_thomVertex`
* `CobordismProgram.MadsenTillmann.isGroupLocal_bordismToLoops_of_centreVertex`
-/

open CategoryTheory Simplicial Opposite Set Bundle CobordismLow CobordismProgram.Excision
  CobordismProgram.Stages CobordismProgram.Collapse
open CobordismLow.Slices (elementMap)
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

open Simplicial in
/-- The unit over the point of a frame is the simplex of its turned suspensions. -/
theorem loopSimplex_eq_thomVertex (p₀ : Frames θ) {N : ℕ} (hN : p₀.proj ∈ stage θ N) {T : Set X}
    (hp : p₀.proj ∈ T) (g : C(stdSimplex ℝ (Fin 1) × (Fin (d + N) → I), Disc θ (d + (d + N))))
    (hg : ∀ s y, g (s, y) = thomPoint p₀ hN y)
    (hb : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(g (s, y)).1.2‖ = 1)
    (hT : ∀ p, (g p).1.1 ∈ T) :
    loopSimplex θ (l := op ⦋0⦌) g hb hT = thomVertex p₀ hN hp := by
  refine Subtype.ext (congrArg ((Limits.colimit.ι (loopSystem ((smashFiniteSet
    (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ))) (d + N)).app (op ⦋0⦌))
      (((loopStage _ (d + N)).toSSetObjEquiv (op ⦋0⦌)).injective
        (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_)))
  exact congrArg (fun z ↦ Quot.mk _ (ThomSpace.mk θ z, 1)) (hg s y)


/-! ### The unit at a standard point -/

section Standard

variable {x₀ : X} (hx : IsStandardAt θ x₀)

/-- The iterated suspensions of the origin over a standard point. -/
def standardPoint (q : ℕ) (y : Fin q → I) : Disc θ (d + q) :=
  standardDisc hx (Nat.le_add_right d q) (raisedVector q y)
    (fun i hi ↦ (congrArg (raisedVector q y) (show i = Fin.castAdd q ⟨i, hi⟩ from rfl)).trans
      (raisedVector_castAdd q y _))
    (norm_raisedVector_le q y)

/-- They depend continuously on the point. -/
def standardFamily (l : SimplexCategoryᵒᵖ) (q : ℕ) :
    C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → I), Disc θ (d + q)) :=
  ⟨fun p ↦ standardPoint hx q p.2,
    (continuous_const.prodMk ((continuous_raisedVector q).comp continuous_snd)).subtype_mk _⟩

/-- The simplex of the suspensions over a standard point. -/
def standardSimplex (l : SimplexCategoryᵒᵖ) (q : ℕ) :
    ((thomFamily θ d {x₀}).toDiagram.obj (objectIndex 0)).obj l :=
  loopSimplex θ (standardFamily hx l q) (fun _ _ hy ↦ norm_raisedVector_eq_one (d := d) hy)
    fun _ ↦ rfl

/-- **The unit at a standard point**: the centre, with no suspension. -/
abbrev centreVertex : ((thomFamily θ d {x₀}).toDiagram.obj (objectIndex 0)) _⦋0⦌ :=
  standardSimplex hx (op ⦋0⦌) 0

/-- The suspensions give one simplex. -/
theorem standardSimplex_eq (l : SimplexCategoryᵒᵖ) (q : ℕ) :
    standardSimplex hx l q = standardSimplex hx l 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    exact (loopSimplex_raise θ (standardFamily hx l q) _ (standardFamily hx l (q + 1))
      (fun _ _ ↦ rfl) _ _ _).trans ih

end Standard

/-- Equal structures have generators at equal families together. -/
theorem isGroupLocal_elementMap_loopSimplex_congr {η η' : C(X, TopCat.infiniteGrassmannian d)}
    (h : η = η') {q : ℕ} {T : Set X}
    {g : C(stdSimplex ℝ (Fin 1) × (Fin q → I), Disc η (d + q))}
    {g' : C(stdSimplex ℝ (Fin 1) × (Fin q → I), Disc η' (d + q))}
    (hg : ∀ p, (g p).1 = (g' p).1)
    {hb : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g (s, y)).1.2‖ = 1}
    {hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g' (s, y)).1.2‖ = 1}
    {hT : ∀ p, (g p).1.1 ∈ T} {hT' : ∀ p, (g' p).1.1 ∈ T}
    (hu : IsGroupLocal (elementMap (loopSimplex η (l := op ⦋0⦌) g hb hT))) :
    IsGroupLocal (elementMap (loopSimplex η' (l := op ⦋0⦌) g' hb' hT')) := by
  subst h
  rwa [loopSimplex_congr (l := op ⦋0⦌) g hb (fun p ↦ Subtype.ext (hg p).symm) hb' hT hT']

/-! ### The path of planes of a frame -/

variable (p₀ : Frames θ) {N : ℕ} (hN : p₀.proj ∈ stage θ N)
include hN

/-- The turned axes are orthonormal. -/
theorem orthonormal_turnedAxes (t : ℝ) :
    Orthonormal ℝ fun i : Fin d ↦ frameTurn p₀ N t (axis (Fin.castAdd (d + N) i)) := by
  classical
  refine orthonormal_iff_ite.2 fun i k ↦ ?_
  rw [inner_frameTurn p₀ hN]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff]

/-- The path of planes spanned by the turned axes. -/
def turnPlane : C(I, TopCat.infiniteGrassmannian d) :=
  ⟨fun t ↦ Theta.plane d _ ⟨_, orthonormal_turnedAxes p₀ hN t⟩,
    (Theta.continuous_plane _).comp ((continuous_pi fun _ ↦
      ((continuous_frameTurn p₀ N).comp continuous_subtype_val).clm_apply
        continuous_const).subtype_mk _)⟩

/-- It begins at the plane `ℝ^d`. -/
theorem turnPlane_zero :
    (turnPlane p₀ hN 0).1 = LinearMap.range (TopCat.finiteCoordinates d) := by
  classical
  show Submodule.span ℝ (range fun i ↦ TopCat.finiteCoordinates _
    (frameTurn p₀ N ((0 : I) : ℝ) (axis (Fin.castAdd (d + N) i)))) = _
  rw [LinearMap.range_eq_map, ← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq,
    Submodule.map_span, ← range_comp]
  refine congrArg (fun v ↦ Submodule.span ℝ (range v)) (funext fun i ↦ ?_)
  have h : frameTurn p₀ N (0 : ℝ) = 1 := by simp [frameTurn, turn_zero]; rfl
  ext m
  rw [Icc.coe_zero, h]
  simp [TopCat.finiteCoordinates_apply, Fin.ext_iff, PiLp.single_apply]
  split_ifs <;> first | rfl | omega

/-- It ends at the plane of the frame. -/
theorem turnPlane_one : turnPlane p₀ hN 1 = θ p₀.proj := by
  refine Subtype.ext ?_
  show Submodule.span ℝ (range fun i ↦ TopCat.finiteCoordinates _
    (frameTurn p₀ N ((1 : I) : ℝ) (axis (Fin.castAdd (d + N) i)))) = _
  simp only [Icc.coe_one, frameTurn_one_axis p₀ hN,
    finiteCoordinates_stageFrame (stage_mem_add p₀ hN)]
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun i ↦
    TangentialFibre.vec_mem (p₀.basis i))) fun w hw ↦ ?_
  let w' : TangentialFibre θ p₀.proj := ⟨w, hw⟩
  rw [show w = ∑ i, ⟪p₀.basis i, w'⟫ • TangentialFibre.vec (p₀.basis i) from Finsupp.ext fun j ↦ by
    have h := congrFun (congrArg (TangentialFibre.coords p₀.proj) (p₀.basis.sum_repr' w')) j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] at h
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact h.symm]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The turned suspensions, along the path of planes. -/
def turnPoint (t : I) (y : Fin (d + N) → I) : Disc (turnPlane p₀ hN) (d + (d + N)) :=
  ⟨(t, frameTurn p₀ N t (raisedVector (d + N) y)),
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ LinearMap.mem_range_self _ _),
    fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        refine Eq.trans ?_ ((inner_frameTurn p₀ hN (t : ℝ) (axis (Fin.castAdd (d + N) i))
          (raisedVector (d + N) y)).trans (by
            simp [EuclideanSpace.inner_single_left, raisedVector_castAdd]))
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [TopCat.finiteCoordinates_apply]
      | zero => simp
      | add a b _ _ ha hb =>
        simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
      | smul c a _ ha =>
        simp only [Finsupp.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha,
          mul_zero],
    (norm_frameTurn p₀ hN _ _).trans_le (norm_raisedVector_le _ y)⟩

/-- They are continuous in time and point. -/
theorem continuous_turnPoint :
    Continuous fun q : I × (Fin (d + N) → I) ↦ turnPoint p₀ hN q.1 q.2 :=
  Continuous.subtype_mk (continuous_fst.prodMk
    (((continuous_frameTurn p₀ N).comp (continuous_subtype_val.comp continuous_fst)).clm_apply
      ((continuous_raisedVector (d + N)).comp continuous_snd))) _

/-- The turned suspensions at a time. -/
def turnFamily (t : I) : C(stdSimplex ℝ (Fin 1) × (Fin (d + N) → I),
    Disc (turnPlane p₀ hN) (d + (d + N))) :=
  ⟨fun p ↦ turnPoint p₀ hN t p.2,
    (continuous_turnPoint p₀ hN).comp
      (f := fun p : stdSimplex ℝ (Fin 1) × (Fin (d + N) → I) ↦ (t, p.2))
      (continuous_const.prodMk continuous_snd)⟩

/-- The turned suspensions along an edge. -/
def turnEdge : C(stdSimplex ℝ (Fin 2) × (Fin (d + N) → I),
    Disc (turnPlane p₀ hN) (d + (d + N))) :=
  ⟨fun p ↦ turnPoint p₀ hN ⟨p.1 1, p.1.2.1 1, stdSimplex.le_one p.1 1⟩ p.2,
    (continuous_turnPoint p₀ hN).comp
      (f := fun p : stdSimplex ℝ (Fin 2) × (Fin (d + N) → I) ↦
        ((⟨p.1 1, p.1.2.1 1, stdSimplex.le_one p.1 1⟩ : I), p.2))
      ((((continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd)⟩

/-- On the boundary of the cube the turned suspensions have length one. -/
theorem norm_turnPoint_eq_one (t : I) {y : Fin (d + N) → I}
    (hy : y ∈ Cube.boundary (Fin (d + N))) : ‖(turnPoint p₀ hN t y).1.2‖ = 1 :=
  (norm_frameTurn p₀ hN _ _).trans (norm_raisedVector_eq_one hy)

open Simplicial in
/-- The unit over a time of the path. -/
def turnVertex (t : I) :
    ((thomFamily (turnPlane p₀ hN) d univ).toDiagram.obj (objectIndex 0)) _⦋0⦌ :=
  loopSimplex (turnPlane p₀ hN) (l := op ⦋0⦌) (turnFamily p₀ hN t)
    (fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN t hy) fun _ ↦ trivial

omit hN in
/-- A point of the interval as a map into all of it is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_toUniv (t : I) :
    (⟨fun _ ↦ ⟨t, trivial⟩, continuous_const⟩ :
      C(PUnit.{1}, (univ : Set I))).IsWeakHomotopyEquiv := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (univ : Set I) := (Homeomorph.Set.univ I).contractibleSpace
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

open Simplicial in
/-- The unit at the start generates. -/
theorem isGroupLocal_elementMap_turnVertex_zero
    (hstd : ∀ (η : C(PUnit.{1}, TopCat.infiniteGrassmannian d))
      (hη : IsStandardAt η PUnit.unit), IsGroupLocal (elementMap (centreVertex hη))) :
    IsGroupLocal (elementMap (turnVertex p₀ hN 0)) := by
  let c₀ : C(PUnit.{1}, I) := ContinuousMap.const _ 0
  have hx₀ : IsStandardAt ((turnPlane p₀ hN).comp c₀) PUnit.unit := turnPlane_zero p₀ hN
  have hy : ∀ y : PUnit.{1}, y ∈ ({PUnit.unit} : Set PUnit.{1}) := fun _ ↦ rfl
  have hm₀ : MapsTo c₀ ({PUnit.unit} : Set PUnit.{1}) univ := mapsTo_univ _ _
  have e₀ : ((baseMap (turnPlane p₀ hN) c₀ hm₀).app (objectIndex 0)).app (op ⦋0⦌)
      (centreVertex hx₀) = turnVertex p₀ hN 0 := by
    rw [centreVertex, ← standardSimplex_eq hx₀ (op ⦋0⦌) (d + N)]
    refine baseMap_loopSimplex (turnPlane p₀ hN) c₀ hm₀ _ _
      (fun p ↦ Subtype.ext (Prod.ext rfl ?_)) _ _ _ _
    show frameTurn p₀ N ((0 : I) : ℝ) _ = _
    rw [Icc.coe_zero, show frameTurn p₀ N (0 : ℝ) = 1 by simp [frameTurn, turn_zero]; rfl]
    rfl
  rw [← e₀]
  exact (isGroupLocal_elementMap_iff_baseMap _ c₀ hy hm₀
    (isWeakHomotopyEquiv_toUniv 0) (centreVertex hx₀)).2 (hstd _ hx₀)

open Simplicial in
/-- The units at the ends lie in one component. -/
theorem π₀_mk_turnVertex :
    SSet.π₀.mk (turnVertex p₀ hN 0) = SSet.π₀.mk (turnVertex p₀ hN 1) := by
  have hδ : ∀ (j : Fin 2) (s : stdSimplex ℝ (Fin 1)),
      stdSimplex.map (SimplexCategory.δ j).toOrderHom s 1 = if j = 0 then 1 else 0 := fun j s ↦ by
    have hj : SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (if j = 0 then 1 else 0) := by
      fin_cases j <;> decide
    rw [hj]
    exact (congrArg (fun w : Canon.TopologicalSimplex 1 ↦ w 1)
      (Canon.TopologicalSimplex.map_const_apply _ s)).trans (by fin_cases j <;> simp)
  let e : ((thomFamily (turnPlane p₀ hN) d univ).toDiagram.obj (objectIndex 0)) _⦋1⦌ :=
    loopSimplex (turnPlane p₀ hN) (l := op ⦋1⦌) (turnEdge p₀ hN)
      (fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN _ hy) fun _ ↦ trivial
  refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_)
  · refine map_loopSimplex (turnPlane p₀ hN) (l := op ⦋1⦌) (l' := op ⦋0⦌) (turnEdge p₀ hN)
      (fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN _ hy) (SimplexCategory.δ _).op (turnFamily p₀ hN 0)
      (fun s y ↦ ?_) _ _ _
    exact congrArg (turnPoint p₀ hN · y) (Subtype.ext ((hδ 1 s).trans (if_neg (by decide))).symm)
  · refine map_loopSimplex (turnPlane p₀ hN) (l := op ⦋1⦌) (l' := op ⦋0⦌) (turnEdge p₀ hN)
      (fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN _ hy) (SimplexCategory.δ _).op (turnFamily p₀ hN 1)
      (fun s y ↦ ?_) _ _ _
    exact congrArg (turnPoint p₀ hN · y) (Subtype.ext ((hδ 0 s).trans (if_pos rfl)).symm)

/-- The suspensions at the end, over one point. -/
def endFamily : C(stdSimplex ℝ (Fin 1) × (Fin (d + N) → I),
    Disc (θ.comp (ContinuousMap.const PUnit.{1} p₀.proj)) (d + (d + N))) :=
  ⟨fun p ↦ ⟨(PUnit.unit, (thomPoint p₀ hN p.2).1.2), (thomPoint p₀ hN p.2).2⟩,
    (continuous_const.prodMk ((frameTurn p₀ N 1).continuous.comp
      ((continuous_raisedVector (d + N)).comp continuous_snd))).subtype_mk _⟩

open Simplicial in
/-- The unit at the end, over one point, generates. -/
theorem isGroupLocal_elementMap_endFamily
    (hstd : ∀ (η : C(PUnit.{1}, TopCat.infiniteGrassmannian d))
      (hη : IsStandardAt η PUnit.unit), IsGroupLocal (elementMap (centreVertex hη)))
    (hb : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(endFamily p₀ hN (s, y)).1.2‖ = 1) :
    IsGroupLocal (elementMap (loopSimplex (θ.comp (ContinuousMap.const PUnit.{1} p₀.proj))
      (l := op ⦋0⦌) (endFamily p₀ hN) hb (T := {PUnit.unit}) fun _ ↦ rfl)) := by
  let c₁ : C(PUnit.{1}, I) := ContinuousMap.const _ 1
  have h₁ : (turnPlane p₀ hN).comp c₁ = θ.comp (ContinuousMap.const PUnit.{1} p₀.proj) :=
    ContinuousMap.ext fun _ ↦ turnPlane_one p₀ hN
  have hy : ∀ y : PUnit.{1}, y ∈ ({PUnit.unit} : Set PUnit.{1}) := fun _ ↦ rfl
  have hm₁ : MapsTo c₁ ({PUnit.unit} : Set PUnit.{1}) univ := mapsTo_univ _ _
  let g : C(stdSimplex ℝ (Fin 1) × (Fin (d + N) → I),
      Disc ((turnPlane p₀ hN).comp c₁) (d + (d + N))) :=
    ⟨fun p ↦ ⟨(PUnit.unit, (turnFamily p₀ hN 1 p).1.2), (turnFamily p₀ hN 1 p).2⟩,
      (continuous_const.prodMk (continuous_snd.comp
        (continuous_subtype_val.comp (turnFamily p₀ hN 1).continuous))).subtype_mk _⟩
  have hbg : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(g (s, y)).1.2‖ = 1 :=
    fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN 1 hy
  refine isGroupLocal_elementMap_loopSimplex_congr h₁ (g := g) (hb := hbg) (hT := fun _ ↦ rfl)
    (fun p ↦ Prod.ext rfl rfl) ?_
  have hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(turnFamily p₀ hN 1 (s, y)).1.2‖ = 1 :=
    fun _ _ hy ↦ norm_turnPoint_eq_one p₀ hN 1 hy
  have e₁ := baseMap_loopSimplex (turnPlane p₀ hN) (l := op ⦋0⦌) c₁ hm₁ g (turnFamily p₀ hN 1)
    (fun _ ↦ rfl) hbg hb' (fun _ ↦ rfl) (fun _ ↦ trivial)
  exact (isGroupLocal_elementMap_iff_baseMap (turnPlane p₀ hN) c₁ hy hm₁
    (isWeakHomotopyEquiv_toUniv 1) _).1 (e₁ ▸ isGroupLocal_elementMap_of_π₀_mk_eq
      (π₀_mk_turnVertex p₀ hN) (isGroupLocal_elementMap_turnVertex_zero p₀ hN hstd))

open Simplicial in
/-- **Generation moves from the standard point to the point of a frame** in a contractible
set. -/
theorem isGroupLocal_elementMap_thomVertex
    (hstd : ∀ (η : C(PUnit.{1}, TopCat.infiniteGrassmannian d))
      (hη : IsStandardAt η PUnit.unit), IsGroupLocal (elementMap (centreVertex hη)))
    {T : Set X} [ContractibleSpace T] (hp : p₀.proj ∈ T) :
    IsGroupLocal (elementMap (thomVertex p₀ hN hp)) := by
  let cx : C(PUnit.{1}, X) := ContinuousMap.const _ p₀.proj
  have hy : ∀ y : PUnit.{1}, y ∈ ({PUnit.unit} : Set PUnit.{1}) := fun _ ↦ rfl
  have hm : MapsTo cx ({PUnit.unit} : Set PUnit.{1}) T := fun _ _ ↦ hp
  have hb : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(endFamily p₀ hN (s, y)).1.2‖ = 1 :=
    fun _ y hy ↦ show ‖frameTurn p₀ N 1 (raisedVector (d + N) y)‖ = 1 from
      (norm_frameTurn p₀ hN 1 (raisedVector (d + N) y)).trans (norm_raisedVector_eq_one hy)
  let g : C(stdSimplex ℝ (Fin 1) × (Fin (d + N) → I), Disc θ (d + (d + N))) :=
    ⟨fun p ↦ thomPoint p₀ hN p.2, (continuous_const.prodMk ((frameTurn p₀ N 1).continuous.comp
      ((continuous_raisedVector (d + N)).comp continuous_snd))).subtype_mk _⟩
  have hbg : ∀ s, ∀ y ∈ Cube.boundary (Fin (d + N)), ‖(g (s, y)).1.2‖ = 1 := fun _ y hy ↦
    show ‖frameTurn p₀ N 1 (raisedVector (d + N) y)‖ = 1 from
      (norm_frameTurn p₀ hN 1 (raisedVector (d + N) y)).trans (norm_raisedVector_eq_one hy)
  have e' : ((baseMap θ cx hm).app (objectIndex 0)).app (op ⦋0⦌)
      (loopSimplex (θ.comp cx) (l := op ⦋0⦌) (endFamily p₀ hN) hb (T := {PUnit.unit})
        fun _ ↦ rfl) = thomVertex p₀ hN hp := by
    have e₁ := baseMap_loopSimplex θ (l := op ⦋0⦌) cx hm (endFamily p₀ hN) g (fun _ ↦ rfl) hb hbg
      (fun _ ↦ rfl) (fun _ ↦ hp)
    exact e₁.trans (loopSimplex_eq_thomVertex p₀ hN hp g (fun _ _ ↦ rfl) hbg fun _ ↦ hp)
  rw [← e']
  exact (isGroupLocal_elementMap_iff_baseMap θ cx hy hm
    (ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _) _).2
    (isGroupLocal_elementMap_endFamily p₀ hN hstd hb)

omit hN in
/-- **The base case of the collapse**, from generation at the standard point. -/
theorem isGroupLocal_bordismToLoops_of_centreVertex
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ)
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)))
    (hstd : ∀ (η : C(PUnit.{1}, TopCat.infiniteGrassmannian d))
      (hη : IsStandardAt η PUnit.unit), IsGroupLocal (elementMap (centreVertex hη)))
    {T : Set X} [ContractibleSpace T]
    (hsec : ∃ s : T → Frames θ, Continuous s ∧ ∀ x, (s x).proj = x) :
    IsGroupLocal (Local.Sub.restrictMap (bordismToLoops θ) _ _ (mapsInto_bordismToLoops θ T)) := by
  obtain ⟨s, -, hs⟩ := id hsec
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  obtain ⟨M, hM⟩ := exists_forall_mem_stage θ (ContinuousMap.const PUnit.{1} (s x).proj)
  have hp : (s x).proj ∈ T := (hs x).symm ▸ x.2
  exact isGroupLocal_bordismToLoops_of_thomVertex (s x) (hM PUnit.unit) h hsec hp
    (isGroupLocal_elementMap_thomVertex (s x) (hM PUnit.unit) hstd hp)

end CobordismProgram.MadsenTillmann
