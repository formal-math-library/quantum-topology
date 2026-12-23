/-
The fillings of the standard surface by its handlebody with loops round the holes.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.TailExists.DescentSquares

/-!
# The fillings of the standard surface with loops round the holes

The cube in which a coupon and loops round the holes are drawn is put flat into the handlebody of
space: its first coordinate runs along the axis of the holes, its third one across it and its
second one through a thin layer about the plane of the holes.  So the drawing gives a filling of
the surface of genus `g + 1` without marked points.

## Main definitions

* `DefectTQFT.HandlebodyModel.cubeToSpace`: the flat cube in space.
* `DefectTQFT.HandlebodyModel.handleSurface`: the surface, without marked points.
* `DefectTQFT.HandlebodyModel.handleFilling`: the filling of a family of colours and a coupon.

## Main results

* `DefectTQFT.HandlebodyModel.cubeToSpace_mem_openSolid`: the disc with holes lands inside.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.InDiscWithHoles Handlebody.openSolid)
open Canon.HandlebodyProfile (edge rounded)

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable (g : ℕ)

/-- Half the thickness of the layer. -/
def layer : ℝ :=
  √edge / 2

theorem layer_pos : 0 < layer := by
  have := Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos
  unfold layer
  positivity

/-- The cube, put flat into space along the plane of the holes. -/
def cubeToSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((3 * g + 6) * p.1 - 3 / 2, 6 * p.2.2 - 3, -layer * (p.2.1 - 1 / 2))

theorem contDiff_cubeToSpace : ContDiff ℝ ∞ (cubeToSpace g) := by
  unfold cubeToSpace
  fun_prop

theorem injective_cubeToSpace : Function.Injective (cubeToSpace g) := fun p q h => by
  simp only [cubeToSpace, Prod.mk.injEq, sub_left_inj, mul_eq_mul_left_iff, neg_eq_zero,
    layer_pos.ne', or_false, OfNat.ofNat_ne_zero,
    (show (3 * (g : ℝ) + 6) ≠ 0 by positivity)] at h
  exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

theorem hasFDerivAt_cubeToSpace (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (cubeToSpace g)
      (((3 * (g : ℝ) + 6) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((6 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((-layer) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (3 * (g : ℝ) + 6)).sub_const (3 / 2)
  have h2 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul 6).sub_const 3
  have h3 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const (1 / 2 : ℝ)).const_mul (-layer)
  exact h1.prodMk (h2.prodMk h3)

theorem preservesAt_cubeToSpace (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (cubeToSpace g) p := by
  refine preservesAt_space_of_det3_pos ?_
  rw [(hasFDerivAt_cubeToSpace g p).fderiv]
  have : 0 < (3 * (g : ℝ) + 6) * (6 * layer) := mul_pos (by positivity) (by linarith [layer_pos])
  simp [det3]
  linarith

/-- The open cube is carried into the layer. -/
theorem sq_height_lt {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (0 : ℝ) 1) :
    (cubeToSpace g p).2.2 ^ 2 < edge / 2 := by
  obtain ⟨h0, h1⟩ := hp
  have hl : layer ^ 2 = edge / 4 := by
    rw [layer, div_pow, Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]
    norm_num
  have : (cubeToSpace g p).2.2 ^ 2 = edge / 4 * (p.2.1 - 1 / 2) ^ 2 := by
    simp only [cubeToSpace]
    rw [mul_pow, neg_sq, hl]
  rw [this]
  have h2 : (p.2.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 Canon.HandlebodyProfile.edge_pos.le,
    Canon.HandlebodyProfile.edge_pos]

/-- A point of the cube over which every factor of the profile is at least one half is carried
into the handlebody. -/
theorem mem_openSolid_of_factor {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (0 : ℝ) 1)
    (h : ∀ k, 1 / 2 ≤ Canon.HandlebodyProfile.factor (g + 1) k
      (Skein.ofCoords3 (cubeToSpace g p))) :
    cubeToSpace g p ∈ Handlebody.openSolid g := by
  show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) _
  rw [rounded, Canon.HandlebodyProfile.profile_eq_edge h]
  have h2 := sq_height_lt g hp
  have e : Skein.ofCoords3 (cubeToSpace g p) 2 = (cubeToSpace g p).2.2 := by
    simp [Skein.ofCoords3_apply]
  rw [e]
  linarith [StateSpace.Complement.level_le_edge g]

/-- **The disc with holes lands inside the handlebody.** -/
theorem cubeToSpace_mem_openSolid {p : ℝ × ℝ × ℝ} (hp : Handlebody.InDiscWithHoles g p) :
    cubeToSpace g p ∈ Handlebody.openSolid g := by
  obtain ⟨hy, -, q, hq, hout, hholes⟩ := hp
  refine mem_openSolid_of_factor g (by rw [hy]; norm_num) fun k => ?_
  have hx : (3 * (g : ℝ) + 6) * p.1 - 3 / 2 = q := by
    rw [hq, StateSpace.Handlebody.xinv]
    field_simp
    ring
  cases k with
  | none =>
    simp [Canon.HandlebodyProfile.factor, cubeToSpace, Skein.ofCoords3_apply, hx]
    linarith
  | some i =>
    simp [Canon.HandlebodyProfile.factor, cubeToSpace, Skein.ofCoords3_apply, hx]
    linarith [hholes i]

/-- The points of the open cube that are carried inside the handlebody. -/
def cubeNhd : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ cubeToSpace g ⁻¹' Handlebody.openSolid g

theorem isOpen_cubeNhd : IsOpen (cubeNhd g) :=
  TailExists.isOpen_openCube'.inter
    ((StateSpace.Handlebody.isOpen_openSolid g).preimage (contDiff_cubeToSpace g).continuous)

/-- A point of the cube read in the handlebody. -/
def cubeChart (p : ℝ × ℝ × ℝ) : (StateSpace.Handlebody.bordism g).carrier :=
  StateSpace.Handlebody.ofSpace g (cubeToSpace g p)

theorem toSpace_cubeChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeNhd g) :
    StateSpace.Handlebody.toSpace g (cubeChart g p) = cubeToSpace g p :=
  StateSpace.Handlebody.toSpace_ofSpace g (StateSpace.Handlebody.openSolid_subset_solid g hp.2)

theorem contMDiffOn_cubeChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (cubeChart g) (cubeNhd g) :=
  (StateSpace.Handlebody.contMDiffOn_ofSpace g).comp
    (contMDiff_iff_contDiff.2 (contDiff_cubeToSpace g)).contMDiffOn fun _ hp => hp.2

theorem injOn_cubeChart : InjOn (cubeChart g) (cubeNhd g) := fun p hp q hq h => by
  refine injective_cubeToSpace g ?_
  rw [← toSpace_cubeChart g hp, ← toSpace_cubeChart g hq, h]

theorem preservesAt_cubeChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeNhd g) :
    spaceManifoldOrientation.PreservesAt (StateSpace.Handlebody.bordism g).orientation
      (cubeChart g) p :=
  (StateSpace.Handlebody.preservesAt_ofSpace g hp.2).comp (preservesAt_cubeToSpace g p)
    (((StateSpace.Handlebody.contMDiffOn_ofSpace g).contMDiffAt
      ((StateSpace.Handlebody.isOpen_openSolid g).mem_nhds hp.2)).mdifferentiableAt (by simp))
    ((contDiff_cubeToSpace g).differentiable (by simp) p).mdifferentiableAt

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The surface of genus `g + 1`, without marked points. -/
@[reducible] def handleSurface : DecoratedSurface C where
  toExtendedSurface := StateSpace.Handlebody.extendedSurface g
  marks := ∅
  finite_marks := finite_empty
  injOn_pt := injOn_empty _

/-- The colours of the loops, which leave their left feet downwards. -/
def loopColours (X : Fin (g + 1) → C) : Fin (g + 1) → C × Bool :=
  fun j => (X j, false)

/-- The row of the feet of the loops on the coupon. -/
abbrev footRow (X : Fin (g + 1) → C) : List (C × Bool) :=
  StateSpace.Handlebody.handleRow g [] (loopColours g X)

variable {g} in
theorem handleDiagram_support_subset {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (footRow g X)} :
    (StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ).support ∩ openCube ⊆
      cubeNhd g := fun p hp => by
  refine ⟨hp.2, ?_⟩
  rcases StateSpace.Handlebody.handleDiagram_support g hp.1 with h | ⟨i, -⟩
  · exact cubeToSpace_mem_openSolid g h
  · exact i.elim0

/-- The graph of the loops of colours `X` on the coupon `φ` in the handlebody. -/
def handleCobordismGraph (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := handleSurface g)
      (StateSpace.Handlebody.bordism g) where
  bottom := Boundary.empty
  top := StateSpace.Handlebody.rowBoundary g []
  diagram := StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ
  nhd := cubeNhd g
  chart _ := cubeChart g
  isOpen_nhd := isOpen_cubeNhd g
  support_subset_nhd := handleDiagram_support_subset
  contMDiffOn_chart _ := contMDiffOn_cubeChart g
  injOn_chart _ := injOn_cubeChart g
  preservesAt_chart _ _ hp := preservesAt_cubeChart g hp
  bottom_end _ ha := False.elim ha
  marks_bottom _ hp := False.elim hp
  top_end _ ha := (Set.mem_range.1 ha).choose.elim0
  marks_top _ hp := False.elim hp

/-- **The filling by the handlebody with loops of colours `X` on the coupon `φ`.** -/
def handleFilling (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    DecoratedCobordism DecoratedSurface.empty (handleSurface (C := C) g) :=
  ⟨StateSpace.Handlebody.bordism g, handleCobordismGraph g X φ, 0⟩

end DefectTQFT.HandlebodyModel

end
