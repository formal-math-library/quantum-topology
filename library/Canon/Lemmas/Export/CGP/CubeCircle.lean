import Canon.RibbonDiagram.Figure
import Canon.RibbonGraph.EmptyBoundary
import Canon.RibbonGraph.Skein
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Lemmas.RibbonGraph.LoopSystem
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.RoundPair
import Canon.Lemmas.RibbonGraph.Surface.Diagram

/-!
# The round circle of the cube as a framed link

The horizontal circle of radius `1/4` about the centre of the cube with the vertical field, which
is the framed link under the round annulus, and the closed diagram without ribbons and coupons.

## Main definitions

* `Export.cubeCircle`: the round framed circle of the cube.
* `Export.emptyGraph`: the empty closed ribbon graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace Export

/-- The velocity of the round circle of the cube is nowhere vertical. -/
theorem vertical_ne_smul_deriv_cubeLink (i : Fin 1) (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (((Knot.roundCircle (1 / 4) (1 / 2) (by norm_num)).translate
        !₂[1 / 2, 1 / 2, 0]) i) t := by
  intro h
  have hd : deriv (((Knot.roundCircle (1 / 4) (1 / 2) (by norm_num)).translate
      !₂[1 / 2, 1 / 2, 0]) i) t = (1 / 4 : ℝ) • deriv Knot.unknotCurve t := by
    have h0 : HasDerivAt (fun t => ((1 / 4 : ℝ) • Knot.unknotCurve t +
        (1 / 2 : ℝ) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) +
          !₂[1 / 2, 1 / 2, 0]) ((1 / 4 : ℝ) • deriv Knot.unknotCurve t) t :=
      ((((Knot.contDiff_unknotCurve.differentiable (by simp)).differentiableAt
        (x := t)).hasDerivAt.const_smul (1 / 4 : ℝ)).add_const _).add_const _
    exact h0.deriv
  rw [hd, smul_smul] at h
  exact Knot.single_ne_smul_deriv_unknotCurve t _ h

/-- The horizontal circle of radius `1/4` about the centre of the cube, counterclockwise, with
the vertical field. -/
def cubeCircle : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.blackboard
    ((Knot.roundCircle (1 / 4) (1 / 2) (by norm_num)).translate !₂[1 / 2, 1 / 2, 0])
    (EuclideanSpace.single 2 1) fun i t c => vertical_ne_smul_deriv_cubeLink i t c

/-- The circle, read with period one, is the round strand. -/
theorem coords_cubeCircle (i : Fin 1) (t : ℝ) :
    (cubeCircle.toFun i t 0, cubeCircle.toFun i t 1, cubeCircle.toFun i t 2) =
      roundStrand (t / (2 * Real.pi)) := by
  have e : 2 * Real.pi * (t / (2 * Real.pi)) = t :=
    mul_div_cancel₀ t Real.two_pi_pos.ne'
  simp [cubeCircle, Knot.FramedLink.blackboard, Knot.Link.translate, Knot.Link.ofContDiff,
    Knot.roundCircle, Knot.unknotCurve, roundStrand, e, add_comm]

/-- The field of the circle is vertical. -/
theorem coords_cubeCircle_framing (i : Fin 1) (t : ℝ) :
    (cubeCircle.framing i t 0, cubeCircle.framing i t 1, cubeCircle.framing i t 2) =
      ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [cubeCircle]

/-- The system of no loops. -/
theorem isLoopSystem_none :
    IsLoopSystem (fun i : Fin 0 => i.elim0 (α := ℝ → ℝ × ℝ × ℝ))
      (fun i : Fin 0 => i.elim0 (α := ℝ → ℝ × ℝ × ℝ)) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closed ribbon graph without ribbons and coupons. -/
def emptyGraph : Diagram (∅ : Boundary C) ∅ :=
  Diagram.ofLoops isLoopSystem_none fun i => i.elim0

/-- The empty graph has an empty figure. -/
theorem figure_emptyGraph : (emptyGraph C).figure = (∅, ∅) := by
  refine Prod.ext (Set.eq_empty_of_forall_notMem ?_) (Set.eq_empty_of_forall_notMem ?_)
  · rintro z ⟨r, -⟩
    exact Fin.elim0 r
  · rintro w ⟨c, -⟩
    exact Fin.elim0 c

/-- The empty graph has no points. -/
theorem support_emptyGraph : (emptyGraph C).support = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p (h | h) <;> obtain ⟨r, -⟩ := mem_iUnion.1 h <;> exact Fin.elim0 r

/-- The two round circles at the heights `1/2` and `3/4` with vertical fields are a system of
loops. -/
theorem isLoopSystem_pair : IsLoopSystem pairStrand fun _ _ => ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  let P := Diagram.roundPair.{0, 0} (C := Dot.{0}) Dot.pt true
  exact
    { strand_contDiff := P.strand_contDiff
      framing_contDiff := P.framing_contDiff
      periodic := fun r => P.annular_periodic r rfl
      independent := P.framing_independent
      injective := fun r r' s hs s' hs' e =>
        ⟨(P.strand_injective r r' s s' hs hs' e).1,
          (P.strand_injective r r' s s' hs hs' e).2.imp id And.right⟩
      mem_openCube := fun r s hs => P.strand_mem_openCube r s hs fun e he =>
        absurd he.1 (show ¬ (twoAnnuliGraph true).annular r = false by simp [twoAnnuliGraph]) }

/-- The upper of the two circles is a system of loops. -/
theorem isLoopSystem_upper :
    IsLoopSystem (fun _ : Fin 1 => pairStrand 1) fun _ _ => ((0, 0, 1) : ℝ × ℝ × ℝ) :=
  have h := isLoopSystem_pair
  { strand_contDiff := fun _ => h.strand_contDiff 1
    framing_contDiff := fun _ => h.framing_contDiff 1
    periodic := fun _ => h.periodic 1
    independent := fun _ => h.independent 1
    injective := fun r r' s hs s' hs' e =>
      ⟨Subsingleton.elim r r', (h.injective 1 1 s hs s' hs' e).2⟩
    mem_openCube := fun _ => h.mem_openCube 1 }

/-- The cube of side `1/8` at the centre of space, read in the plane times the line. -/
def centreCube (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((7 / 16 + p.1 / 8, 7 / 16 + p.2.1 / 8), 7 / 16 + p.2.2 / 8)

/-- The cube at the centre is a cube in space. -/
theorem isSurfaceCube_centreCube : IsSurfaceCube openSquareOpens centreCube := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (centreCube p).1 := by unfold centreCube; fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (centreCube p).2 := by unfold centreCube; fun_prop
  refine ⟨contMDiff_iff_contDiff.2 h1, h2, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · intro x _ y _ h
    simp only [centreCube, Prod.mk.injEq] at h
    obtain ⟨⟨e1, e2⟩, e3⟩ := h
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  all_goals obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ := hx
  all_goals simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at *
  · show ((centreCube x).1) ∈ openSquare
    simp only [centreCube, openSquare, mem_prod, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · simp only [centreCube, mem_Icc]
    constructor <;> linarith
  · have hd : ∀ v, spaceDeriv (M := ℝ × ℝ) centreCube x v =
        ((1 / 8 : ℝ) * v.1, (1 / 8 : ℝ) * v.2.1, (1 / 8 : ℝ) * v.2.2) := fun v => by
      have hΘ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => ((7 / 16 + p.1 / 8, 7 / 16 + p.2.1 / 8,
          7 / 16 + p.2.2 / 8) : ℝ × ℝ × ℝ))
          ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x := by
        have h := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1 / 8 : ℝ)).const_add
          ((7 / 16 : ℝ), (7 / 16 : ℝ), (7 / 16 : ℝ))
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
        simp [Prod.ext_iff, div_eq_inv_mul]
      have e : spaceDeriv (M := ℝ × ℝ) centreCube x v =
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => ((7 / 16 + p.1 / 8, 7 / 16 + p.2.1 / 8,
            7 / 16 + p.2.2 / 8) : ℝ × ℝ × ℝ)) x v :=
        spaceDeriv_plane hΘ.differentiableAt v
      rw [e, hΘ.fderiv]
      simp [Prod.ext_iff]
    simp [hd, det3]

/-- The round strand misses the cube at the centre. -/
theorem roundStrand_notMem_centreCube (s : ℝ) :
    (((roundStrand s).1, (roundStrand s).2.1), (roundStrand s).2.2) ∉
      centreCube '' Icc 0 1 := by
  rintro ⟨x, hx, h⟩
  obtain ⟨⟨g1, g2, -⟩, g4, g5, -⟩ := hx
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at *
  simp only [centreCube, roundStrand, Prod.mk.injEq] at h
  obtain ⟨⟨e1, e2⟩, -⟩ := h
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]

/-- The drawing of the identity of the empty row has no points. -/
theorem figure_id_unit :
    RibbonDiagramB.figure (RibbonDiagramB.id (C := C) FreeMonoidalCategory.unit) =
      (emptyGraph C).figure := by
  rw [figure_emptyGraph]
  simp [RibbonDiagramB.figure, RibbonDiagramB.boundary, Boundary.cylinder, Boundary.empty]

end Export

end
