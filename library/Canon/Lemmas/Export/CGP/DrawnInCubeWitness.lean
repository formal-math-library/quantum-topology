/-
Examples of graphs drawn in a cube by given expressions.
-/
import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Surface.CubeValues

/-!
# Closed expressions drawn in the middle box

The homothety of ratio one half about the centre carries the drawing of a closed expression into
the middle box `[1/4, 3/4]³`.  So every family of closed expressions is drawn in that box, by
closed graphs without points outside it.

## Main results

* `Export.exists_isDrawnInCube_middle`: closed graphs drawn in the middle box by given expressions.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace Export

/-- The homothety of ratio one half about the centre of the cube. -/
def toMiddle (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)) + (1 / 2 : ℝ) • p

/-- The homothety onto the middle box is smooth. -/
theorem contDiff_toMiddle : ContDiff ℝ ∞ toMiddle :=
  contDiff_const.add (contDiff_id.const_smul (1 / 2 : ℝ))

/-- The differential of the homothety onto the middle box halves every vector. -/
theorem fderiv_toMiddle (p v : ℝ × ℝ × ℝ) : fderiv ℝ toMiddle p v = (1 / 2 : ℝ) • v := by
  have h : HasFDerivAt toMiddle ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
    ((hasFDerivAt_id p).const_smul (1 / 2 : ℝ)).const_add _
  simp [h.fderiv]

/-- The homothety onto the middle box is injective. -/
theorem toMiddle_injective : Function.Injective toMiddle := fun p q h =>
  smul_right_injective (ℝ × ℝ × ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_left_cancel h)

/-- The homothety carries the closed cube into the open cube. -/
theorem toMiddle_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    toMiddle p ∈ openCube := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at *
  simp only [openCube, openSquare, toMiddle, mem_prod, mem_Ioo, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mem_ofPred_eq]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Closed expressions are drawn in the middle box**: there are closed graphs, the halved
drawings of the expressions, that are drawn by them there and agree, having nothing, outside. -/
theorem exists_isDrawnInCube_middle {n : ℕ}
    (D : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ G : Fin n → Diagram (∅ : Boundary C) ∅,
      (IsDrawnInCube (fun p => (((toMiddle p).1, (toMiddle p).2.1), (toMiddle p).2.2)) D
        fun i => (G i).toSurface) ∧
        ∀ i, (G i).figure = (D i).figure.map toMiddle := by
  choose E hE using fun i => RibbonDiagramB.isDrawn (D i)
  have hd : Differentiable ℝ toMiddle := contDiff_toMiddle.differentiable (by simp)
  have hup : ∀ i c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ toMiddle ((E i).plaque c q) (fderiv ℝ ((E i).plaque c) q (0, 1))).2.2 :=
    fun i c q hq => by
      rw [fderiv_toMiddle]
      exact mul_pos (by norm_num) ((E i).plaque_upward c q hq)
  have hG : ∀ i, ∃ G : Diagram (∅ : Boundary C) ∅, G.figure = (E i).figure.map toMiddle :=
    fun i => ⟨_, (E i).figure_mapSpace contDiff_toMiddle toMiddle_injective.injOn
      (fun q _ hq => toMiddle_mem_openCube (openCube_subset_Icc hq))
      (fun top a ha => by cases top <;> exact absurd ha (Set.notMem_empty a))
      (fun r s hs => by
        rw [fderiv_toMiddle, fderiv_toMiddle]
        have := ((E i).framing_independent r s hs).units_smul
          (fun _ => Units.mk0 (1 / 2 : ℝ) (by norm_num))
        convert this using 1
        funext j
        fin_cases j <;> rfl)
      (fun c q _ => by
        simp only [fderiv_toMiddle, det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        norm_num)
      (hup i)⟩
  choose G hG using hG
  refine ⟨G, ?_, fun i => (hG i).trans (congrArg (Figure.map toMiddle) (hE i))⟩
  have hs : ∀ x v, spaceDeriv (M := ℝ × ℝ)
      (fun p => (((toMiddle p).1, (toMiddle p).2.1), (toMiddle p).2.2)) x v =
        fderiv ℝ toMiddle x v := fun x v => spaceDeriv_plane (hd x) v
  have hfig : ∀ i, (G i).toSurface.figure =
      (E i).figure.push fun p => (((toMiddle p).1, (toMiddle p).2.1), (toMiddle p).2.2) := by
    intro i
    rw [Diagram.figure_toSurface, hG]
    refine Prod.ext ?_ ?_
    · simp only [Figure.toSurface, Figure.push, Figure.map, image_image, hs]
    · simp only [Figure.toSurface, Figure.push, Figure.map, image_image]
      rfl
  set ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (((toMiddle p).1, (toMiddle p).2.1), (toMiddle p).2.2)
  have hall : ∀ i, (G i).toSurface.figure.inside (ε '' Icc 0 1) = (E i).figure.push ε ∧
      (G i).toSurface.figure.outside (ε '' Icc 0 1) = (∅, ∅) := by
    intro i
    have h1 : ∀ z ∈ ((E i).figure.push ε).1, z.1 ∈ ε '' Icc 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem ε ((E i).mem_Icc_of_mem_figure.1 z hz)
    have h2 : ∀ w ∈ ((E i).figure.push ε).2, ∀ q, w.1 q ∈ ε '' Icc 0 1 := by
      rintro _ ⟨w, ⟨c, rfl⟩, rfl⟩ q
      exact mem_image_of_mem ε (openCube_subset_Icc ((E i).plaque_mem_openCube c q q.2))
    rw [hfig]
    refine ⟨Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, h1 z h⟩⟩)
        (Set.ext fun w => ⟨And.left, fun h => ⟨h, ?_⟩⟩),
      Prod.ext (Set.eq_empty_of_forall_notMem fun z h => h.2 (h1 z h.1))
        (Set.eq_empty_of_forall_notMem fun w h => ?_)⟩
    · exact ⟨w.1 ⟨(0, 0), by simp [unitSquare]⟩, mem_range_self _, h2 w h _⟩
    · exact Set.disjoint_left.1 h.2 (mem_range_self ⟨(0, 0), by simp [unitSquare]⟩) (h2 w h.1 _)
  refine ⟨⟨?_, ?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩,
    fun i => ⟨E i, E i, .refl _, hE i, (hall i).1⟩, fun i j => (hall i).2.trans (hall j).2.symm⟩
  · exact contMDiff_iff_contDiff.2
      (contDiff_toMiddle.fst.prodMk contDiff_toMiddle.snd.fst)
  · exact contDiff_toMiddle.snd.snd
  · exact fun x _ y _ h => toMiddle_injective (congrArg (fun q => (q.1.1, q.1.2, q.2)) h)
  · exact (toMiddle_mem_openCube hx).1
  · exact Ioo_subset_Icc_self (toMiddle_mem_openCube hx).2
  · simp only [ε, hs, fderiv_toMiddle, det3]
    norm_num

end Export

end
