/-
Two ribbon diagrams shrunk into the two halves of the cube.
-/
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.SurgeredRibbon.Beside
import Canon.RibbonGraph.Meridian

/-!
# Two drawings shrunk into the two halves of the cube

For `0 < δ ≤ 1 / 8` the blocks `p ↦ (1 / 2, 1 / 4) + δ • p` and `p ↦ (1 / 2, 3 / 4) + δ • p`
carry the open square into itself, into the two sides of the line `y = 1 / 2`.  A bounded set
of the plane is carried into the corresponding side as soon as `δ` is small enough; this is
what a disjoint union of two drawings with their meridian discs needs, as the discs may leave
the cube.

## Main results

* `RibbonGraphB.Block.preservesAt_tube_const`: the map of space given by a block of positive
  determinant preserves the orientation of space.
* `RibbonGraphB.Diagram.support_union`: the points of a union of two diagrams.
* `RibbonGraphB.Diagram.IsMeridianDisc.moveBy`: a meridian disc moved with its diagram.
* `RibbonGraphB.Diagram.IsMeridianDisc.union_left`, `union_right`: a meridian disc of one of two
  diagrams, in a union of the two.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB

namespace Block

/-- The block which shrinks the plane by the factor `δ` around the middle of the lower half of
the square. -/
def shrinkLow (δ : ℝ) : Block := rect (1 / 2) δ (1 / 4) δ

/-- The block which shrinks the plane by the factor `δ` around the middle of the upper half of
the square. -/
def shrinkHigh (δ : ℝ) : Block := rect (1 / 2) δ (3 / 4) δ

variable {δ : ℝ}

theorem det_shrinkLow_pos (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) : 0 < (shrinkLow δ).det := by
  rw [shrinkLow, det_rect]
  exact mul_pos hδ.1 hδ.1

theorem det_shrinkHigh_pos (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) : 0 < (shrinkHigh δ).det := by
  rw [shrinkHigh, det_rect]
  exact mul_pos hδ.1 hδ.1

theorem shrinkLow_mem_openSquare (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) (p : ℝ × ℝ)
    (hp : p ∈ openSquare) : (shrinkLow δ).app p ∈ openSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [shrinkLow, app_rect]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hδ.1, hδ.2]

theorem shrinkHigh_mem_openSquare (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) (p : ℝ × ℝ)
    (hp : p ∈ openSquare) : (shrinkHigh δ).app p ∈ openSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [shrinkHigh, app_rect]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hδ.1, hδ.2]

/-- The second coordinate of a point moved by the shrinking into the lower half. -/
theorem tube_shrinkLow_snd (δ : ℝ) (q : ℝ × ℝ × ℝ) :
    (tube (fun _ => shrinkLow δ) q).2.1 = 1 / 4 + δ * q.2.1 := by
  simp only [tube, shrinkLow, app_rect]

/-- The second coordinate of a point moved by the shrinking into the upper half. -/
theorem tube_shrinkHigh_snd (δ : ℝ) (q : ℝ × ℝ × ℝ) :
    (tube (fun _ => shrinkHigh δ) q).2.1 = 3 / 4 + δ * q.2.1 := by
  simp only [tube, shrinkHigh, app_rect]

/-- A point over the open square is moved below the line `y = 1 / 2`. -/
theorem shrinkLow_snd_lt (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) {p : ℝ × ℝ} (hp : p ∈ openSquare) :
    ((shrinkLow δ).app p).2 < 1 / 2 := by
  rw [shrinkLow, app_rect]
  nlinarith [hp.2.1, hp.2.2, hδ.1, hδ.2]

/-- A point over the open square is moved above the line `y = 1 / 2`. -/
theorem lt_shrinkHigh_snd (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) {p : ℝ × ℝ} (hp : p ∈ openSquare) :
    1 / 2 < ((shrinkHigh δ).app p).2 := by
  rw [shrinkHigh, app_rect]
  nlinarith [hp.2.1, hp.2.2, hδ.1, hδ.2]

/-- The map of space given by a block sends a point of a line to the line through the moved
point in the moved direction. -/
theorem tube_const_add_smul_add_smul (m : Block) (p u v : ℝ × ℝ × ℝ) (a b : ℝ) :
    tube (fun _ => m) (p + a • u + b • v) =
      tube (fun _ => m) p + a • m.linTube u + b • m.linTube v := by
  rw [tube_const_eq m (p + a • u + b • v), tube_const_eq m p, map_add, map_add, map_smul,
    map_smul]
  abel

/-- The affine map of the plane given by a block has its linear part as derivative. -/
theorem hasFDerivAt_app (m : Block) (x : ℝ × ℝ) :
    HasFDerivAt m.app ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) x := by
  have h : m.app = fun p => m.1 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) p := by
    funext p
    show m.1 + p.1 • m.2.1 + p.2 • m.2.2 = _
    rw [add_assoc]
    rfl
  rw [h]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

/-- The derivative of the affine map of the plane given by a block, on a vector. -/
theorem fderiv_app (m : Block) (x v : ℝ × ℝ) : fderiv ℝ m.app x v = m.lin v := by
  rw [(hasFDerivAt_app m x).fderiv]
  rfl

/-- The map of space given by a block of positive determinant preserves the orientation of
space. -/
theorem preservesAt_tube_const {m : Block} (h : 0 < m.det) (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (tube fun _ => m) q := by
  refine preservesAt_space_of_det3_pos ?_
  rw [fderiv_tube_const, fderiv_tube_const, fderiv_tube_const, det3_linTube]
  refine mul_pos h ?_
  simp [det3]

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The union of two boundaries whose points are at distinct positions. -/
def Boundary.union (A A' : Boundary C) (h : ∀ a ∈ A.pts, ∀ b ∈ A'.pts, a.1 ≠ b.1) :
    Boundary C where
  pts := A.pts ∪ A'.pts
  finite := A.finite.union A'.finite
  mem_openSquare := by
    rintro a (ha | ha)
    exacts [A.mem_openSquare a ha, A'.mem_openSquare a ha]
  framing_ne_zero := by
    rintro a (ha | ha)
    exacts [A.framing_ne_zero a ha, A'.framing_ne_zero a ha]
  position_injective := by
    rintro a (ha | ha) b (hb | hb) e
    exacts [A.position_injective a ha b hb e, (h a ha b hb e).elim, (h b hb a ha e.symm).elim,
      A'.position_injective a ha b hb e]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a union of two boundaries. -/
theorem Boundary.union_pts (A A' : Boundary C) (h : ∀ a ∈ A.pts, ∀ b ∈ A'.pts, a.1 ≠ b.1) :
    (A.union A' h).pts = A.pts ∪ A'.pts :=
  rfl

namespace Diagram

variable {A B A' B' X Y : Boundary C}

/-- The points of the union of two diagrams. -/
theorem support_union (F : Diagram A B) (G : Diagram A' B')
    (hdisj : Disjoint F.support G.support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) :
    (F.union G hdisj hX hY).support = F.support ∪ G.support :=
  support_eq_union_of_figure_eq_sup _ _ _ (figure_union F G hdisj hX hY)

/-- A meridian disc of a ribbon of a diagram, moved by a block, is a meridian disc of the ribbon
in the moved diagram. -/
theorem IsMeridianDisc.moveBy {F : Diagram A B} {ρ : Fin F.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (h : F.IsMeridianDisc ρ p u v) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    (F.moveBy m hdet hm).IsMeridianDisc ρ (Block.tube (fun _ => m) p) (m.linTube u)
      (m.linTube v) := by
  obtain ⟨s, hs, rfl, hdisc, hpos⟩ := h
  refine ⟨s, hs, rfl, fun x y hxy hmem => hdisc x y hxy ?_, ?_⟩
  · rw [← Block.tube_const_add_smul_add_smul, support_moveBy] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    exact Block.tube_const_injective hdet.ne' e ▸ hw
  · show 0 < det3 (m.linTube u) (m.linTube v) (outward (F.graph.dir ρ) •
      deriv (fun s => Block.tube (fun _ => m) (F.strand ρ s)) s)
    rw [Block.deriv_tube_const_comp m
      (((F.strand_contDiff ρ).differentiable (by simp)).differentiableAt), ← map_smul,
      Block.det3_linTube]
    exact mul_pos hdet hpos

/-- A meridian disc of a ribbon of the first of two diagrams which does not meet the second is a
meridian disc of the ribbon in their union. -/
theorem IsMeridianDisc.union_left {F : Diagram A B} {G : Diagram A' B'}
    {hdisj : Disjoint F.support G.support} {hX : X.pts = A.pts ∪ A'.pts}
    {hY : Y.pts = B.pts ∪ B'.pts} {ρ : Fin F.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (h : F.IsMeridianDisc ρ p u v)
    (hfree : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∉ G.support) :
    (F.union G hdisj hX hY).IsMeridianDisc (Fin.castAdd G.graph.ribbons ρ) p u v := by
  obtain ⟨s, hs, hp, hdisc, hpos⟩ := h
  refine ⟨s, hs, by simpa [union] using hp, fun x y hxy hmem => ?_, by simpa [union] using hpos⟩
  rw [support_union] at hmem
  exact hdisc x y hxy (hmem.resolve_right (hfree x y hxy))

/-- A meridian disc of a ribbon of the second of two diagrams which does not meet the first is a
meridian disc of the ribbon in their union. -/
theorem IsMeridianDisc.union_right {F : Diagram A B} {G : Diagram A' B'}
    {hdisj : Disjoint F.support G.support} {hX : X.pts = A.pts ∪ A'.pts}
    {hY : Y.pts = B.pts ∪ B'.pts} {ρ : Fin G.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (h : G.IsMeridianDisc ρ p u v)
    (hfree : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∉ F.support) :
    (F.union G hdisj hX hY).IsMeridianDisc (Fin.natAdd F.graph.ribbons ρ) p u v := by
  obtain ⟨s, hs, hp, hdisc, hpos⟩ := h
  refine ⟨s, hs, by simpa [union] using hp, fun x y hxy hmem => ?_, by simpa [union] using hpos⟩
  rw [support_union] at hmem
  exact hdisc x y hxy (hmem.resolve_left (hfree x y hxy))

end Diagram

end RibbonGraphB
