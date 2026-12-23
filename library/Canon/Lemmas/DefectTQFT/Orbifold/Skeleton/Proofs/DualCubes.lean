/-
Graphs along the dual of a triangulation that are drawn in cubes.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Pictures
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Colours
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.LineTubes
import Canon.Lemmas.DefectTQFT.Orbifold.TwoPointDatum
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Exists

/-!
# Graphs along the dual of a triangulation that are drawn in cubes

## Main results

* `DefectTQFT.exists_isDrawnIn`: a graph along the dual of a triangulation whose legs continue its
  coupons smoothly is drawn in cubes.
* `DefectTQFT.exists_areDualCubes`: there is such a graph with any colours and morphisms.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open Supplements (surfaceWithPunctures)
open SkeinStructure.GraphBasis
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Coupon

/-- The places in a row of two ribbons. -/
theorem rowY_twoRow {C : Type u} (A B : C) (j : Fin (RibbonDiagramB.ends (twoRow A B)).length) :
    RibbonDiagramB.rowY (twoRow A B) j = (2 * j + 1) / 4 := by
  obtain ⟨_ | _ | j, hj⟩ := j
  on_goal 3 => exact absurd hj (by simp [RibbonDiagramB.ends])
  all_goals
    simp [RibbonDiagramB.rowY, RibbonDiagramB.places, Block.lHalf, Block.rHalf, Block.rect,
      Block.comp, Block.app, Block.one, Block.lin]
    norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A row of two ribbons is bracketed already. -/
theorem rowIso_twoRow (A B : C) : RibbonDiagramB.rowIso (twoRow A B) = Iso.refl (A ⊗ B) := by
  ext
  show 𝟙 (A ⊗ B) ≫ (𝟙 A ⊗ₘ 𝟙 B) = 𝟙 (A ⊗ B)
  simp

variable {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : DGGPR.CobordismGraph (S := S) (S' := S') W) (h : G.nhd.Nonempty)
  {c : Fin G.diagram.graph.coupons} {x : ∀ top, Fin (G.diagram.graph.legs c top).length → ℝ}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {κ : ∀ top, Fin (G.diagram.graph.legs c top).length → ℝ → ℝ}

variable (hK : IsCouponBall G.diagram c x (G.nhd ∩ openCube) K κ)
  (hx : ∀ top i, x top i = (2 * i + 1) / 4)

include hK hx

/-- A coupon with two upward legs at each side in the ball about it. -/
theorem part_twoRow {A B A' B' : C} (g : A ⊗ B ⟶ A' ⊗ B')
    (hrow : ∀ top, (G.diagram.graph.legs c top).map (fun b =>
      (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b (!top))) =
        RibbonDiagramB.ends (if top then twoRow A' B' else twoRow A B))
    (hg : Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk g) :
    ManifoldFigure.part G.figure (couponCube G h K '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (couponCube G h K) ((RibbonDiagramB.id (twoRow A B)).comp
        ((RibbonDiagramB.coupon _ _ g).comp (RibbonDiagramB.id (twoRow A' B')))).figure := by
  refine part_ball G h hK hrow (fun top i => ?_) (hg.trans ?_)
  · cases top <;> exact (hx _ _).trans (rowY_twoRow _ _ (i.cast _)).symm
  · rw [rowIso_twoRow, rowIso_twoRow]
    exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id g)).symm

/-- The coupon at a point shows its picture in the ball about it. -/
theorem part_pointCoupon {N : Fin 4 → C} : ∀ {side : Bool}
    (g : lineProduct N (!side) ⟶ lineProduct N side)
    (_ : ∀ top, (G.diagram.graph.legs c top).map (fun b =>
      (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b (!top))) =
        RibbonDiagramB.ends (rowProduct (fun i => .of (N i, true)) (bif top then side else !side)))
    (_ : Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk g),
    ManifoldFigure.part G.figure (couponCube G h K '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (couponCube G h K) ((RibbonDiagramB.id _).comp
        ((pointCoupon N g).comp (RibbonDiagramB.id _))).figure
  | true, g, hrow, hg => part_twoRow G h hK hx g (fun top => (hrow top).trans
      (by cases top <;> rfl)) hg
  | false, g, hrow, hg => part_twoRow G h hK hx g (fun top => (hrow top).trans
      (by cases top <;> rfl)) hg

end Coupon

section Exists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Drawn

variable {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := S) (S' := S') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **A graph along the dual of a triangulation** whose legs continue its coupons smoothly is drawn
in cubes. -/
theorem exists_isDrawnIn (h : IsAlongDual t G line point) (hs : G.diagram.HasSmoothCoupons)
    {M : t.toTriangulation.Simplex 2 → C} (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ))
    (f : PointMaps t M)
    (hf : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (f (point c))) :
    ∃ (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
      (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier), AreDualCubes t ball tube ∧
      IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
        G.figure := by
  cases isEmpty_or_nonempty (t.toTriangulation.Simplex 3) with
  | inl he =>
    have he' : IsEmpty (t.toTriangulation.Simplex 2) :=
      ⟨fun F => he.elim (t.exists_tetrahedron F.2.1).choose⟩
    exact ⟨isEmptyElim, isEmptyElim, ⟨isEmptyElim, fun {F} => isEmptyElim F, isEmptyElim,
      fun {s} => isEmptyElim s, fun {s} => isEmptyElim s, fun s => isEmptyElim s,
      fun {F} => isEmptyElim F, fun {F} => isEmptyElim F⟩, ⟨isEmptyElim, fun {F} => isEmptyElim F⟩⟩
  | inr he =>
    obtain ⟨s⟩ := he
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
    have hn : G.nhd.Nonempty := ⟨G.diagram.plaque (point.symm s) (0, 0), G.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨_, _, hq, rfl⟩), G.diagram.plaque_mem_openCube _ _ hq⟩⟩
    obtain ⟨x, K, κ, hK, hd, hm, hx, hKs⟩ := exists_couponBalls h hs hn
    obtain ⟨tube, hc, ht⟩ := exists_lineTubes h hn hK hd hm hx hKs
    refine ⟨_, tube, hc, ⟨fun s => part_pointCoupon G hn (hK _) (hx _) (f s) (fun top => ?_) ?_,
      fun {F} hF => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := map_legs_eq h (point.symm s) top
      rw [point.apply_symm_apply] at h1
      rw [List.map_congr_left (g := (fun F => (M F, true)) ∘ fun b => line b.1) fun b hb =>
        Prod.ext (hM b.1) (h2 b hb), ← List.map_map, h1]
      obtain hε | hε := Int.units_eq_one_or (t.sign s) <;> rw [hε] <;> cases top <;> rfl
    · refine (hf _).trans ?_
      rw [point.apply_symm_apply]
    · refine (ht F hF).trans ?_
      rw [hM, line.apply_symm_apply]

end Drawn

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- **There is a graph along the dual of a triangulation that is drawn in cubes**, with any colours
and any morphisms. -/
theorem exists_areDualCubes (t : BordismTriangulation W τ τ')
    {M : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M)
    {N₀ : τ.toTriangulation.Simplex 2 → C} {N₁ : τ'.toTriangulation.Simplex 2 → C}
    (h₀ : ∀ s F, F.1 = s.1.image t.inVertex → N₀ s = M F)
    (h₁ : ∀ s F, F.1 = s.1.image t.outVertex → N₁ s = M F) :
    ∃ (G : DGGPR.CobordismGraph (S := surfaceWithPunctures S τ N₀)
        (S' := surfaceWithPunctures S' τ' N₁) W)
      (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
      (ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier)
      (tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier),
      IsAlongDual (R := surfaceWithPunctures S τ N₀)
        (R' := surfaceWithPunctures S' τ' N₁) t G line point ∧
      (∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      (∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (f (point c))) ∧
      AreDualCubes t ball tube ∧
      IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
        G.figure := by
  obtain ⟨G₀, line₀, point₀, hs₀, hG₀, -⟩ :=
    FurtherNotions.DualGraph.exists_isAlongDual_hasSmoothCoupons RelationModel.pointDatum t
  obtain ⟨G, line, point, hG, hM, hf, hs⟩ := exists_isAlongDual_of_pointMaps
    (M₀ := fun _ => RelationModel.pointDatum.T) (M₁ := fun _ => RelationModel.pointDatum.T) hG₀ f
    h₀ h₁
  obtain ⟨ball, tube, hc, hd⟩ := exists_isDrawnIn hG (hs hs₀) hM f hf
  exact ⟨G, line, point, ball, tube, hG, hM, hf, hc, hd⟩

end Exists

end DefectTQFT

end
