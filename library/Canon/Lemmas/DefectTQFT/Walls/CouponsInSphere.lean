/-
Graphs in the 3-sphere that show expressions in two places.
-/
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.Ribbonisation.Balls
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.CouponNumbers
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# Graphs in the 3-sphere that show expressions in two places

Two expressions between one upward strand and itself close up, beside each other, to a graph in the
3-sphere.  The first is drawn in a cube, and outside it the graph has the coupons of the second.

* `DefectTQFT.exists_closures`.
-/

universe v u

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupon of a morphism has its number, if isomorphic morphisms have the same. -/
theorem number_coupon {n : Arrow C → ZMod 2} (hn : ∀ a b : Arrow C, Nonempty (a ≅ b) → n a = n b)
    {S T : FreeMonoidalCategory (C × Bool)} (g : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) :
    n (Arrow.mk ((RibbonDiagramB.rowIso S).hom ≫ g ≫ (RibbonDiagramB.rowIso T).inv)) =
      n (Arrow.mk g) :=
  hn _ _ ⟨Arrow.isoMk (RibbonDiagramB.rowIso S) (RibbonDiagramB.rowIso T) (by simp)⟩

/-- The drawing of one coupon has only coupons of the number `1` exactly if this one has it. -/
theorem isOne_image_coupon_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {n : Arrow C → ZMod 2}
    (hn : ∀ a b : Arrow C, Nonempty (a ≅ b) → n a = n b) (β : ℝ × ℝ × ℝ → M)
    {S T : FreeMonoidalCategory (C × Bool)} (g : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) :
    IsOne n (Figure.image (𝓡∂ (2 + 1)) β ((RibbonDiagramB.id S).comp
      ((RibbonDiagramB.coupon S T g).comp (RibbonDiagramB.id T))).figure) ↔ n (Arrow.mk g) = 1 := by
  simp [isOne_image_iff, RibbonDiagramB.arrows_figure, RibbonDiagramB.couponArrows,
    number_coupon hn]

/-- Two round annuli beside each other, with the same colour. -/
theorem exists_two_annuli (X : C) : ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
    Λ.graph.ribbons = 2 ∧ Λ.graph.coupons = 0 ∧ ∀ r, Λ.colouring.ribbon r = X := by
  let R := Diagram.roundAnnulus X true
  let m : Bool → Block := fun b => ((if b then 1 / 2 else 0, 0), (1 / 2, 0), (0, 1))
  have happ b (p : ℝ × ℝ) : (m b).app p = ((if b then 1 / 2 else 0) + p.1 / 2, p.2) := by
    refine Prod.ext ?_ ?_
    · rw [Block.app_fst]; simp [m]; ring
    · rw [Block.app_snd]; simp [m]
  have hdet b : 0 < (m b).det := by simp [Block.det, m]
  have hm b : ∀ p ∈ openSquare, (m b).app p ∈ openSquare := by
    rintro p ⟨⟨h1, h2⟩, h3⟩
    rw [happ]
    refine ⟨⟨?_, ?_⟩, h3⟩ <;> cases b <;> simp <;> linarith
  have hdisj : Disjoint (R.moveBy (m false) (hdet _) (hm _)).support
      (R.moveBy (m true) (hdet _) (hm _)).support := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨q, hq, rfl⟩ := R.exists_of_mem_support_moveBy _ (hdet _) (hm _) hp
    obtain ⟨q', hq', h⟩ := R.exists_of_mem_support_moveBy _ (hdet _) (hm _) hp'
    have h1 : (m false).app (q.1, q.2.1) = (m true).app (q'.1, q'.2.1) :=
      Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h)
    have h2 := (R.fst_mem_openSquare_of_mem_support hq).1.2
    have h3 := (R.fst_mem_openSquare_of_mem_support hq').1.1
    have h4 := congrArg Prod.fst h1
    simp only [happ, Bool.false_eq_true, if_false, if_true] at h2 h3 h4
    linarith
  refine ⟨(R.moveBy (m false) (hdet _) (hm _)).union (R.moveBy (m true) (hdet _) (hm _)) hdisj
    (by simp [Boundary.moveBy, Boundary.empty]) (by simp [Boundary.moveBy, Boundary.empty]),
    rfl, rfl, ?_⟩
  intro r
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) r
  · simp [Diagram.union, Colouring.sum]
    rfl
  · simp [Diagram.union, Colouring.sum]
    rfl

/-- **Closures in the 3-sphere** of two expressions `D` and `D'`.  In a cube one sees `D`, and
outside it the picture depends on `D'` alone and has the coupons of `D'`. -/
theorem exists_closures (X : C) :
    let x := FreeMonoidalCategory.of (X, true)
    ∃ (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
        (DecoratedSurface.empty : DecoratedSurface C).surface) (β : ℝ × ℝ × ℝ → W.carrier)
      (K : RibbonDiagramB C x x → RibbonDiagramB C x x →
        CobordismGraph (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) W)
      (F : RibbonDiagramB C x x → BordismFigure C W.carrier),
      IsOrientedCube W.orientation β ∧
      (∀ (n : Arrow C → ZMod 2) D', IsOne n (F D') ↔ ∀ a ∈ D'.couponArrows, n a = 1) ∧
      ∀ D D', ManifoldFigure.part (K D D').figure (β '' Icc 0 1)ᶜ = F D' ∧
        ManifoldFigure.part (K D D').figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
          ((RibbonDiagramB.id x).comp (D.comp (RibbonDiagramB.id x))).figure := by
  intro x
  obtain ⟨Λ, h2, h0, hX⟩ := exists_two_annuli X
  let G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) (BordismB.sphere 2) :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Λ
      nhd := univ
      chart := fun _ => CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => CGP.SphereUnknot.contMDiff_chart.contMDiffOn
      injOn_chart := fun _ => CGP.SphereUnknot.injective_chart.injOn
      preservesAt_chart := fun _ p _ => CGP.SphereUnknot.preserves_chart p
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  have hG : G.figure.2 = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨-, _, ⟨c, -⟩, -⟩ := (G.mem_figure_snd_iff w).1 hw
    exact Fin.elim0 (h0 ▸ c)
  obtain ⟨β, hβ, hd⟩ := FurtherTheory.Orbifold.exists_balls G
  let r : Fin Λ.graph.ribbons := ⟨0, by omega⟩
  let r' : Fin Λ.graph.ribbons := ⟨1, by omega⟩
  have hd' : Disjoint (β r '' Icc 0 1) (β r' '' Icc 0 1) := hd (by simp [r, r'])
  obtain ⟨h1, -, h1'⟩ := hβ r
  obtain ⟨h3, -, h3'⟩ := hβ r'
  rw [show G.diagram.colouring.ribbon r = X from hX r] at h1'
  rw [show G.diagram.colouring.ribbon r' = X from hX r'] at h3'
  choose K' hK' using FurtherTheory.Orbifold.exists_graph_three G h3 h3'
  have h4 D' : ManifoldFigure.part (K' D').figure (β r '' Icc 0 1) =
      ManifoldFigure.part G.figure (β r '' Icc 0 1) := by
    have h := hd'.subset_compl_right
    rw [← FurtherTheory.Orbifold.part_part_of_subset _ h, (hK' D').2.2,
      FurtherTheory.Orbifold.part_part_of_subset _ h]
  choose K hK using fun D' =>
    FurtherTheory.Orbifold.exists_graph_three (K' D') h1 ((h4 D').trans h1')
  refine ⟨_, β r, fun D D' => K D' D,
    fun D' => ManifoldFigure.part (K' D').figure (β r '' Icc 0 1)ᶜ, h1,
    fun n D' => ?_, fun D D' => ⟨(hK D' D).2.2, (hK D' D).2.1⟩⟩
  have h5 (L : Set _) : IsOne n (ManifoldFigure.part G.figure L) := fun w hw => (hG.le hw.1).elim
  have h6 : IsOne n (K' D').figure ↔
      IsOne n (ManifoldFigure.part (K' D').figure (β r '' Icc 0 1)ᶜ) := by
    rw [isOne_iff_part _ (β r '' Icc 0 1), h4, and_iff_right (h5 _)]
  rw [← h6, isOne_iff_part _ (β r' '' Icc 0 1), (hK' D').2.1, (hK' D').2.2, and_iff_left (h5 _),
    isOne_image_iff, FurtherTheory.Orbifold.threeFigure, RibbonDiagramB.arrows_figure]
  simp [RibbonDiagramB.couponArrows]

end DefectTQFT
