/-
The diagram that a frame of a spine shows round a vertex.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.LegDiagram
import Canon.Homfly.GraphBasis.Proofs.Spanning.SpineFrame

/-!
# The diagram round a vertex

The legs of a frame of a spine in the column round a vertex with its legs on its top base are
legs of a coupon over the height, vertical over their places near the top face.  So the column
shows a diagram that deforms to the drawing of a coupon over the row of the legs.

## Main results

* `SkeinStructure.GraphBasis.exists_vertexDiagram`
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open RibbonDiagramB (rowY rowEnd square listRow ends_listRow)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [RightRigidCategory C] [MonoidalCategory C] in
/-- The places of a row forget its entries. -/
theorem places_listRow_eq : ∀ {l l' : List (C × Bool)}, l.length = l'.length →
    RibbonDiagramB.places (listRow l) = RibbonDiagramB.places (listRow l')
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: b :: l, _ :: b' :: l', h => by
    simp only [listRow, RibbonDiagramB.places,
      places_listRow_eq (l := b :: l) (l' := b' :: l') (by simpa using h)]

omit [RightRigidCategory C] in
/-- The points of a row lie at the second coordinates that its length gives. -/
theorem rowY_listRow {l : List (C × Bool)} {n : ℕ} (h : l.length = n)
    (j : Fin (RibbonDiagramB.ends (listRow l)).length) :
    rowY (listRow l) j = rowPos C n (j.cast (by rw [ends_listRow, h])) := by
  unfold rowPos RibbonDiagramB.rowY
  congr 2
  exact List.getElem_of_eq (places_listRow_eq (h.trans List.length_replicate.symm)) _

variable {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

/-- A leg does not turn from the straight part on. -/
theorem SpineFrame.deriv_leg_eq_zero_of_mem_Ico (F : SpineFrame M)
    (c : Fin M.graph.diagram.graph.coupons)
    (i : Fin (M.graph.diagram.graph.legs c true).length) {z : ℝ} (hz : z ∈ Ico (1 - F.δ) 2) :
    deriv (F.legFst c i) z = 0 ∧ deriv (F.legSnd c i) z = 0 := by
  have key : ∀ {f : ℝ → ℝ} {a : ℝ}, ContDiff ℝ ∞ f → (∀ w ∈ Icc (1 - F.δ) 2, f w = a) →
      deriv f z = 0 := by
    intro f a hf h
    exact ((uniqueDiffOn_Icc (by linarith [F.δ_pos])) z (Ico_subset_Icc_self hz)).eq_deriv _
      ((hf.differentiable (by simp)) z).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const z _ a).congr h (h z (Ico_subset_Icc_self hz)))
  exact ⟨key (F.leg_smooth c i).1 fun w hw => (F.leg_straight c i w hw).1,
    key (F.leg_smooth c i).2.1 fun w hw => (F.leg_straight c i w hw).2.1⟩

/-- The translations of space have the identity as differential. -/
private theorem fderiv_shift (a : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
  rw [e, fderiv_add_const, fderiv_fun_id]

/-- **The column round a vertex shows a diagram of a coupon.**  For the colours `col` of the
ribbons and a morphism `e` to the row of the legs there is a colour `f` of the coupon, so that
the column shows a diagram deformable to the drawing of the coupon `e`. -/
theorem exists_vertexDiagram (F : SpineFrame M) (c : Fin M.graph.diagram.graph.coupons)
    (hc : M.graph.diagram.graph.legs c false = [])
    (col : Fin M.graph.diagram.graph.ribbons → C)
    (e : RibbonDiagramB.obj .unit ⟶ RibbonDiagramB.obj (legRow M col c)) :
    ∃ (f : M.graph.diagram.graph.baseColour col c false ⟶
        M.graph.diagram.graph.baseColour col c true)
      (D' G' : Diagram (RibbonDiagramB.boundary .unit) (RibbonDiagramB.boundary (legRow M col c))),
      D'.IsDeformableTo G' ∧
      G'.figure = (RibbonDiagramB.coupon .unit (legRow M col c) e).figure ∧
      (diagramColumnFigure D').map (F.region (.inl c)) =
        ({z ∈ shape M.graph.diagram col | z.1 ∈ F.region (.inl c) '' columnSlab},
          {(unitSquare.domRestrict (M.graph.diagram.plaque c), Arrow.mk f)}) := by
  let Y := legRow M col c
  let entry : Fin M.graph.diagram.graph.ribbons × Bool → C × Bool := fun b =>
    (col b.1, M.graph.diagram.graph.upward b false)
  have hY : RibbonDiagramB.ends Y = (M.graph.diagram.graph.legs c true).map entry :=
    ends_listRow _
  have hn : (RibbonDiagramB.ends Y).length = (M.graph.diagram.graph.legs c true).length := by
    rw [hY, List.length_map]
  have hentry : ∀ j, rowEnd Y j = entry ((M.graph.diagram.graph.legs c true).get (j.cast hn)) :=
    fun j => (List.getElem_of_eq hY _).trans (List.getElem_map entry)
  have hrow : ∀ j, rowY Y j = rowPos C _ (j.cast hn) := fun j =>
    rowY_listRow (List.length_map entry) j
  have hz₁ : ∀ z ∈ Icc (2 / 3 : ℝ) 1, z ∈ Icc (2 / 3 : ℝ) 2 := fun z hz =>
    ⟨hz.1, by linarith [hz.2]⟩
  obtain ⟨D', G', hdef, hfig, hD'⟩ := exists_legDiagram Y e
    (a := fun j => F.legFst c (j.cast hn)) (b := fun j => F.legSnd c (j.cast hn))
    (σ := fun j => F.legSlope c (j.cast hn)) (fun j => (F.leg_smooth c _).1)
    (fun j => (F.leg_smooth c _).2.1) (fun j => (F.leg_smooth c _).2.2)
    (fun j => F.leg_attached c _) (fun j z hz => F.leg_mem c _ z (hz₁ z hz))
    (fun z hz i j hij => F.leg_order c z (hz₁ z hz) hij) F.δ_pos
    (fun j z hz => by
      obtain ⟨h₁, h₂, h₃⟩ := F.leg_straight c (j.cast hn) z ⟨hz.1, by linarith [hz.2]⟩
      exact ⟨h₁, h₂.trans (hrow j).symm, h₃⟩)
  have h₁ : M.graph.diagram.graph.baseColour col c false =
      tensorList (RibbonDiagramB.endObjs (FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool))) := by
    simp only [baseColour, hc, List.map_nil, RibbonDiagramB.endObjs]
  have h₂ : tensorList (RibbonDiagramB.endObjs Y) =
      M.graph.diagram.graph.baseColour col c true := by
    rw [RibbonDiagramB.endObjs_eq_map, hY, List.map_map, baseColour]
    refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
    simp only [Function.comp_apply, entry, legColour, Bool.not_true]
    cases M.graph.diagram.graph.upward b false <;> rfl
  refine ⟨eqToHom h₁ ≫ ((RibbonDiagramB.rowIso .unit).hom ≫ e ≫
    (RibbonDiagramB.rowIso Y).inv) ≫ eqToHom h₂, D', G', hdef, hfig, Prod.ext ?_ ?_⟩
  · show _ '' (diagramColumnFigure D').1 = _
    rw [F.vertex_shape col c]
    refine congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨(hw | hw) | hw, hslab⟩
      · obtain ⟨_, ⟨a, ha, -⟩, -⟩ := hw
        obtain ⟨j, -⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha
        exact j.elim0
      · rw [hD'] at hw
        obtain ⟨j, z, hz, x, hx, y, hy, k, rfl⟩ := hw
        refine ⟨j.cast hn, z, ⟨hz.1, by linarith [hz.2]⟩, x, hx, y, hy, k, ?_⟩
        rw [hentry]
      · obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ := hw
        obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha
        have ht₂ : t + 1 < 2 := hslab.2.2
        have hI : t + 1 ∈ Ioo (1 - F.δ) 2 := ⟨by linarith [ht.1, F.δ_pos], ht₂⟩
        obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c (j.cast hn) _ (Ioo_subset_Icc_self hI)
        obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero_of_mem_Ico c (j.cast hn) (Ioo_subset_Ico_self hI)
        refine ⟨j.cast hn, t + 1, ⟨by linarith [ht.1], ht₂⟩, x, hx, y, hy, k, ?_⟩
        simp [shift, fderiv_shift, e₁, e₂, e₃, d₁, d₂, hrow, hentry, entry]
    · rintro ⟨i, z, hz, x, hx, y, hy, k, rfl⟩
      obtain ⟨hm₁, hm₂⟩ := F.leg_mem c i z ⟨hz.1, hz.2.le⟩
      refine ⟨?_, ⟨Ioo_subset_Icc_self hm₁, Ioo_subset_Icc_self hm₂⟩, by
        linarith [hz.1], hz.2⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin _, j.cast hn = i := ⟨i.cast hn.symm, rfl⟩
      rcases le_or_gt z 1 with h | h
      · refine Or.inl (Or.inr ?_)
        rw [hD']
        refine ⟨j, z, ⟨hz.1, h⟩, x, hx, y, hy, k, ?_⟩
        rw [hentry]
      · refine Or.inr ⟨_, ⟨_, (RibbonDiagramB.mem_boundary_pts_iff _).2 ⟨j, rfl⟩, z - 1,
          ⟨by linarith, by linarith [hz.2]⟩, x, hx, y, hy, k, rfl⟩, ?_⟩
        have hI : z ∈ Ioo (1 - F.δ) 2 := ⟨by linarith [F.δ_pos], hz.2⟩
        obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c (j.cast hn) _ (Ioo_subset_Icc_self hI)
        obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero_of_mem_Ico c (j.cast hn) (Ioo_subset_Ico_self hI)
        simp [shift, fderiv_shift, e₁, e₂, e₃, d₁, d₂, hrow, hentry, entry]
  · show _ '' (diagramColumnFigure D').2 = _
    rw [show (diagramColumnFigure D').2 = D'.figure.2 from rfl, hD', image_singleton]
    refine congrArg _ (Prod.ext (funext fun q => F.plaque_eq c q q.2) ?_)
    exact (Assembly.arrow_mk_eqToHom h₁ h₂ _).symm

end SkeinStructure.GraphBasis

end
