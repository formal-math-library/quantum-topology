/-
Members of a cube family from one of them: a row of two strands.
-/
import Canon.DGGPR.Proofs.Local.ColumnPair
import Canon.DGGPR.Proofs.Local.ExtendedChart
import Canon.DGGPR.Proofs.Local.RowInsertion
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Members of a cube family from a row of two strands

A cobordism that shows two straight strands in the column of a chart is a member of a family in
this chart with every expression with the ends of the strands in place of them.

## Main results

* `DGGPR.Spanning.exists_isCubeFamilyIn_of_row`.
* `DGGPR.Spanning.exists_couponMember_of_row`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Below the cube an expression shows the straight ribbons of its source. -/
theorem mem_columnFigure_of_lt {X : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X X)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (columnFigure (RibbonDiagramB.id X)).1) (h : z.1.2.2 < 0) :
    z ∈ (columnFigure E).1 := by
  obtain ⟨(hz | hz) | hz, hs⟩ := hz
  · exact ⟨Or.inl (Or.inl hz), hs⟩
  · obtain ⟨a, -, t, ht, x, -, y, -, w, rfl⟩ := hz
    exact absurd ht.1 (not_le.2 h)
  · obtain ⟨_, ⟨a, -, t, ht, x, -, y, -, w, rfl⟩, rfl⟩ := hz
    simp [shift] at h
    linarith [ht.1]

theorem isPreconnected_columnSlab : _root_.IsPreconnected columnSlab := by
  have e : columnSlab = (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.1.2, q.2) : ℝ × ℝ × ℝ)) ''
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Ioo (-1 : ℝ) 2) := by
    ext p
    exact ⟨fun h => ⟨((p.1, p.2.1), p.2.2), ⟨⟨h.1.1, h.1.2⟩, h.2⟩, rfl⟩, by
      rintro ⟨q, hq, rfl⟩; exact ⟨⟨hq.1.1, hq.1.2⟩, hq.2⟩⟩
  rw [e]
  exact ((isPreconnected_Icc.prod isPreconnected_Icc).prod isPreconnected_Ioo).image _
    (by fun_prop)

variable {S S' : DecoratedSurface C}

/-- **Members of a cube family from two strands.** -/
theorem exists_isCubeFamilyIn_of_row {W₀ : DecoratedCobordism S S'} {a b : C × Bool}
    {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}
    {rest : BordismFigure C B.carrier} {n : ℤ}
    (h : IsCubeFamilyIn (fun _ : Unit => W₀) (fun _ => RibbonDiagramB.id
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)))
      B χ U rest n)
    {ι : Type w}
    (E : ι → RibbonDiagramB C
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))) :
    ∃ W : ι → DecoratedCobordism S S',
      IsCubeFamilyIn (fun o : Option ι => o.elim W₀ W) (fun o => o.elim (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))) E)
        B χ U rest n ∧ ∀ i, W₀.IsAdmissible → (W i).IsAdmissible := by
  obtain ⟨ψ, hψ, -, hm⟩ := h.member ()
  obtain ⟨T, hne, P, η, s, hTfig, hη, hη', hs, hs', hP, hPi, hdet, hPc, hagree, hsupp⟩ :=
    exists_rowMove (W₀.graph.map ψ hψ) h.isOpen h.column_subset h.contMDiffOn h.injOn h.preservesAt
      h.rest_ribbons h.rest_coupons ((W₀.graph.figure_map ψ hψ).trans hm)
  have hTid : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)))) :=
    hTfig.trans ((W₀.graph.figure_map ψ hψ).trans hm)
  set V : Set (ℝ × ℝ × ℝ) := Ioo (1 / 2 - η) (1 / 2 + η) ×ˢ
    Ioo (1 / 4 - 2 * s) (3 / 4 + 2 * s) ×ˢ Ioo (1 / 2 - η) (1 / 2 + η) with hVdef
  set L : Set (ℝ × ℝ × ℝ) := Icc (1 / 2 - η) (1 / 2 + η) ×ˢ
    Icc (1 / 4 + s) (3 / 4 - s) ×ˢ Icc (1 / 2 - η) (1 / 2 + η) with hLdef
  have hVS : closure V ⊆ columnSlab := fun p hp => by
    rw [hVdef, closure_prod_eq, closure_prod_eq, closure_Ioo (by linarith),
      closure_Ioo (by linarith)] at hp
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hp
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hLV : L ⊆ closure V := by
    rw [hVdef, closure_prod_eq, closure_prod_eq, closure_Ioo (by linarith),
      closure_Ioo (by linarith)]
    exact prod_mono subset_rfl (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl)
  have hslabU : columnSlab ⊆ U := columnSlab_subset_column.trans h.column_subset
  have hVo : IsOpen V := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hVne : V.Nonempty :=
    ⟨(1 / 2, 1 / 2, 1 / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  -- the graph keeps away from what the chart shows between the two strands
  have hgraph : ∀ x ∈ T.diagram.support ∩ openCube, T.chart hne x ∉ χ '' L := by
    intro x hx
    have hmem : T.chart hne x ∈ ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) :=
      mem_iUnion.2 ⟨hne, mem_image_of_mem _ hx⟩
    rw [T.iUnion_chart_image_support_eq, hTid] at hmem
    rintro ⟨p, hp, e⟩
    have hpS := hVS (hLV hp)
    rcases hmem with ⟨z, hz | ⟨w, hw, rfl⟩, hzx⟩ | hmem
    · exact h.rest_ribbons z hz ⟨p, hpS, e.trans hzx.symm⟩
    · have hw' : w ∈ (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.tensor
          (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)))).1 := hw
      have hpw : p = w.1 := h.injOn (hslabU hpS) (hslabU hw'.2) (e.trans hzx.symm)
      rw [columnFigure_id_pair] at hw'
      obtain ⟨-, ⟨hy, hy'⟩, -⟩ := hp
      rcases hw' with ⟨t, -, x', -, y', -, c', rfl⟩ | ⟨t, -, x', -, y', -, c', rfl⟩ <;>
        · rw [hpw] at hy hy'
          change _ ≤ (_ : ℝ) at hy hy'
          linarith
    · obtain ⟨w, hw | hw, q, hq⟩ := mem_iUnion₂.1 hmem
      · exact h.rest_coupons w hw q ⟨p, columnSlab_subset_column hpS, e.trans hq.symm⟩
      · obtain ⟨w₀, hw₀, -⟩ := hw
        rw [columnFigure_id_pair] at hw₀
        exact hw₀.elim
  obtain ⟨T₁, hT₁, hne₁, -, hchart⟩ := T.exists_extendedChart hne h.isOpen h.contMDiffOn h.injOn
    h.preservesAt hVo hVne (subset_closure.trans (hVS.trans hslabU))
    (hLV.trans (hVS.trans hslabU)) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hP hPi
    hdet ((image_mono hLV).trans hPc) hagree hsupp hgraph
  choose G H hH hG using fun i => exists_rowInsertion h (l := 1 / 4) (by norm_num) (by norm_num)
    (fun c hc => by
      have e : c.1.2 = 1 / 4 ∨ c.1.2 = 3 / 4 := by
        rcases hc with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          norm_num [Boundary.movePt, Block.lHalf, Block.rHalf, Block.rect, Block.app]
      rcases e with e | e <;> rw [e] <;> exact ⟨by norm_num, by norm_num⟩)
    T₁ (hT₁.trans hTid) (V := V) (P := P)
    ⟨hP, hVo, fun y hy => ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith, by linarith⟩,
      subset_closure.trans hVS, hPi, hdet,
      fun v hv => ⟨(hchart hne₁ v hv).1, hPc (mem_image_of_mem P (subset_closure hv))⟩,
      fun h' v hv => (hchart h' v hv).2⟩ hne₁ (E i)
  have hfig : ∀ i, ((G i).map (H i).symm (hH i).symm).figure =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)) := fun i => by
    rw [CobordismGraph.figure_map, hG i, BordismFigure.map_map_of_mem _ _ _
      (fun _ _ => (H i).mdifferentiable (by simp) _)
      (fun _ _ => (H i).symm.mdifferentiable (by simp) _),
      show ⇑(H i).symm ∘ ⇑(H i) = id from funext (H i).symm_apply_apply, BordismFigure.map_id_eq]
  refine ⟨fun i => ⟨B, (G i).map (H i).symm (hH i).symm, n⟩,
    ⟨h.isOpen, h.column_subset, h.contMDiffOn, h.injOn, h.preservesAt, h.rest_ribbons,
      h.rest_coupons, ?_⟩, fun i hA => ?_⟩
  · rintro (_ | i)
    · exact h.member ()
    · exact ⟨Diffeomorph.refl _ _ _, ⟨fun x => B.orientation.preservesAt_id x,
        ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl,
        (BordismFigure.map_id_eq _).trans (hfig i)⟩
  · rw [DecoratedCobordism.isAdmissible_iff] at hA ⊢
    intro x hx
    have hcc : ∀ y ∈ connectedComponent (ψ.symm x), ψ y ∈ connectedComponent x := fun y hy => by
      have := ψ.continuous.mapsTo_connectedComponent (ψ.symm x) hy
      rwa [ψ.apply_symm_apply] at this
    obtain ⟨z, hz, hc, hP'⟩ := hA (ψ.symm x) (Set.disjoint_left.2 fun y hy => by
      rintro ⟨u, rfl⟩
      exact Set.disjoint_left.1 hx (hcc _ hy) ⟨u, (hψ.apply_inEnd u).symm⟩)
    show ∃ z ∈ ((G i).map (H i).symm (hH i).symm).figure.1, _
    rw [hfig i]
    rcases hm.le.1 (mem_image_of_mem _ hz) with hz' | ⟨w, hw, hwz⟩
    · exact ⟨_, Or.inl hz', hcc _ hc, hP'⟩
    have hwc : w.2.2.2 = z.2.2.2 := congrArg (fun q : Σ y : B.carrier,
      TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C => q.2.2.2) hwz
    have hwx : χ w.1 ∈ connectedComponent x := by
      rw [show χ w.1 = ψ z.1 from congrArg Sigma.fst hwz]
      exact hcc _ hc
    -- the same line below the cube
    obtain ⟨w', hw', hlow, hcol⟩ : ∃ w' ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a)
          (FreeMonoidalCategory.of b)))).1, w'.1.2.2 < 0 ∧ w'.2.2.2 = w.2.2.2 := by
      rw [columnFigure_id_pair] at hw ⊢
      have hm2 : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      rcases hw with ⟨t, -, x', hx', y', hy', c', rfl⟩ | ⟨t, -, x', hx', y', hy', c', rfl⟩
      · exact ⟨_, Or.inl ⟨-1 / 2, hm2, x', hx', y', hy', c', rfl⟩, by norm_num, rfl⟩
      · exact ⟨_, Or.inr ⟨-1 / 2, hm2, x', hx', y', hy', c', rfl⟩, by norm_num, rfl⟩
    have hw₁ := mem_columnFigure_of_lt (E i) hw' hlow
    refine ⟨pushPoint χ w', Or.inr ⟨w', hw₁, rfl⟩, ?_, ?_⟩
    · rw [connectedComponent_eq hwx]
      exact (isPreconnected_columnSlab.image χ
        (h.contMDiffOn.continuousOn.mono hslabU)).subset_connectedComponent
          (mem_image_of_mem χ hw.2) (mem_image_of_mem χ hw'.2)
    · show Projective w'.2.2.2
      rw [hcol, hwc]
      exact hP'

/-- **A coupon in place of two strands.** -/
theorem exists_couponMember_of_row (a b : C × Bool)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a)
        (FreeMonoidalCategory.of b)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a)
        (FreeMonoidalCategory.of b)))
    (W₀ : DecoratedCobordism S S') (B : BordismB S.surface S'.surface)
    (χ : ℝ × ℝ × ℝ → B.carrier) (U : Set (ℝ × ℝ × ℝ)) (rest : BordismFigure C B.carrier) (n : ℤ)
    (h : IsCubeFamilyIn (fun _ : Unit => W₀) (fun _ => RibbonDiagramB.id
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)))
      B χ U rest n) :
    ∃ W₁ : DecoratedCobordism S S', IsCubeFamilyIn (fun _ : Unit => W₁)
      (fun _ => RibbonDiagramB.coupon
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)) f)
      B χ U rest n := by
  obtain ⟨W, hW, -⟩ := exists_isCubeFamilyIn_of_row h fun _ : Unit => RibbonDiagramB.coupon
    (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))
    (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)) f
  exact ⟨W (), hW.isOpen, hW.column_subset, hW.contMDiffOn, hW.injOn, hW.preservesAt,
    hW.rest_ribbons, hW.rest_coupons, fun _ => hW.member (some ())⟩

end DGGPR.Spanning

end
