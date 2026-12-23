/-
The surgered cylinder with a coupon, glued from the two halves.
-/
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Glue
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Halves
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Marks
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Reach
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Sides
import Canon.DGGPR.Proofs.Spanning.Compression.SurgeryTradeData

/-!
# The coupon on the upper half

The column lies above the middle level.  So the surgered cylinder with a coupon in the column is
glued from the lower half and from the upper half with that coupon, and the trade of the band is
one of a glued cobordism.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.exists_compressionTrade`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupons of an expression lie in the column. -/
theorem mem_column_of_coupon {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (columnFigure E).2) (q : unitSquare) :
    w.1 q ∈ column := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  have hw' : w ∈ F.figure.2 := by rw [hF]; exact hw
  obtain ⟨c, rfl⟩ := hw'
  obtain ⟨h1, h2⟩ := F.plaque_mem_openCube c q.1 q.2
  exact ⟨⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩,
    ⟨le_trans (by norm_num) h2.1.le, h2.2.le.trans (by norm_num)⟩⟩

namespace BandSurgery.LevelCut

variable {S : DecoratedSurface C} {B : BandSurgery S}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
  (K : LevelCut B c)

/-- The chart of the column in the half above. -/
def upperChart (p : ℝ × ℝ × ℝ) : K.upper.carrier :=
  K.upperInv (B.columnChart p)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure above the level, moved into the half above and back. -/
theorem map_upperInv_map_upperMap (F : BordismFigure C B.manifold.carrier) :
    ((K.above F).map K.upperInv).map K.upperMap = K.above F := by
  have h : ∀ z ∈ (K.above F).1, K.upperMap ∘ K.upperInv =ᶠ[𝓝 z.1] id := fun z hz => by
    filter_upwards [K.isClosed_range_lowerMap.isOpen_compl.mem_nhds hz.2] with y hy using
      K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap hy)
  rw [BordismFigure.map_map_of_mem K.upperInv K.upperMap (K.above F)
    (fun z hz => (K.contMDiffAt_upperInv hz.2).mdifferentiableAt (by simp))
    (fun z _ => K.contMDiff_upperMap.mdifferentiableAt (by simp))]
  refine Prod.ext
    ((image_congr fun z hz => BordismFigure.map_point_eq_self z (h z hz)).trans (image_id' _))
    (Eq.trans ?_ (image_id (K.above F).2))
  exact image_congr fun w hw => Prod.ext
    (funext fun q => K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap (hw.2 q))) rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure in the half above is the inverse image of the one it shows above the level. -/
theorem eq_map_upperInv {T : BordismFigure C K.upper.carrier}
    {F : BordismFigure C B.manifold.carrier} (h : T.map K.upperMap = K.above F) :
    T = (K.above F).map K.upperInv := by
  rw [← h, BordismFigure.map_map_of_mem _ _ _
    (fun z _ => K.contMDiff_upperMap.mdifferentiableAt (by simp)) (fun z hz => ?_),
    show K.upperInv ∘ K.upperMap = id from funext K.upperInv_upperMap, BordismFigure.map_id_eq]
  exact (K.contMDiffAt_upperInv (h.le.1 (mem_image_of_mem _ hz)).2).mdifferentiableAt (by simp)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem contMDiffOn_upperChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ K.upperChart columnRegion := fun p hp =>
  (K.contMDiffAt_upperInv (K.columnChart_notMem_range_lowerMap hp)).comp_contMDiffWithinAt p
    (B.contMDiffOn_columnChart p hp)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem upperMap_upperChart {p : ℝ × ℝ × ℝ} (hp : p ∈ columnRegion) :
    K.upperMap (K.upperChart p) = B.columnChart p :=
  K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap (K.columnChart_notMem_range_lowerMap hp))

/-- Above the level a figure with an expression in the column keeps the expression. -/
theorem above_sup_column {X Y : FreeMonoidalCategory (C × Bool)}
    (rest : BordismFigure C B.manifold.carrier) (E : RibbonDiagramB C X Y) :
    K.above (rest ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart (columnFigure E)) =
      K.above rest ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart (columnFigure E) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨hz | hz, h⟩
    exacts [Or.inl ⟨hz, h⟩, Or.inr hz]
  · rintro (hz | hz)
    · exact ⟨Or.inl hz.1, hz.2⟩
    · refine ⟨Or.inr hz, ?_⟩
      obtain ⟨p, hp, rfl⟩ := hz
      exact K.columnChart_notMem_range_lowerMap
        (column_subset_columnRegion (columnSlab_subset_column hp.2))
  · rintro ⟨hw | hw, h⟩
    exacts [Or.inl ⟨hw, h⟩, Or.inr hw]
  · rintro (hw | hw)
    · exact ⟨Or.inl hw.1, hw.2⟩
    · refine ⟨Or.inr hw, fun q => ?_⟩
      obtain ⟨w₀, hw₀, -, hsame⟩ := hw
      obtain ⟨q', e⟩ : w.1 q ∈ range (B.columnChart ∘ w₀.1) :=
        hsame.range_eq ▸ mem_range_self q
      rw [← e]
      exact K.columnChart_notMem_range_lowerMap
        (column_subset_columnRegion (mem_column_of_coupon E hw₀ q'))

/-- The figure above the level, in the half above. -/
theorem map_upperInv_sup_column {X Y : FreeMonoidalCategory (C × Bool)}
    (rest : BordismFigure C B.manifold.carrier) (E : RibbonDiagramB C X Y) :
    (K.above (rest ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart (columnFigure E))).map K.upperInv =
      (K.above rest).map K.upperInv ⊔
        Figure.image (𝓡∂ (2 + 1)) K.upperChart (columnFigure E) := by
  have hc : ∀ z ∈ (columnFigure E).1, z.1 ∈ columnRegion := fun z hz =>
    column_subset_columnRegion (columnSlab_subset_column hz.2)
  rw [K.above_sup_column, map_sup_image]
  · rfl
  · exact fun z hz => (B.contMDiffOn_columnChart.contMDiffAt
      (isOpen_columnRegion.mem_nhds (hc z hz))).mdifferentiableAt (by simp)
  · exact fun z hz => (K.contMDiffAt_upperInv
      (K.columnChart_notMem_range_lowerMap (hc z hz))).mdifferentiableAt (by simp)

/-- The half above with the start graph shows the two strands in the column. -/
theorem isCubeFamilyIn_upper {hc : c.band = B.band} {G : C}
    {T : CobordismGraph (S := K.middle hc G) (S' := S) K.upper} (n : ℤ)
    (hT : T.figure.map K.upperMap = K.above (B.verticals ⊔ Spanning.coreFigure B.upTube G)) :
    IsCubeFamilyIn (fun _ : Unit => (⟨K.upper, T, n⟩ : DecoratedCobordism (K.middle hc G) S))
      (fun _ => RibbonDiagramB.id (B.startRow G)) K.upper K.upperChart columnRegion
      ((K.above (B.restFigure G)).map K.upperInv) n := by
  refine ⟨isOpen_columnRegion, column_subset_columnRegion, K.contMDiffOn_upperChart,
    fun p hp q hq e => B.injOn_columnChart hp hq ?_, fun p hp => ?_, ?_, ?_, fun _ =>
    ⟨Diffeomorph.refl _ _ _, ⟨fun x => K.upper.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl, ?_⟩⟩
  · rw [← K.upperMap_upperChart hp, ← K.upperMap_upperChart hq, e]
  · exact (K.preservesAt_upperInv (K.columnChart_notMem_range_lowerMap hp)).comp
      (B.preservesAt_columnChart hp)
      ((K.contMDiffAt_upperInv (K.columnChart_notMem_range_lowerMap hp)).mdifferentiableAt
        (by simp))
      ((B.contMDiffOn_columnChart.contMDiffAt
        (isOpen_columnRegion.mem_nhds hp)).mdifferentiableAt (by simp))
  · rintro _ ⟨z, ⟨hz, hzu⟩, rfl⟩ ⟨p, hp, e⟩
    refine hz.2 ⟨p, hp, ?_⟩
    rw [← K.upperMap_upperChart (column_subset_columnRegion (columnSlab_subset_column hp)), e]
    exact K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap hzu)
  · rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
    exact hw.elim
  · refine (BordismFigure.map_id_eq _).trans ((K.eq_map_upperInv hT).trans ?_)
    rw [B.verticals_sup_core_eq, K.map_upperInv_sup_column]

/-- **The trade of a band on a glued cobordism.**  The surgered cylinder with a coupon in the
column is glued from admissible halves through the middle decorated surface, and it is traded for
the identity of the cylinder. -/
theorem exists_compressionTrade (hc : c.band = B.band) (G : C)
    (f : RibbonDiagramB.obj (B.startRow G) ⟶ RibbonDiagramB.obj (B.startRow G)) :
    ∃ (lower : DecoratedCobordism S (K.middle hc G))
      (upper : DecoratedCobordism (K.middle hc G) S) (V W : DecoratedCobordism S S)
      (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
      (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
      (ψ : V.toBordismB.carrier → W.toBordismB.carrier) (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier)
      (U : Set (ℝ × ℝ × ℝ)) (graph rest : BordismFigure C V.toBordismB.carrier),
      lower.IsAdmissible ∧ upper.IsAdmissible ∧ lower.IsGluing upper V ∧ W.IsAdmissible ∧
      W.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧
      IsSurgeryTrade (B.startRow G) f G V W τ σ ψ χ U graph rest ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0) := by
  obtain ⟨T₁, T₂, h₁, h₂⟩ := K.exists_halves hc G
  -- the coupon in the surgered cylinder and in the half above
  obtain ⟨T₀, hT₀⟩ := B.exists_isCubeFamilyIn_start G 0
  obtain ⟨X, hX⟩ := exists_couponMember_of_row _ _ f _ _ _ _ _ _ hT₀
  obtain ⟨φ, hφ, -, hXf⟩ := hX.member ()
  obtain ⟨Y, hY⟩ := exists_couponMember_of_row _ _ f _ _ _ _ _ _
    (K.isCubeFamilyIn_upper 0 h₂)
  obtain ⟨θ, hθ, -, hYf⟩ := hY.member ()
  have hT : (X.graph.map φ hφ).figure = B.restFigure G ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart
      (columnFigure (RibbonDiagramB.coupon (B.startRow G) (B.startRow G) f)) :=
    (X.graph.figure_map φ hφ).trans hXf
  have hT₂ : (Y.graph.map θ hθ).figure = (K.above (X.graph.map φ hφ).figure).map K.upperInv := by
    rw [CobordismGraph.figure_map, hYf, hT, K.map_upperInv_sup_column]
    rfl
  have hcol : ∀ {E : RibbonDiagramB C (B.startRow G) (B.startRow G)},
      ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) B.columnChart (columnFigure E)).1,
        z.1 ∉ range K.lowerMap := by
    rintro E _ ⟨p, hp, rfl⟩
    exact K.columnChart_notMem_range_lowerMap
      (column_subset_columnRegion (columnSlab_subset_column hp.2))
  have hsame : {z ∈ (X.graph.map φ hφ).figure.1 | z.1 ∈ range K.lowerMap} =
      {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∈ range K.lowerMap} := by
    rw [hT, B.verticals_sup_core_eq]
    exact Set.ext fun z => ⟨fun hz => ⟨Or.inl (hz.1.resolve_right fun h => hcol z h hz.2), hz.2⟩,
      fun hz => ⟨Or.inl (hz.1.resolve_right fun h => hcol z h hz.2), hz.2⟩⟩
  have hcoup : ∀ w ∈ (X.graph.map φ hφ).figure.2, ∀ q, w.1 q ∉ range K.lowerMap := by
    intro w hw q
    rw [hT] at hw
    rcases hw with hw | ⟨w₀, hw₀, -, he⟩
    · exact hw.elim
    obtain ⟨q', e⟩ : w.1 q ∈ range (B.columnChart ∘ w₀.1) := he.range_eq ▸ mem_range_self q
    rw [← e]
    exact K.columnChart_notMem_range_lowerMap
      (column_subset_columnRegion (mem_column_of_coupon _ hw₀ q'))
  obtain ⟨n₂, hg⟩ := K.exists_isGluing hc (T₂ := Y.graph.map θ hθ) (T := X.graph.map φ hφ) h₁
    (by rw [hT₂, K.map_upperInv_map_upperMap]) hsame hcoup 0
  obtain ⟨W, σ, ψ, hW, hcyl, htr⟩ := B.exists_isSurgeryTrade G f (X.graph.map φ hφ) 0 hT
  exact ⟨_, _, _, W, _, σ, ψ, _, _, _, _, K.isAdmissible_lower hc G T₁ 0,
    K.isAdmissible_upper hc G (Y.graph.map θ hθ) n₂, hg, hW, hcyl, htr,
    fun t ht => B.columnLines_core ht⟩

end BandSurgery.LevelCut

end DGGPR.Spanning

end
