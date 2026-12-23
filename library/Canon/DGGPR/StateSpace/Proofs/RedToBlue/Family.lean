import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.RedCycles
import Canon.Lemmas.RibbonDiagram.UprightFigure

/-!
# Cube families of bichrome cobordisms

A member of a cube family is bichrome when another one is and its own expression is blue.

## Main results

* `DGGPR.Spanning.exists_mem_figure_of_row`: colours stay in their components.
* `DGGPR.isBichrome_read_of_isCubeFamilyIn`: the members of a cube family are bichrome when one is
  and the expressions of the others are blue.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (mapFigure)
open DefectTQFT.RT

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {ι : Type w} {W : ι → DecoratedCobordism S S'}

section Row

variable {a b : C × Bool}
  {E : ι → RibbonDiagramB C (.tensor (.of a) (.of b)) (.tensor (.of a) (.of b))}
  {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {rest : BordismFigure C B.carrier} {n : ℤ}

/-- **The colours of a row of two strands stay in their component** when another expression takes
the place of the strands. -/
theorem exists_mem_figure_of_row (h : IsCubeFamilyIn W E B χ U rest n) {o : ι}
    (ho : E o = RibbonDiagramB.id _) (o' : ι)
    {z : Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E o))).1) :
    ∃ z' ∈ (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E o'))).1,
      z'.2.2.2 = z.2.2.2 ∧ z'.1 ∈ connectedComponent z.1 := by
  rcases hz with hz | ⟨w, hw, rfl⟩
  · exact ⟨z, .inl hz, rfl, mem_connectedComponent⟩
  obtain ⟨w', hw', hlow, hcol⟩ : ∃ w' ∈ (columnFigure (E o)).1, w'.1.2.2 < 0 ∧
      w'.2.2.2 = w.2.2.2 := by
    rw [ho, columnFigure_id_pair] at hw ⊢
    have hm2 : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    rcases hw with ⟨t, -, x', hx', y', hy', c', rfl⟩ | ⟨t, -, x', hx', y', hy', c', rfl⟩
    · exact ⟨_, Or.inl ⟨-1 / 2, hm2, x', hx', y', hy', c', rfl⟩, by norm_num, rfl⟩
    · exact ⟨_, Or.inr ⟨-1 / 2, hm2, x', hx', y', hy', c', rfl⟩, by norm_num, rfl⟩
  refine ⟨pushPoint χ w', .inr ⟨w', mem_columnFigure_of_lt (E o') (ho ▸ hw') hlow, rfl⟩, hcol, ?_⟩
  exact (isPreconnected_columnSlab.image χ (h.contMDiffOn.continuousOn.mono
    (columnSlab_subset_column.trans h.column_subset))).subset_connectedComponent
      (mem_image_of_mem χ hw.2) (mem_image_of_mem χ hw'.2)

end Row

variable {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
  {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {rest : BordismFigure C B.carrier} {n : ℤ}

/-- The coupons of an expression are in the slab of the column. -/
theorem mem_columnSlab_of_mem_snd (E : RibbonDiagramB C X Y)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (columnFigure E).2) (q : unitSquare) :
    w.1 q ∈ columnSlab :=
  have h := RibbonDiagramB.mem_openCube_of_mem_figure_snd E hw q
  ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- **A colour outside the column**: its part does not see the expression. -/
theorem IsCubeFamilyIn.colourPart_sup (h : IsCubeFamilyIn W E B χ U rest n) {o : ι} {c : C}
    (hc : ∀ z ∈ (columnFigure (E o)).1, z.2.2.2 ≠ c) :
    BordismFigure.colourPart (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E o))) c =
      BordismFigure.colourPart rest c := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨z, hz | ⟨w, hw, rfl⟩, hcol, hp⟩
    · refine ⟨z, hz, hcol, hp.imp_right ?_⟩
      rintro ⟨w, hw | ⟨u, hu, -, hs⟩, hzw, hpw⟩
      · exact ⟨w, hw, hzw, hpw⟩
      · obtain ⟨q, hq⟩ := hs.range_eq.subset hzw
        exact (h.rest_ribbons z hz ⟨_, mem_columnSlab_of_mem_snd (E o) hu q, hq⟩).elim
    · exact (hc w hw hcol).elim
  · rintro p ⟨z, hz, hcol, hp⟩
    exact ⟨z, .inl hz, hcol, hp.imp_right fun ⟨w, hw, h⟩ => ⟨w, .inl hw, h⟩⟩

end DGGPR.Spanning

namespace DGGPR

open Spanning

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {K : Type u} {S S' : DecoratedSurface C} {ι : Type w}
  {X Y : FreeMonoidalCategory ((Discrete K ⥤ C) × Bool)}
  {U : ι → DecoratedCobordism (S.labelled K) (S'.labelled K)}
  {E : ι → RibbonDiagramB (Discrete K ⥤ C) X Y} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {N : Set (ℝ × ℝ × ℝ)}
  {rest : BordismFigure (Discrete K ⥤ C) B.carrier} {n : ℤ}

/-- The figure of a cobordism with several labels, read at given ones. -/
theorem DecoratedCobordism.figure_read (V : DecoratedCobordism (S.labelled K) (S'.labelled K))
    (s : C → K) : (V.read s).graph.figure = mapFigure (relabel s) V.graph.figure :=
  Recolour.figure_graph (isStrictOnObjects_relabel s) V.graph (hA := S.marks_blue_eq_image s)
    (hB := S'.marks_blue_eq_image s)

/-- The same after a move to another bordism. -/
theorem figure_map_read (V : DecoratedCobordism (S.labelled K) (S'.labelled K)) (s : C → K)
    (φ : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier)
    (hφ : CGP.IsBordismEquiv V.toBordismB B φ) :
    (CobordismGraph.map (V.read s).graph φ hφ).figure =
      mapFigure (relabel s) (V.graph.figure.map φ) :=
  (CobordismGraph.figure_map (V.read s).graph φ hφ).trans
    ((congrArg (BordismFigure.map φ) (V.figure_read s)).trans
      (Recolour.mapFigure_map (relabel s) φ V.graph.figure).symm)

/-- **A member of a cube family is bichrome** at labels at which another one is, when its expression
is blue there. -/
theorem isBichrome_read_of_isCubeFamilyIn (h : IsCubeFamilyIn U E B χ N rest n) {s : C → K}
    {a b : ι} (h₀ : IsBichrome i ((U a).read s).graph.diagram)
    (h₁ : ∀ z ∈ (columnFigure (E b)).1, ∃ V, (relabel s).obj z.2.2.2 = blue V)
    (h₂ : ∀ w ∈ (E b).figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨s X⟩) = f) :
    IsBichrome i ((U b).read s).graph.diagram := by
  obtain ⟨φ, hφ, -, ha⟩ := h.member a
  obtain ⟨ψ, hψ, -, hb⟩ := h.member b
  have hfa := (figure_map_read (U a) s φ hφ).trans (congrArg _ ha)
  have hfb := (figure_map_read (U b) s ψ hψ).trans (congrArg _ hb)
  refine IsBichrome.of_figure (i := i) (G₀ := CobordismGraph.map ((U a).read s).graph φ hφ)
    (G₁ := CobordismGraph.map ((U b).read s).graph ψ hψ) h₀ ?_ ?_ (fun z hz => ?_) fun w hw => ?_
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨p.colour, rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨p.colour, rfl⟩
  · obtain ⟨z, hz' | ⟨z, hz', rfl⟩, rfl⟩ := (congrArg Prod.fst hfb).subset hz
    · exact IsBichrome.colour_figure (i := i)
        (G := CobordismGraph.map ((U a).read s).graph φ hφ) h₀
        ((congrArg Prod.fst hfa).superset ⟨z, .inl hz', rfl⟩)
    · exact .inr (h₁ z hz')
  · obtain ⟨w, hw' | ⟨u, hu, e, hs⟩, rfl⟩ := (congrArg Prod.snd hfb).subset hw
    · refine .inr ⟨(congrArg Prod.snd hfa).superset ⟨w, .inl hw', rfl⟩, fun z hz => ⟨fun h' => ?_,
        fun h' => ?_⟩⟩
      · obtain ⟨z, hz' | ⟨z, hz', rfl⟩, rfl⟩ := (congrArg Prod.fst hfb).subset h'
        · exact (congrArg Prod.fst hfa).superset ⟨z, .inl hz', rfl⟩
        · obtain ⟨q, hq⟩ := hz
          exact (h.rest_coupons w hw' q ⟨_, columnSlab_subset_column hz'.2, hq.symm⟩).elim
      · obtain ⟨z, hz' | ⟨z, hz', rfl⟩, rfl⟩ := (congrArg Prod.fst hfa).subset h'
        · exact (congrArg Prod.fst hfb).superset ⟨z, .inl hz', rfl⟩
        · obtain ⟨q, hq⟩ := hz
          exact (h.rest_coupons w hw' q ⟨_, columnSlab_subset_column hz'.2, hq.symm⟩).elim
    · refine .inl ⟨fun z hz hzw => ?_, ?_⟩
      · obtain ⟨z, hz' | ⟨z, hz', rfl⟩, rfl⟩ := (congrArg Prod.fst hfb).subset hz
        · obtain ⟨q, hq⟩ := hs.range_eq.subset hzw
          exact (h.rest_ribbons z hz' ⟨_, mem_columnSlab_of_mem_snd (E b) hu q, hq⟩).elim
        · exact h₁ z hz'
      · obtain ⟨f, hf⟩ := h₂ u hu
        exact ⟨f, fun X => (congrArg (fun g : Arrow (Discrete K ⥤ C) => Arrow.mk
          (g.hom.app ⟨s X.as⟩)) e).trans (hf X.as)⟩

end DGGPR

end
