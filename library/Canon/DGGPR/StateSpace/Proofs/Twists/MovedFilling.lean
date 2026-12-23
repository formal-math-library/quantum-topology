/-
The fillings with rows, moved by diffeomorphisms of the handlebody which fix the rows.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.RowFigure
import Canon.DGGPR.StateSpace.Proofs.Twists.Extension
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnsLeft
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Fillings with rows, moved

A diffeomorphism of the handlebody that fixes the points left of `3/2` carries a filling with a
row of marks to one with the same row.  If it extends a diffeomorphism of the surface, gluing the
mapping cylinder of the latter to the filling gives the moved one up to the weight, and if it is a
map of space near the graph, the figure of the moved filling is read in space.

## Main definitions

* `FieldTheoryResults.DGGPR.movedFilling`: the moved filling.

## Main results

* `FieldTheoryResults.DGGPR.figure_movedFilling_space`.
* `FieldTheoryResults.DGGPR.isDiffeomorphic_gluing_movedFilling`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo loopColours figureImage_map figureImage_congr
  mdifferentiableAt_ofSpace)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {g : ℕ} {s : Shrink} {row : List (C × Bool)} {X : Fin (g + 1) → C}
  {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

/-! ### Moved fillings -/

variable {ψ : HandlebodyDiffeo g}

/-- Near the top face the chart is left of `3/2`. -/
theorem moved_rowChart (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w) {q : ℝ × ℝ}
    (hq : q ∈ rowTopFace g s) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 6) :
    ψ (rowChart g s (q.1, q.2, rowTime g u)) = rowChart g s (q.1, q.2, rowTime g u) := by
  refine hfix _ ?_
  rw [(rowChart_rowTime g s hq hu).2, rowStrip, toSpace_outCollar_topPoint g hq.2]
  have : (rowFoot g s q).1 < 5 / 4 := hq.2.1.2
  show (rowFoot g s q).1 < 3 / 2
  linarith

variable (g s row X φ) in
/-- **The filling moved by a diffeomorphism which fixes the points left of `3/2`.** -/
def movedFilling (ψ : HandlebodyDiffeo g)
    (hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ)
    (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w) :
    DecoratedCobordism DecoratedSurface.empty (rowSurface g s row) :=
  ⟨Handlebody.bordism g,
    { rowCobordismGraph g s row X φ with
      chart := fun _ => ψ ∘ rowChart g s
      contMDiffOn_chart := fun _ => ψ.contMDiff.comp_contMDiffOn (contMDiffOn_rowChart g s)
      injOn_chart := fun _ _ hp _ hq h => injOn_rowChart g s hp hq (ψ.injective h)
      preservesAt_chart := fun _ p hp => (hψ _).comp (preservesAt_rowChart g s hp)
        (ψ.mdifferentiable (by simp) _)
        (((contMDiffOn_rowChart g s).contMDiffAt
          ((isOpen_rowNhd g s).mem_nhds hp)).mdifferentiableAt (by simp))
      bottom_end := fun _ ha => False.elim ha
      marks_bottom := fun _ hp => False.elim hp
      top_end := by
        rintro _ ⟨i, rfl⟩
        refine ⟨rowMark g s row i, mem_range_self i,
          ⟨_, (rowChart_rowTime g s (xinv_rowPlace_mem_rowTopFace g s _ i) (u := 1)
            ⟨one_pos, by norm_num⟩).1⟩, ?_⟩
        obtain ⟨h1, h2, f, k, U, δ, hU, ha, hδ, hk, hk', hlim, hp, hv, he⟩ :=
          isProductEnd_rowMark g s row i
        exact isProductEnd_of (f := rowStrip g s) (k := rowTime g) (U := rowTopFace g s) (δ := 1)
          rfl rfl (isOpen_rowTopFace g s) (xinv_rowPlace_mem_rowTopFace g s _ i) one_pos
          (continuous_rowTime g).continuousOn
          (fun u hu => ⟨(lt_trans (by norm_num) (rowTime_mem_Ioo g ⟨hu.1, by linarith [hu.2]⟩).1),
            (rowTime_mem_Ioo g ⟨hu.1, by linarith [hu.2]⟩).2⟩)
          (Tendsto.mono_left (by simpa [level, rowTime_zero] using (continuous_rowTime g).tendsto 0)
            nhdsWithin_le_nhds)
          (congrArg (topPoint g) (rowFoot_xinv_rowPlace g s _ i))
          (mfderiv_rowStrip g s (rowFoot_xinv_rowPlace g s row.length i) (rowSpot_mem s _ i))
          fun q hq u hu => ⟨(rowChart_rowTime g s hq ⟨hu.1, by linarith [hu.2]⟩).1,
            (moved_rowChart hfix hq ⟨hu.1, by linarith [hu.2]⟩).trans
              (rowChart_rowTime g s hq ⟨hu.1, by linarith [hu.2]⟩).2⟩
      marks_top := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, mem_range_self i,
          ⟨_, (rowChart_rowTime g s (xinv_rowPlace_mem_rowTopFace g s _ i) (u := 1)
            ⟨one_pos, by norm_num⟩).1⟩, isProductEnd_of (f := rowStrip g s) (k := rowTime g)
          (U := rowTopFace g s) (δ := 1) rfl rfl (isOpen_rowTopFace g s)
          (xinv_rowPlace_mem_rowTopFace g s _ i) one_pos (continuous_rowTime g).continuousOn
          (fun u hu => ⟨(lt_trans (by norm_num) (rowTime_mem_Ioo g ⟨hu.1, by linarith [hu.2]⟩).1),
            (rowTime_mem_Ioo g ⟨hu.1, by linarith [hu.2]⟩).2⟩)
          (Tendsto.mono_left (by simpa [level, rowTime_zero] using (continuous_rowTime g).tendsto 0)
            nhdsWithin_le_nhds)
          (congrArg (topPoint g) (rowFoot_xinv_rowPlace g s _ i))
          (mfderiv_rowStrip g s (rowFoot_xinv_rowPlace g s row.length i) (rowSpot_mem s _ i))
          fun q hq u hu => ⟨(rowChart_rowTime g s hq ⟨hu.1, by linarith [hu.2]⟩).1,
            (moved_rowChart hfix hq ⟨hu.1, by linarith [hu.2]⟩).trans
              (rowChart_rowTime g s hq ⟨hu.1, by linarith [hu.2]⟩).2⟩⟩ }, 0⟩

variable {hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ}
  {hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w}

/-- A moved filling is admissible when the filling is. -/
theorem isAdmissible_movedFilling (h : (rowFilling g s row X φ).IsAdmissible) :
    (movedFilling g s row X φ ψ hψ hfix).IsAdmissible := fun x hx => by
  obtain ⟨h0, r, t, ht, hmem, hr⟩ := h (ψ.symm x)
    (Set.disjoint_left.2 fun _ _ ⟨y, _⟩ => (IsEmpty.false y).elim)
  refine ⟨h0, r, t, ht, ?_, hr⟩
  have := Handlebody.connectedSpace g
  exact (PreconnectedSpace.connectedComponent_eq_univ (X := (Handlebody.bordism g).carrier) x).ge
    (mem_univ _)

/-- The figure of a moved filling is the image of the figure of the filling. -/
theorem figure_movedFilling :
    (movedFilling g s row X φ ψ hψ hfix).graph.figure = BordismFigure.map (C := C)
      (X := (rowFilling g s row X φ).toBordismB.carrier)
      (Y := (movedFilling g s row X φ ψ hψ hfix).toBordismB.carrier) ψ
      (rowFilling g s row X φ).graph.figure := by
  show (⨆ _ : (rowNhd g s).Nonempty,
      Figure.image (𝓡∂ (2 + 1)) (ψ ∘ rowChart g s) (rowCubeFigure g row X φ)) =
    BordismFigure.map ψ (⨆ _ : (rowNhd g s).Nonempty,
      Figure.image (𝓡∂ (2 + 1)) (rowChart g s) (rowCubeFigure g row X φ))
  rw [ciSup_pos (rowNhd_nonempty row X φ), ciSup_pos (rowNhd_nonempty row X φ)]
  exact (DGGPR.Spanning.map_figureImage (rowChart g s) ψ _ (fun z hz =>
    ((contMDiffOn_rowChart g s).contMDiffAt ((isOpen_rowNhd g s).mem_nhds
      ((mem_rowNhd_of_mem_rowCubeFigure s).1 z hz))).mdifferentiableAt
        (by simp)) fun z _ => ψ.mdifferentiable (by simp) _).symm

/-- **The figure of a moved filling**, in space, when the diffeomorphism is a map of space near
the graph. -/
theorem figure_movedFilling_space {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h₁ : ∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1, DifferentiableAt ℝ T z.1 ∧
      T z.1 ∈ Handlebody.openSolid g ∧
        (ψ ∘ Handlebody.ofSpace g) =ᶠ[𝓝 z.1] (Handlebody.ofSpace g ∘ T))
    (h₂ : ∀ w ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).2, ∀ q,
      ψ (Handlebody.ofSpace g (w.1 q)) = Handlebody.ofSpace g (T (w.1 q))) :
    (movedFilling g s row X φ ψ hψ hfix).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
        (((rowCubeFigure g row X φ).map (rowMap g s)).map T) := by
  have e : Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
      (((rowCubeFigure g row X φ).map (rowMap g s)).map T) =
      Figure.image (𝓡∂ (2 + 1)) (ψ ∘ Handlebody.ofSpace g)
        ((rowCubeFigure g row X φ).map (rowMap g s)) :=
    (figureImage_map fun z hz => ⟨(h₁ z hz).1, mdifferentiableAt_ofSpace (h₁ z hz).2.1⟩).trans
      (figureImage_congr (fun z hz => (h₁ z hz).2.2.symm) fun w hw =>
        funext fun q => (h₂ w hw q).symm)
  rw [figure_movedFilling, figure_rowFilling_space, e]
  exact DGGPR.Spanning.map_figureImage (Handlebody.ofSpace g) ψ _
    (fun z ⟨z₀, hz₀, e⟩ => e ▸ mdifferentiableAt_ofSpace
      ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₀ hz₀).2)
    fun z _ => ψ.mdifferentiable (by simp) _

/-! ### Gluing the mapping cylinder -/

theorem topPoint_mem_leftPart {w : ℝ × ℝ} (hw : w ∈ topRegion) (h1 : w.1 < 1) :
    topPoint g w ∈ leftPart g := by
  show (Handlebody.toSpace g ((Handlebody.bordism g).outCollar
    (Manifold.halfLineMk 0, topPoint g w))).1 < 1
  rw [toSpace_outCollar_topPoint g hw]
  exact h1

theorem rowSpot_fst_lt_one (n : ℕ) (i : Fin n) : (rowSpot s n i).1 < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_rowPlace_lt n i)
  obtain ⟨h3, h4⟩ := abs_le.1 s.abs_shift_le
  have := s.scale_pos
  show s.scale * _ + s.shift < 1
  nlinarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A diffeomorphism which is the identity left of `1` fixes the marks. -/
theorem map_rowSurface_marks {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (Handlebody.surface g).carrier} (hleft : ∀ y ∈ leftPart g, f y = y) :
    MarkedPoint.map (C := C) f '' (rowSurface g s row).marks = (rowSurface g s row).marks := by
  refine (image_congr fun p hp => ?_).trans (image_id' _)
  obtain ⟨i, rfl⟩ := hp
  have hm := topPoint_mem_leftPart (g := g) (rowSpot_mem s row.length i)
    (rowSpot_fst_lt_one row.length i)
  have e : (f : (Handlebody.surface g).carrier → (Handlebody.surface g).carrier) =ᶠ[
      𝓝 (rowMark g s row i).pt] id :=
    eventually_of_mem (isOpen_leftPart.mem_nhds hm) fun y hy => hleft y hy
  refine MarkedPoint.ext_of e.eq_of_nhds rfl ?_ rfl
  show mfderiv (𝓡 2) (𝓡 2) f (rowMark g s row i).pt (rowMark g s row i).vec = _
  rw [e.mfderiv_eq, mfderiv_id]
  rfl

/-- **Gluing the mapping cylinder moves the filling.** -/
theorem isDiffeomorphic_gluing_movedFilling
    {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier}
    (hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f)
    (hbd : ∀ y, ψ ((Handlebody.bordism g).outEnd y) = (Handlebody.bordism g).outEnd (f y))
    {A : DecoratedCobordism (rowSurface g s row) (rowSurface g s row)} (hA : A.IsMappingCylinder f)
    {W : DecoratedCobordism DecoratedSurface.empty (rowSurface g s row)}
    (hW : (rowFilling g s row X φ).IsGluing A W) :
    ({ W with weight := 0 } : DecoratedCobordism DecoratedSurface.empty
      (rowSurface g s row)).IsDiffeomorphic (movedFilling g s row X φ ψ hψ hfix) := by
  obtain ⟨hleft, ε, hε, hcol⟩ := exists_collar_left hbd hfix
  set D := Handlebody.handleDiagram g row (loopColours g X) φ
  set Kc := D.support ∩ {p | p.2.2 ≤ rowTime g 6}
  obtain ⟨h6, h6'⟩ := rowTime_mem_Ioo g (u := 6) ⟨by norm_num, le_rfl⟩
  have hopen : Kc ⊆ D.support ∩ openCube := fun p hp => by
    refine ⟨hp.1, ?_⟩
    rcases Handlebody.handleDiagram_support g hp.1 with ⟨hy, ht, q, hq, hout, -⟩ | ⟨i, t, ht, rfl⟩
    · rcases hp.1 with h | h
      · obtain ⟨r, u, hu, rfl⟩ := mem_iUnion.1 h
        exact D.strand_mem_openCube r u hu fun e he => by
          obtain ⟨i, hi⟩ := (Handlebody.isFree_handleGraph_iff g (row := row)
            (loops := loopColours g X) _).1 he
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hi
          intro hu1
          subst hu1
          simp [D, Handlebody.handleDiagram, Handlebody.handleStrand, Handlebody.rowStrand,
            level] at ht
          linarith
      · obtain ⟨c, q', hq', rfl⟩ := mem_iUnion.1 h
        exact D.plaque_mem_openCube c q' hq'
    · exact ⟨⟨Handlebody.rowPlace_mem_cube g _ i, by norm_num, by norm_num⟩,
        by linarith [ht.1], lt_of_le_of_lt hp.2 h6'⟩
  have hsub : Kc ⊆ rowNhd g s := hopen.trans support_subset_rowNhd
  have hK : IsClosed (ψ ∘ rowChart g s '' Kc) :=
    ((D.isCompact_support.inter_right (isClosed_le (by fun_prop) continuous_const))
      |>.image_of_continuousOn (ψ.continuous.comp_continuousOn
        ((contMDiffOn_rowChart g s).continuousOn.mono hsub))).isClosed
  refine isDiffeomorphic_gluing_of_boundary (N := movedFilling g s row X φ ψ hψ hfix) hf
    (map_rowSurface_marks hleft) hA hW ψ hψ hbd (B := leftPart g) hε hcol hK ?_ ?_ ?_
    figure_movedFilling.symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy⟩
    have h2 : rowChart g s p = (Handlebody.bordism g).outEnd (f.symm y) :=
      ψ.injective (hy.symm.trans ((congrArg (Handlebody.bordism g).outEnd
        (f.apply_symm_apply y).symm).trans (hbd _).symm))
    have h1 : Handlebody.toSpace g (rowChart g s p) ∈ Handlebody.openSolid g := by
      rw [toSpace_rowChart g s (hsub hp)]
      exact (hsub hp).2
    rw [h2] at h1
    change _ < Canon.HandlebodyProfile.rounded _ (Skein.ofCoords3
      (Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (_, _)))) at h1
    rw [Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar] at h1
    have h0 : Canon.Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    simp only [Prod.swap_prod_mk, h0, Canon.DoubleModel.collarLevel_zero] at h1
    exact lt_irrefl _ h1
  · intro z hz
    rw [figure_rowFilling] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hsupp := D.fst_mem_support_of_mem_figure hz₀.1
    have hcube := hz₀.2
    show ψ (rowChart g s z₀.1) ∈ _
    rcases le_or_gt z₀.1.2.2 (rowTime g 6) with ht | ht
    · exact Or.inl ⟨z₀.1, ⟨hsupp, ht⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := exists_rowTime_eq g ⟨ht, hcube.2.2⟩
    rcases Handlebody.handleDiagram_support g hsupp with hd | ⟨i, t, -, hp⟩
    · linarith [hd.2.1]
    have hq := xinv_rowPlace_mem_rowTopFace g s row.length i
    have e' : z₀.1 = (Handlebody.xinv g (Handlebody.rowPlace row.length i), 1 / 2, rowTime g u) :=
      by rw [hp] at e ⊢; rw [e]
    refine Or.inr ⟨(Manifold.halfLineMk u, rowStrip g s (Handlebody.xinv g
      (Handlebody.rowPlace row.length i), 1 / 2)), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [isOpen_leftPart.interior_eq, rowStrip, rowFoot_xinv_rowPlace]
      exact topPoint_mem_leftPart (rowSpot_mem s _ i) (rowSpot_fst_lt_one _ i)
    · rw [e', moved_rowChart hfix hq ⟨hu.1, hu.2.le⟩]
      exact (rowChart_rowTime g s hq ⟨hu.1, hu.2.le⟩).2.symm
  · intro w hw q
    rw [figure_rowFilling] at hw
    obtain ⟨w₀, hw₀, -, ρ, hρ, -⟩ := hw
    obtain ⟨c, rfl⟩ := hw₀
    refine ⟨D.plaque c (ρ q), ⟨Or.inr (mem_iUnion.2 ⟨c, _, (ρ q).2, rfl⟩), ?_⟩,
      congrArg ψ (hρ q).symm⟩
    show (Handlebody.handleSquare g _).2.2 ≤ _
    simp only [Handlebody.handleSquare]
    linarith [(ρ q).2.2.2]

end FieldTheoryResults.DGGPR

end
