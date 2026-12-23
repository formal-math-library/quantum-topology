/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.LocalTheory
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Arcs
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Ball
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Near
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Reading
import Canon.Homfly.GraphBasis.Proofs.Spanning.TubeEnds
import Canon.Lemmas.FurtherTheory.HandlebodySpine.Connected

/-!
# The loops of the handlebody span

Every vector of a graph in the standard handlebody is a combination of the vectors of the
colourings of the loops: squeeze the graph to the loops, make it one strand in every window and
read what is left over the sector as one coupon.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.exists_loopGraph_of_straight`: straight windows.
* `ShortProofs.SurgeryHQFT.span_loopVectors_eq_top`: the loops span.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT SkeinStructure.GraphBasis DefectTQFT

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects at the ends of the row of the loops are their colours. -/
theorem endObjs_loopRow {g : ℕ} (a : Fin g → C) :
    RibbonDiagramB.endObjs (loopRow a) = List.ofFn a := by
  rw [RibbonDiagramB.endObjs_eq_map, loopRow, RibbonDiagramB.ends_listRow, List.map_ofFn]
  rfl

variable [BraidedCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Straight windows**: the value of a figure near the loops that is straight in every window
is that of a colouring of the loops. -/
theorem IsLocalFunction.exists_loopGraph_of_straight {N : Type*} [AddCommGroup N] [Module k N]
    {g : ℕ} {v : DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C) → N}
    (hv : IsLocalFunction k θ v) (hg : 0 < g) (p₀ : (Model.surface g).carrier)
    {a : Fin g → C} {G : Figure C} (hG : IsShown (loopModel g) G)
    (hGN : PointsIn G (loopNear g))
    (hwin : ∀ i : Fin g, IsStraightOver (windowColumn g i) midHeights (some (a i)) G) :
    ∃ (γ : GraphColours (modelLoops hg p₀) C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (loopSurface g : DecoratedSurface C)) (Model.bordism g)),
      T.figure = γ.figure ∧ figureValue v (loopModel g) G = v ⟨Model.bordism g, T, 0⟩ := by
  obtain ⟨τ, hτ⟩ := exists_isPortMap hg (rowPort_spec a).1 (rowPort_spec a).2
  obtain ⟨U, hK⟩ := exists_isChartInto_sectorColumn (C := C) hg hτ
  obtain ⟨hU, hcol, hsm, hinj, hmaps, hdet⟩ := id hK
  have hsplit := eq_outsidePart_sup G (K := fun _ : Unit => sectorColumn g τ)
    (fun _ p hp => (hK.bijective_fderiv (hcol hp)).2)
    fun _ w hw => Or.inl fun q => coupon_mem_sector hg hτ hGN hwin hw q
  rw [iSup_unique] at hsplit
  rw [hsplit] at hG ⊢
  obtain ⟨L, hL, e, he⟩ := hv.exists_ballMap (isStraightBall_sector hg hτ hGN hwin) hU hcol
    hsm hinj hmaps hdet
    (rest := outsidePart G fun _ : Unit => sectorColumn g τ) (fun _ hz => hz.2 ())
    (fun _ hw => hw.2 ()) hG
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn_coupon (loopRow a) (loopRow a) e
  obtain ⟨h₁, h₂⟩ := hL F (RibbonDiagramB.coupon (loopRow a) (loopRow a) e) ⟨F, .refl _, hF⟩
  rw [RibbonDiagramB.eval_coupon] at h₂
  rw [he, ← h₂]
  rw [diagramColumnFigure_eq_columnFigure hF] at h₁ ⊢
  obtain ⟨hfst, hsnd⟩ := outside_sup_coupon hg hτ hGN hwin e
  exact hv.exists_loopGraph hg p₀ a
    (eqToHom (congrArg RibbonGraphB.tensorList (endObjs_loopRow a)).symm ≫
      ((RibbonDiagramB.rowIso (loopRow a)).hom ≫ e ≫ (RibbonDiagramB.rowIso (loopRow a)).inv) ≫
        eqToHom (congrArg RibbonGraphB.tensorList (endObjs_loopRow a)))
    (isSameCoupon_loopSquare hτ) hfst
    (by rw [hsnd, RibbonGraphB.arrow_mk_eqToHom_comp]) h₁

variable {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **Every graph in the handlebody is a combination of loops.** -/
theorem IsLocalTheory.fillingVector_mem_span_loops {ι : Type*} {Vc : ι → C}
    (hdom : TensorCat.Dominates k Vc) (hT : IsLocalTheory θ obj map μ u)
    (hS : HasDiagramSubstitution θ map u) {g : ℕ} (hg : 0 < g) (p₀ : (Model.surface g).carrier)
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (loopSurface g : DecoratedSurface C)) (Model.bordism g)) (n : ℤ) :
    fillingVector map u
        (⟨Model.bordism g, T, n⟩ : DecoratedCobordism DecoratedSurface.empty (loopSurface g)) ∈
      Submodule.span k {v | ∃ (γ : GraphColours (modelLoops hg p₀) C)
        (T' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := (loopSurface g : DecoratedSurface C)) (Model.bordism g)),
        T'.figure = γ.figure ∧ v = fillingVector map u
          (⟨Model.bordism g, T', 0⟩ :
            DecoratedCobordism DecoratedSurface.empty (loopSurface g))} := by
  have hv := hT.isLocalFunction hS (loopSurface g : DecoratedSurface C)
  obtain ⟨G, hG, hGN, c, hc⟩ :=
    ShortProofs.SurgeryHQFT.IsLocalTheory.exists_shown_near_loops hT hS hg T n isOpen_loopNear
      toCube_loopSupport_subset
  refine hc.symm ▸ Submodule.smul_mem _ c ?_
  choose U hU using fun i : Fin g => exists_isChartInto_windowColumn (C := C) i.2
  refine Submodule.span_le.2 ?_ (mem_closure_straight_tubes
    (fun h hg => hv.figureValue_map h hg) (Submodule.gi k _).gc.closureOperator
    (fun X _ _ _ hK hrest hsh => hv.fusion hdom X hK hrest hsh) (e := fun _ => none)
    (K := fun i : Fin g => windowColumn g i) (x := fun _ => none)
    (by simpa only [overSquare_tubeHeights_none] using hU)
    (fun i j h => by
      simpa only [overSquare_tubeHeights_none] using disjoint_windowColumn fun e => h (Fin.ext e))
    isOpen_loopNear loopNear_subset_drawingSpace
    (s := 1 / 4) (by norm_num) (by norm_num)
    (by simpa only [overSquare_tubeHeights_none] using fun i p hp =>
      windowColumn_mem_loopNear_iff i.2 hp) (by simp) hG hGN (by simp))
  rintro _ ⟨G', hG', hGN', -, hwin, rfl⟩
  choose a ha hwin using fun i => hwin i rfl
  obtain ⟨γ, T', hfig, h⟩ := hv.exists_loopGraph_of_straight hg p₀ (a := a) hG' hGN'
    fun i => tubeWindow_none ▸ hwin i
  exact Submodule.subset_span ⟨γ, T', hfig, h⟩

end SkeinStructure.GraphBasis

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The coloured loops span the space of the standard surface** in every theory of a modular
category. -/
theorem span_loopVectors_eq_top (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {g : ℕ} (hg : 0 < g)
    (p₀ : (Model.surface g).carrier) : Submodule.span k (loopVectors Z hg p₀) = ⊤ := by
  have : ConnectedSpace (loopSurface g : DecoratedSurface C).surface.carrier :=
    inferInstanceAs (ConnectedSpace (Model.surface g).carrier)
  have : ConnectedSpace (Model.bordism g).carrier :=
    IsSpine.connectedSpace (M := (loopModel g : DecoratedCobordism
      DecoratedSurface.empty (loopSurface g : DecoratedSurface C)))
      (IsSpine.intro (fun _ => rfl)
        (fun c => (List.length_map _).trans_le (length_vertexEnds_le g 0 c))
        (exists_homeomorph_support_compl g 0 Fin.elim0))
  refine eq_top_iff.2 ((span_manifoldVectors_eq_top hθ hD Z (loopSurface g)
    (Model.bordism g)).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨T, n, rfl⟩
  exact (isLocalTheory hθ hD Z).fillingVector_mem_span_loops (dominates_out hθ)
    (hasDiagramSubstitution hθ hD Z) hg p₀ T n

end ShortProofs.SurgeryHQFT

end
