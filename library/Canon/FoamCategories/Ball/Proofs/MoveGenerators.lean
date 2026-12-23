/-
Columns that differ by a move in their discs have generators.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds

/-!
# Generators of the columns of moves

A pair of cuts with adapted drawings that differ in the disc as the two sides of a move has a
generator of degree zero: the move is redrawn with a map, and the new drawings are adapted again.

## Main definitions

* `FloerLinks.LocalMaps.HasMovePowers`: maps of moves have the power of degree zero.
* `FloerLinks.LocalMaps.HasStepShape`: some adapted drawings differ as the sides of a move.

## Main results

* `FloerLinks.LocalMaps.exists_reidemeisterMap_of_hasStepShape`: adapted drawings with the map
  of the move.
* `FloerLinks.LocalMaps.hasColumnGenerator_of_hasStepShape`: such a column has a generator.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The maps of Reidemeister moves have the power of the root value that degree zero fixes. -/
def HasMovePowers (N : ℕ) : Prop :=
  ∀ {D D' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {f : GradedChainMap N D D' 0},
    IsReidemeisterMap U f → IsPowerNormal 0 f

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- The disc of a pair of cuts has a radius that is not zero. -/
theorem radius_ne_zero_of_cut (K : T.ColumnCut c r a b X.drawing Y.drawing) : r ≠ 0 :=
  (K.isPiece.proper.hole_radius_pos (i := K.discHole) (c := c) (r := r)
    K.region_hole_disc).ne'

/-- A point off the open disc comes from off the interior of the disc of a chart onto it. -/
theorem notMem_interior_symm {L : Canon.Link} {A : Drawn L} {o : ℝ × ℝ} {ρ : ℝ} (hr : r ≠ 0)
    (h : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r) {P : ℝ × ℝ}
    (hP : P ∉ Canon.openRoundDisc c r) :
    A.chart.symm P ∉ interior (Canon.roundDisc o ρ) := fun hint => hP <| by
  have := mem_image_of_mem A.chart hint
  rw [A.chart.image_interior, h, Homeomorph.apply_symm_apply] at this
  exact sub_neg.1 ((MorseFlat.mem_interior_iff_discFun hr).1 this)

/-- The circles outside are not over the open disc. -/
theorem circle_notMem_disc (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (q : Fin K.code.numFreeCircles) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K.circle q) :
    planeProj x ∉ Canon.openRoundDisc c r := by
  obtain ⟨i, hi, hall⟩ := K.isPiece.range_circle.subset (mem_range_self q)
  rw [hi] at hx
  obtain ⟨s, rfl⟩ := hx
  exact fun hlt => (hall s).2 (mem_iUnion.2 ⟨K.discHole, by
    rw [K.region_hole_disc]; exact le_of_lt (α := ℝ) hlt⟩)

/-- Some adapted drawings of the cuts differ in the disc as the two sides of a move, with clean
rim. -/
def HasStepShape (K : T.ColumnCut c r a b X.drawing Y.drawing) : Prop :=
  ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
    SectionsAdapted K a b A B o ρ m ∧
    MovePlacement.IsCleanRim A.diagram (Canon.roundDisc o ρ) ∧
    MovePlacement.IsStepShape A.diagram B.diagram (Canon.roundDisc o ρ) m

/-- A column that differs by a move in its disc has adapted drawings with the map of a move
between them, whatever number of crossings outside they are read with. -/
theorem exists_reidemeisterMap_of_hasStepShape {N : ℕ} (hM : MovePlacement.HasMoveMaps N)
    {K : T.ColumnCut c r a b X.drawing Y.drawing} (h : HasStepShape K) :
    ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ)
      (f : GradedChainMap N A.diagram B.diagram 0),
      IsReidemeisterMap (Canon.roundDisc o ρ) f ∧
      ∀ m, AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m →
        SectionsAdapted K a b A B o ρ m := by
  obtain ⟨A, B, o, ρ, m, hAB, hclean, hshape⟩ := h
  obtain ⟨E, E', ρ', g, g', hρ', ⟨haE, haE'⟩, ⟨hrE, hrE'⟩, hdraw, hdraw', heq, himg, f, hf⟩ :=
    hM A.diagram B.diagram o ρ m hAB.radius_pos hAB.agree A.apart B.apart hclean hAB.rim hAB.rim'
      hshape
  obtain ⟨m', hT⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hf
  obtain ⟨-, -, -, hu, hu', -⟩ := hT.1
  let A' : Drawn X.link := ⟨E, hu, haE, g.trans A.chart, hdraw _ _ A.draws⟩
  let B' : Drawn Y.link := ⟨E', hu', haE', g'.trans B.chart, hdraw' _ _ B.draws⟩
  -- on the outside the second redrawing is the first
  change g '' Canon.roundDisc o ρ' = Canon.roundDisc o ρ at himg
  change EqOn g g' (interior (Canon.roundDisc o ρ'))ᶜ at heq
  have hcompl : g '' (interior (Canon.roundDisc o ρ'))ᶜ = (interior (Canon.roundDisc o ρ))ᶜ := by
    rw [g.image_compl, g.image_interior]
    exact congrArg (fun U => (interior U)ᶜ) himg
  have hcompl' : g' '' (interior (Canon.roundDisc o ρ'))ᶜ = (interior (Canon.roundDisc o ρ))ᶜ :=
    heq.image_eq.symm.trans hcompl
  have himg' : g' '' Canon.roundDisc o ρ' = Canon.roundDisc o ρ := by
    have h₁ : g' '' interior (Canon.roundDisc o ρ') = interior (Canon.roundDisc o ρ) := by
      rw [← compl_inj_iff, ← g'.image_compl, hcompl']
    have h₂ : g' '' frontier (Canon.roundDisc o ρ') = frontier (Canon.roundDisc o ρ) := by
      rw [← (heq.mono fun x hx => hx.2).image_eq, g.image_frontier]
      exact congrArg frontier himg
    have hcl : ∀ σ, closure (Canon.roundDisc o σ) = Canon.roundDisc o σ := fun σ =>
      (FoamCat.isCompact_roundDisc o σ).isClosed.closure_eq
    rw [← hcl ρ', closure_eq_interior_union_frontier, image_union, h₁, h₂,
      ← closure_eq_interior_union_frontier, hcl]
  have hout : ∀ x, x ∉ interior (Canon.roundDisc o ρ) → g' (g.symm x) = x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hcompl.symm.subset hx
    rw [g.symm_apply_apply, ← heq hy]
  have hr := radius_ne_zero_of_cut K
  refine ⟨A', B', o, ρ', f, hf, fun m'' hA =>
    ⟨hρ', hA, hrE, hrE', ?_, ?_, fun i => ?_, fun i => ?_⟩⟩
  · rw [show ⇑A'.chart = A.chart ∘ g from rfl, image_comp, ← hAB.chart_disc, himg]
  · rw [show ⇑B'.chart = B.chart ∘ g' from rfl, image_comp, ← hAB.chart_disc', himg']
  · change B.chart (g' (g.symm (A.chart.symm _))) = _
    rw [hout _ (notMem_interior_symm hr hAB.chart_disc ?_)]
    · exact hAB.end_eq i
    · rw [K.holeAt_start]
      exact K.hole_notMem i.1 i.2
  · refine Eq.trans ?_ (hAB.circle_eq i)
    simp only [image_image]
    refine image_congr fun x hx => congrArg B.chart (hout _ ?_)
    refine notMem_interior_symm hr hAB.chart_disc ?_
    rw [ColumnMotion.spaceAt_start]
    exact circle_notMem_disc K i hx

/-- **A column that differs by a move in its disc has a generator.** -/
theorem hasColumnGenerator_of_hasStepShape {N : ℕ} (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) {K : T.ColumnCut c r a b X.drawing Y.drawing} (h : HasStepShape K) :
    HasColumnGenerator N K 0 := by
  obtain ⟨A, B, o, ρ, f, hf, hAB⟩ := exists_reidemeisterMap_of_hasStepShape hM h
  obtain ⟨m, hT⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hf
  obtain ⟨F, hF, hFp, -⟩ := exists_recast (show (0 : ℤ) = (1 - (N : ℤ)) * 0 by ring) rfl hT (hp hf)
  exact ⟨A, B, o, ρ, m, hAB m hT.1, F, hF, hFp⟩

end FloerLinks.LocalMaps

end
