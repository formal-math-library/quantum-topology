/-
Twins redrawn for a column apart and carried over it.
-/
import Canon.FoamCategories.Ball.Proofs.ApartPassing
import Canon.FoamCategories.Ball.Proofs.ApartMarks
import Canon.FoamCategories.Ball.Proofs.GluedDrawings
import Canon.Lemmas.FloerLinks.Adapted.Proofs.FittedOutside
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps

/-!
# Twins over a column apart

The outside of twins is drawn anew so that the disc of a column apart is a round disc too, the
insides kept.  A motion of the column that keeps the disc of the twins carries the first drawing to
the last time; the second keeps the new outside and takes its inside by the motion of the other
surface, the chart being corrected along the rim, where the two motions agree on the link.  The
crossings in the second disc are then numbered last in one order for both.

## Main definitions

* `FloerLinks.LocalMaps.IsSided`: segments and crossings are on one side of a rim each.

## Main results

* `FloerLinks.LocalMaps.hasApartTwinDrawings`: **the drawings exist.**
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open scoped Manifold ContDiff
open FloerLinks.Adapted
open FloerLinks.MoveStep (crossingEnds)
open FloerLinks.MorseFlat (discFun mem_interior_iff_discFun mem_frontier_iff_discFun)

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {D E : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m : ℕ}

/-- Each segment is on one side of the rim of a set and the hull of each crossing too. -/
def IsSided (D : DrawnDiagram) (W : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ segmentSet D, p ∈ W ×ˢ W ∨ segment ℝ p.1 p.2 ∩ interior W = ∅) ∧
    ∀ q ∈ range (crossingEnds D), endSet q ⊆ W ∨ convexHull ℝ (endSet q) ∩ interior W = ∅

/-- A fitting diagram is sided. -/
theorem isSided_of_fits (h : FitsDisc D W m) : IsSided D W := by
  constructor
  · rintro _ ⟨e, rfl⟩
    exact h.2.1 e
  · rintro _ ⟨x, rfl⟩
    rcases lt_or_ge (x : ℕ) m with hx | hx
    exacts [.inr (h.2.2.1 x hx), .inl (corners_subset_of_fits h hx)]

/-- A renumbered diagram is sided alike. -/
theorem IsSided.renumber (h : IsSided D W) (σ : Equiv.Perm (Fin D.numCrossings)) :
    IsSided (renumber D σ) W :=
  ⟨h.1, fun q hq => h.2 q (range_crossingEnds_renumber σ ▸ hq)⟩

/-- A diagram that agrees outside a disc with one sided for a disc apart is sided for it. -/
theorem IsSided.of_agree (h : IsSided D W) (hag : AgreeOutside D E U m) (hUW : Disjoint U W) :
    IsSided E W := by
  obtain ⟨hU, -, -, -, -, -, hE, -, -⟩ := id hag
  have key : ∀ S : Set (ℝ × ℝ), S ⊆ U → convexHull ℝ S ∩ interior W = ∅ := fun S hS =>
    eq_empty_iff_forall_notMem.2 fun z hz =>
      disjoint_left.1 hUW (convexHull_min hS hU.convex hz.1) (interior_subset hz.2)
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · by_cases hpU : p ∈ U ×ˢ U
    · refine .inr ?_
      rw [← convexHull_pair]
      exact key _ (insert_subset hpU.1 (singleton_subset_iff.2 hpU.2))
    · exact h.1 p ((segmentSet_iff_of_agree hag hpU).2 hp)
  · by_cases hqU : (q.1, q.2.1) ∈ U ×ˢ U
    · obtain ⟨x, rfl⟩ := hq
      exact .inr (key _ (corners_subset_of_fits hE ((inDisc_over_iff hU hE x).1 hqU)))
    · exact h.2 q ((crossings_iff_of_agree hag hqU).2 hq)

/-- A renumbered diagram runs along alike. -/
theorem runsAlong_renumber {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Fin D.numEdges → Prop} {h : ℝ × ℝ → ℝ × ℝ} {R : Set (ℝ × ℝ)}
    {co : Fin D.numEdges → Fin n} {uo : Fin D.numEdges → ℝ → ℝ}
    (hrun : RunsAlong D S L h R co uo) (σ : Equiv.Perm (Fin D.numCrossings)) :
    RunsAlong (renumber D σ) S L h R co uo :=
  ⟨hrun.1, hrun.2.1, hrun.2.2.1, fun x => hrun.2.2.2 (σ.symm x)⟩

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- A point on a link is a point of it read with period one. -/
theorem exists_curve_eq (L : Canon.Link) (i : Fin L.numComponents) (θ : ℝ) :
    Knot.Link.ofPeriodOne L (Equiv.refl _) i θ = L.curve i ((2 * Real.pi)⁻¹ * θ) ∧
      Knot.Link.ofPeriodOne L (Equiv.refl _) i θ ∈ L.image :=
  ⟨rfl, mem_iUnion.2 ⟨i, _, rfl⟩⟩

/-- **Inner charts corrected along the rim.**  Two charts that agree at the rim points of a drawn
link agree on the whole rim after a homeomorphism that rests on the segments inside. -/
theorem exists_correctedInside {L : Canon.Link} (A : Drawn L) (hρ : 0 < ρ) (hr : 0 < r)
    {h H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (himg : h '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (himg' : H '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hagree : ∀ w, discFun o ρ w = 0 → ∀ p ∈ L.image, planeProj p = A.chart w → h w = H w) :
    ∃ K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn (K.trans h) H (frontier (FoamCat.roundDisc o ρ)) ∧
      K '' FoamCat.roundDisc o ρ = FoamCat.roundDisc o ρ ∧
      ∀ e, InDisc A.diagram (FoamCat.roundDisc o ρ) e →
        ∀ v ∈ Icc (0 : ℝ) 1, K (lineMap (A.diagram.tail e) (A.diagram.head e) v) =
          lineMap (A.diagram.tail e) (A.diagram.head e) v := by
  obtain ⟨-, -, comp, u, hu, -⟩ := A.draws
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound
    (κ := {e // InDisc A.diagram (FoamCat.roundDisc o ρ) e}) hρ (fun e => A.diagram.tail e.1)
    (fun e => A.diagram.head e.1) (fun e => A.diagram.tail_ne_head e.1) fun e v hv =>
      ((mem_interior_iff_discFun hρ.ne').1 ((strictConvex_roundDisc o ρ).openSegment_subset
        e.2.1 e.2.2 (A.diagram.tail_ne_head e.1)
        (openSegment_eq_image_lineMap ℝ (A.diagram.tail e.1) (A.diagram.head e.1) ▸
          mem_image_of_mem _ hv))).ne
  let X := {w | discFun o ρ w = 0 ∧ w ∈ range A.diagram.tail ∪ range A.diagram.head}
  have : Finite X := (((finite_range A.diagram.tail).union (finite_range _)).subset
    fun w hw => hw.2).to_subtype
  choose θ hθ using fun w : X => exists_angle hρ w.2.1
  have hθ' : ∀ w : X, h (circlePlanePoint o ρ (θ w)) = H (circlePlanePoint o ρ (θ w)) := fun w => by
    rw [hθ w]
    rcases w.2.2 with ⟨e, he⟩ | ⟨e, he⟩
    · refine hagree _ w.2.1 _ (exists_curve_eq L (comp e) (u e 0)).2 ?_
      rw [(hu e).2.2 0 (left_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_zero, he]
    · refine hagree _ w.2.1 _ (exists_curve_eq L (comp e) (u e 1)).2 ?_
      rw [(hu e).2.2 1 (right_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_one, he]
  obtain ⟨K, -, hKH, hKS, hKU⟩ := exists_chartCorrection hh hH hρ hr himg himg' θ hθ'
    (S := ⋃ e : {e // InDisc A.diagram (FoamCat.roundDisc o ρ) e},
      segment ℝ (A.diagram.tail e.1) (A.diagram.head e.1)) hε fun z hz => by
      obtain ⟨e, he⟩ := mem_iUnion.1 hz
      rcases hbound e z he with h' | ⟨w, hw, h0, h'⟩
      · exact .inl h'
      · have hwX : w ∈ X := ⟨h0, hw.imp (fun h => ⟨e.1, h.symm⟩) fun h => ⟨e.1, h.symm⟩⟩
        exact .inr ⟨⟨w, hwX⟩, by rw [hθ ⟨w, hwX⟩]; exact h'⟩
  exact ⟨K, hKH, hKU, fun e he v hv => hKS _ (mem_iUnion.2 ⟨⟨e, he⟩,
    segment_eq_image_lineMap ℝ (A.diagram.tail e) (A.diagram.head e) ▸ mem_image_of_mem _ hv⟩)⟩

/-- **Twins are redrawn and carried over a column apart.** -/
theorem hasApartTwinDrawings : HasApartTwinDrawings := by
  intro L₀ L₁ G G' c r a b hw hw' hoff s t x r' has htb hdisj hcol hcol' _ X X' Y Y' A A' o ρ m
      hs hs' ht
    ht' htw K K'
  have hst := hcol.lt
  have hI : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hsI := left_mem_Icc.2 hst.le
  have htI := right_mem_Icc.2 hst.le
  have hag := hoff.mono hI
  have hr := hw.radius_pos
  have hcrs : ∀ {τ : ℝ} {L : Canon.Link}, τ ∈ Icc s t → G.IsSliceAt τ L →
      CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r :=
    fun hτ hL => crossesRim_of_rim hr hw.rim_transverse hw.rim_injective (hI hτ) hL
  have hcrs' : ∀ {τ : ℝ} {L : Canon.Link}, τ ∈ Icc s t → G'.IsSliceAt τ L →
      CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r :=
    fun hτ hL => crossesRim_of_rim hr hw'.rim_transverse hw'.rim_injective (hI hτ) hL
  have hρ := htw.radius_pos
  have hsc : StrictConvex ℝ (FoamCat.roundDisc o ρ) := strictConvex_roundDisc o ρ
  have hclU : IsClosed (FoamCat.roundDisc o ρ) := (isCompact_roundDisc o ρ).isClosed
  have hagA := htw.agree
  obtain ⟨-, -, -, -, -, hfitA, hfitA', -, -⟩ := id hagA
  -- the new outside
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne X.link (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact X.drawing.generic)
  obtain ⟨D₀, H₁, o', ρ', co, uo, hD₀, hD₀A, hH₁, hH₁U, hH₁eq, hrun₀, hseg₀, hhull₀, hρ', hUW,
    hH₁W, hsegW, hhullW⟩ := exists_fittedOutside hP hρ (hcrs hsI hs) A.draws.1 htw.chart_disc
      (crossesRim_slice hcol hsI hs) hdisj.symm
  have hscW : StrictConvex ℝ (FoamCat.roundDisc o' ρ') := strictConvex_roundDisc o' ρ'
  have hWi : (interior (FoamCat.roundDisc o' ρ')).Nonempty :=
    ⟨o', lt_mem_interior (by simpa using pow_pos hρ' 2)⟩
  have hUi : (interior (FoamCat.roundDisc o ρ)).Nonempty :=
    ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩
  obtain ⟨σ₀, m₁, hfit₁⟩ := exists_renumber_fitsDisc D₀ hseg₀ hhull₀
  set D := renumber D₀ σ₀ with hDdef
  have hDA : CrossingsApart D := MoveStep.crossingsApart_renumber hD₀A σ₀
  have hrunD := runsAlong_renumber hrun₀ σ₀
  rw [interior_roundDisc_eq hr.ne'] at hrunD
  have hoff : ∀ y : Fin D.numCrossings, (y : ℕ) < m₁ →
      Disjoint (corners D y) (FoamCat.roundDisc o ρ) := fun y hy => by
    rcases hhull₀ (σ₀.symm y) with hin | hd
    · exact absurd (hfit₁.2.2.1 y hy) fun he => eq_empty_iff_forall_notMem.1 he _
        ⟨subset_convexHull ℝ _ (mem_insert _ _), hin (subset_convexHull ℝ _ (mem_insert _ _))⟩
    · exact hd.mono_left (subset_convexHull ℝ _)
  have hDW : IsSided D (FoamCat.roundDisc o' ρ') := by
    refine IsSided.renumber ⟨?_, ?_⟩ σ₀
    · rintro _ ⟨e, rfl⟩
      exact hsegW e
    · rintro _ ⟨y, rfl⟩
      exact (hhullW y).imp (fun h => (subset_convexHull ℝ _).trans (h.trans interior_subset))
        fun h => eq_empty_iff_forall_notMem.2 fun z hz =>
          disjoint_left.1 h hz.1 (interior_subset hz.2)
  have hfront : frontier (FoamCat.roundDisc o ρ) ⊆ FoamCat.roundDisc o ρ := hclU.frontier_subset
  have hfront' : frontier (FoamCat.roundDisc o ρ) ⊆ (Canon.openRoundDisc o ρ)ᶜ := fun z hz h =>
    hz.2 (by rw [interior_roundDisc_eq hρ.ne']; exact h)
  -- the first pair
  obtain ⟨ci, ui, hinn⟩ := exists_runsAlong_inDisc A.draws (hcrs hsI hs) htw.chart_disc hfitA.2.1
  obtain ⟨A₁, hagD, hsame₁, -, hout₁, hin₁, himg₁⟩ := exists_drawn_glued X.drawing.generic hρ
    (hcrs hsI hs) (show D.IsUncoloured from hD₀) hDA hfit₁ A.apart hfitA (.inr hoff) hH₁ hH₁U
    htw.chart_disc hH₁eq.symm (fun e _ => ⟨co e⟩) (fun f _ => ⟨ci f⟩)
    (fun _ => ⟨co, uo, hrunD⟩) fun _ => ⟨ci, ui, hinn⟩
  have hagX := hag.agreesOn hs hs' hsI
  have hDout : ∀ e, ¬InDisc D (FoamCat.roundDisc o ρ) e → ∀ v ∈ Icc (0 : ℝ) 1,
      H₁ (lineMap (D.tail e) (D.head e) v) ∉ Canon.openRoundDisc c r :=
    fun e he v hv => chart_notMem hr.ne' hH₁U hfit₁ he hv
  obtain ⟨ci', ui', hinn'⟩ :=
    exists_runsAlong_inDisc A'.draws (hcrs' hsI hs') htw.chart_disc' hfitA'.2.1
  obtain ⟨A₁', hagD', hsame₁', -, hout₁', hin₁', himg₁'⟩ := exists_drawn_glued X'.drawing.generic
    hρ (hcrs' hsI hs') (show D.IsUncoloured from hD₀) hDA hfit₁ A'.apart hfitA' (.inr hoff) hH₁ hH₁U
    htw.chart_disc' (fun z hz => (htw.eqOn (hfront' hz)).symm.trans (hH₁eq hz).symm)
    (fun e he => by
      have h0 := (hrunD.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨i, -⟩ := mem_iUnion.1 ((hagX.mem_iff _ (by
        show planeProj _ ∈ _
        rw [h0]
        exact hDout e he 0 (left_mem_Icc.2 zero_le_one))).2
          (exists_curve_eq X.link (co e) (uo e 0)).2)
      exact ⟨i⟩)
    (fun f _ => ⟨ci' f⟩) (fun hn => hrunD.exists_agreesOn hDout hagX)
    fun _ => ⟨ci', ui', hinn'⟩
  obtain ⟨-, -, -, -, -, -, hfitA₁, -, -⟩ := id hagD
  obtain ⟨-, -, -, -, -, -, hfitA₁', -, -⟩ := id hagD'
  have hag₁ := hagD.symm.trans hagD'
  have hsub : FoamCat.roundDisc o' ρ' ⊆ (interior (FoamCat.roundDisc o ρ))ᶜ := fun z hz hz' =>
    disjoint_left.1 hUW (interior_subset hz') hz
  have hsub' : FoamCat.roundDisc o ρ ⊆ (interior (FoamCat.roundDisc o' ρ'))ᶜ := fun z hz hz' =>
    disjoint_left.1 hUW hz (interior_subset hz')
  -- numbering for the column
  have hA₁W : IsSided A₁.diagram (FoamCat.roundDisc o' ρ') := hDW.of_agree hagD hUW
  obtain ⟨σ, σ₂, n, hagσ⟩ := exists_agreeOutside_numbering hscW (isCompact_roundDisc o' ρ') hWi
    A₁.uncoloured A₁.uncoloured (fun p hp => hA₁W.1 p (hp.elim id id))
    (fun q hq => hA₁W.2 q (hq.elim id id)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  obtain ⟨-, -, -, -, -, hfitσ, -, -, -⟩ := id hagσ
  have himgW : A₁.chart '' FoamCat.roundDisc o' ρ' = FoamCat.roundDisc x r' := by
    rw [(hout₁.mono hsub).image_eq, hH₁W]
  have himgW' : A₁'.chart '' FoamCat.roundDisc o' ρ' = FoamCat.roundDisc x r' := by
    rw [(hout₁'.mono hsub).image_eq, hH₁W]
  -- the motions
  obtain ⟨R, ⟨M, hMo, hMc, hMa⟩, M', hMo', hMc', -⟩ :=
    ((hw.eventually_exists_motion_keeping hcol has htb hdisj).and
      (hw'.eventually_exists_motion_keeping hcol' has htb hdisj)).exists
  have hkeep := fun u y => And.intro (hMo u y) (hMc u y)
  have hkeep' := fun u y => And.intro (hMo' u y) (hMc' u y)
  have hMcP : ∀ P, M.planeMap P ∈ Canon.roundDisc c r ↔ P ∈ Canon.roundDisc c r :=
    fun P => hMc (t - s) (P, s)
  have hMcP' : ∀ P, M'.planeMap P ∈ Canon.roundDisc c r ↔ P ∈ Canon.roundDisc c r :=
    fun P => hMc' (t - s) (P, s)
  have himgM : ∀ (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∀ P, φ P ∈ Canon.roundDisc c r ↔
      P ∈ Canon.roundDisc c r) → φ '' FoamCat.roundDisc c r = FoamCat.roundDisc c r := fun φ h => by
    ext P
    rw [φ.image_eq_preimage_symm, mem_preimage]
    conv_rhs => rw [← φ.apply_symm_apply P]
    exact (h (φ.symm P)).symm
  have hxc : ∀ P ∈ Canon.roundDisc c r, P ∉ Canon.openRoundDisc x r' := fun P hP h =>
    disjoint_left.1 hdisj (le_of_lt (α := ℝ) h) hP
  -- the first drawing at the last time
  obtain ⟨B₀, hagB₀, hrimB₀, heqB₀, himgB₀⟩ :=
    exists_drawn_movedOutside hcol hs ht M (A₁.renumber σ) hρ' hfitσ himgW
  have hB₀U : EqOn B₀.chart (A₁.chart.trans M.planeMap) (FoamCat.roundDisc o ρ) :=
    heqB₀.mono hsub'
  have hB₀img : B₀.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
    rw [hB₀U.image_eq, show ⇑(A₁.chart.trans M.planeMap) = ⇑M.planeMap ∘ ⇑A₁.chart from rfl,
      image_comp, himg₁, himgM _ hMcP]
  have hA₁U : IsSided (renumber A₁.diagram σ) (FoamCat.roundDisc o ρ) :=
    (isSided_of_fits hfitA₁).renumber σ
  have hB₀side : IsSided B₀.diagram (FoamCat.roundDisc o ρ) := hA₁U.of_agree hagB₀ hUW.symm
  obtain ⟨π₀, π₂, m₂, hagπ⟩ := exists_agreeOutside_numbering hsc (isCompact_roundDisc o ρ) hUi
    B₀.uncoloured B₀.uncoloured (fun p hp => hB₀side.1 p (hp.elim id id))
    (fun q hq => hB₀side.2 q (hq.elim id id)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  obtain ⟨-, -, -, -, -, hfitπ, -, -, -⟩ := id hagπ
  have hnot : ∀ {p : (ℝ × ℝ) × ℝ × ℝ}, p ∈ FoamCat.roundDisc o ρ ×ˢ FoamCat.roundDisc o ρ →
      p ∉ FoamCat.roundDisc o' ρ' ×ˢ FoamCat.roundDisc o' ρ' :=
    fun hp hp' => disjoint_left.1 hUW hp.1 hp'.1
  have hcσ : range (crossingEnds (A₁.renumber σ).diagram) = range (crossingEnds A₁.diagram) :=
    range_crossingEnds_renumber σ
  obtain ⟨π₁, -, hfitB, hsameB⟩ := exists_renumber_sameInside hsc hfitπ hfitA₁
    (fun p hp => (segmentSet_iff_of_agree hagB₀ (hnot hp)).symm) fun q hq => by
      rw [range_crossingEnds_renumber, ← crossings_iff_of_agree hagB₀ (hnot hq), hcσ]
  let B : Drawn Y.link := B₀.renumber (π₀.trans π₁)
  have hcB : range (crossingEnds B.diagram) = range (crossingEnds B₀.diagram) :=
    range_crossingEnds_renumber _
  -- the inside of the second
  obtain ⟨k, e, he⟩ := hw.exists_isRimList (hI hsI) hs
  obtain ⟨J, hJH, hJU, hJS⟩ := exists_correctedInside A' hρ hr
    (exists_planeIsotopy_trans A'.draws.1 (exists_planeIsotopy_planeMap M'))
    (exists_planeIsotopy_trans A.draws.1 (exists_planeIsotopy_planeMap M))
    (by rw [show ⇑(A'.chart.trans M'.planeMap) = ⇑M'.planeMap ∘ ⇑A'.chart from rfl, image_comp,
      show A'.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r from htw.chart_disc',
      himgM _ hMcP'])
    (by rw [show ⇑(A.chart.trans M.planeMap) = ⇑M.planeMap ∘ ⇑A.chart from rfl, image_comp,
      show A.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r from htw.chart_disc,
      himgM _ hMcP])
    fun w h0 p hp hpw => by
      have hwf := (mem_frontier_iff_discFun hρ.ne').2 h0
      have hAw : A.chart w = planeProj p := (htw.eqOn (hfront' hwf)).trans hpw.symm
      have hrim := discFun_map_eq_zero hr.ne' htw.chart_disc (hfront hwf) hwf.2
      rw [hAw] at hrim
      obtain ⟨i, v, rfl⟩ := mem_iUnion.1 ((hagX.mem_iff p (fun h : _ < _ =>
        h.ne (sub_eq_zero.1 hrim))).1 hp)
      show M'.planeMap (A'.chart w) = M.planeMap (A.chart w)
      rw [← hpw, hAw]
      exact (planeMap_eq_on_rim hag hst M M' hkeep hkeep' hs hdisj he (sub_eq_zero.1 hrim)).symm
  have hginn : Nonempty (Fin Y'.link.numComponents) → ∃ cj uj,
      RunsAlong A'.diagram (InDisc A'.diagram (FoamCat.roundDisc o ρ))
        (Knot.Link.ofPeriodOne Y'.link (Equiv.refl _)) (J.trans (A'.chart.trans M'.planeMap))
        (FoamCat.roundDisc c r) cj uj := fun hn => by
    obtain ⟨cj, uj, h1, h2⟩ := hinn'.exists_moved_over (fun f hf v hv =>
      (MorseFlat.mem_roundDisc_iff_discFun).2 ((discFun_map hr.ne' htw.chart_disc' _).1
        (hsc.convex.segment_subset hf.1 hf.2
          (segment_eq_image_lineMap ℝ (A'.diagram.tail f) (A'.diagram.head f) ▸
            mem_image_of_mem _ hv)))) M' hxc hMcP' hst hs' ht'
    exact ⟨cj, uj, fun f hf => ⟨(h1 f hf).1, (h1 f hf).2.1, fun v hv =>
      ((h1 f hf).2.2 v hv).trans (congrArg (fun z => M'.planeMap (A'.chart z))
        (hJS f hf v hv).symm)⟩, h2⟩
  obtain ⟨cb, ub, hrunB⟩ := exists_runsAlong_not_inDisc B.draws (hcrs htI ht) hB₀img
  rw [interior_roundDisc_eq hr.ne'] at hrunB
  have hBout : ∀ e, ¬InDisc B.diagram (FoamCat.roundDisc o ρ) e → ∀ v ∈ Icc (0 : ℝ) 1,
      B.chart (lineMap (B.diagram.tail e) (B.diagram.head e) v) ∉ Canon.openRoundDisc c r :=
    fun e he v hv => chart_notMem hr.ne' hB₀img hfitB he hv
  have hagY := hag.agreesOn ht ht' htI
  have hoffB : ∀ y : Fin B.diagram.numCrossings, (y : ℕ) < m₂ →
      Disjoint (corners B.diagram y) (FoamCat.roundDisc o ρ) := fun y hy => by
    have hqU : ((crossingEnds B.diagram y).1, (crossingEnds B.diagram y).2.1) ∉
        FoamCat.roundDisc o ρ ×ˢ FoamCat.roundDisc o ρ := fun h =>
      Nat.not_lt.2 ((inDisc_over_iff hsc hfitB y).1 h) hy
    have hmem : crossingEnds B.diagram y ∈ range (crossingEnds B₀.diagram) :=
      range_crossingEnds_renumber (π₀.trans π₁) ▸ ⟨y, rfl⟩
    rcases (isSided_of_fits hagB₀.2.2.2.2.2.2.1).2 _ hmem with hin | hout
    · exact hUW.symm.mono_left hin
    · have hqW : ((crossingEnds B.diagram y).1, (crossingEnds B.diagram y).2.1) ∉
          FoamCat.roundDisc o' ρ' ×ˢ FoamCat.roundDisc o' ρ' := fun h =>
        hull_inter_ne_empty (x := y) (e := B.diagram.overEdge y) hscW (.inl rfl) h hout
      rw [← crossings_iff_of_agree hagB₀ hqW, hcσ,
        ← crossings_iff_of_agree hagD hqU] at hmem
      obtain ⟨z, hz⟩ := hmem
      rw [show corners B.diagram y = endSet (crossingEnds B.diagram y) from rfl, ← hz]
      refine hoff z (not_le.1 fun hle => hqU ?_)
      rw [← hz]
      exact (inDisc_over_iff hsc hfit₁ z).2 hle
  obtain ⟨B', hagB', hsameB', hrimB', heqB', hginB', himgB'⟩ := exists_drawn_glued
    Y'.drawing.generic hρ (hcrs' htI ht') B.uncoloured B.apart hfitB A'.apart hfitA' (.inr hoffB)
    B.draws.1 hB₀img (g := J.trans (A'.chart.trans M'.planeMap))
    (by rw [show ⇑(J.trans (A'.chart.trans M'.planeMap)) = ⇑M'.planeMap ∘ ⇑A'.chart ∘ ⇑J from rfl,
      image_comp, image_comp, hJU,
      show A'.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r from htw.chart_disc',
      himgM _ hMcP'])
    (fun z hz => (hJH hz).trans (by
      show M.planeMap (A.chart z) = B₀.chart z
      rw [hB₀U (hfront hz), Homeomorph.trans_apply, hin₁ (hfront hz)]))
    (fun e he => by
      obtain ⟨i, -⟩ := mem_iUnion.1 ((hagY.mem_iff _ (by
        show planeProj _ ∈ _
        rw [(hrunB.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)]
        exact hBout e he 0 (left_mem_Icc.2 zero_le_one))).2
          (exists_curve_eq Y.link (cb e) (ub e 0)).2)
      exact ⟨i⟩)
    (fun f hf => by
      have hin : planeProj (Knot.Link.ofPeriodOne X'.link (Equiv.refl _) (ci' f) (ui' f 0)) ∈
          Canon.roundDisc c r := by
        rw [(hinn'.1 f hf).2.2 0 (left_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_zero]
        exact htw.chart_disc'.subset (mem_image_of_mem _ hf.1)
      obtain ⟨i, -⟩ := mem_iUnion.1 ((M'.spaceMap_mem_image_iff hst hs' ht'
        (.inl (hxc _ hin))).2 (exists_curve_eq X'.link (ci' f) (ui' f 0)).2)
      exact ⟨i⟩)
    (fun hn => hrunB.exists_agreesOn hBout hagY) hginn
  -- numbering the second pair for the column
  have hA₁'W : IsSided A₁'.diagram (FoamCat.roundDisc o' ρ') := hDW.of_agree hagD' hUW
  have hBW : IsSided B.diagram (FoamCat.roundDisc o' ρ') :=
    (isSided_of_fits hagB₀.2.2.2.2.2.2.1).renumber _
  have hB'W : IsSided B'.diagram (FoamCat.roundDisc o' ρ') := hBW.of_agree hagB' hUW
  obtain ⟨σ₁, τ₁, n', hagW⟩ := exists_agreeOutside_numbering hscW (isCompact_roundDisc o' ρ') hWi
    A₁'.uncoloured B'.uncoloured
    (fun p hp => hp.elim (hA₁'W.1 p) (hB'W.1 p)) (fun q hq => hq.elim (hA₁'W.2 q) (hB'W.2 q))
    (fun p hp => by
      by_cases hU : p ∈ FoamCat.roundDisc o ρ ×ˢ FoamCat.roundDisc o ρ
      · rw [← segmentSet_iff_of_same hsame₁' hU, segmentSet_iff_of_same hsameB' hU]
      · rw [← segmentSet_iff_of_agree hag₁ hU, ← segmentSet_iff_of_agree hagB' hU]
        exact segmentSet_iff_of_agree hagB₀ hp)
    fun q hq => by
      obtain ⟨-, -, -, -, -, -, hfitB', -, -⟩ := id hagB'
      by_cases hU : (q.1, q.2.1) ∈ FoamCat.roundDisc o ρ ×ˢ FoamCat.roundDisc o ρ
      · rw [← crossings_iff_of_same hsc hsame₁' hfitA' hfitA₁' hU,
          crossings_iff_of_same hsc hsameB' hfitA' hfitB' hU]
      · rw [← crossings_iff_of_agree hag₁ hU, ← crossings_iff_of_agree hagB' hU,
          hcB, ← crossings_iff_of_agree hagB₀ hq, hcσ]
  obtain ⟨-, -, -, -, -, hfitσ₁, hfitτ₁, -, -⟩ := id hagW
  obtain ⟨-, -, -, -, -, -, hfitB₀W, -, -⟩ := id hagB₀
  have hnot' : ∀ {p : (ℝ × ℝ) × ℝ × ℝ}, p ∈ FoamCat.roundDisc o' ρ' ×ˢ FoamCat.roundDisc o' ρ' →
      p ∉ FoamCat.roundDisc o ρ ×ˢ FoamCat.roundDisc o ρ := fun hp hp' => hnot hp' hp
  obtain ⟨σ₃, hσ₃, hfitσ₃, hsameσ⟩ := exists_renumber_sameInside hscW hfitσ₁ hfitσ
    (fun p hp => (segmentSet_iff_of_agree hag₁ (hnot' hp)).symm) fun q hq => by
      rw [range_crossingEnds_renumber, range_crossingEnds_renumber,
        crossings_iff_of_agree hag₁ (hnot' hq)]
  obtain ⟨τ₃, hτ₃, hfitτ₃, hsameτ⟩ := exists_renumber_sameInside hscW hfitτ₁ hfitB₀W
    (fun p hp => (segmentSet_iff_of_agree hagB' (hnot' hp)).symm) fun q hq => by
      rw [range_crossingEnds_renumber, ← crossings_iff_of_agree hagB' (hnot' hq), hcB]
  -- the drawings
  have hττ : (B.renumber (π₀.trans π₁).symm).diagram = B₀.diagram := renumber_renumber_symm _
  have hBeq : ∀ P, P ∉ Canon.openRoundDisc x r' →
      B₀.chart (A₁.chart.symm P) = M.planeMap P := fun P hP => by
    rw [heqB₀ (symm_notMem_interior hcol.radius_pos.ne' himgW hP), Homeomorph.trans_apply]
    exact congrArg M.planeMap (A₁.chart.apply_symm_apply P)
  obtain ⟨-, hspace, hcirc⟩ :=
    K.moved M hcol hs le_rfl hst.le le_rfl hcol.generic_start hs X.drawing
  obtain ⟨-, hspace', hcirc'⟩ :=
    K'.moved M' hcol' hs' le_rfl hst.le le_rfl hcol'.generic_start hs' X'.drawing
  -- where the second chart takes the link
  have hin' : ∀ p ∈ X'.link.image, planeProj p ∈ Canon.roundDisc c r →
      B'.chart (A₁'.chart.symm (planeProj p)) = planeProj (M'.spaceMap p) := fun p hp hpc => by
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hp
    have hz : Knot.Link.ofPeriodOne X'.link (Equiv.refl _) i (2 * Real.pi * v) =
        X'.link.curve i v := by
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity), Equiv.refl_apply]
    obtain ⟨f, hf, w, hw₁, hfw⟩ := hinn'.2.2.1 i (2 * Real.pi * v) (hz.symm ▸ hpc)
    have he' := (hinn'.1 f hf).2.2 w hw₁
    rw [← hfw, hz] at he'
    have hzU : lineMap (A'.diagram.tail f) (A'.diagram.head f) w ∈ FoamCat.roundDisc o ρ :=
      hsc.convex.segment_subset hf.1 hf.2
        (segment_eq_image_lineMap ℝ (A'.diagram.tail f) (A'.diagram.head f) ▸
          mem_image_of_mem _ hw₁)
    rw [show A₁'.chart.symm (planeProj (X'.link.curve i v)) =
        lineMap (A'.diagram.tail f) (A'.diagram.head f) w from
      A₁'.chart.symm_apply_eq.2 ((he'.trans (hin₁' hzU).symm)), hginB' hzU,
      Homeomorph.trans_apply, hJS f hf w hw₁, Homeomorph.trans_apply, ← he']
    exact (M'.spaceMap_shadow _).symm
  have hout' : ∀ p : EuclideanSpace ℝ (Fin 3), planeProj p ∉ Canon.openRoundDisc c r →
      planeProj p ∉ Canon.openRoundDisc x r' →
      B'.chart (A₁'.chart.symm (planeProj p)) = planeProj (M.spaceMap p) := fun p hpc hpx => by
    have hz := symm_notMem_interior hr.ne' himg₁' hpc
    have e₁ : A₁'.chart.symm (planeProj p) = A₁.chart.symm (planeProj p) := by
      rw [A₁.chart.eq_symm_apply, hout₁ hz, ← hout₁' hz, Homeomorph.apply_symm_apply]
    rw [heqB' hz, e₁]
    exact (hBeq _ hpx).trans (M.spaceMap_shadow p).symm
  refine ⟨A₁, A₁', B, B', σ, σ₁.trans σ₃, (π₀.trans π₁).symm, τ₁.trans τ₃, o', ρ', m₁, m₂, n, n',
    ⟨hρ, hag₁, touchesRimAtEnds_of_draws A₁.draws (hcrs hsI hs) himg₁,
      touchesRimAtEnds_of_draws A₁'.draws (hcrs' hsI hs') himg₁', himg₁, himg₁', fun z hz => ?_⟩,
    ⟨hρ, hagB', touchesRimAtEnds_of_draws B.draws (hcrs htI ht) hB₀img,
      touchesRimAtEnds_of_draws B'.draws (hcrs' htI ht') himgB', hB₀img, himgB', fun z hz => ?_⟩,
    hin₁.symm, hin₁'.symm, hsame₁, hsame₁', hsameB,
    TangleMaps.sameInside_trans (sameInside_symm hsame₁') hsameB', fun j l hl => ?_, hUW, ?_, ?_,
    hsameσ, ?_⟩
  · have hz' : z ∉ interior (FoamCat.roundDisc o ρ) := by
      rw [interior_roundDisc_eq hρ.ne']
      exact hz
    exact (hout₁ hz').trans (hout₁' hz').symm
  · refine (heqB' ?_).symm
    rw [interior_roundDisc_eq hρ.ne']
    exact hz
  · have hlc : ∀ i, planeProj (l i).1 ∈ Canon.roundDisc c r := hl.mem_roundDisc
    refine ⟨fun i => Prod.map M.spaceMap id (l i), ?_,
      M.isRimMotion_of_keeps hs hst.le hkeep hl fun i => hxc _ (hlc i), fun i => ?_⟩
    · exact M.isRimList_map_of_keeps hst hs ht hr (fun P hP => .inl (hxc P (le_of_eq (α := ℝ) hP)))
        (fun p hp hpt => hw.rim_transverse p hp (hI hpt)) ⟨hMo, hMc, hMa⟩ hl
    · have hz : A.chart.symm (planeProj (l i).1) ∈ FoamCat.roundDisc o ρ := by
        obtain ⟨z, hz, e⟩ := htw.chart_disc.superset (hlc i)
        rw [← e, Homeomorph.symm_apply_apply]
        exact hz
      show B₀.chart _ = _
      rw [hB₀U hz, Homeomorph.trans_apply, hin₁ hz, Homeomorph.apply_symm_apply]
      exact (M.spaceMap_shadow _).symm
  · refine ⟨hρ', hττ.symm ▸ hagB₀, touchesRimAtEnds_of_draws (A₁.renumber σ).draws
      (crossesRim_slice hcol hsI hs) himgW, hττ.symm ▸ hrimB₀, himgW, himgB₀, fun y => ?_,
      fun q => ?_⟩
    · show B₀.chart (A₁.chart.symm (planeProj (K.holeAt s y.1 y.2).1)) =
        planeProj (K.motion.spaceAt t (K.hole y.1 y.2).1)
      rw [← hspace y.1 y.2]
      refine (hBeq _ ?_).trans (M.spaceMap_shadow _).symm
      rw [K.holeAt_start]
      exact K.hole_notMem y.1 y.2
    · show B₀.chart '' (A₁.chart.symm '' (planeProj '' K.circleAt s q)) = _
      rw [← hcirc q, K.circleAt_start, ← image_comp]
      obtain ⟨i, hi, hout⟩ := K.circle_spec q
      refine (image_congr (g := M.planeMap) ?_).trans ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨v, rfl⟩ := hi.subset hz
        exact hBeq _ fun h => hout v (le_of_lt (α := ℝ) h)
      · simp only [image_image]
        exact image_congr fun z _ => (M.spaceMap_shadow z).symm
  · refine ⟨hρ', agreeOutside_renumber hagW hσ₃ hτ₃ hfitσ₃ hfitτ₃,
      touchesRimAtEnds_of_draws (A₁'.renumber _).draws (crossesRim_slice hcol' hsI hs') himgW',
      touchesRimAtEnds_of_draws (B'.renumber _).draws (crossesRim_slice hcol' htI ht') ?_, himgW',
      ?_, fun y => ?_, fun q => ?_⟩
    · show B'.chart '' FoamCat.roundDisc o' ρ' = _
      rw [(heqB'.mono hsub).image_eq]
      exact himgB₀
    · show B'.chart '' FoamCat.roundDisc o' ρ' = _
      rw [(heqB'.mono hsub).image_eq]
      exact himgB₀
    · show B'.chart (A₁'.chart.symm (planeProj (K'.holeAt s y.1 y.2).1)) =
        planeProj (K'.motion.spaceAt t (K'.hole y.1 y.2).1)
      have h0 : (K'.holeAt s y.1 y.2).1 = (K'.hole y.1 y.2).1 := by rw [K'.holeAt_start]
      rw [← hspace' y.1 y.2, h0, K'.motion.spaceAt_start, id_eq]
      by_cases hc : planeProj (K'.hole y.1 y.2).1 ∈ Canon.roundDisc c r
      · exact hin' _ (K'.hole_mem y.1 y.2).1 hc
      · have hc' : planeProj (K'.hole y.1 y.2).1 ∉ Canon.openRoundDisc c r := fun h =>
          hc (le_of_lt (α := ℝ) h)
        rw [hout' _ hc' (K'.hole_notMem y.1 y.2),
          spaceMap_hole_eq hag hst M M' hkeep hs' K' y.1 y.2 hc']
    · show B'.chart '' (A₁'.chart.symm '' (planeProj '' K'.circleAt s q)) =
        planeProj '' K'.circleAt t q
      obtain ⟨i, hi, hx⟩ := K'.circle_spec q
      have hx' : ∀ p ∈ range (X'.link.curve i), planeProj p ∉ Canon.openRoundDisc x r' := by
        rintro _ ⟨v, rfl⟩ h
        exact hx v (le_of_lt (α := ℝ) h)
      rw [← hcirc' q, K'.circleAt_start, hi, image_image, image_image, image_image]
      refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) (image_subset_iff.2 fun p hp => ?_)
      · by_cases hc : planeProj p ∈ Canon.roundDisc c r
        · exact ⟨p, hp, (hin' p (mem_iUnion.2 ⟨i, hp⟩) hc).symm⟩
        · have hc' : planeProj p ∉ Canon.openRoundDisc c r := fun h => hc (le_of_lt (α := ℝ) h)
          obtain ⟨p', hp', e⟩ :=
            spaceMap_mem_image_range hag hst M M' hkeep hs' hp hc' (hx' p hp)
          exact ⟨p', hp', by simp only [e, hout' p hc' (hx' p hp)]⟩
      · by_cases hc : planeProj p ∈ Canon.roundDisc c r
        · exact ⟨p, hp, hin' p (mem_iUnion.2 ⟨i, hp⟩) hc⟩
        · have hc' : planeProj p ∉ Canon.openRoundDisc c r := fun h => hc (le_of_lt (α := ℝ) h)
          obtain ⟨p', hp', hp'c, e⟩ :=
            exists_spaceMap_eq hag hst M M' hkeep hkeep' hs hs' ht ht' hp hc' (hx' p hp)
          exact ⟨p', hp', by simp only [← e, hout' p' hp'c (hx' p' hp')]⟩
  · rw [hττ]
    exact hsameτ

end FloerLinks.LocalMaps

end
