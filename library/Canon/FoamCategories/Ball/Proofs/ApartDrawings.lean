/-
Drawings adapted to a column and to a disc apart from it.
-/
import Canon.FoamCategories.Ball.Proofs.RigidSlices
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FloerLinks.Adapted.Fitting
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion

/-!
# Drawings for a disc apart from a column

The first slice is drawn by segments on one side of each of the two rims.  A motion of the column
that keeps the other disc carries the part outside the column to the last slice, where it is
completed to a drawing.  Both drawings have the same crossings and segments in the other disc, so
with the crossings there numbered last, in one order, they have one tangle in it.

## Main results

* `FloerLinks.LocalMaps.exists_renumber_last`: given crossings numbered last, in a given order.
* `FloerLinks.LocalMaps.hasApartDrawings`: the drawings.
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open FloerLinks.Adapted

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

/-- Some of the crossings may be numbered last, in a given order. -/
theorem exists_renumber_last {n k : ℕ} {g : Fin k → Fin n} (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin n), (∀ (i : Fin k) (x : Fin n), (x : ℕ) = n - k + i → σ.symm x = g i) ∧
      ∀ x : Fin n, (x : ℕ) < n - k → σ.symm x ∉ range g := by
  classical
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have hcard : Fintype.card {x // x ∉ range g} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_congr (Equiv.ofInjective g hg).symm, Fintype.card_fin]
  let τ : Fin n ≃ Fin n := (finCongr (Nat.sub_add_cancel hk).symm).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumComm _ _).trans (((Equiv.ofInjective g hg).sumCongr
      ((finCongr hcard.symm).trans (Fintype.equivFin _).symm)).trans
        (Equiv.sumCompl (· ∈ range g)))))
  refine ⟨τ.symm, fun i x hx => ?_, fun x hx => ?_⟩
  · obtain rfl : x = finCongr (Nat.sub_add_cancel hk) (finSumFinEquiv (.inr i)) :=
      Fin.ext (by simpa using hx)
    simp [τ]
  · obtain ⟨j, rfl⟩ : ∃ j, x = finCongr (Nat.sub_add_cancel hk) (finSumFinEquiv (.inl j)) :=
      ⟨⟨x, hx⟩, Fin.ext (by simp)⟩
    simpa [τ] using ((Fintype.equivFin {x // x ∉ range g}).symm (Fin.cast hcard.symm j)).2

/-- With given crossings numbered last a diagram fits a disc with exactly those inside. -/
theorem fitsDisc_renumber_last {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {k : ℕ}
    {g : Fin k → Fin D.numCrossings} {σ : Equiv.Perm (Fin D.numCrossings)}
    (hseg : ∀ e, InDisc D U e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅)
    (hlast : ∀ (i : Fin k) (x : Fin D.numCrossings), (x : ℕ) = D.numCrossings - k + i →
      σ.symm x = g i)
    (hfirst : ∀ x : Fin D.numCrossings, (x : ℕ) < D.numCrossings - k → σ.symm x ∉ range g)
    (hin : ∀ i, corners D (g i) ⊆ U)
    (hout : ∀ x, x ∉ range g → Disjoint (convexHull ℝ (corners D x)) U) :
    FitsDisc (renumber D σ) U (D.numCrossings - k) :=
  ⟨Nat.sub_le _ _, hseg, fun x hx => eq_empty_iff_forall_notMem.2 fun z hz =>
    disjoint_left.1 (hout _ (hfirst x hx)) hz.1 (interior_subset hz.2), fun x hx => by
    have hlt : (x : ℕ) - (D.numCrossings - k) < k := by
      have : (x : ℕ) < D.numCrossings := x.2
      omega
    have e := hlast ⟨_, hlt⟩ x (Nat.add_sub_cancel' hx).symm
    have hc : corners D (σ.symm x) ⊆ U := by
      rw [e]
      exact hin _
    exact ⟨⟨hc (by simp [corners]), hc (by simp [corners])⟩,
      ⟨hc (by simp [corners]), hc (by simp [corners])⟩⟩⟩

/-- **Drawings adapted to a column and to a disc apart from it exist.** -/
theorem hasApartDrawings : HasApartDrawings := by
  intro L₀ L₁ T c x r r' s t W W' hcol hs ht hr hdisj _ htrans hinj K
  have hsI := left_mem_Icc.2 hcol.lt.le
  have htI := right_mem_Icc.2 hcol.lt.le
  obtain ⟨ρ₀, ⟨hbig, hsub⟩, -, hsub'⟩ := ((eventually_forall_mem_openRoundDisc T c r).and
    (eventually_forall_mem_openRoundDisc T x r')).exists
  obtain ⟨M, -, hkeep, -⟩ := hcol.exists_motion_keeping hr htrans hinj
    (fun P hP hP' => disjoint_left.1 hdisj (le_of_eq (α := ℝ) hP') (le_of_eq (α := ℝ) hP))
    (fun p hp _ => hbig p hp) hsub hsub'
  obtain ⟨-, hspace, hcirc⟩ := K.moved M hcol hs le_rfl hcol.lt.le le_rfl hcol.generic_start hs
    W.drawing
  have hcrX : ∀ {τ : ℝ} {L : Canon.Link}, τ ∈ Icc s t → T.IsSliceAt τ L →
      CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r :=
    fun hτ hL => crossesRim_of_rim hr htrans hinj hτ hL
  set U := FoamCat.roundDisc c r
  set U' := FoamCat.roundDisc x r'
  have hUU' : Disjoint U U' := hdisj
  -- the first drawing
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne W.link (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact W.drawing.generic)
  have hrims : ∀ l : Bool, CrossesRim (Knot.Link.ofPeriodOne W.link (Equiv.refl _))
      (bif l then c else x) (bif l then r else r') := fun l => by
    cases l
    exacts [crossesRim_slice hcol hsI hs, hcrX hsI hs]
  obtain ⟨D, h, hD, hDA, hdraw, hl⟩ := MorseFlat.exists_draws_fitsRims hP
    (c := fun l : Bool => bif l then c else x) (r := fun l : Bool => bif l then r else r')
    (fun l => (hrims l).radius_pos) (fun l l' hne => by
      have key : Disjoint (frontier U) (frontier U') :=
        hUU'.mono (isCompact_roundDisc _ _).isClosed.frontier_subset
          (isCompact_roundDisc _ _).isClosed.frontier_subset
      cases l <;> cases l'
      exacts [absurd rfl hne, key.symm, key, absurd rfl hne])
    (fun l => (hrims l).transverse) fun l => (hrims l).injective
  obtain ⟨-, himg, -, hseg, hhull⟩ := hl true
  obtain ⟨-, himg', -, hseg', hhull'⟩ := hl false
  obtain ⟨σ₀, n, hfit'⟩ := exists_renumber_fitsDisc D hseg' hhull'
  let A : Drawn W.link := ⟨renumber D σ₀, fun e => hD e, MoveStep.crossingsApart_renumber hDA σ₀, h,
    MoveStep.draws_renumber hdraw σ₀⟩
  -- the second one
  obtain ⟨B, hAB, hrimB, heq, hdiscB⟩ :=
    exists_drawn_movedOutside hcol hs ht M A hcol.radius_pos hfit' himg'
  have hB : ∀ P, P ∉ Canon.openRoundDisc x r' → B.chart (A.chart.symm P) = M.planeMap P :=
    fun P hP => by
      rw [heq (symm_notMem_interior hcol.radius_pos.ne' himg' hP), Homeomorph.trans_apply,
        Homeomorph.apply_symm_apply]
  have hBU : B.chart '' U = U := by
    rw [(heq.mono fun z hz hz' => disjoint_left.1 hUU' hz (interior_subset hz')).image_eq,
      show ⇑(A.chart.trans M.planeMap) = ⇑M.planeMap ∘ ⇑A.chart from rfl, image_comp,
      show A.chart '' U = U from himg]
    ext P
    rw [← M.planeMap.preimage_symm, mem_preimage]
    conv_rhs => rw [← M.planeMap.apply_symm_apply P]
    exact (hkeep (t - s) (M.planeMap.symm P, s)).symm
  -- the crossings in the disc
  classical
  let inU : Fin A.diagram.numCrossings → Prop := fun y => corners A.diagram y ⊆ U
  have hhullA : ∀ y, ¬inU y → Disjoint (convexHull ℝ (corners A.diagram y)) U := fun y hy =>
    (hhull (σ₀.symm y)).resolve_left fun h' =>
      hy ((subset_convexHull ℝ _).trans (h'.trans interior_subset))
  have hlow : ∀ y, inU y → (y : ℕ) < n := fun y hy => not_le.1 fun hle =>
    disjoint_left.1 hUU' (hy (mem_insert _ _)) (hfit'.2.2.2 y hle).1.1
  obtain ⟨-, -, -, -, -, -, hfitB, hsegs, hcr⟩ := id hAB
  have hnB : n ≤ B.diagram.numCrossings := hfitB.1
  have hsame : ∀ (y : Fin A.diagram.numCrossings) (z : Fin B.diagram.numCrossings), (y : ℕ) = z →
      (y : ℕ) < n → corners A.diagram y = corners B.diagram z := fun y z e he => by
    obtain ⟨h1, h2, h3, h4⟩ := hcr y z e he
    simp only [corners, h1, h2, h3, h4]
  let g : Fin (Fintype.card {y // inU y}) → Fin A.diagram.numCrossings := fun i =>
    ((Fintype.equivFin {y // inU y}).symm i).1
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (Fintype.equivFin {y // inU y}).symm.injective
  have hgin : ∀ i, inU (g i) := fun i => ((Fintype.equivFin {y // inU y}).symm i).2
  have hgrange : ∀ y, inU y → y ∈ range g := fun y hy =>
    ⟨Fintype.equivFin {y // inU y} ⟨y, hy⟩, by simp [g]⟩
  let g' : Fin (Fintype.card {y // inU y}) → Fin B.diagram.numCrossings := fun i =>
    ⟨g i, (hlow _ (hgin i)).trans_le hnB⟩
  have hg' : Function.Injective g' := fun i j e => hg (Fin.ext (congrArg Fin.val e :))
  obtain ⟨σ, hlast, hfirst⟩ := exists_renumber_last hg
  obtain ⟨σ', hlast', hfirst'⟩ := exists_renumber_last hg'
  have hin' : ∀ i, corners B.diagram (g' i) ⊆ U := fun i =>
    hsame (g i) (g' i) rfl (hlow _ (hgin i)) ▸ hgin i
  have hout' : ∀ z, z ∉ range g' → Disjoint (convexHull ℝ (corners B.diagram z)) U := fun z hz => by
    rcases lt_or_ge (z : ℕ) n with hlt | hge
    · have hy : (z : ℕ) < A.diagram.numCrossings := hlt.trans_le hfit'.1
      rw [← hsame ⟨z, hy⟩ z rfl hlt]
      refine hhullA _ fun hin => ?_
      obtain ⟨i, hi⟩ := hgrange _ hin
      exact hz ⟨i, Fin.ext (congrArg Fin.val hi :)⟩
    · refine hUU'.symm.mono_left (convexHull_min ?_ (strictConvex_roundDisc x r').convex)
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hfitB.2.2.2 z hge
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [h1, h2, h3, h4]
  have hnot : ∀ {E : DrawnDiagram} {e}, InDisc E U e → ¬InDisc E U' e := fun he he' =>
    disjoint_left.1 hUU' he.1 he'.1
  have hsegB : ∀ e, InDisc B.diagram U e ∨
      segment ℝ (B.diagram.tail e) (B.diagram.head e) ∩ interior U = ∅ := fun e => by
    by_cases he : InDisc B.diagram U' e
    · refine .inr (eq_empty_iff_forall_notMem.2 fun z hz => disjoint_left.1 hUU'
        (interior_subset hz.2) ((strictConvex_roundDisc x r').convex.segment_subset he.1 he.2 hz.1))
    · obtain ⟨e', -, he'⟩ := hsegs.superset ⟨e, he, rfl⟩
      rw [Prod.mk.injEq] at he'
      rw [InDisc, he'.1, he'.2]
      exact hseg e'
  have hfitA := fitsDisc_renumber_last (D := A.diagram) hseg hlast hfirst hgin fun y hy =>
    hhullA y fun hin => hy (hgrange y hin)
  have hfitB' := fitsDisc_renumber_last (D := B.diagram) hsegB hlast' hfirst' hin' hout'
  let A₁ : Drawn W.link := ⟨renumber A.diagram σ, fun e => A.uncoloured e,
    MoveStep.crossingsApart_renumber A.apart σ, A.chart, MoveStep.draws_renumber A.draws σ⟩
  let B₁ : Drawn W'.link := ⟨renumber B.diagram σ', fun e => B.uncoloured e,
    MoveStep.crossingsApart_renumber B.apart σ', B.chart, MoveStep.draws_renumber B.draws σ'⟩
  refine ⟨A, B, σ, σ', A₁, B₁, c, x, r, r', _, _, n, ⟨hcol.radius_pos, hAB,
      touchesRimAtEnds_of_draws A.draws (crossesRim_slice hcol hsI hs) himg', hrimB, himg', hdiscB,
      fun y => ?_, fun q => ?_⟩, rfl, rfl,
    ⟨hr, agreeOutside_self hr A₁.uncoloured hfitA,
      touchesRimAtEnds_of_draws A₁.draws (hcrX hsI hs) himg,
      touchesRimAtEnds_of_draws A₁.draws (hcrX hsI hs) himg, himg, himg, isEmptyElim, isEmptyElim⟩,
    ⟨hr, agreeOutside_self hr B₁.uncoloured hfitB',
      touchesRimAtEnds_of_draws B₁.draws (hcrX htI ht) hBU,
      touchesRimAtEnds_of_draws B₁.draws (hcrX htI ht) hBU, hBU, hBU, isEmptyElim, isEmptyElim⟩,
    hdisj, ?_, ?_, fun y z hy hz => ?_⟩
  · show B.chart (A.chart.symm (planeProj (K.holeAt s y.1 y.2).1)) =
      planeProj (K.motion.spaceAt t (K.hole y.1 y.2).1)
    rw [← hspace y.1 y.2]
    refine (hB _ ?_).trans (M.spaceMap_shadow _).symm
    rw [K.holeAt_start]
    exact K.hole_notMem y.1 y.2
  · show B.chart '' (A.chart.symm '' (planeProj '' K.circleAt s q)) = _
    rw [← hcirc q, ← image_comp]
    refine (image_congr (g := M.planeMap) ?_).trans ?_
    · obtain ⟨i, hi, hout⟩ := K.circle_spec q
      rw [K.circleAt_start]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := hi.subset hz
      exact hB _ fun h => hout v (le_of_lt (α := ℝ) h)
    · simp only [image_image]
      exact image_congr fun z _ => (M.spaceMap_shadow _).symm
  · ext p
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, he'⟩ := hsegs.subset ⟨e, hnot he, rfl⟩
      rw [Prod.mk.injEq] at he'
      refine ⟨e', ?_, Prod.ext he'.1 he'.2⟩
      change InDisc B.diagram U e'
      rw [InDisc, ← he'.1, ← he'.2]
      exact he
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, he'⟩ := hsegs.superset ⟨e, hnot he, rfl⟩
      rw [Prod.mk.injEq] at he'
      refine ⟨e', ?_, Prod.ext he'.1 he'.2⟩
      change InDisc A.diagram U e'
      rw [InDisc, ← he'.1, ← he'.2]
      exact he
  · show A.diagram.numCrossings + (B.diagram.numCrossings - _) =
      B.diagram.numCrossings + (A.diagram.numCrossings - _)
    have hkA : Fintype.card {y // inU y} ≤ A.diagram.numCrossings := by
      simpa using Fintype.card_le_of_injective g hg
    have hkB : Fintype.card {y // inU y} ≤ B.diagram.numCrossings := by
      simpa using Fintype.card_le_of_injective g' hg'
    omega
  · change Fin A.diagram.numCrossings at y
    change Fin B.diagram.numCrossings at z
    have hlt : (y : ℕ) - (A.diagram.numCrossings - Fintype.card {y // inU y}) <
        Fintype.card {y // inU y} := by
      have : (y : ℕ) < A.diagram.numCrossings := y.2
      omega
    have e1 := hlast ⟨_, hlt⟩ y (Nat.add_sub_cancel' hy).symm
    have e2 := hlast' ⟨_, hlt⟩ z (by
      show (z : ℕ) = _ + ((y : ℕ) - (A.diagram.numCrossings - _))
      omega)
    have hcor := hcr (g ⟨_, hlt⟩) (g' ⟨_, hlt⟩) rfl (hlow _ (hgin _))
    show A.diagram.tail (A.diagram.overEdge (σ.symm y)) =
        B.diagram.tail (B.diagram.overEdge (σ'.symm z)) ∧
      A.diagram.head (A.diagram.overEdge (σ.symm y)) =
        B.diagram.head (B.diagram.overEdge (σ'.symm z)) ∧
      A.diagram.tail (A.diagram.underEdge (σ.symm y)) =
        B.diagram.tail (B.diagram.underEdge (σ'.symm z)) ∧
      A.diagram.head (A.diagram.underEdge (σ.symm y)) =
        B.diagram.head (B.diagram.underEdge (σ'.symm z))
    rw [e1, e2]
    exact hcor

end FloerLinks.LocalMaps

end
