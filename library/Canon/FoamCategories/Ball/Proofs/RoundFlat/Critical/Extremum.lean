/-
A stage with one extremum: drawings of both ends, a flat map, a Morse event and the shape.
-/
import Canon.FoamCategories.Ball.Proofs.FlatEventValues
import Canon.FoamCategories.Ball.Proofs.MorseGenerators
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical.Caps
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical.Cone
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical.Levels
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Drawings
import Canon.FoamCategories.Ball.Proofs.TwinExtensions

/-!
# Births and deaths

A stage with one extremum in a small disc is the event of a diamond born or dead: the drawing of
the side with the circle is drawn again with a diamond, and the levels of the stage carry the cap
over it onto what is over the disc.

## Main results

* `FloerLinks.EventValues.exists_extremumStep`: **the step of a birth or a death.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawnCurves FoamCat.RoundCircle Set FloerLinks.LocalMaps
    Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X : DrawnLink} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c o : ℝ × ℝ} {r ρ : ℝ}

/-- A drawing read with period one. -/
theorem draws_toPeriodOne {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} :
    Draws D (Knot.Link.ofPeriodOne L.toPeriodOne (Equiv.refl _)) h ↔ Draws D L h := by
  rw [Knot.Link.ofPeriodOne_toPeriodOne]
  exact Iff.rfl

/-- A point within the diamond is inside a larger disc. -/
theorem mem_interior_of_taxi_le {x : ℝ × ℝ} {l : ℝ} (hlρ : l < ρ) (hx : taxi (x - o) ≤ l) :
    x ∈ interior (Canon.roundDisc o ρ) := by
  have h : taxi (x - o) < ρ := hx.trans_lt hlρ
  refine lt_mem_interior ?_
  simp only [taxi, Prod.fst_sub, Prod.snd_sub] at h
  nlinarith [abs_nonneg (x.1 - o.1), abs_nonneg (x.2 - o.2), sq_abs (x.1 - o.1),
    sq_abs (x.2 - o.2)]

/-- With a diamond inside a drawing what is over the disc is over the diamond. -/
theorem mem_planeProj_overDisc_iff {L : Canon.Link} {A : Drawn L} {D : GlFoam.DrawnDiagram}
    {l : ℝ} {ccw : Bool} {hl : 0 < l} {hD : MorseFlat.MissesDisc D (FoamCat.roundDisc o l)}
    (hlρ : l < ρ) (hA : A.diagram = MorseFlat.addDiamond o l D ccw hl hD)
    (hempty : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) (Canon.roundDisc o ρ))
    (hfit : FitsDisc D (Canon.roundDisc o ρ) D.numCrossings)
    (hfit' : FitsDisc A.diagram (Canon.roundDisc o ρ) D.numCrossings)
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r) (z : ℝ × ℝ) :
    z ∈ planeProj '' L.overDisc c r ↔ taxi (A.chart.symm z - o) = l := by
  obtain ⟨r₀, hlr, hsub, hDr⟩ := MorseFlat.exists_missesDisc_between hl hlρ hempty hfit
  have himage : z ∈ planeProj '' L.overDisc c r ↔
      A.chart.symm z ∈ Locality.insideSupport (Canon.roundDisc o ρ) A.diagram := by
    rw [← image_overDisc hL himg hfit']
    simp [drawnPoint]
  rw [himage, hA, ← MorseFlat.mem_discSupport_addDiamond (ccw := ccw) hl hlr hD hDr]
  simp only [Locality.insideSupport, discSupport, discSegments, mem_iUnion, mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨e, he, hq⟩
    refine ⟨_, ⟨e, ?_, rfl⟩, hq⟩
    change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e =>
      refine absurd ?_ (MorseFlat.not_inDisc_of_disjoint hempty e)
      change InDisc (MorseFlat.addDiamond o l D ccw hl hD) (FoamCat.roundDisc o ρ) _ at he
      show InDisc D (FoamCat.roundDisc o ρ) e
      simpa [InDisc, MorseFlat.addDiamond, MorseFlat.newTail,
        MorseFlat.newHead] using he
    | right j =>
      have h : ∀ (b : Bool) i, MorseFlat.place o l (corner (if b then i else -i)) ∈
          FoamCat.roundDisc o r₀ := fun b i =>
        interior_subset (MorseFlat.diamondPolygon_mem_interior hl hlr b i)
      have h' : ∀ i, MorseFlat.place o l (corner i) ∈ FoamCat.roundDisc o r₀ := fun i => h true i
      refine ⟨?_, ?_⟩ <;>
        simp only [MorseFlat.addDiamond, MorseFlat.newTail, MorseFlat.newHead,
            Fin.addCases_right] <;>
        cases ccw <;> exact h' _
  · rintro ⟨x, ⟨e, he, rfl⟩, hq⟩
    exact ⟨e, ⟨hsub he.1, hsub he.2⟩, hq⟩

/-- **The shape about an extremum**: a piece homeomorphic, fixing the rim, to a cap over a diamond
that the chart takes onto the level at the end has the shape of what is over the disc. -/
theorem isShaped_extremum {S : Knot.LinkCobordism X.link L} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
    (hS : IsFlatOver S V z₀) (hsub : Canon.roundDisc c r ⊆ interior V)
    (hcol : S.toSlab.IsColumn c r 0 1) {p : Canon.SpaceTime}
    (hp : p ∈ S.toSlab.columnPiece c r 0 1) (hpcrit : S.toSlab.IsCriticalPoint p)
    (honly : ∀ q ∈ S.toSlab.columnPiece c r 0 1, S.toSlab.IsCriticalPoint q → q = p)
    (hnorim : ∀ q ∈ S.toSlab.carrier, (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 ≠ r ^ 2)
    {e : ℝ} (he : e = 0 ∨ e = 1)
    (hempty : ∀ q ∈ S.toSlab.columnPiece c r 0 1, q.2 ≠ 1 - e)
    {W : Canon.Link} (hW : S.toSlab.IsSliceAt e W) {h₀ h₁ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hg : ∀ x, endMap h₀ h₁ (x, e) = (g x, e))
    (himg : h₀ '' Canon.roundDisc o ρ = Canon.roundDisc c r) {l : ℝ} (hl : 0 < l) (hlρ : l < ρ)
    (hover : ∀ z, z ∈ planeProj '' W.overDisc c r ↔ taxi (g.symm z - o) = l)
    {Z : Set (ℝ × ℝ)} (hZ : Z ⊆ (interior (Canon.roundDisc o ρ))ᶜ) {T T₀ : LocalTerm N}
    {φ ψ : Trace.Space → Trace.Space}
    (hφ : IsRelHomeomorph (pieceRim Z) T.support T₀.support φ ψ) {s : ℝ} (hs : 0 < s)
    (hs8 : s < 1 / 8)
    (hsupp : T₀.support =
      {x | x.2 ∈ uIcc (5 / 8) e ∧ taxi (x.1 - o) = l * min 1 (|x.2 - 5 / 8| / s)}) :
    IsShaped h₀ h₁ Z T {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ x.1 ∈ Canon.roundDisc c r ∧
      ∃ y, planeProj y = x.1 ∧ (y, x.2) ∈ S.carrier} := by
  obtain ⟨hcpt, hpP, ht, hrange, honlyP, q, hq, hend, hmem, hinj, hsurj⟩ :=
    hS.exists_extremumLevels hsub hcol hp hpcrit honly hnorim he hempty rfl
  have hat : ∀ x : EuclideanSpace ℝ (Fin 3),
      (x, e) ∈ S.toSlab.carrier ↔ x ∈ W.image := fun x => Set.ext_iff.1 hW.1 x
  have he01 : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  refine isShaped_of_relHomeomorph (isShaped_of_cone hl hs hs8 he hsupp hg
    (fun x hx hmem' => hZ hmem' (mem_interior_of_taxi_le hlρ hx)) ?_ hcpt hpP rfl ht hrange honlyP
    hq hend hmem hinj hsurj fun z => ?_) hφ
  · rintro ⟨y, u⟩ ⟨hu, hy, w, hw, hS'⟩ ⟨x, hx, hxy⟩
    simp only at hy hw hxy hS'
    refine hnorim (w, u) ⟨hS', hu⟩ ?_
    have h0 : y ∉ interior (Canon.roundDisc c r) := by
      rw [← himg, ← h₀.image_interior, ← hxy, h₀.injective.mem_set_image]
      exact hZ hx
    have hlt : ¬ (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 < r ^ 2 := fun h' => h0 (lt_mem_interior h')
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hw
    show (w 0 - c.1) ^ 2 + (w 1 - c.2) ^ 2 = r ^ 2
    rw [e₁, e₂]
    exact le_antisymm hy (not_lt.1 hlt)
  · rw [← hover]
    constructor
    · rintro ⟨-, hd, y, hy, hS'⟩
      exact ⟨y, ⟨(hat y).1 ⟨hS', he01⟩, show planeProj y ∈ _ from hy ▸ hd⟩, hy⟩
    · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
      exact ⟨he01, hd, y, rfl, ((hat y).2 hy).1⟩

/-- **The step of a birth or a death.** -/
theorem exists_extremumStep (hN : 2 ≤ N) (hρ : 0 < ρ)
    (hfit : FitsDisc X.diagram (Canon.roundDisc o ρ) X.diagram.numCrossings)
    (hrim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ))
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) {S : Knot.LinkCobordism X.link L}
    {V : Set (ℝ × ℝ)} {z₀ : ℝ} (hS : IsFlatOver S V z₀) (hone : IsOneCritical V 1 c r S) :
    ∃ (D₀ : GlFoam.DrawnDiagram) (hu₀ : D₀.IsUncoloured) (ha₀ : CrossingsApart D₀)
      (h₀ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd₀ : Draws D₀ X.link h₀)
      (D : GlFoam.DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D L h) (T : LocalTerm N)
      (F : GradedChainMap N D₀ D ((1 - (N : ℤ)) * 1)),
      AgreeOutside X.diagram D₀ (Canon.roundDisc o ρ) X.diagram.numCrossings ∧
      D₀.numCrossings = X.diagram.numCrossings ∧
      EqOn h₀ X.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsFlatMap (Canon.roundDisc o ρ) T F ∧
      IsMorseEvent (N := N) ⟨D₀, hu₀, ha₀, X.numComponents, X.link, h₀, hd₀⟩
        ⟨D, hu, ha, n, L, h, hd⟩ S o ρ 1 F c r ∧
      IsShaped h₀ h (rimPoints D₀ (Canon.roundDisc o ρ)) T
        (flatShadow (X := ⟨D₀, hu₀, ha₀, X.numComponents, X.link, h₀, hd₀⟩)
          (Y := ⟨D, hu, ha, n, L, h, hd⟩) S (Canon.roundDisc c r)) := by
  obtain ⟨hr, hsub, ⟨s, hs0, hsr, hrest⟩, hclean, hwindow⟩ := hone
  have hsq : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ hsr hs0 two_ne_zero
  have hgen := X.draws.2.1.choose_spec.isGeneric_toPeriodOne
  have hgen' := hP.choose_spec.isGeneric_toPeriodOne
  -- the column of the whole stage
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.roundDisc c s →
      ((x, t) ∈ S.toSlab.carrier ↔ x ∈ X.link.toPeriodOne.image) := fun t ht x hx => by
    rw [Knot.Link.image_toPeriodOne]
    exact ⟨fun h' => (hrest t ht x hx).1 h'.1, fun h' => ⟨(hrest t ht x hx).2 h', ht⟩⟩
  have hKd : Canon.roundDisc c s ⊆ Canon.openRoundDisc c r := fun x hx =>
    lt_of_le_of_lt (show _ ≤ s ^ 2 from hx) hsq
  have hcol : S.toSlab.IsColumn c r 0 1 := isColumn_of_resting hr zero_lt_one subset_rfl
    (isClosed_le (by fun_prop) continuous_const : IsClosed (Canon.roundDisc c s)) hKd hrest' hgen
    (IsSliceAt.isGenericOver_univ S.toSlab.slice_zero hgen)
    (IsSliceAt.isGenericOver_univ S.toSlab.slice_one hgen') hclean
  have hL := Adapted.crossesRim_slice hcol (left_mem_Icc.2 zero_le_one) S.toSlab.slice_zero
  have hL' := Adapted.crossesRim_slice hcol (right_mem_Icc.2 zero_le_one) S.toSlab.slice_one
  -- a drawing of the last link agreeing outside the disc
  have hS' : IsFlatOver S (Canon.roundDisc c s) z₀ := ⟨hrest, fun t ht x hx hxS =>
    hS.height t ht x (interior_subset (hsub (le_of_lt (α := ℝ) (hKd hx)))) hxS⟩
  let A : Drawn X.link.toPeriodOne :=
    ⟨X.diagram, X.uncoloured, X.apart, X.chart, draws_toPeriodOne.2 X.draws⟩
  obtain ⟨B, hAB, hrimB, heqB, hdiscB⟩ := exists_drawn_agreeingOutside hgen' hL hL'
    (hS'.agreesOn_toPeriodOne hr (Canon.isCompact_roundDisc c s)
      ⟨c, show (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 ≤ s ^ 2 by simp [sq_nonneg]⟩ hKd) A hρ hfit himg
  let Y₀ : DrawnLink :=
    ⟨B.diagram, B.uncoloured, B.apart, n, L, B.chart, draws_toPeriodOne.1 B.draws⟩
  have hX : S.toSlab.IsSliceAt 0 (MovieUnique.placed X).link := by
    exact S.toSlab.slice_zero
  have hY : S.toSlab.IsSliceAt 1 (MovieUnique.placed Y₀).link := by
    exact S.toSlab.slice_one
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
      (MovieUnique.placed Y₀).drawing
  obtain ⟨hwin, htan, -⟩ := hwindow S.toSlab S.toSlab.isPart_self hcol
  obtain ⟨hc, hc', -, hkind⟩ := htan hX hY K
  rcases hkind with ⟨-, hends, hcirc⟩ | ⟨h', -⟩
  swap
  · norm_num at h'
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  simp only [Canon.PictureRegion.ofDisc, Canon.PictureRegion.hole_mk,
    Canon.LinkCobordism.ColumnCut.discHole, Fin.append_left, Canon.PictureHole.map] at hU hU'
  obtain ⟨p, hp, hnd, honly, -⟩ := hwin.exists_critical
  -- nothing is over the rim
  have hnorim : ∀ q ∈ S.toSlab.carrier,
      (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 ≠ r ^ 2 := fun q hq hrad => by
    obtain ⟨i, u, hu⟩ : ∃ i u, (MovieUnique.placed X).link.curve i u = q.1 := by
      have := (hrest' q.2 (S.toSlab.mem_slab q hq) q.1 fun h' =>
        (show (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 < r ^ 2 from hKd h').ne hrad).1 hq
      simpa [MovieUnique.placed, Canon.Link.image] using this
    obtain ⟨j, -⟩ := hU.isPiece.isRimList.2.1 i u (by simpa [Canon.Link.shadow, hu] using hrad)
    exact isEmptyElim j
  have hover : ∀ {e : ℝ} {W : Canon.Link}, S.toSlab.IsSliceAt e W → W.overDisc c r = ∅ →
      ∀ q ∈ S.toSlab.columnPiece c r 0 1, q.2 ≠ e := fun {e W} hW h0 q hq hqe => by
    refine (h0.subset (show q.1 ∈ W.overDisc c r from ⟨hW.1.subset ?_, hq.2.1⟩)).elim
    show (q.1, e) ∈ S.toSlab.carrier
    exact hqe ▸ hq.1
  have hm : B.diagram.numCrossings = X.diagram.numCrossings := by
    exact numCrossings_eq_of_crossingless (A := (B : Drawn (MovieUnique.placed Y₀).link))
        hdiscB hAB.2.2.2.2.2.2.1
      hU'
  have hrest'' : ∃ s, 0 ≤ s ∧ s < r ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      planeProj x ∉ Canon.roundDisc c s → ((x, t) ∈ S.carrier ↔ x ∈ X.link.carrier) :=
    ⟨s, hs0, hsr, hrest⟩
  rcases hcirc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- a birth
    have h0 : (MovieUnique.placed X).link.overDisc c r = ∅ :=
      not_nonempty_iff_eq_empty.1 fun hne => (hU.numFreeCircles_pos hne).ne' h₁
    have hmiss := disjoint_of_overDisc_eq_empty (A := (A : Drawn (MovieUnique.placed X).link))
        himg h0
    obtain ⟨l, ccw, hl, hD, hlρ, H, hH, hdraw⟩ := MorseFlat.exists_diamondRedrawing hρ hAB rfl hm
      hmiss (fun _ => disjoint_of_isEmpty (A := (B : Drawn (MovieUnique.placed Y₀).link)) hdiscB
        hAB.2.2.2.2.2.2.1 hU')
      (fun e he => ⟨mem_interior_of_isEmpty (A := (B : Drawn (MovieUnique.placed Y₀).link))
          hdiscB hU'
          (left_mem_segment ℝ _ _) he.1,
        mem_interior_of_isEmpty (A := (B : Drawn (MovieUnique.placed Y₀).link)) hdiscB hU'
          (right_mem_segment ℝ _ _) he.2⟩)
      (exists_inDisc_of_circle (A := (B : Drawn (MovieUnique.placed Y₀).link)) hL' hdiscB
        hAB.2.2.2.2.2.2.1 hU' (one_pos.trans_le h₂.ge))
      (fun _ _ => reflTransGen_of_circle (A := (B : Drawn (MovieUnique.placed Y₀).link)) hL' hdiscB
        hAB.2.2.2.2.2.2.1 hU' h₂.le) B.draws
    let B' : Drawn L.toPeriodOne := ⟨_, MorseFlat.isUncoloured_addDiamond (ccw := ccw) hl hD
      X.uncoloured, MorseFlat.crossingsApart_addDiamond hl hD X.apart, H.trans B.chart, hdraw⟩
    have hA' := MorseFlat.agreeOutside_addDiamond_of_fitsDisc (ccw := ccw) hl hlρ hD hmiss hfit
      X.uncoloured
    have heq : EqOn X.chart B'.chart (interior (Canon.roundDisc o ρ))ᶜ := fun x hx => by
      show X.chart x = B.chart (H x)
      rw [hH x hx]
      exact (heqB hx).symm
    have himg' : B'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r :=
      (image_eq_of_eqOn_compl heq).symm.trans himg
    obtain ⟨t, T, T₀, F, φ, ψ, ht, ht8, hF, hFT, hpow, hsupp, hφ⟩ :=
      exists_isFlatMap_birthCap (N := N) (ccw := ccw) hN hl hlρ hD hmiss hfit X.uncoloured
    refine ⟨X.diagram, X.uncoloured, X.apart, X.chart, X.draws, B'.diagram, B'.uncoloured, B'.apart,
      B'.chart, draws_toPeriodOne.1 B'.draws, T, F, Adapted.agreeOutside_self hρ X.uncoloured hfit,
      rfl, eqOn_refl _ _, hF, ⟨hρ, hFT, hpow, hrim,
        MorseFlat.touchesRimAtEnds_addDiamond hl hlρ hD hmiss, himg, heq, hrest'', hclean,
        hwindow⟩, ?_⟩
    refine isShaped_extremum hS hsub hcol hp hnd.1 honly hnorim (e := 1) (.inr rfl)
      (fun q hq => by simpa using hover hX h0 q hq) S.toSlab.slice_one (g := B'.chart)
      (fun x => by simp [endMap]) himg hl hlρ
      (mem_planeProj_overDisc_iff (hl := hl) (hD := hD) (A := B') hlρ rfl hmiss hfit
          hA'.2.2.2.2.2.2.1 hL' himg')
      rimPoints_subset hφ ht ht8 (hsupp.trans (Set.ext fun x => ?_))
    simp only [MorseFlat.birthPiece, mem_ofPred_eq, uIcc_of_le (show (5 / 8 : ℝ) ≤ 1 by norm_num),
        mem_Icc]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, by rwa [abs_of_nonneg (by linarith)]⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, by rwa [abs_of_nonneg (by linarith)] at h₃⟩⟩
  · -- a death
    have h0 : (MovieUnique.placed Y₀).link.overDisc c r = ∅ :=
      not_nonempty_iff_eq_empty.1 fun hne => (hU'.numFreeCircles_pos hne).ne' h₂
    have hmiss := disjoint_of_overDisc_eq_empty (A := (B : Drawn (MovieUnique.placed Y₀).link))
        hdiscB h0
    obtain ⟨l, ccw, hl, hD, hlρ, H, hH, hdraw⟩ := MorseFlat.exists_diamondRedrawing hρ
      hAB.symm hm rfl hmiss
      (fun _ => disjoint_of_isEmpty (A := (A : Drawn (MovieUnique.placed X).link)) himg hfit hU)
      (fun e he => ⟨mem_interior_of_isEmpty (A := (A : Drawn (MovieUnique.placed X).link)) himg hU
          (left_mem_segment ℝ _ _) he.1,
        mem_interior_of_isEmpty (A := (A : Drawn (MovieUnique.placed X).link)) himg hU
          (right_mem_segment ℝ _ _) he.2⟩)
      (exists_inDisc_of_circle (A := (A : Drawn (MovieUnique.placed X).link)) hL himg hfit hU
        (one_pos.trans_le h₁.ge))
      (fun _ _ => reflTransGen_of_circle (A := (A : Drawn (MovieUnique.placed X).link))
          hL himg hfit hU h₁.le)
      A.draws
    have hfitB : FitsDisc B.diagram (Canon.roundDisc o ρ) B.diagram.numCrossings :=
      hm.symm ▸ hAB.2.2.2.2.2.2.1
    let A' : Drawn X.link.toPeriodOne := ⟨_, MorseFlat.isUncoloured_addDiamond (ccw := ccw) hl hD
      B.uncoloured, MorseFlat.crossingsApart_addDiamond hl hD B.apart, H.trans A.chart, hdraw⟩
    have hA' := MorseFlat.agreeOutside_addDiamond_of_fitsDisc (ccw := ccw) hl hlρ hD hmiss hfitB
      B.uncoloured
    have heq : EqOn A'.chart X.chart (interior (Canon.roundDisc o ρ))ᶜ := fun x hx =>
      show X.chart (H x) = X.chart x by rw [hH x hx]
    have himg' : A'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r :=
      (image_eq_of_eqOn_compl heq).trans himg
    obtain ⟨t, T, T₀, F, φ, ψ, ht, ht8, hF, hFT, hpow, hsupp, hφ⟩ :=
      exists_isFlatMap_deathCap (N := N) (ccw := ccw) hN hl hlρ hD hmiss hfitB B.uncoloured
    refine ⟨A'.diagram, A'.uncoloured, A'.apart, A'.chart, draws_toPeriodOne.1 A'.draws,
      B.diagram, B.uncoloured, B.apart, B.chart, draws_toPeriodOne.1 B.draws, T, F,
      hAB.trans (hm ▸ hA'), hm, heq, hF, ⟨hρ, hFT, hpow,
        MorseFlat.touchesRimAtEnds_addDiamond hl hlρ hD hmiss, hrimB, himg',
        heq.trans heqB.symm, hrest'', hclean, hwindow⟩, ?_⟩
    refine isShaped_extremum hS hsub hcol hp hnd.1 honly hnorim (e := 0) (.inl rfl)
      (fun q hq => by simpa using hover hY h0 q hq) S.toSlab.slice_zero (g := A'.chart)
      (fun x => by simp [endMap]) himg' hl hlρ
      (mem_planeProj_overDisc_iff (hl := hl) (hD := hD) (A := A') hlρ rfl
          hmiss hfitB hA'.2.2.2.2.2.2.1 hL himg')
      rimPoints_subset hφ ht ht8 (hsupp.trans (Set.ext fun x => ?_))
    simp only [MorseFlat.deathPiece, mem_ofPred_eq, uIcc_of_ge (show (0 : ℝ) ≤ 5 / 8 by norm_num),
        mem_Icc]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, by
        rwa [abs_of_nonpos (by linarith), neg_sub]⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, by rwa [abs_of_nonpos (by linarith), neg_sub] at h₃⟩⟩

end FloerLinks.EventValues

end
