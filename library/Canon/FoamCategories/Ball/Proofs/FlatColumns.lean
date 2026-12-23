/-
Values over columns inside flat windows carry the sided powers.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.FoamCategories.Ball.Proofs.PowerNormal
import Canon.FoamCategories.Ball.Proofs.SidedPowers
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler

/-!
# Columns inside flat windows

Over the disc of a flat window nothing crosses, and the events inside are isotopies, saddles and
either births or deaths.  The map of each carries the power of the root value from the side of the
window, so in adapted drawings the value over a column of the disc is a tangle map of the degree
that the Euler characteristic below changes by, with the sided power of this degree.

## Main definitions

* `FloerLinks.LocalMaps.HasSidedGenerators`: generators of Morse columns with sided powers.
* `FloerLinks.LocalMaps.HasComparisonPowers`: comparisons are balanced.

## Main results

* `FloerLinks.LocalMaps.hasComparisonPowers`: comparisons are balanced for `2 ≤ N`.
* `FloerLinks.LocalMaps.numCrossings_eq_of_isFlatWindow`: drawings have no crossing in the disc
  of a flat window.
* `FloerLinks.LocalMaps.exists_isLocalBy_sided`: **values over columns inside flat windows.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Columns with the tangles of a Morse event have generators that carry the monochrome functional
where the tangle at the start has no circle, and the cycle where that at the end has none. -/
def HasSidedGenerators (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.HasMorseTangles c r a b d →
    T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
    ∀ K : T.ColumnCut c r a b X.drawing Y.drawing,
      ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
        SectionsAdapted K a b A B o ρ m ∧
        ∃ f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * d),
          TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal d f ∧
          ((K.tangle K.discHole).numFreeCircles = 0 → IsSidedNormal true d f) ∧
          ((K.tangle' K.discHole).numFreeCircles = 0 → IsSidedNormal false d f)

/-- Comparisons of drawings of a link in general position are classes of balanced maps. -/
def HasComparisonPowers (N : ℕ) : Prop :=
  ∀ {L : Canon.Link}, L.IsGeneric → ∀ {A B : Drawn L} {φ : A.kom N ⟶ B.kom N},
    IsComparison A B φ →
      ∃ F : GradedChainMap N A.diagram B.diagram 0, FoamKom.homMk F = φ ∧ IsPowerNormal 0 F

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W W' : Canon.DrawnDiagram} {side : Bool}

/-- For two or more pigments comparisons are classes of balanced maps. -/
theorem hasComparisonPowers (hN : 2 ≤ N) : HasComparisonPowers N := by
  intro L _ A B φ h
  induction h with
  | @step A B ψ σ F H hF hH hdraw h0 h1 =>
    exact ⟨F, rfl, isPowerNormal_of_isTracingMap hN hF⟩
  | refl A =>
    exact ⟨FoamKom.identity N A.diagram, FoamKom.homMk_identity _,
      isPowerNormal_of_isRootBalanced hN A.uncoloured A.uncoloured rfl
        (TangleMaps.isRootBalanced_identity A.diagram)⟩
  | @trans A B C φ χ _ _ ih ih' =>
    obtain ⟨F, rfl, hF⟩ := ih
    obtain ⟨G, rfl, hG⟩ := ih'
    refine ⟨FoamKom.compose F G, FoamKom.homMk_compose (Y := B.kom N) _ _, ?_⟩
    simpa using hF.compose B.uncoloured C.uncoloured (.inl rfl) hG

/-- Drawings have no crossing in the disc of a flat window. -/
theorem numCrossings_eq_of_isFlatWindow (h : T.IsFlatWindow c r a b) {τ : ℝ} (hτ : τ ∈ Icc a b)
    (hW : T.IsSliceAt τ W.link) {A : Drawn W.link} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hU : Convex ℝ U) (hdisc : A.chart '' U = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram U m) : A.diagram.numCrossings = m := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) hfit.1
  set i : Fin A.diagram.numCrossings := ⟨m, hlt⟩
  obtain ⟨⟨hot, hoh⟩, -⟩ := hfit.2.2.2 i le_rfl
  obtain ⟨p, ⟨hp₁, hp₂⟩, -⟩ := Placement.exists_crossPoint i
  have hpd : A.chart p ∈ Canon.roundDisc c r :=
    hdisc ▸ mem_image_of_mem A.chart (hU.segment_subset hot hoh hp₁)
  rw [segment_eq_image_lineMap] at hp₁ hp₂
  obtain ⟨s, hs, es⟩ := hp₁
  obtain ⟨s', hs', es'⟩ := hp₂
  obtain ⟨-, -, comp, u, hu, -, -, hover⟩ := A.draws
  have h₁ := (hu (A.diagram.overEdge i)).2.2 s hs
  have h₂ := (hu (A.diagram.underEdge i)).2.2 s' hs'
  have hlt' := hover i s hs s' hs' (es.trans es'.symm)
  rw [es] at h₁
  rw [es'] at h₂
  have hmem : ∀ j θ, planeProj (Knot.Link.ofPeriodOne W.link (Equiv.refl _) j θ) = A.chart p →
      ((Knot.Link.ofPeriodOne W.link (Equiv.refl _) j θ, τ) : Canon.SpaceTime) ∈
        T.columnPiece c r a b := fun j θ e =>
    ⟨hW.1.symm.subset (mem_iUnion.2 ⟨_, _, (Knot.Link.ofPeriodOne_apply _ _ _ _).symm⟩),
      (e ▸ hpd :
        planeProj (Knot.Link.ofPeriodOne W.link (Equiv.refl _) j θ) ∈ Canon.roundDisc c r), hτ⟩
  have key := h.injOn (hmem _ _ h₁) (hmem _ _ h₂) (Prod.ext (h₁.trans h₂.symm) rfl)
  exact hlt'.ne' (congrArg (fun q : Canon.SpaceTime => q.1 2) key)

/-- A comparison before and one after keep the sided power of a class. -/
theorem IsSidedNormal.of_comparisons (hQ : HasComparisonPowers N)
    {L L' : Canon.Link} (hL : L.IsGeneric) (hL' : L'.IsGeneric) {A A' : Drawn L}
    {B B' : Drawn L'} {d : ℤ} {f : GradedChainMap N A.diagram B.diagram d}
    {f' : GradedChainMap N A'.diagram B'.diagram d} {α : A'.kom N ⟶ A.kom N}
    {β : B.kom N ⟶ B'.kom N} (hα : IsComparison A' A α) (hβ : IsComparison B B' β)
    (e : FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) f' =
      α ≫ FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β)
    {k : ℤ} (hf : IsSidedNormal side k f) : IsSidedNormal side k f' := by
  obtain ⟨u, rfl, hu⟩ := hQ hL hα
  obtain ⟨v, rfl, hv⟩ := hQ hL' hβ
  rw [← FoamKom.homMk_compose (Y := B.kom N), ← FoamKom.homMk_compose (Y := A.kom N)] at e
  simpa using ((hu.isSidedNormal side).compose A.uncoloured
    (hf.compose B.uncoloured (hv.isSidedNormal side))).of_isHomotopic (FoamKom.homMk_eq_iff.1 e)

section Sections

variable {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}

variable {S : K.Section s W} {S' : K.Section t W'}

/-- A local morphism of degree zero has both sided powers. -/
theorem isLocalBy_sided_of_locS_zero {φ : obj N W ⟶ obj N W'} (h : locS N S S' 0 φ) :
    IsLocalBy (sidedNormal N side) K s t 0 φ := fun A B o ρ m had =>
  let ⟨f, α, β, hf, hp, hα, hβ, e⟩ := h A B o ρ m had
  ⟨f, α, β, hf, hp.isSidedNormal side, hα, hβ, e⟩

/-- Morphisms with sided powers compose, the degrees adding. -/
theorem isLocalBy_sided_comp (hC : HasComparisons N) (hA : HasAdaptedDrawings)
    (hT : HasTangleAlgebra N) {u : ℝ} {W'' : Canon.DrawnDiagram} (S : K.Section s W)
    (S' : K.Section t W') (S'' : K.Section u W'') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hst : s ≤ t) (htu : t ≤ u) {e e' : ℤ}
    {φ : obj N W ⟶ obj N W'} {ψ : obj N W' ⟶ obj N W''}
    (hφ : IsLocalBy (sidedNormal N side) K s t e φ)
    (hψ : IsLocalBy (sidedNormal N side) K t u e' ψ) :
    IsLocalBy (sidedNormal N side) K s u (e + e') (φ ≫ ψ) := by
  intro A C o ρ m h
  obtain ⟨B, h₁, h₂⟩ := hA.exists_middle S S' S'' hcol hX hst htu h
  obtain ⟨f, α, β, hf, hp, hα, hβ, ef⟩ := hφ A B o ρ m h₁
  obtain ⟨g, β', γ, hg, hq, hβ', hγ, eg⟩ := hψ B C o ρ m h₂
  obtain rfl := hC.unique W'.drawing.generic hβ hβ'
  obtain ⟨F, hF, hFp, eF⟩ := exists_recastBy (sidedNormal N side)
    (show (1 - (N : ℤ)) * e + (1 - (N : ℤ)) * e' = (1 - (N : ℤ)) * (e + e') by ring) rfl
    (hT.compose h₁.rim' hf hg) (IsSidedNormal.compose B.uncoloured hp hq)
  refine ⟨F, α, γ, hF, hFp, hα, hγ, ?_⟩
  rw [eF, FoamKom.homMk_compose (Y := B.kom N), Category.assoc, eg, ← Category.assoc, ef,
    Category.assoc]

end Sections

/-- On the side without deaths a column inside a flat window has no circle at the start, on the
other none at the end. -/
theorem numFreeCircles_eq_zero_of_side
    (hside : ∀ p ∈ T.columnPiece c r a b,
      if side then ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) T.carrier p)
    {c' : ℝ × ℝ} {r' s t : ℝ} {d : ℤ} (hel : T.IsElementaryColumn c' r' s t d)
    (hsub : Canon.roundDisc c' r' ⊆ Canon.roundDisc c r) (hst : Icc s t ⊆ Icc a b)
    (hs : T.IsSliceAt s W.link) (ht : T.IsSliceAt t W'.link)
    (K : T.ColumnCut c' r' s t W.drawing W'.drawing) :
    if side then (K.tangle K.discHole).numFreeCircles = 0
    else (K.tangle' K.discHole).numFreeCircles = 0 := by
  have h₀ := K.isFilling K.discHole
  have h₁ := K.isFilling' K.discHole
  simp only [Canon.PictureRegion.ofDisc, Canon.PictureRegion.hole_mk, ColumnCut.discHole,
    Fin.append_left, Canon.PictureHole.map] at h₀ h₁
  rcases hel.kind with ⟨-, hiso⟩ | ⟨hM, -⟩
  · cases side
    · exact Nat.le_zero.1 (hiso.descending_end.isDescendingOver.numFreeCircles_le ht h₁)
    · exact Nat.le_zero.1 (hiso.descending_start.isDescendingOver.numFreeCircles_le hs h₀)
  obtain ⟨p, hp, -, -, hcase⟩ := hM.exists_critical
  have hs' := hside p ⟨hp.1, hsub hp.2.1, hst hp.2.2⟩
  rcases hcase with ⟨hmin, ha, hb⟩ | ⟨hmax, ha, hb⟩ | ⟨-, -, ha, hb⟩ <;> cases side
  exacts [absurd hmin hs', Nat.le_zero.1 (ha.isDescendingOver.numFreeCircles_le hs h₀),
    Nat.le_zero.1 (hb.isDescendingOver.numFreeCircles_le ht h₁), absurd hmax hs',
    Nat.le_zero.1 (hb.isDescendingOver.numFreeCircles_le ht h₁),
    Nat.le_zero.1 (ha.isDescendingOver.numFreeCircles_le hs h₀)]

/-- **Values over columns inside a window of one side**, without deaths or without births, are
tangle maps in adapted drawings, of the degree that the Euler characteristic below changes by, with
the sided power. -/
theorem exists_isLocalBy_sided (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasTransport N) (hQ : HasComparisonPowers N) (hS : HasSidedGenerators N)
    (hfine : T.IsFine)
    (hside : ∀ p ∈ T.columnPiece c r a b,
      if side then ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) T.carrier p)
    {u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b) (hcol : T.IsColumn c r u v)
    (hX : T.IsSliceAt u X.link) (hY : T.IsSliceAt v Y.link)
    (K : T.ColumnCut c r u v X.drawing Y.drawing) :
    ∃ δ > 0, ∀ φ, (ColumnRule.theory (obj N) (loc N) (rel N)).HasValueWithin T
        (T.IsSmallColumn δ 0) u X v Y φ →
      ∃ e, (∀ χ, Canon.HasEulerChar (T.below u) χ → Canon.HasEulerChar (T.below v) (χ + e)) ∧
        IsLocalBy (sidedNormal N side) K u v e φ := by
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hclosed := isLocalClosed hC hL hA hT hasCarriers hR
  obtain ⟨δ₁, hδ₁, hinner⟩ := hcol.exists_small_inner hfine
  obtain ⟨δ₂, hδ₂, htangles⟩ := hfine.exists_small_morseTangles
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ hφ => ?_⟩
  refine K.discInduction (Θ := ColumnRule.theory (obj N) (loc N) (rel N))
    (ColumnRule.isLawful_theory hlaw) hcol hX hY
    (fun {s t _ _} _ _ f => ∃ e,
      (∀ χ, Canon.HasEulerChar (T.below s) χ → Canon.HasEulerChar (T.below t) (χ + e)) ∧
        IsLocalBy (sidedNormal N side) K s t e f)
    ?comp ?redraw ?missed ?step
    (fun {c' r' s t} hP' hr' has htb =>
      hinner (hP'.mono (min_le_left _ _) le_rfl) hr' has htb) hφ
  case comp =>
    intro s t w W W' W'' S S' S'' f f' hst htw ⟨e, hχ, hf⟩ ⟨e', hχ', hf'⟩
    refine ⟨e + e', fun χ h => ?_, isLocalBy_sided_comp hC hA hT S S' S'' hcol hX hst htw hf hf'⟩
    rw [← add_assoc]
    exact hχ' _ (hχ χ h)
  case redraw =>
    intro t W W' S S' M hM g hg
    exact ⟨0, fun χ h => by rwa [add_zero],
      isLocalBy_sided_of_locS_zero (hclosed.redraw S S' hM hg)⟩
  case missed =>
    intro s t c' r' W W' S S' hcol' hgen' K' hout g hg
    exact ⟨0, fun χ h => by
      rw [add_zero]
      exact hasEulerChar_below_of_regular hcol'.lt.le hcol'.subset
        (fun p hp hpt => ((hgen' _ hpt).1 p ⟨hp, rfl, mem_univ _⟩).1) h,
      isLocalBy_sided_of_locS_zero (hclosed.missed S S' hcol hX hcol' hgen' K' hout hg.1)⟩
  case step =>
    intro s t c' r' d W W' S S' hsm hel hin K' g hg
    refine ⟨d, fun χ h => hel.hasEulerChar_below hfine h, ?_⟩
    have hshrink := hclosed.shrink S S' hcol hX hel.toIsColumn hin K' hg.1
    rcases hel.kind with ⟨rfl, -⟩ | ⟨hM, -⟩
    · exact isLocalBy_sided_of_locS_zero hshrink
    obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
    have htan : T.HasMorseTangles c' r' s t d :=
      (htangles (hsm.mono (min_le_right _ _) le_rfl)).resolve_left
        (fun hreg => hreg p hp.1 hp.2.2 hnd.1) hel
    obtain ⟨A₀, B₀, o₀, ρ₀, m₀, had₀, f₀, hf₀, hf₀p, hf₀t, hf₀f⟩ :=
      hS hel.toIsColumn htan S.isSliceAt S'.isSliceAt K'
    have hst : Icc s t ⊆ Icc a b :=
      Icc_subset_Icc (hau.trans S.time_mem.1) (S'.time_mem.2.trans hvb)
    have hsided : IsSidedNormal side d f₀ := by
      have hz := numFreeCircles_eq_zero_of_side hside hel
        (hin.trans fun x hx => le_of_lt (α := ℝ) hx) hst S.isSliceAt S'.isSliceAt K'
      cases side
      exacts [hf₀f hz, hf₀t hz]
    obtain ⟨α₀, hα₀⟩ := hC.exists_comparison W.drawing.generic (drawn W) A₀
    let i := comparisonIso hC W'.drawing.generic (drawn W') B₀
    have hi := isComparison_comparisonIso hC W'.drawing.generic (drawn W') B₀
    obtain rfl : α₀ ≫ FoamKom.homMk f₀ ≫ i.inv = g :=
      hg.2 _ (loc_of_pair hP hel.toIsColumn S.isSliceAt S'.isSliceAt had₀ hf₀ hf₀p hα₀ hi
        (by simp [i]))
    intro A B o ρ m h
    obtain ⟨f, α, β, hf, -, hα, hβ, e⟩ := hshrink A B o ρ m h
    obtain ⟨α', hα'⟩ := hC.exists_comparison W.drawing.generic A A₀
    obtain ⟨β', hβ'⟩ := hC.exists_comparison W'.drawing.generic B₀ B
    refine ⟨f, α, β, hf, hsided.of_comparisons hQ W.drawing.generic
      W'.drawing.generic
      hα' hβ' ?_, hα, hβ, e⟩
    obtain rfl : α₀ = α ≫ α' := hC.unique W.drawing.generic hα₀ (hα.trans hα')
    obtain rfl : β = i.hom ≫ β' := hC.unique W'.drawing.generic hβ (hi.trans hβ')
    let j := comparisonIso hC W.drawing.generic (drawn W) A
    obtain rfl : α = j.hom :=
      hC.unique W.drawing.generic hα (isComparison_comparisonIso hC W.drawing.generic _ _)
    rw [← cancel_epi j.hom, ← e]
    simp [i]

end FloerLinks.LocalMaps

end
