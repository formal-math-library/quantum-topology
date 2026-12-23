/-
Columns of isotopy windows are rigid.
-/
import Canon.FoamCategories.Ball.Proofs.HeldIsotopy
import Canon.FoamCategories.Ball.Proofs.MoveEquivs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut

/-!
# Rigidity of isotopy windows

A column whose disc is an isotopy window has no critical point over its time, so on a fine surface
it has an equivalence.  Where it takes all the time and the slices rest outside the disc, a fine
surface nearby has one of the same cuts.  The last slice descends, so it is rigid over the disc,
and the equivalence passes this to the pair.

## Main results

* `FloerLinks.LocalMaps.exists_isCutEquiv_of_regular`, `exists_isCutEquiv_of_resting`: columns
  without critical points have equivalences.
* `FloerLinks.LocalMaps.hasWindowRigidity`: **isotopy windows are rigid columns.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- Over the time of an isotopy window that is a column the surface has no critical point. -/
theorem not_isCriticalPoint_of_isIsotopyWindow {a b : ℝ} (hcol : T.IsColumn c r a b)
    (hwin : T.IsIsotopyWindow c r a b) {p : Canon.SpaceTime} (hp : p ∈ T.carrier)
    (hpt : p.2 ∈ Icc a b) : ¬ T.IsCriticalPoint p := by
  by_cases hin : Canon.shadowPoint p ∈ Canon.openRoundDisc c r
  · exact hwin.regular p ⟨hp, le_of_lt (α := ℝ) hin, hpt⟩
  · exact ((hcol.generic_outside p.2 hpt).1 p ⟨hp, rfl, hin⟩).1

/-- **A column of a fine surface without critical points over its time has an equivalence**, if
some small columns about moves have them. -/
theorem exists_isCutEquiv_of_regular (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hS : HasSmallMoveEquivs N) {a b : ℝ} (hfine : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) : ∃ φ, IsCutEquiv N K φ :=
  exists_isCutEquiv_of_eventEquivs hC hL hA hT hR hfine hcol hX hY (fun τ hτ hn δ hδ => by
    rcases hfine.event τ (hcol.subset hτ) hn with ⟨p, rfl, hp, -⟩ |
      ⟨a₁, b₁, F, s, hF, hs, hst, hkind⟩
    · exact absurd hp.1 (hreg p hp.1.1 hτ)
    · exact hS hfine (hcol.subset hτ) hn hF hs hst hkind δ hδ) K

/-- Having an equivalence does not depend on the motion between the two cuts. -/
theorem isCutEquiv_withMotion {a b : ℝ} {K₀ K₁ : Canon.Link} {S : Canon.LinkCobordism K₀ K₁}
    {K : T.ColumnCut c r a b X.drawing Y.drawing}
    (M : S.ColumnMotion c r (0, 0) K.largeRadius a b)
    (hplane : ∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, M.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ q, M.spaceMap '' K.circle q = K.motion.spaceMap '' K.circle q)
    {φ : obj N X ⟶ obj N Y} :
    IsCutEquiv N (K.withMotion M hplane hspace hcircle) φ ↔ IsCutEquiv N K φ := by
  have e₁ : (fun x : Σ i, Fin (K.numEnds i) => M.spaceMap (K.hole x.1 x.2).1) =
      fun x => K.motion.spaceMap (K.hole x.1 x.2).1 := funext fun x => hspace x.1 x.2
  have e₂ : (fun j => M.spaceMap '' K.circle j) = fun j => K.motion.spaceMap '' K.circle j :=
    funext hcircle
  refine and_congr (loc_withMotion M hplane hspace hcircle) ?_
  show (∃ ψ, IsLocalBetween Y X c r (fun x : Σ i, Fin (K.numEnds i) =>
      M.spaceMap (K.hole x.1 x.2).1) (fun x => (K.hole x.1 x.2).1)
      (fun j => M.spaceMap '' K.circle j) K.circle 0 ψ ∧ φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _) ↔ _
  rw [e₁, e₂]

/-- **A column over all the time without critical points, with slices at rest outside its disc, has
an equivalence.** -/
theorem exists_isCutEquiv_of_resting (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hS : HasSmallMoveEquivs N) (hcol : T.IsColumn c r 0 1) (hX : T.IsSliceAt 0 X.link)
    (hY : T.IsSliceAt 1 Y.link)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ X.link.image))
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      Canon.shadowPoint p ∈ Canon.roundDisc c r → ¬ T.IsCriticalPoint p)
    (K : T.ColumnCut c r 0 1 X.drawing Y.drawing) : ∃ φ, IsCutEquiv N K φ := by
  obtain ⟨ε₁, hε₁, hreg'⟩ := exists_stable_regular (T := T) hcol.lt.le hreg
  obtain ⟨ε₂, hε₂, hnear⟩ := K.exists_nearby_motion hcol hrest
  obtain ⟨w, hw, hfirst⟩ := exists_shift_forall_isFine (fun _ : Unit => T)
    (fun _ => hcol.generic_start) (fun _ => hcol.generic_end) (lt_min hε₁ hε₂)
  obtain ⟨G, -, hcar, -, hfine⟩ := hfirst ()
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), ∀ z, (z, t) ∈ G.carrier ↔ (z, t) ∈ T.carrier := by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (G.slice_zero.1.trans T.slice_zero.1.symm) z
    · exact Set.ext_iff.1 (G.slice_one.1.trans T.slice_one.1.symm) z
  obtain ⟨hGcol, M, h₁, h₂, h₃⟩ := hnear w (hw.mono (min_le_right _ _)) G hcar hends
  have hGreg : ∀ p ∈ G.carrier, p.2 ∈ Icc (0 : ℝ) 1 → ¬ G.IsCriticalPoint p := fun p hp hpt => by
    by_cases hin : Canon.shadowPoint p ∈ Canon.openRoundDisc c r
    · exact hreg' w (hw.mono (min_le_left _ _)) G hcar 0 1
        (by simpa using hε₁.le) (by simpa using hε₁.le) p hp hpt (le_of_lt (α := ℝ) hin)
    · exact ((hGcol.generic_outside p.2 hpt).1 p ⟨hp, rfl, hin⟩).1
  have hG₀ : G.IsSliceAt 0 X.link := IsSliceAt.transfer (L := L₀) T.slice_zero hX G.slice_zero
  have hG₁ : G.IsSliceAt 1 Y.link := IsSliceAt.transfer (L := L₁) T.slice_one hY G.slice_one
  obtain ⟨φ, hφ⟩ := exists_isCutEquiv_of_regular hC hL hA hT hR hS hfine hGcol hG₀ hG₁ hGreg
    (K.withMotion M h₁ h₂ h₃)
  exact ⟨φ, (isCutEquiv_withMotion M h₁ h₂ h₃).1 hφ⟩

/-- **Columns of isotopy windows are rigid**, where descending slices are. -/
theorem hasWindowRigidity (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hS : HasSmallMoveEquivs N)
    (hdesc : ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ},
      W.link.DescendingArcs c r n → IsRigidSlice N W c r) : HasWindowRigidity N := by
  intro L₀ L₁ T c r a b X Y hcol hwin hkind hX hY K
  obtain ⟨φ, hφ⟩ : ∃ φ, IsCutEquiv N K φ := by
    rcases hkind with hfine | ⟨rfl, rfl, hrest⟩
    · exact exists_isCutEquiv_of_regular hC hL hA hT hR hS hfine hcol hX hY
        (fun _ hp hpt => not_isCriticalPoint_of_isIsotopyWindow hcol hwin hp hpt) K
    · exact exists_isCutEquiv_of_resting hC hL hA hT hR hS hcol hX hY hrest
        (fun _ hp hpt _ => not_isCriticalPoint_of_isIsotopyWindow hcol hwin hp hpt) K
  have hb : b ∈ Icc a b := right_mem_Icc.2 hwin.lt.le
  obtain ⟨n, ⟨arcs⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs hwin.descending_end hY
    hwin.radius_pos (fun p hp hpt => hwin.rim_transverse p hp (hpt.symm ▸ hb))
    (fun p hp q hq hpt => hwin.rim_injective p hp q hq (hpt.symm ▸ hb))
  obtain ⟨A, B, o, ρ, m, hAB⟩ := hA.exists_pair hcol hX hY K
  exact ⟨A, B, o, ρ, m, hAB,
    isRigidAt_of_isLocalEquiv hC hT hcol hX hY ((isLocalEquiv_ends hcol hX hY).2 hφ) (hdesc arcs)
      hAB⟩

end FloerLinks.LocalMaps

end
