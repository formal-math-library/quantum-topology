/-
Equivalences of pairs of cuts pass between surfaces that agree outside the disc.
-/
import Canon.FoamCategories.Ball.Proofs.LocalEquivs
import Canon.FoamCategories.Ball.Proofs.TwinExtensions

/-!
# Equivalences of surfaces that agree outside the disc

A pair of cuts of one surface is one of every surface with the same column that agrees with it
outside the open disc: motions of the two move the crossings, ends and circles outside alike.  So
an equivalence for every pair of cuts of the other surface is one for the pair.

## Main results

* `FloerLinks.LocalMaps.exists_cutAgreeing`: the pair of cuts of the other surface.
* `FloerLinks.LocalMaps.exists_isCutEquiv_of_agreeOff`: **equivalences pass over.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L₀ L₁ : Canon.Link} {T T' : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- **A pair of cuts of a surface is one of a surface that agrees outside the disc**, with the
same ends and circles, moved alike. -/
theorem exists_cutAgreeing (hag : AgreeOff T T' c r (Icc a b)) (hcol' : T'.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hX' : T'.IsSliceAt a X.link)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) :
    ∃ K' : T'.ColumnCut c r a b X.drawing Y.drawing,
      ∀ {N : ℕ} {φ : obj N X ⟶ obj N Y}, IsCutEquiv N K' φ → IsCutEquiv N K φ := by
  have hab := hcol'.lt.le
  have hbig : ∀ p ∈ T'.carrier, p.2 ∈ Icc a b →
      Canon.shadowPoint p ∈ Canon.openRoundDisc (0, 0) K.largeRadius := fun p hp hpt => by
    by_cases h : Canon.shadowPoint p ∈ Canon.openRoundDisc c r
    · exact K.roundDisc_subset (le_of_lt (α := ℝ) h)
    · exact K.shadow_mem hX hab ((hag.mem_carrier_iff hpt h).2 hp) hpt
  obtain ⟨M⟩ := hcol'.exists_motion hbig K.roundDisc_subset
  obtain ⟨hspace, hcircle⟩ := marks_moved_eq hag.symm hab hX' hX M K
  have hplane : ∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x) := fun x => by
    have h := K.isPiece.isHoleList (Fin.natAdd 1 x)
    rw [K.region_hole_outside] at h
    have hx : K.outside x ∉ Canon.openRoundDisc c r :=
      fun hlt => K.outside_notMem x (le_of_lt (α := ℝ) hlt)
    exact (hag.planeMap_eq_of_isSlotList hab hX K.motion M
      (fun u y => not_congr (M.mem_openRoundDisc_iff u y)) X.drawing h hx hx).symm
  refine ⟨K.withMotion M hplane (fun i j => (hspace i j).symm) (fun q => (hcircle q).symm),
    fun {N φ} h => ?_⟩
  have e₁ : (fun x : Σ i, Fin (K.numEnds i) => M.spaceMap (K.hole x.1 x.2).1) =
      fun x => K.motion.spaceMap (K.hole x.1 x.2).1 := funext fun x => (hspace x.1 x.2).symm
  have e₂ : (fun j => M.spaceMap '' K.circle j) = fun j => K.motion.spaceMap '' K.circle j :=
    funext fun q => (hcircle q).symm
  simpa only [IsCutEquiv, loc, ColumnCut.withMotion, e₁, e₂] using h

/-- **Equivalences pass between surfaces that agree outside the disc.** -/
theorem exists_isCutEquiv_of_agreeOff {N : ℕ} (hag : AgreeOff T T' c r (Icc a b))
    (hcol' : T'.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hX' : T'.IsSliceAt a X.link)
    (h : ∀ K' : T'.ColumnCut c r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K' φ)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) : ∃ φ, IsCutEquiv N K φ := by
  obtain ⟨K', hK'⟩ := exists_cutAgreeing hag hcol' hX hX' K
  exact (h K').imp fun _ => hK'

end FloerLinks.LocalMaps

end
