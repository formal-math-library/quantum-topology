/-
The readings of the birth and of the death of a circle.
-/
import Canon.Bridge.Proofs.BarNatan.BornCircle
import Canon.Bridge.Proofs.BarNatan.DressedEntries
import Canon.Bridge.Proofs.BarNatan.RelabelStep
import Canon.Bridge.Proofs.BarNatan.ShownStep
import Canon.Lemmas.BarNatan.ActEntry
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps

/-!
# Births and deaths

The birth of a circle in an empty hole is read on the codes as the birth of a free circle followed
by a relabelling, the death as the relabelling backwards followed by the death.

## Main results

* `BarNatan.MovieStep.hasReading_birth`, `hasReading_death`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Canon.LinkHomology

/-- A renumbering that keeps the order reverses no pair. -/
theorem inversionsOn_of_strictMono {m n : ℕ} {e : Fin m → Fin n} (he : StrictMono e)
    (B : Finset (Fin m)) : inversionsOn e B = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg fun h => (he h.1).asymm h.2

/-- A free circle more keeps a code planar. -/
theorem isPlanar_ofLinkDiagram_addCircle {D : LinkDiagram}
    (h : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar :=
  (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram D.addCircle).toUnorientedVirtualTangleDiagram)).1
      (UnorientedDiagram.IsPlanar.addCircle (D := D.toUnorientedDiagram)
        (isPlanar_of_ofLinkDiagram h))

open CategoryTheory Canon.BarNatan

variable {D E : LinkDiagram} (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hC : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar)
  (hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar) (M : D.addCircle.Relabelling E)

/-- The entries of a birth followed by a relabelling that keeps the order of the crossings. -/
theorem birthEntry_comp_relabelEntry (hM : StrictMono M.crossing) (S : Finset (Fin D.numCrossings))
    (S₂ : Finset (Fin D.numCrossings)) :
    MovieStep.relabelEntry ℤ hD hD (identityRelabelling D) S
          (S.image (identityRelabelling D).crossing) ≫
        MovieStep.birthEntry ℤ hD hC (S.image (identityRelabelling D).crossing) S₂ ≫
          MovieStep.relabelEntry ℤ hC hE M S₂ (S₂.image M.crossing) =
      if S₂.image M.crossing = S.image M.crossing then
        pointSurface ℤ hD hE S (S₂.image M.crossing) fun p q => q = M.point (keptPoint D p)
      else 0 := by
  classical
  rw [MovieStep.relabelEntry_image, MovieStep.relabelEntry_image,
    inversionsOn_of_strictMono (e := M.crossing) hM,
    inversionsOn_of_strictMono (e := (identityRelabelling D).crossing) strictMono_id, pow_zero,
    one_smul, one_smul]
  unfold MovieStep.birthEntry
  by_cases h : S₂ = S
  · subst h
    rw [if_pos rfl, if_pos (show S₂ = S₂.image (identityRelabelling D).crossing from
      Finset.image_id.symm)]
    refine (congrArg (pointSurface ℤ hD hD _ _ _ ≫ ·)
      (pointSurface_comp_relabel ℤ hD hC hE M _ _ _ _)).trans ?_
    rw [relabel_comp_pointSurface]
    congr 1
    funext p q
    rcases p with x | k <;> simp [identityRelabelling, LinkDiagram.Relabelling.point]
  · rw [if_neg fun e => h (Finset.image_injective M.crossing.injective e),
      if_neg fun e : S₂ = S.image (identityRelabelling D).crossing => h (e.trans Finset.image_id),
      Limits.zero_comp, Limits.comp_zero]

/-- The entries of a relabelling that keeps the order of the crossings followed by a death. -/
theorem relabelEntry_comp_deathEntry (M' : E.Relabelling D.addCircle)
    (hM : StrictMono M'.crossing) (S : Finset (Fin E.numCrossings))
    (S₂ : Finset (Fin D.numCrossings)) :
    MovieStep.relabelEntry ℤ hE hC M' S (S.image M'.crossing) ≫
        MovieStep.deathEntry ℤ hD hC (S.image M'.crossing) S₂ ≫
          MovieStep.relabelEntry ℤ hD hD (identityRelabelling D) S₂
            (S₂.image (identityRelabelling D).crossing) =
      if S₂.image (identityRelabelling D).crossing = S.image M'.crossing then
        pointSurface ℤ hE hD S (S₂.image (identityRelabelling D).crossing)
          fun p q => M'.point p = keptPoint D q
      else 0 := by
  classical
  rw [MovieStep.relabelEntry_image, MovieStep.relabelEntry_image,
    inversionsOn_of_strictMono (e := M'.crossing) hM,
    inversionsOn_of_strictMono (e := (identityRelabelling D).crossing) strictMono_id, pow_zero,
    one_smul, one_smul]
  unfold MovieStep.deathEntry
  by_cases h : S₂ = S.image M'.crossing
  · subst h
    rw [if_pos rfl, if_pos (show (S.image M'.crossing).image (identityRelabelling D).crossing =
      S.image M'.crossing from Finset.image_id)]
    refine (congrArg (pointSurface ℤ hE hC _ _ _ ≫ ·)
      (pointSurface_comp_relabel ℤ hC hD hD (identityRelabelling D) _ _ _ _)).trans ?_
    rw [relabel_comp_pointSurface]
    congr 1
    funext p q
    refine propext ⟨?_, fun h => ⟨q, h, ?_⟩⟩
    · rintro ⟨q₀, h, rfl⟩
      rcases q₀ with x | k <;> simpa [identityRelabelling, LinkDiagram.Relabelling.point] using h
    · rcases q with x | k <;> simp [identityRelabelling, LinkDiagram.Relabelling.point]
  · rw [if_neg h, if_neg fun e : S₂.image (identityRelabelling D).crossing = S.image M'.crossing =>
        h (Finset.image_id.symm.trans e), Limits.zero_comp, Limits.comp_zero]

end Canon.LinkHomology

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram CategoryTheory
open OrientedTangleDiagram (codeEntry)
open Canon.LinkHomology (MarkedPoint keptPoint pointSurface)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Relations

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {h : L.numCrossings = L'.numCrossings} {m : ℕ}
  (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J') (hL : L.numCrossings = 0)

theorem actCrossingEquiv_symm_apply (x : Fin (∑ i, (withActive L' T i).numCrossings)) :
    (actCrossingEquiv T h).symm x = actCrossingEquiv T h.symm x := by
  rw [Equiv.symm_apply_eq]
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [actCrossingEquiv_apply, actCrossingEquiv_apply]
  cases i using Fin.cases with
  | zero => exact congrArg _ (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
  | succ i => rfl

include hL in
/-- Which darts a step in the hole `0` relates, when no crossing lies there. -/
theorem actDart_iff (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :
    actDart L L' T
        ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation _) x)
        ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation _) y) ↔
      y.1 = actCrossingEquiv T h x.1 ∧ y.2 = x.2 := by
  have hE : ∀ (j : Fin d) (c : Fin (T j).numCrossings),
      actCrossingEquiv T h (finSigmaFinEquiv
          (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
        finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings) :=
    fun j c => actCrossingEquiv_apply T h j.succ c
  have hslot := D.slotDart_actCrossingEquiv (h := h) J ν hJ J' ν' hJ' hL x
  constructor
  · rintro (⟨j, c, hx, hy, hp⟩ | ⟨c, _⟩)
    · obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl : x₁ = finSigmaFinEquiv
          (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings) := Fin.ext hx
      obtain rfl : y₁ = finSigmaFinEquiv
          (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings) := Fin.ext hy
      refine ⟨(hE j c).symm, ?_⟩
      have h2 : ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation _)) (actCrossingEquiv T h (finSigmaFinEquiv
            (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)), y₂) =
        ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation _)) (actCrossingEquiv T h (finSigmaFinEquiv
            (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)), x₂) := by
        refine Eq.trans (Prod.ext ?_ ?_) hslot.symm
        · exact rfl
        · erw [hE j c]
          exact hp
      exact congrArg Prod.snd (((OrientedTangleDiagram.toPD
        (D.composite (withActive L' T) J' ν' hJ')).slotDart _).injective h2)
    · exact (hL ▸ c : Fin 0).elim0
  · rintro ⟨h1, h2⟩
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain rfl : y₁ = actCrossingEquiv T h x₁ := h1
    obtain rfl : y₂ = x₂ := h2
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x₁
    cases i using Fin.cases with
    | zero => exact (hL ▸ c : Fin 0).elim0
    | succ j =>
      refine .inl ⟨j, c, rfl, ?_, ?_⟩
      · exact congrArg Fin.val (hE j c)
      · exact congrArg Prod.snd hslot

/-- No closed curve without crossings runs through darts when the two pieces in the hole `0` have
the same arcs. -/
theorem not_loopOnStrand_of_sameArcs (harc : SameArcs T h)
    (n : Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (pieces L T i).arcs).loops)
    (y : Fin (∑ i, (pieces L' T i).numCrossings) × ZMod 4) :
    ¬D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν false n y := by
  rintro ⟨q, z, -, hz, hr⟩
  unfold ArcDiagram.OnStrand at hr
  have hseam : strandSeam (pieces L' T) false = substSeam := by
    funext w
    rcases w with (p | ⟨i, p⟩) | ⟨i, p | ⟨c, p⟩⟩ <;> rfl
  have hr' := (curveSetoid_iff_eqvGen _ _ _ _).1 hr
  rw [hseam] at hr'
  have hr'' : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L' T i).arcs) substSeam_involutive).r
      (Sum.inl z) (ArcDiagram.dartPoint (pieces L' T) y) :=
    (curveSetoid_iff_eqvGen _ _ _ _).2 hr'
  have h2 := curveSetoid_placeMap D (SameArcs.symm harc) hr''
  refine (ν q).2 _ ((Quotient.sound ((curveSetoid _ _).symm h2)).trans hz) ?_
  obtain ⟨y, p⟩ := y
  rfl

end Relations

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)

variable {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) →
    Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) →
      Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
      T))) ≃
    D.SeamLoop (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T))
  (hJ' : D.IsRegionGluing (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J')

theorem actLoop_born_iff (n : Fin ((D.composite (withActive (OrientedTangleDiagram.circles 0
    Fin.elim0) T) J ν hJ)).arcs.loops) (n' : Fin ((D.composite (withActive
        ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν' hJ')).arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram (OrientedTangleDiagram.circles 0 Fin.elim0)
        ((OrientedTangleDiagram.circles 1 (fun _ => b))) T ν ν' n n' ↔
      n' = D.bornCircle T b J ν hJ J' ν' hJ' n.castSucc := by
  have hM : ∀ p, Sum.inr (D.bornCircle T b J ν hJ J' ν' hJ' p.castSucc) =
      D.bornPoint T b J ν hJ J' ν' hJ' (Sum.inr p) := fun _ => rfl
  constructor
  · rintro (⟨hn, hn'⟩ | ⟨j, l, hn, hn'⟩ | ⟨q, q', z, hn, hn', hz, hz', -⟩)
    · obtain ⟨l, rfl⟩ : ∃ l, n = D.arcLoopNumber (withActive (OrientedTangleDiagram.circles 0
        Fin.elim0) T) J ν hJ l :=
        ⟨⟨n, hn⟩, Fin.ext rfl⟩
      refine Sum.inr_injective ((congrArg Sum.inr (Fin.ext ?_)).trans
        ((hM _).trans (D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' _)).symm)
      exact hn'
    · obtain rfl : n = D.pieceLoopNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)
        J ν hJ j.succ l := Fin.ext hn
      refine Sum.inr_injective ((congrArg Sum.inr (Fin.ext ?_)).trans
        ((hM _).trans (D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l)).symm)
      exact hn'
    · obtain rfl : n = D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
        hJ (ν q) := Fin.ext (by
        rw [seamNumber, Equiv.symm_apply_apply]
        exact hn)
      refine Sum.inr_injective ((congrArg Sum.inr ?_).trans
        ((hM _).trans (D.bornPoint_seam T b J ν hJ J' ν' hJ' _)).symm)
      rw [show seamLoopEquiv D (sameArcs_circles T b) (ν q) = ν' q' from
        Subtype.ext ((seamLoopEquiv_mk D (sameArcs_circles T b) hz).symm.trans hz')]
      refine Fin.ext ?_
      rw [seamNumber, Equiv.symm_apply_apply]
      exact hn'
  · rintro rfl
    rcases D.exists_bornLoop_cases T J ν hJ n with ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨γ, rfl⟩
    · refine .inl ⟨l.2, ?_⟩
      exact congrArg Fin.val (Sum.inr_injective
        ((hM _).trans (D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' l)))
    · refine .inr (.inl ⟨j, l, rfl, ?_⟩)
      exact congrArg Fin.val (Sum.inr_injective
        ((hM _).trans (D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l)))
    · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
      refine .inr (.inr ⟨ν.symm γ, ν'.symm (seamLoopEquiv D (sameArcs_circles T b) γ), z, rfl,
        congrArg Fin.val (Sum.inr_injective ((hM _).trans
          (D.bornPoint_seam T b J ν hJ J' ν' hJ' γ))), ?_, ?_, fun p => p.elim0⟩)
      · rw [Equiv.apply_symm_apply]
        exact hz
      · rw [Equiv.apply_symm_apply]
        exact seamLoopEquiv_mk D (sameArcs_circles T b) hz

include hJ hJ' in
theorem actLoop_died_iff (n' : Fin ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun
    _ => b))) T) J' ν' hJ')).arcs.loops) (n : Fin ((D.composite (withActive
        (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram ((OrientedTangleDiagram.circles 1 (fun _ => b)))
        (OrientedTangleDiagram.circles 0 Fin.elim0) T ν' ν n' n ↔
      n' = D.bornCircle T b J ν hJ J' ν' hJ' n.castSucc := by
  rw [← D.actLoop_born_iff T b J ν hJ J' ν' hJ']
  constructor
  · rintro (⟨hn, hn'⟩ | ⟨j, l, hn, hn'⟩ | ⟨q, q', z, hn, hn', hz, hz', -⟩)
    · exact .inl ⟨hn' ▸ hn, hn'.symm⟩
    · exact .inr (.inl ⟨j, l, hn', hn⟩)
    · exact .inr (.inr ⟨q', q, z, hn', hn, hz', hz, fun p => p.elim0⟩)
  · rintro (⟨hn, hn'⟩ | ⟨j, l, hn, hn'⟩ | ⟨q, q', z, hn, hn', hz, hz', -⟩)
    · exact .inl ⟨hn' ▸ hn, hn'.symm⟩
    · exact .inr (.inl ⟨j, l, hn', hn⟩)
    · exact .inr (.inr ⟨q', q, z, hn', hn, hz', hz, fun p => p.elim0⟩)

/-! ### Entries -/

variable (hX : (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
    hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
      hJ').linkTangle.IsPlanar)
  (a : (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ).State)
  (a' : (D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
      hJ').State)
  (ha : ∀ c, a' (actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
      ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl c) = a c)

theorem closedCircleOf_bornPoint_placePoint
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString [] ss j).length) 0) :
    closedCircleOf hY (((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
        T) J' ν' hJ')).stateSet a') (D.bornPoint T b J ν hJ J' ν' hJ'
        (D.placePoint (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ (Sum.inl
            z))) =
      closedCircleOf hY (((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
          T) J' ν' hJ')).stateSet a')
        (D.placePoint (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν' hJ'
            (Sum.inl z)) :=
  D.closedCircleOf_placePoint_placeMap J ν hJ J' ν' hJ' rfl (sameArcs_circles T b) hY a' _
    (fun _ => rfl) (D.bornPoint_seam T b J ν hJ J' ν' hJ') (Sum.inl z)

theorem bornPoint_dart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    D.bornPoint T b J ν hJ J' ν' hJ' (Sum.inl (((D.composite (withActive
        (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.circles 0
            Fin.elim0) T i).numCrossings)) p)) =
      Sum.inl (((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
          hJ')).dartSlot (finSigmaFinEquiv
        (⟨j.succ, c⟩ : Σ i, Fin (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T
            i).numCrossings)) p) :=
  congrArg Sum.inl ((D.dartSlot_actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0))
      (L' := ((OrientedTangleDiagram.circles 1 (fun _ => b)))) (T := T)
      (h := rfl)
      J ν hJ J' ν' hJ' rfl _ p).symm.trans
    (congrArg (fun c => ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
        T) J' ν' hJ')).dartSlot c p)
      (actCrossingEquiv_apply (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
          ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl j.succ c)))

include ha in
theorem pieceState_eq_of_born (j : Fin d) :
    pieceState (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) a j.succ =
      pieceState (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) a' j.succ := by
  funext c
  refine (ha _).symm.trans (congrArg a' ?_)
  exact actCrossingEquiv_apply (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
      ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl j.succ c

theorem exists_pieceState_ne_of_born
    (h : ¬∀ c, a' (actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
        ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl c) = a c) :
    ∃ j : Fin d, pieceState (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) a j.succ ≠
      pieceState (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) a' j.succ := by
  by_contra hne
  refine h fun c => ?_
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  cases i using Fin.cases with
  | zero => exact c.elim0
  | succ j =>
    rw [actCrossingEquiv_apply]
    exact (congrFun (not_not.1 (not_exists.1 hne j)) c).symm

include ha in
/-- The entry of a birth is the surface of the kept points. -/
theorem codeEntry_birth :
    codeEntry hX hY (D.actEntry (LocalStep.birth b).entry T J ν hJ J' ν' hJ' a a') =
      pointSurface ℤ (D := ((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)
          J ν hJ)).linkCode) (D' := ((D.composite (withActive ((OrientedTangleDiagram.circles 1
              (fun _ => b))) T) J' ν' hJ')).linkCode) hX hY
        (((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).stateSet
            a) (((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
                hJ')).stateSet a')
        fun p q => q = D.bornPoint T b J ν hJ J' ν' hJ' p := by
  classical
  have hj := D.pieceState_eq_of_born T b J ν hJ J' ν' hJ' a a' ha
  unfold OrientedPlanarArcCode.actEntry
  have hsign : (((-1 : ℤ)) ^ ((((OrientedTangleDiagram.circles 0 Fin.elim0)).numNegative +
      ((OrientedTangleDiagram.circles 1 (fun _ => b))).numNegative) *
      ∑ j : Fin d, cubeHeight (pieceState (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
          T) a j.succ))) = 1 := by
    rw [show ((OrientedTangleDiagram.circles 0 Fin.elim0)).numNegative = 0 from rfl, show
        ((OrientedTangleDiagram.circles 1 (fun _ => b))).numNegative = 0 from rfl]
    simp
  rw [hsign, one_smul]
  have hone : ∀ x y : Port (((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing (pieceState
      (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) a 0))
      (((OrientedTangleDiagram.circles 1 (fun _ => b))).smoothing (pieceState (withActive
          ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) a' 0)), x = y := by
    have key : ∀ (c : Bool) (u : ((OrientedTangleDiagram.circles 0 Fin.elim0)).State) (u' :
        ((OrientedTangleDiagram.circles 1 (fun _ => c))).State)
        (x y : Port (((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u)
            (((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing u')), x = y := by decide
    exact key b _ _
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' a a' _ hX hY hj _ rfl Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) ?_ (fun z => ?_) (fun l => ?_) (fun j l => ?_)
    (fun j c p => ?_) (fun x y _ => ?_) fun p q hq => ?_
  · have key : ∀ (c : Bool) (u : ((OrientedTangleDiagram.circles 0 Fin.elim0)).State) (u' :
      ((OrientedTangleDiagram.circles 1 (fun _ => c))).State),
        (((Finset.univ : Finset ((((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u).Loop ⊕
            (((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing u').Loop)).card : ℤ) ≤
          (Cobordism.ofLabel (O := ((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u) (O'
              := ((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing u')
            (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree + 1) := by decide
    exact key b _ _
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl,
      D.closedCircleOf_bornPoint_placePoint T b J ν hJ J' ν' hJ' hY a' z⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl,
      congrArg _ (D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' l)⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl,
      congrArg _ (D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l)⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl,
      congrArg _ (D.bornPoint_dart T b J ν hJ J' ν' hJ' j c p)⟩
  · rw [hone x y]
    exact .refl _
  · subst hq
    rcases p with x | n
    · obtain ⟨⟨c, p⟩, rfl⟩ : ∃ u : Fin ((D.composite (withActive (OrientedTangleDiagram.circles 0
        Fin.elim0) T) J ν hJ)).numCrossings × Fin 4,
          ((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
              hJ)).dartSlot u.1 u.2 = x :=
        ⟨(OrientedTangleDiagram.toPD (D.composite (withActive (OrientedTangleDiagram.circles 0
            Fin.elim0) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive
              (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)) x, Equiv.symm_apply_apply _ x⟩
      obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      cases i using Fin.cases with
      | zero => exact c.elim0
      | succ j =>
        erw [D.bornPoint_dart T b J ν hJ J' ν' hJ' j c p]
        exact D.actCob_rel_dart T J ν hJ J' ν' hJ' a a' _ hX hY hj j c p
    · rcases D.exists_bornLoop_cases T J ν hJ n with ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨γ, rfl⟩
      · rw [bornPoint_arcLoop]
        exact D.actCob_rel_arcLoop T J ν hJ J' ν' hJ' a a' _ hX hY l
      · rw [bornPoint_pieceLoop]
        exact D.actCob_rel_pieceLoop T J ν hJ J' ν' hJ' a a' _ hX hY hj j l
      · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
        rw [bornPoint_seam]
        have h1 : D.placePoint (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
            (Sum.inl z) =
            Sum.inr (D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
                γ) := by
          rw [placePoint, (substEndOf_eq_inr_iff _ _).2 hz]
          rfl
        have h2 : D.placePoint (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J'
            ν' hJ' (Sum.inl z) =
            Sum.inr (D.seamNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T)
                J' ν' hJ'
              (seamLoopEquiv D (sameArcs_circles T b) γ)) := by
          rw [placePoint, (substEndOf_eq_inr_iff _ _).2
            (show Quotient.mk _ (Sum.inl z : Place (withActive ((OrientedTangleDiagram.circles 1
                (fun _ => b))) T)) = _ from
              seamLoopEquiv_mk D (sameArcs_circles T b) hz)]
          rfl
        rw [← h1, ← h2]
        exact D.actCob_rel_curve T J ν hJ J' ν' hJ' a a' _ hX hY z

include ha in
/-- The entry of a death is the surface of the kept points. -/
theorem codeEntry_death :
    codeEntry hY hX (D.actEntry (LocalStep.death b).entry T J' ν' hJ' J ν hJ a' a) =
      pointSurface ℤ (D := ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ =>
          b))) T) J' ν' hJ')).linkCode) (D' := ((D.composite (withActive
              (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).linkCode) hY hX
        (((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
            hJ')).stateSet a') (((D.composite (withActive (OrientedTangleDiagram.circles 0
                Fin.elim0) T) J ν hJ)).stateSet a)
        fun p q => p = D.bornPoint T b J ν hJ J' ν' hJ' q := by
  classical
  have hj := fun j => (D.pieceState_eq_of_born T b J ν hJ J' ν' hJ' a a' ha j).symm
  unfold OrientedPlanarArcCode.actEntry
  have hsign : (((-1 : ℤ)) ^ ((((OrientedTangleDiagram.circles 1 (fun _ => b))).numNegative +
      ((OrientedTangleDiagram.circles 0 Fin.elim0)).numNegative) *
      ∑ j : Fin d, cubeHeight (pieceState (withActive ((OrientedTangleDiagram.circles 1 (fun _ =>
          b))) T) a' j.succ))) = 1 := by
    rw [show ((OrientedTangleDiagram.circles 0 Fin.elim0)).numNegative = 0 from rfl, show
        ((OrientedTangleDiagram.circles 1 (fun _ => b))).numNegative = 0 from rfl]
    simp
  rw [hsign, one_smul]
  have hone : ∀ x y : Port (((OrientedTangleDiagram.circles 1 (fun _ => b))).smoothing (pieceState
      (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) a' 0))
      (((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing (pieceState (withActive
          (OrientedTangleDiagram.circles 0 Fin.elim0) T) a 0)), x = y := by
    have key : ∀ (c : Bool) (u : ((OrientedTangleDiagram.circles 1 (fun _ => c))).State) (u' :
        ((OrientedTangleDiagram.circles 0 Fin.elim0)).State)
        (x y : Port (((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing u)
            (((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u')), x = y := by decide
    exact key b _ _
  refine D.codeEntry_actCob T J' ν' hJ' J ν hJ a' a _ hY hX hj _ rfl Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) ?_ (fun z => ?_) (fun l => ?_) (fun j l => ?_)
    (fun j c p => ?_) (fun x y _ => ?_) fun p q hq => ?_
  · have key : ∀ (c : Bool) (u : ((OrientedTangleDiagram.circles 1 (fun _ => c))).State) (u' :
      ((OrientedTangleDiagram.circles 0 Fin.elim0)).State),
        (((Finset.univ : Finset ((((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing
            u).Loop ⊕
            (((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u').Loop)).card : ℤ) ≤
          (Cobordism.ofLabel (O := ((OrientedTangleDiagram.circles 1 (fun _ => c))).smoothing u)
              (O' := ((OrientedTangleDiagram.circles 0 Fin.elim0)).smoothing u')
            (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree + 1) := by decide
    exact key b _ _
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl,
      D.closedCircleOf_bornPoint_placePoint T b J ν hJ J' ν' hJ' hY a' z, rfl⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl,
      congrArg _ (D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' l), rfl⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl,
      congrArg _ (D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l), rfl⟩
  · exact .rel _ _ ⟨_, _, rfl, rfl, _, _, rfl,
      congrArg _ (D.bornPoint_dart T b J ν hJ J' ν' hJ' j c p), rfl⟩
  · rw [hone x y]
    exact .refl _
  · subst hq
    rcases q with x | n
    · obtain ⟨⟨c, p⟩, rfl⟩ : ∃ u : Fin ((D.composite (withActive (OrientedTangleDiagram.circles 0
        Fin.elim0) T) J ν hJ)).numCrossings × Fin 4,
          ((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
              hJ)).dartSlot u.1 u.2 = x :=
        ⟨(OrientedTangleDiagram.toPD (D.composite (withActive (OrientedTangleDiagram.circles 0
            Fin.elim0) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive
              (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)) x, Equiv.symm_apply_apply _ x⟩
      obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      cases i using Fin.cases with
      | zero => exact c.elim0
      | succ j =>
        erw [D.bornPoint_dart T b J ν hJ J' ν' hJ' j c p]
        exact D.actCob_rel_dart T J' ν' hJ' J ν hJ a' a _ hY hX hj j c p
    · rcases D.exists_bornLoop_cases T J ν hJ n with ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨γ, rfl⟩
      · rw [bornPoint_arcLoop]
        exact D.actCob_rel_arcLoop T J' ν' hJ' J ν hJ a' a _ hY hX l
      · rw [bornPoint_pieceLoop]
        exact D.actCob_rel_pieceLoop T J' ν' hJ' J ν hJ a' a _ hY hX hj j l
      · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
        rw [bornPoint_seam]
        have h1 : D.placePoint (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
            (Sum.inl z) =
            Sum.inr (D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
                γ) := by
          rw [placePoint, (substEndOf_eq_inr_iff _ _).2 hz]
          rfl
        have h2 : D.placePoint (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J'
            ν' hJ' (Sum.inl z) =
            Sum.inr (D.seamNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T)
                J' ν' hJ'
              (seamLoopEquiv D (sameArcs_circles T b) γ)) := by
          rw [placePoint, (substEndOf_eq_inr_iff _ _).2
            (show Quotient.mk _ (Sum.inl z : Place (withActive ((OrientedTangleDiagram.circles 1
                (fun _ => b))) T)) = _ from
              seamLoopEquiv_mk D (sameArcs_circles T b) hz)]
          rfl
        rw [← h1, ← h2]
        exact D.actCob_rel_curve T J' ν' hJ' J ν hJ a' a _ hY hX z

end BarNatan.OrientedPlanarArcCode

namespace BarNatan.MovieStep

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open OrientedTangleDiagram (codeMap chainEntry_codeMap codeEntry_zero image_stateSet_eq_iff)
open OrientedPlanarArcCode
open Canon.LinkHomology (DressedStep identityRelabelling keptPoint pointSurface layerState)

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J)
  {m' : ℕ}
  (J' : D.PieceRegion (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop
      (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J')

/-- The birth of a free circle followed by the relabelling underlies the birth. -/
theorem underlies_birth :
    (⟨_, _, identityRelabelling _, .birth _, D.bornRelabelling T b J ν hJ J' ν' hJ'⟩ :
      DressedStep (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
          hJ).linkCode
        (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
          hJ').linkCode).Underlies (MovieStep.act D (.birth b) T J ν hJ J' ν' hJ').toKnot := by
  refine ⟨rfl, fun x y => ?_, fun n n' => ?_, fun n y => ?_, fun x n' => ?_⟩
  · refine (D.actDart_iff (L := OrientedTangleDiagram.circles 0 Fin.elim0)
      (L' := OrientedTangleDiagram.circles 1 fun _ => b) (T := T) (h := rfl) J ν hJ J' ν' hJ'
      rfl x y).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    exact fun _ => Iff.rfl
  · refine (D.actLoop_born_iff T b J ν hJ J' ν' hJ' n n').trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    exact Iff.rfl
  · refine iff_of_false (D.not_loopOnStrand_of_sameArcs ν (sameArcs_circles T b) n _) ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel]
  · refine iff_of_false (D.not_loopOnStrand_of_sameArcs ν' (SameArcs.symm (sameArcs_circles T b))
      n' _) ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel]

/-- The birth of a free circle followed by the relabelling keeps the colours. -/
theorem compat_birthReading :
    (⟨_, _, identityRelabelling _, .birth _, D.bornRelabelling T b J ν hJ J' ν' hJ'⟩ :
      DressedStep (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
          hJ).linkCode
        (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
          hJ').linkCode).Compat
      (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ).leftColour
      (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
        hJ').leftColour := by
  refine ⟨(D.composite _ J ν hJ).leftColour,
    fun q => (D.composite _ J' ν' hJ').leftColour
      ((D.bornRelabelling T b J ν hJ J' ν' hJ').point q), fun p => ?_,
    D.leftColour_bornPoint T b J ν hJ J' ν' hJ', fun p => rfl⟩
  rcases p with x | k <;> rfl

/-- A birth is read as the birth of a free circle followed by a relabelling. -/
theorem hasReading_birth : (MovieStep.act D (.birth b) T J ν hJ J' ν' hJ').HasReading := by
  classical
  intro hX hY so so'
  let M := D.bornRelabelling T b J ν hJ J' ν' hJ'
  refine ⟨⟨_, _, identityRelabelling _, .birth _, M⟩, ?_, ?_, ?_⟩
  · exact underlies_birth D T b J ν hJ J' ν' hJ'
  · exact compat_birthReading D T b J ν hJ J' ν' hJ'
  · obtain ⟨χ, hχ⟩ := Canon.LinkHomology.MovieStep.exists_birth (k := ℤ)
      (D := (D.composite _ J ν hJ).linkCode) (hD := hX)
      (hE := Canon.LinkHomology.isPlanar_ofLinkDiagram_addCircle hX)
    refine DressedStep.isKobMap_of_entries _ hχ hχ fun r B B₁ B₂ B' h₁ h₂ => ?_
    refine (chainEntry_codeMap hX hY _ _
      (E := fun S S' => if S' = S.image M.crossing then
        pointSurface ℤ (D := (D.composite _ J ν hJ).linkCode)
          (D' := (D.composite _ J' ν' hJ').linkCode) hX hY S S'
          fun p q => q = D.bornPoint T b J ν hJ J' ν' hJ' p else 0)
      (fun s t => ?_) r B B').trans ?_
    · by_cases h : (D.composite _ J' ν' hJ').stateSet t =
          ((D.composite _ J ν hJ).stateSet s).image M.crossing
      · rw [if_pos h]
        exact (D.codeEntry_birth T b J ν hJ J' ν' hJ' hX hY s t (image_stateSet_eq_iff.1 h)).symm
      · rw [if_neg h]
        obtain ⟨j, hj⟩ := D.exists_pieceState_ne_of_born T b J ν hJ J' ν' hJ' s t
          fun ha => h (image_stateSet_eq_iff.2 ha)
        refine Eq.symm ?_
        show OrientedTangleDiagram.codeEntry hX hY (D.actEntry _ T J ν hJ J' ν' hJ' s t) = 0
        rw [D.actEntry_eq_zero_of_ne _ T J ν hJ J' ν' hJ' s t hj, codeEntry_zero]
    · generalize layerState B = S at h₁ ⊢
      generalize layerState B' = S' at h₂ ⊢
      subst h₁ h₂
      exact (Canon.LinkHomology.birthEntry_comp_relabelEntry hX _ hY M
        (actCrossingEquiv_strictMono (L := OrientedTangleDiagram.circles 0 Fin.elim0)
          (L' := OrientedTangleDiagram.circles 1 fun _ => b) (T := T) (h := rfl)) S B₂).symm

/-- The relabelling followed by the death of a free circle underlies the death. -/
theorem underlies_death :
    (⟨_, _, Canon.LinkDiagram.Relabelling.between
          (identityRelabelling (D.composite _ J ν hJ).linkCode.addCircle)
          (D.bornRelabelling T b J ν hJ J' ν' hJ'), .death _, identityRelabelling _⟩ :
      DressedStep (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
          hJ').linkCode
        (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
          hJ).linkCode).Underlies
      (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ).toKnot := by
  let M := D.bornRelabelling T b J ν hJ J' ν' hJ'
  let P := Canon.LinkDiagram.Relabelling.between
    (identityRelabelling (D.composite _ J ν hJ).linkCode.addCircle) M
  refine ⟨rfl, fun x y => ?_, fun n' n => ?_, fun n y => ?_, fun x n' => ?_⟩
  · refine (D.actDart_iff (L := OrientedTangleDiagram.circles 1 fun _ => b)
      (L' := OrientedTangleDiagram.circles 0 Fin.elim0) (T := T) (h := rfl) J' ν' hJ' J ν hJ
      rfl x y).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    intro _
    exact Iff.of_eq (congrArg (fun z => y.1 = z) (actCrossingEquiv_symm_apply
      (L := OrientedTangleDiagram.circles 0 Fin.elim0)
      (L' := OrientedTangleDiagram.circles 1 fun _ => b) (T := T) (h := rfl) x.1).symm)
  · refine (D.actLoop_died_iff T b J ν hJ J' ν' hJ' n' n).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    constructor
    · rintro rfl
      exact ⟨n, M.circle.symm_apply_apply _, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (M.circle.apply_symm_apply n').symm.trans (congrArg M.circle hj)
  · refine iff_of_false (D.not_loopOnStrand_of_sameArcs ν' (SameArcs.symm (sameArcs_circles T b))
      n _) ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel]
  · refine iff_of_false (D.not_loopOnStrand_of_sameArcs ν (sameArcs_circles T b) n' _) ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel]

/-- The relabelling followed by the death of a free circle keeps the colours. -/
theorem compat_deathReading :
    (⟨_, _, Canon.LinkDiagram.Relabelling.between
          (identityRelabelling (D.composite _ J ν hJ).linkCode.addCircle)
          (D.bornRelabelling T b J ν hJ J' ν' hJ'), .death _, identityRelabelling _⟩ :
      DressedStep (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
          hJ').linkCode
        (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
          hJ).linkCode).Compat
      (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν'
        hJ').leftColour
      (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
        hJ).leftColour := by
  let M := D.bornRelabelling T b J ν hJ J' ν' hJ'
  let P := Canon.LinkDiagram.Relabelling.between
    (identityRelabelling (D.composite _ J ν hJ).linkCode.addCircle) M
  have hMP : ∀ p, M.point (P.point p) = p := by
    rintro (⟨c, v⟩ | k)
    · exact congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply c) rfl)
    · exact congrArg Sum.inr (M.circle.apply_symm_apply k)
  refine ⟨fun q => (D.composite _ J' ν' hJ').leftColour (M.point q),
    (D.composite _ J ν hJ).leftColour, fun p => ?_,
    D.leftColour_bornPoint T b J ν hJ J' ν' hJ', fun p => ?_⟩
  · exact congrArg _ (hMP p)
  · rcases p with x | k <;> rfl

/-- A death is read as a relabelling followed by the death of the last free circle. -/
theorem hasReading_death : (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ).HasReading := by
  classical
  intro hY hX so so'
  let M := D.bornRelabelling T b J ν hJ J' ν' hJ'
  let P := Canon.LinkDiagram.Relabelling.between
    (identityRelabelling (D.composite _ J ν hJ).linkCode.addCircle) M
  have hPM : ∀ p, P.point (M.point p) = p := by
    rintro (⟨c, v⟩ | k)
    · exact congrArg Sum.inl (Prod.ext (M.crossing.symm_apply_apply c) rfl)
    · exact congrArg Sum.inr (M.circle.symm_apply_apply k)
  have hMP : ∀ p, M.point (P.point p) = p := by
    rintro (⟨c, v⟩ | k)
    · exact congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply c) rfl)
    · exact congrArg Sum.inr (M.circle.apply_symm_apply k)
  refine ⟨⟨_, _, P, .death _, identityRelabelling _⟩, ?_, ?_, ?_⟩
  · exact underlies_death D T b J ν hJ J' ν' hJ'
  · exact compat_deathReading D T b J ν hJ J' ν' hJ'
  · obtain ⟨χ, hχ⟩ := Canon.LinkHomology.MovieStep.exists_death (k := ℤ)
      (D := (D.composite _ J ν hJ).linkCode) (hD := hX)
      (hE := Canon.LinkHomology.isPlanar_ofLinkDiagram_addCircle hX)
    refine DressedStep.isKobMap_of_entries _ hχ hχ fun r B B₁ B₂ B' h₁ h₂ => ?_
    have hP : StrictMono P.crossing := fun x y hxy => by
      have e := actCrossingEquiv_strictMono (L := OrientedTangleDiagram.circles 0 Fin.elim0)
        (L' := OrientedTangleDiagram.circles 1 fun _ => b) (T := T) (h := rfl)
      exact e.lt_iff_lt.1 (lt_of_eq_of_lt (M.crossing.apply_symm_apply x)
        (lt_of_lt_of_eq hxy (M.crossing.apply_symm_apply y).symm))
    refine (chainEntry_codeMap hY hX _ _
      (E := fun S S' => if S'.image (identityRelabelling
          (D.composite _ J ν hJ).linkCode).crossing = S.image P.crossing then
        pointSurface ℤ (D := (D.composite _ J' ν' hJ').linkCode)
          (D' := (D.composite _ J ν hJ).linkCode) hY hX S S'
          fun p q => p = D.bornPoint T b J ν hJ J' ν' hJ' q else 0)
      (fun t s => ?_) r B B').trans ?_
    · have him : ∀ S : Finset (Fin (D.composite _ J' ν' hJ').linkCode.numCrossings),
          (S.image P.crossing).image M.crossing = S := fun S => by
        rw [Finset.image_image, show ⇑M.crossing ∘ ⇑P.crossing = id from
          funext fun x => M.crossing.apply_symm_apply x, Finset.image_id]
      by_cases h : (D.composite _ J' ν' hJ').stateSet t =
          ((D.composite _ J ν hJ).stateSet s).image M.crossing
      · rw [if_pos (show ((D.composite _ J ν hJ).stateSet s).image (identityRelabelling
            (D.composite _ J ν hJ).linkCode).crossing =
          ((D.composite _ J' ν' hJ').stateSet t).image P.crossing from
          Finset.image_id.trans (Finset.image_injective M.crossing.injective
            (h.symm.trans (him _).symm)))]
        exact (D.codeEntry_death T b J ν hJ J' ν' hJ' hX hY s t (image_stateSet_eq_iff.1 h)).symm
      · rw [if_neg fun e : ((D.composite _ J ν hJ).stateSet s).image (identityRelabelling
            (D.composite _ J ν hJ).linkCode).crossing =
          ((D.composite _ J' ν' hJ').stateSet t).image P.crossing =>
          h ((him _).symm.trans (congrArg (Finset.image M.crossing)
            (e.symm.trans Finset.image_id)))]
        obtain ⟨j, hj⟩ := D.exists_pieceState_ne_of_born T b J ν hJ J' ν' hJ' s t
          fun ha => h (image_stateSet_eq_iff.2 ha)
        refine Eq.symm ?_
        show OrientedTangleDiagram.codeEntry hY hX (D.actEntry _ T J' ν' hJ' J ν hJ t s) = 0
        rw [D.actEntry_eq_zero_of_ne _ T J' ν' hJ' J ν hJ t s hj.symm, codeEntry_zero]
    · generalize layerState B = S at h₁ ⊢
      generalize layerState B' = S' at h₂ ⊢
      subst h₁ h₂
      refine Eq.trans ?_ (Canon.LinkHomology.relabelEntry_comp_deathEntry hX _ hY P hP S B₂).symm
      rw [show (B₂.image (identityRelabelling (D.composite _ J ν hJ).linkCode).crossing).image
          (identityRelabelling (D.composite _ J ν hJ).linkCode).crossing =
        B₂.image (identityRelabelling (D.composite _ J ν hJ).linkCode).crossing from
        Finset.image_id]
      congr 2
      funext p q
      refine propext ⟨fun e => ?_, fun e => ?_⟩
      · rw [e]
        exact hPM _
      · exact ((congrArg M.point e).symm.trans (hMP p)).symm

end BarNatan.MovieStep
