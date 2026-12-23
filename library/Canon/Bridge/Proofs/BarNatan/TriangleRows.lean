/-
The chain map of a third move is the map of the move between the renumbered codes.
-/
import Canon.BarNatan.MovieMap
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.BarNatan.TriangleHeads
import Canon.Bridge.Proofs.BarNatan.TriangleLinks
import Canon.Lemmas.BarNatan.ActEntry
import Canon.Lemmas.BarNatan.ActEntryComp
import Canon.Lemmas.BarNatan.EntryLinear
import Canon.Lemmas.BarNatan.TriangleEntryValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces

/-!
# The rows of a third move

With the apex `0`-smoothed in the state with the circle, the chain map of a third move of records
has, on the codes, the map of the third move in standard position, as soon as the disks in the hole
read as the links of this move.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.diskEntry`: the disks between all smoothings;
* `BarNatan.OrientedPlanarArcCode.isKobMap_dressedThree_of_links`: the map.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ k, D'.isPositive (e k) = D.isPositive k)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i) (hover : T.StartsStandard)

/-- The renumbering back takes a set to the numbered set. -/
theorem image_slidPost_inverse (S : Finset (Fin D'.numCrossings)) :
    facing false (S.image (slidNumbering σ h3 (e := e))) =
      S.image (slidPost π σ h3 (e := e)).inverse.crossing :=
  Finset.image_congr fun x _ =>
    ((Relabelling.crossing_inverse (slidPost π σ h3 (e := e)) x).trans
      (Equiv.congr_fun (Equiv.symm_symm (slidNumbering σ h3 (e := e))) x)).symm

/-- A code is planar with one that it relabels. -/
theorem isPlanar_of_relabelling {A B : LinkDiagram} (M : A.Relabelling B)
    (h : (VirtualTangleDiagram.ofLinkDiagram B).IsPlanar) :
    (VirtualTangleDiagram.ofLinkDiagram A).IsPlanar :=
  (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram A).toUnorientedVirtualTangleDiagram)).1
      (M.inverse.isPlanar (isPlanar_of_ofLinkDiagram h))

end Canon.LinkDiagram.SlidTriangle

namespace BarNatan

namespace OrientedTangleDiagram

open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)

/-- The identity is read as the identity. -/
theorem codeEntry_id {X : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar) (s : X.State) :
    codeEntry hX hX (𝟙 (Cob3l.of (X.smoothing s))) =
      Canon.LinkHomology.pointSurface ℤ (D := X.linkCode) (D' := X.linkCode) hX hX (X.stateSet s)
        (X.stateSet s) Eq := by
  refine Eq.trans ?_ (Canon.LinkHomology.pointSurface_eq_id (D := X.linkCode) (k := ℤ) (hD := hX)
    (X.stateSet s)).symm
  simp only [codeEntry, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (triangle triangle' numCrossings_triangle codeEntry codeEntry_zero
  codeEntry_zsmul codeEntry_id codeMap cornerPlace slidPlace stateOnes signs_three place_facts)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (linkEntry pulledLink pulledSign lastThreeCrossing inversionsOn facing
  pulledSign_image_inverse)
open Canon.LinkDiagram.SlidTriangle (slidNumbering slidPost slidRenumber)

section Head

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  {f g : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

variable (L L') in
/-- The disks between all smoothings of two diagrams. -/
abbrev diskEntry (b : L.State) (b' : L'.State) :
    Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b') :=
  Cob3l.homMk (Cobordism.disks (L.smoothing b) (L'.smoothing b'))

/-- An induced entry depends on the entry in the hole alone. -/
theorem actEntry_congr_head
    (h : f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) =
      g (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = D.actEntry g T J ν hJ J' ν' hJ' a a' := by
  unfold actEntry
  rw [h]

/-- An induced entry between states that differ outside the hole is zero. -/
theorem actEntry_eq_zero_of_not_agree
    (h : ¬ D.AgreeOutside (L := L) (L' := L') T J ν hJ J' ν' hJ' a a') :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = 0 := by
  classical
  obtain ⟨j, hj⟩ := not_forall.1 h
  exact D.actEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj

/-- An entry that is zero in the hole induces zero. -/
theorem actEntry_eq_zero_head
    (h : f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) = 0) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = 0 :=
  (D.actEntry_congr_head T J ν hJ J' ν' hJ' a a' (g := fun _ _ => 0) h).trans
    (D.actEntry_zero T J ν hJ J' ν' hJ' a a')

end Head

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

variable (hover : (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard)

variable (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
  {so : LinearOrder (firstRecord D T J ν hJ).State}
  {so' : LinearOrder (secondRecord D T J' ν' hJ').State}

/-- **The map of a third move with the apex `0`-smoothed in the state with the circle.** -/
theorem isKobMap_dressedThree_of_links
    (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = false)
    (hleft : ∀ s u,
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u →
      headState₁ D T J ν hJ s = triangleOpposite (heightBits h) →
      headState₁ D T J ν hJ u = triangleCircle (heightBits h) →
      codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
          hJ s u) =
        linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode) hX hX
          ((firstRecord D T J ν hJ).stateSet s) ((firstRecord D T J ν hJ).stateSet u)
          (pulledLink (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse
            ((MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).leftLink
              (((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing)
              (((firstRecord D T J ν hJ).stateSet u).image (framePre D T J ν hJ σ).crossing))))
    (hright : ∀ s t,
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t →
      ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s) →
      (headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
        (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
          headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))) →
      codeEntry hX hY (D.actEntry (diskEntry (triangle h a b c) (triangle' h a b c)) T J ν hJ J'
          ν' hJ' s t) =
        linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
          ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)
          (pulledLink (framePre D T J ν hJ σ) (framePost D T J ν hJ J' ν' hJ' σ h3)
            ((MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).rightLink
              (((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing)
              (((secondRecord D T J' ν' hJ').stateSet t).image
                (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing)))) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedThree (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so'
        ((MovieStep.thirdStep D T J ν hJ J' ν' hJ').map so so'))) := by
  classical
  have hv₀ := TriangleEntryValues.oddOver_cases h
  let M := MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover
  let Rloc : ∀ (x x' : (triangle h a b c).State),
      Cob3l.of ((triangle h a b c).smoothing x) ⟶ Cob3l.of ((triangle h a b c).smoothing x') :=
    fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x' +
      if x = triangleOpposite (heightBits h) ∧ x' = triangleCircle (heightBits h) then
        diskEntry (triangle h a b c) (triangle h a b c) x x' else 0
  let SA := fun v : (firstRecord D T J ν hJ).State =>
    ((firstRecord D T J ν hJ).stateSet v).image (framePre D T J ν hJ σ).crossing
  let TA := fun v : (secondRecord D T J' ν' hJ').State =>
    ((secondRecord D T J' ν' hJ').stateSet v).image
      (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing
  have hsame : ∀ B : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings),
      B.image M.samePlace = B := fun B => Finset.image_id
  have hTA : ∀ v, facedSet₂ D T J ν hJ J' ν' hJ' σ h3 false v = TA v := fun v =>
    Canon.LinkDiagram.SlidTriangle.image_slidPost_inverse
      (D := (firstRecord D T J ν hJ).linkCode) (D' := (secondRecord D T J' ν' hJ').linkCode)
      (e := triangleCrossing D T J ν hJ J' ν' hJ') (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') σ h3
      _
  refine OrientedTangleDiagram.isKobMap_three_of_rows hX hY _ _ (framePre D T J ν hJ σ)
    (framePost D T J ν hJ J' ν' hJ' σ h3)
    (Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling (framePre D T J ν hJ σ).inverse hX)
    (Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling
      (framePost D T J ν hJ J' ν' hJ' σ h3) hY) 1 M fun s hs => ?_
  have hs₀ := (mem_summand_iff D T J ν hJ J' ν' hJ' σ h3 hσ ha s).1 hs
  refine ⟨1, fun u => D.actEntry Rloc T J ν hJ J ν hJ s u, fun u => ?_, fun t _ => ?_⟩
  · beta_reduce
    rw [one_smul]
    obtain ⟨hl, hc⟩ := left_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs₀ u
    by_cases hu : u = s
    · subst hu
      have hne : ¬ (headState₁ D T J ν hJ u = triangleOpposite (heightBits h) ∧
          headState₁ D T J ν hJ u = triangleCircle (heightBits h)) := fun e =>
        hs₀ (.inr (.inl e.2))
      rw [D.actEntry_congr_head T J ν hJ J ν hJ u u
          (g := fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x')
          ((congrArg (_ + ·) (if_neg hne)).trans (add_zero _)),
        D.actEntry_cubeDelta, cubeDelta_self, codeEntry_id,
        show M.leftLink (SA u) (SA u) = _ from if_pos rfl]
      have h1 : pulledSign (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse
          ((firstRecord D T J ν hJ).stateSet u)
          (((firstRecord D T J ν hJ).stateSet u).image (framePre D T J ν hJ σ).crossing) = 1 :=
        (pulledSign_image_inverse (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse _ _).trans
          (Even.neg_one_pow (Even.add_self _))
      rw [h1, one_smul]
      rw [Canon.LinkHomology.pulledLink_eq]
      rfl
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ s u) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J ν hJ J ν hJ s u hag, codeEntry_zero,
        show M.leftLink (SA s) (SA u) = _ from (if_neg fun e => hu (hl.1 e)).trans
          (if_neg fun e => hag (hc.1 e).1)]
      exact smul_zero _
    have hne : headState₁ D T J ν hJ s ≠ headState₁ D T J ν hJ u := fun e =>
      hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e).symm
    by_cases hp : headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
        headState₁ D T J ν hJ u = triangleCircle (heightBits h)
    · rw [D.actEntry_congr_head T J ν hJ J ν hJ s u
          (g := diskEntry (triangle h a b c) (triangle h a b c))
          ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_pos hp)).trans (zero_add _)),
        hleft s u hag hp.1 hp.2]
      have h1 : pulledSign (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse
          ((firstRecord D T J ν hJ).stateSet s)
          (((firstRecord D T J ν hJ).stateSet u).image (framePre D T J ν hJ σ).crossing) = 1 := by
        refine (pulledSign_image_inverse (framePre D T J ν hJ σ)
          (framePre D T J ν hJ σ).inverse _ _).trans
          ((numbering_sign_firstRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag ?_).1.trans ?_)
        · exact (congrArg (fun z => (stateOnes z).card) hp.1).trans
            ((place_facts _ hv₀).2.2.2.symm.trans
              (congrArg (fun z => (stateOnes z).card) hp.2).symm)
        · exact ((congrArg₂ (OrientedTangleDiagram.placeSign _ _) rfl hp.2).trans
            ((signs_three _ hv₀ ha _ hs₀).2 hp.1).1)
      rw [h1, one_smul]
    · rw [D.actEntry_eq_zero_head T J ν hJ J ν hJ s u
          ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_neg hp)).trans (add_zero _)),
        codeEntry_zero, show M.leftLink (SA s) (SA u) = _ from (if_neg fun e => hu (hl.1 e)).trans
          (if_neg fun e => hp (hc.1 e).2)]
      exact smul_zero _
  · have hm : ∀ x y, (MovieStep.thirdStep D T J ν hJ J' ν' hJ').entry x y =
        D.actEntry (LocalStep.r3 h a b c).entry T J ν hJ J' ν' hJ' x y := fun _ _ => rfl
    simp only [hm]
    rw [one_smul, D.sum_actEntry_comp_actEntry Rloc (LocalStep.r3 h a b c).entry T J ν hJ J ν hJ J'
      ν' hJ' s t, Units.val_one, one_mul]
    obtain ⟨hin, hnin⟩ := right_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs₀ t
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
      J' ν' hJ' s t) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J ν hJ J' ν' hJ' s t hag, codeEntry_zero]
      by_cases hC : lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ false s
      · rw [show M.rightLink (SA s) (TA t) = _ from (if_pos hC).trans
          (if_neg fun e => hag ((hin hC).2.1 ((hTA t).trans (e.trans (hsame _)))).1)]
        exact (smul_zero _).symm
      · rw [show M.rightLink (SA s) (TA t) = _ from (if_neg hC).trans ((if_neg fun e => hag
          ((hnin hC).2.1.1 ((hTA t).trans (e.trans (congrArg (fun z => insert _ (Finset.erase z _))
            (hsame _))))).1).trans (if_neg fun e =>
            hag ((hnin hC).2.2.1 ((hTA t).trans (e.trans (hsame _)))).1))]
        exact (smul_zero _).symm
    by_cases hp : headState₂ D T J' ν' hJ' t =
          triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
        (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
          headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))
    · rw [D.actEntry_congr_head T J ν hJ J' ν' hJ' s t
          (g := fun x x' => triangleSign (heightBits h) (headState₁ D T J ν hJ s) •
            diskEntry (triangle h a b c) (triangle' h a b c) x x')
          ((sum_retract_comp_triangleEntry h ha hs₀ _).trans (if_pos hp)),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul, hright s t hag hs₀ hp]
      refine congrArg (· • _) (Eq.symm ?_)
      refine (pulledSign_image_inverse (framePre D T J ν hJ σ)
        (framePost D T J ν hJ J' ν' hJ' σ h3) _ _).trans
        ((numbering_sign_secondRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag ?_).1.trans ?_)
      · rcases hp with e | ⟨e, e'⟩
        · exact ((place_facts _ hv₀).2.2.1 _ hs₀).symm.trans
            (congrArg (fun z => (stateOnes z).card) e).symm
        · exact (congrArg (fun z => (stateOnes z).card) e).trans
            ((place_facts _ hv₀).2.2.2.symm.trans (congrArg (fun z => (stateOnes z).card) e').symm)
      · rcases hp with e | ⟨e, e'⟩
        · exact (congrArg₂ (OrientedTangleDiagram.placeSign _ _) rfl e).trans
            (signs_three _ hv₀ ha _ hs₀).1
        · exact (congrArg₂ (OrientedTangleDiagram.placeSign _ _) rfl e').trans
            ((signs_three _ hv₀ ha _ hs₀).2 e).2
    · rw [D.actEntry_eq_zero_head T J ν hJ J' ν' hJ' s t
          ((sum_retract_comp_triangleEntry h ha hs₀ _).trans (if_neg hp)), codeEntry_zero]
      by_cases hC : lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ false s
      · rw [show M.rightLink (SA s) (TA t) = _ from (if_pos hC).trans
          (if_neg fun e => hp (.inl ((hin hC).2.1 ((hTA t).trans (e.trans (hsame _)))).2))]
        exact (smul_zero _).symm
      · rw [show M.rightLink (SA s) (TA t) = _ from (if_neg hC).trans ((if_neg fun e => hp (.inl
          ((hnin hC).2.1.1 ((hTA t).trans (e.trans (congrArg (fun z => insert _ (Finset.erase z _))
            (hsame _))))).2)).trans (if_neg fun e => hp (.inr ⟨(hnin hC).1,
              ((hnin hC).2.2.1 ((hTA t).trans (e.trans (hsame _)))).2⟩)))]
        exact (smul_zero _).symm

end OrientedPlanarArcCode

end BarNatan

end
