/-
Classes of retracts of identities split after a map into a cocomplete target.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.FusSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.MappedWhiskering
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SharedEndomorphism
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SplittingTransport

/-!
# Splitting over a shared monad after a map

Two strict adjunctions share their monad and classes of retracts of identities split at the right
adjoint of the second. After a map into a space in which the bar diagrams over the monad have
colimits they split at the right adjoint of the first as well.

## Main results

* `HigherFusion.SplitColimits.splitsAt_map_of_shared_monad`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.BarResolution
open scoped Bicategory

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell triCell)

variable {X Z : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Z) (a : adjunctionShape ⟶ X)

/-- The image of a segment between named ends. -/
theorem objMap_homSpaceMap_segArrow (i j : Fin 5) (h : i ≤ j) {p q : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q) :
    objMap (homSpaceMap f p q) (segArrow a i j h hp hq) =
      segArrow (a ≫ f) i j h (congrArg (objMap f) hp) (congrArg (objMap f) hq) :=
  homSpaceMap_app_arrowAt f _ _ _

/-- The image of a triangle between named vertices. -/
theorem objMap_compSpaceMap_triWitness (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) {p q r : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q)
    (hr : objMap a (![one, two, one, two, one] k) = r) :
    objMap (compSpaceMap f p q r) (triWitness a i j k h h' hp hq hr) =
      triWitness (a ≫ f) i j k h h' (congrArg (objMap f) hp) (congrArg (objMap f) hq)
        (congrArg (objMap f) hr) :=
  compSpaceMap_witnessAt f _ _ _

omit a in
/-- **Splitting over a shared monad after a map.** If the classes of retracts of the identity
split at the right adjoint of the second adjunction and the images of the bar diagrams have
colimits, then those of the right adjoint of the first split after the map. -/
theorem splitsAt_map_of_shared_monad (hX : IsCompleteNFoldSegal X) (hZ : IsCompleteNFoldSegal Z)
    (hB : Canon.IsInjectivelyFibrant Z) (aL aP : adjunctionShape ⟶ X)
    (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) {z P u : X.Obj}
    (hzL : objMap aL two = z) (huL : objMap aL one = u) (hP : objMap aP two = P)
    (huP : objMap aP one = u)
    (hsplit : SplitsRetractsAt (fun _ => True) (rightArrow aP huP hP))
    (hcol : ∀ GR : moduleShape ⟶ Z,
      monadToRightModule ≫ rightModuleIncl ≫ GR = monadToAdjunction ≫ aP ≫ f →
      leftModuleIncl ≫ GR = leftModuleIncl ≫ moduleToAdjunction ≫ aL ≫ f →
      targetObject (Set.mem_univ 2) GR = objMap f u →
      ∀ h : HasEnds (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR) (objMap f z) (objMap f u),
        ∃ c, IsColimitOf barConeIncl (coherentNat.ofNatTrans (arrowsLift _ h)) c)
    (e : hoCat.mk (rightArrow aL huL hzL) ⟶ hoCat.mk (rightArrow aL huL hzL))
    (he : IsIdRetractClass e) :
    SplitsAt ((hoCat.map (homSpaceMap f z u)).map e) := by
  refine Exists.elim (exists_idRetract_of_letter hX aL aP hμ hzL huL hP huP e he) fun b hb => ?_
  refine Exists.elim (hsplit b hb.1) fun R hR => ?_
  refine Exists.elim hR fun p hR => ?_
  refine Exists.elim hR fun s hs => ?_
  have hμ' : monadToAdjunction ≫ aL ≫ f = monadToAdjunction ≫ aP ≫ f := by
    rw [← Category.assoc, hμ, Category.assoc]
  have hgP := objMap_homSpaceMap_segArrow f aP 1 2 (by decide) hP huP
  have hgL := objMap_homSpaceMap_segArrow f aL 1 2 (by decide) hzL huL
  let G := hoCat.map (homSpaceMap f P u)
  let jP : G.obj (hoCat.mk (rightArrow aP huP hP)) ≅ hoCat.mk (rightArrow (aP ≫ f)
      (congrArg (objMap f) huP) (congrArg (objMap f) hP)) := eqToIso (congrArg hoCat.mk hgP)
  let jL : (hoCat.map (homSpaceMap f z u)).obj (hoCat.mk (rightArrow aL huL hzL)) ≅
      hoCat.mk (rightArrow (aL ≫ f) (congrArg (objMap f) huL) (congrArg (objMap f) hzL)) :=
    eqToIso (congrArg hoCat.mk hgL)
  have hsp : (G.map s ≫ jP.hom) ≫ jP.inv ≫ G.map p = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp, hs.2.1, G.map_id]
  have hps : (jP.inv ≫ G.map p) ≫ G.map s ≫ jP.hom = jP.inv ≫ G.map b ≫ jP.hom := by
    rw [Category.assoc, ← G.map_comp_assoc, hs.2.2]
  have key := whiskerLeft_map_eq hX hZ f hb.2
    (objMap_compSpaceMap_triWitness f aP 0 1 2 (by decide) (by decide) huP hP huP)
    (objMap_compSpaceMap_triWitness f aL 0 1 2 (by decide) (by decide) huL hzL huL)
    (objMap_homSpaceMap_segArrow f aP 0 1 (by decide) huP hP)
    (objMap_homSpaceMap_segArrow f aL 0 1 (by decide) huL hzL)
    hgP hgL (objMap_homSpaceMap_segArrow f aL 0 2 (by decide) huL huL)
    (compFirst_triWitness (aP ≫ f) 0 1 2 _ _ _ _ _)
    (compSecond_triWitness (aP ≫ f) 0 1 2 _ _ _ _ _)
    ((compComposite_triWitness (aP ≫ f) 0 1 2 _ _ _ _ _).trans (letterArrow_eq hμ'
      (congrArg (objMap f) huL) (congrArg (objMap f) huP)))
    (compFirst_triWitness (aL ≫ f) 0 1 2 _ _ _ _ _)
    (compSecond_triWitness (aL ≫ f) 0 1 2 _ _ _ _ _)
    (compComposite_triWitness (aL ≫ f) 0 1 2 _ _ _ _ _)
    (ψ := (jP.inv ≫ G.map p) ≫ G.map s ≫ jP.hom)
    (ψ' := jL.inv ≫ (hoCat.map (homSpaceMap f z u)).map e ≫ jL.hom)
    (hps.trans rfl) rfl
  refine Exists.elim (exists_exact_splitting hB hZ (aL ≫ f) (aP ≫ f) hμ'
    (congrArg (objMap f) hzL) (congrArg (objMap f) huL) (congrArg (objMap f) hP)
    (congrArg (objMap f) huP) (R := objMap (homSpaceMap f P u) R) (G.map s ≫ jP.hom)
    (jP.inv ≫ G.map p) hsp (jL.inv ≫ (hoCat.map (homSpaceMap f z u)).map e ≫ jL.hom) key hcol)
    fun c hc => ?_
  refine Exists.elim hc fun π hc => ?_
  refine Exists.elim hc fun ι hι => ?_
  have h : SplitsAt (jL.inv ≫ (hoCat.map (homSpaceMap f z u)).map e ≫ jL.hom) :=
    ⟨c, π, ι, hι.1, hι.2⟩
  have h' := h.conj jL
  rwa [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] at h'

end HigherFusion.SplitColimits

end
