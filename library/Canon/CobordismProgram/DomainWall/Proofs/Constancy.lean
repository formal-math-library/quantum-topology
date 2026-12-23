import Canon.CobordismGeneral.DualPart.Proofs.FramedPart
import Canon.CobordismProgram.DomainWall.Proofs.Globular
import Canon.CobordismProgram.DomainWall.Proofs.Objects
import Canon.CobordismProgram.Powers.Proofs.Constancy

/-!
# The theories with a domain wall form an `∞`-groupoid

Every object of the bordisms with a domain wall comes from the pair of its parts on the two
sides, each of which is a framed object put on its side. Theories of framed bordisms take
objects to fully dualizable ones, so maps out of the bordisms with a domain wall do as well, and
the symmetric monoidal functors out of them are essentially constant.

## Main results

* `CobordismProgram.Wall.isSentToFullyDualizable_sideInclusion`
* `CobordismProgram.Wall.isEssentiallyConstant_symmMonoidalFun_pBordFrWallGamma`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open HigherCat (zeroIndex NUpleSimplicialSpace.Obj)
open CobordismLow (Opens.fieldBord Opens.fieldBord_map_apply)
open CobordismLow.Powers (mem_fullyDualizableClasses)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Powers (IsSentToFullyDualizable pointedForm objectsAt)

noncomputable section

namespace CobordismProgram.Wall

variable (n : ℕ)

/-- A framed object put on one side is sent to fully dualizable objects. -/
theorem isSentToFullyDualizable_sideInclusion {c : ℝ} (hc : c ≠ 0)
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌) :
    IsSentToFullyDualizable (A := PBordFrWallGamma n (n + 1))
      ((((PBordFrWallGamma.sideInclusion n (n + 1) c hc).app (1 : ℕ)).app
        (op (zeroIndex (n + 1)))).app (op ⦋0⦌) q) := by
  intro B hB G
  obtain ⟨D, ι, -, hD, hd, hland⟩ := CobordismGeneral.DualPart.exists_framedPart B hB
  let G' := PBordFrWallGamma.sideInclusion n (n + 1) c hc ≫ G
  obtain ⟨t, ht⟩ := hland (HigherCat.symmMonoidalFun.ofNatTrans G') (1 : ℕ)
    (op (zeroIndex (n + 1))) q
  exact ⟨D, ι, t, hD.1, hd,
    (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2
      (congrArg SSet.π₀.mk (ht.trans (HigherCat.coherentNat.evalAt_ofNatTrans _ _ _)))⟩

/-- The condition only depends on the component of the object. -/
theorem isSentToFullyDualizable_congr
    {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (n + 1)}
    {x y : (A.obj (1 : ℕ)).Obj} (e : SSet.π₀.mk x = SSet.π₀.mk y)
    (h : IsSentToFullyDualizable x) : IsSentToFullyDualizable y := fun B hB G ↦ by
  refine (mem_fullyDualizableClasses hB _).1 (Eq.mp (congrArg
    (· ∈ CobordismLow.Powers.fullyDualizableClasses B) ?_)
      ((mem_fullyDualizableClasses hB _).2 (h B hB G)))
  have := congrArg (SSet.mapπ₀ ((G.app (1 : ℕ)).app (op (zeroIndex (n + 1))))) e
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this

/-- A map of labels takes a pair to the families with the new labels, up to paths. -/
theorem exists_π₀_mk_toWallSide_map
    (y : ((pointedForm (PBordFrWallGamma n (n + 1))).obj (objectsAt (n + 1) 2)) _⦋0⦌)
    (w : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n 2)) _⦋0⦌)
    (e : SSet.π₀.mk (((toWallSide n).app (objectIdx n 2)).app (op ⦋0⦌) y) = SSet.π₀.mk w)
    (u : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1) :
    ∃ v : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n 1)) _⦋0⦌,
      SSet.π₀.mk (((toWallSide n).app (objectIdx n 1)).app (op ⦋0⦌)
        (((pointedForm (PBordFrWallGamma n (n + 1))).map
          ((u, 𝟙 _) : objectsAt (n + 1) 2 ⟶ objectsAt (n + 1) 1)).app (op ⦋0⦌) y)) =
        SSet.π₀.mk v ∧
      (v.1 : ObjectFamily n 1 ⦋0⦌) = StructuredFamily.reindex (w.1 : ObjectFamily n 2 ⦋0⦌)
        u.toFun (fun _ ↦ OrderHom.id) (𝟙 _) := by
  let uH : objectIdx n 2 ⟶ objectIdx n 1 :=
    (HigherCat.Bridge.fromCanonGamma.map u, 𝟙 (op (zeroIndex (n + 1))))
  let f := (sideSub (wallSide n)).toDiagram.map uH
  refine ⟨f.app (op ⦋0⦌) w, ?_, ?_⟩
  · have e' := congrArg (SSet.mapπ₀ f) e
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
    refine Eq.trans (congrArg SSet.π₀.mk ?_) e'
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((toWallSide n).naturality uH) (op ⦋0⦌)) y
    exact h
  · refine (Opens.fieldBord_map_apply uH w.1).trans ?_
    exact congrArg (fun u' : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 ↦
      StructuredFamily.reindex (w.1 : ObjectFamily n 2 ⦋0⦌) u'.toFun (fun _ ↦ OrderHom.id) (𝟙 _))
      (HigherCat.Bridge.toCanonGamma_map_fromCanonGamma u)

/-- **The theories with a domain wall form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_symmMonoidalFun_pBordFrWallGamma
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (n + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant
      (HigherCat.symmMonoidalFun (PBordFrWallGamma n (n + 1)) C) := by
  refine Powers.isEssentiallyConstant_symmMonoidalFun_of_fullyDualizable
    (isEssentiallyConstant_freeze_pBordFrWallGamma n) (fun x ↦ ?_) C hC
  obtain ⟨w, hw, hsign⟩ :=
    exists_split (((toWallSide n).app (objectIdx n 1)).app (op ⦋0⦌) x)
  obtain ⟨y, hy⟩ := (isWeakEquivalence_toWallSide_app n (objectIdx n 2)).bijective_mapπ₀.2
    (SSet.π₀.mk w)
  obtain ⟨y, rfl⟩ := y.mk_surjective
  have hmap := exists_π₀_mk_toWallSide_map n y w ((SSet.mapπ₀_mk _ y).symm.trans hy)
  refine ⟨2, foldSides, y, ?_, fun β ↦ ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hmap foldSides
    refine ((isWeakEquivalence_toWallSide_app n (objectIdx n 1)).bijective_mapπ₀.1 ?_).symm
    exact (SSet.mapπ₀_mk _ _).trans ((hv.trans
      (congrArg SSet.π₀.mk (Subtype.ext (hv'.trans hw)))).trans (SSet.mapπ₀_mk _ _).symm)
  · obtain ⟨v, hv, hv'⟩ := hmap (Canon.SegalGamma.proj 2 β)
    obtain ⟨q, hq⟩ := exists_π₀_mk_eq_sideInclusion (sideSign_ne_zero β) _ v hv
      (fun p hp ↦ hsign β p (hv' ▸ hp))
    exact isSentToFullyDualizable_congr n hq.symm
      (isSentToFullyDualizable_sideInclusion n (sideSign_ne_zero β) q)

end CobordismProgram.Wall
