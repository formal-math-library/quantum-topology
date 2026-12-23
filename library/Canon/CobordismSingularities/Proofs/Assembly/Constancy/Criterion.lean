import Canon.CobordismProgram.DomainWall.Proofs.Constancy

/-!
# Essential constancy from framed objects

When every object of a globular functor on Segal's category comes, up to a path, from a tuple
each entry of which is, up to a path, the image of a framed object under some map out of the
framed bordisms, the symmetric monoidal functors out of it form an `∞`-groupoid: maps out of the
framed bordisms send objects to fully dualizable ones.

## Main results

* `CobordismSingularities.Constancy.isSentToFullyDualizable_of_framed`
* `CobordismSingularities.Constancy.isEssentiallyConstant_of_framedObjects`
-/

open CategoryTheory Simplicial Opposite HigherBord
open CobordismProgram.Powers (IsSentToFullyDualizable pointedForm objectsAt)

noncomputable section

namespace CobordismSingularities.Constancy

variable {N : ℕ} {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)}

/-- The image of a framed object is sent to fully dualizable objects. -/
theorem isSentToFullyDualizable_of_framed (ι : PBordFrGamma (N + 1) (N + 1) ⟶ A)
    (q : HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma (N + 1) (N + 1)).obj (1 : ℕ))) :
    IsSentToFullyDualizable (A := A)
      (((ι.app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) q) := by
  intro B hB G
  obtain ⟨D, j, -, hD, hd, hland⟩ := CobordismGeneral.DualPart.exists_framedPart B hB
  let G' := ι ≫ G
  obtain ⟨t, ht⟩ := hland (HigherCat.symmMonoidalFun.ofNatTrans G') (1 : ℕ)
    (op (HigherCat.zeroIndex (N + 1))) q
  exact ⟨D, j, t, hD.1, hd,
    (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2
      (congrArg SSet.π₀.mk (ht.trans (HigherCat.coherentNat.evalAt_ofNatTrans _ _ _)))⟩

/-- **Essential constancy from framed objects.** -/
theorem isEssentiallyConstant_of_framedObjects
    (hglob : ∀ (m : HigherCat.SegalGamma) (i : Fin (N + 1)) (k : Fin (N + 1) → SimplexCategory),
      HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ A.obj m))
    {L : Type*} (ι : L → (PBordFrGamma (N + 1) (N + 1) ⟶ A))
    (hobj : ∀ x : (A.obj (1 : ℕ)).Obj,
      ∃ (m : ℕ) (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1)
      (y : ((pointedForm A).obj (objectsAt (N + 1) m)) _⦋0⦌),
      SSet.π₀.mk x = SSet.π₀.mk (((pointedForm A).map
        ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) ∧
      ∀ β, ∃ (x' : L) (q : HigherCat.NUpleSimplicialSpace.Obj
          ((PBordFrGamma (N + 1) (N + 1)).obj (1 : ℕ))),
        SSet.π₀.mk (((pointedForm A).map ((Canon.SegalGamma.proj m β, 𝟙 _) :
          objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) = SSet.π₀.mk
          ((((ι x').app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) q))
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant (HigherCat.symmMonoidalFun A C) := by
  refine CobordismProgram.Powers.isEssentiallyConstant_symmMonoidalFun_of_fullyDualizable
    hglob (fun x => ?_) C hC
  obtain ⟨m, u, y, e, hy⟩ := hobj x
  refine ⟨m, u, y, e, fun β => ?_⟩
  obtain ⟨x', q, hq⟩ := hy β
  exact CobordismProgram.Wall.isSentToFullyDualizable_congr N hq.symm
    (isSentToFullyDualizable_of_framed (ι x') q)

end CobordismSingularities.Constancy
