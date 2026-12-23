import Canon.Bordism.Higher.PointEvaluation
import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Lemmas.HigherCat.Strictification

/-!
# A field theory as a map of diagrams

A framed field theory in a symmetric monoidal complete target is, up to paths, a map of diagrams
from the framed bordisms to a pointed injectively fibrant model of the target.

## Main results

* `HigherFusion.Arm.exists_theory_model`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord

noncomputable section

namespace HigherFusion.Arm

variable {n : ℕ}

/-- **A field theory is a map of diagrams out of the framed bordisms, up to paths.** -/
theorem exists_theory_model {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hD : IsSymmetricMonoidalComplete D)
    (Z : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) D).Obj) :
    ∃ (P : Canon.GammaSpace.{0} (n + 1)) (u : D ⟶ ofGammaSpace P)
      (f : Canon.PBordFr (n + 1) ⟶ P),
      P.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ Canon.IsInjectivelyFibrant P ∧
        (∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l))) ∧
        (∀ m K, IsWeakEquivalence ((u.app m).app K)) ∧
        ∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
          (p : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K) _⦋0⦌),
          SSet.π₀.mk ((f.app (⟨m⟩, K)).app (op ⦋0⦌)
              ((framedRestrict (n + 1) m K).app (op ⦋0⦌) p)) =
            SSet.π₀.mk (((u.app m).app K).app (op ⦋0⦌)
              ((coherentHom.evalAt
                (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ)
                (F := Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)))
                (G := Functor.uncurry.obj D) ((m, K) : SegalGamma × _) p).app (op ⦋0⦌) Z)) := by
  have hY := Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1)
  obtain ⟨B, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  let R := symmMonoidalFun.resolution D
  have hDs := CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace hD
  have kR : ∀ p, SSet.KanComplex ((toGammaSpace R).obj p) := fun p ↦
    show SSet.KanComplex (((symmMonoidalFun.resolution D).obj _).obj p.2) from inferInstance
  have hu : Canon.IsLevelwiseWeakEquivalence
      (toGammaSpaceMap (symmMonoidalFun.resolutionUnit D)) := fun p ↦
    (isWeakEquivalence_iff _).2
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app D _ p.2)
  have hR : (toGammaSpace R).IsSymmetricMonoidalCompleteNFoldSegalSpace :=
    ⟨hDs.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hu kR, fun m ↦
      (hDs.isComplete m).of_levelwise
        (F := (Functor.curry.map (toGammaSpaceMap (symmMonoidalFun.resolutionUnit D))).app
          (Canon.SegalGamma.mk m))
        (fun K ↦ hu (Canon.SegalGamma.mk m, K)) fun K ↦ kR (Canon.SegalGamma.mk m, K)⟩
  obtain ⟨P, j, hj, hP, hPs, h0⟩ := hR.exists_pointed_model
  obtain ⟨s, hs⟩ := exists_toGammaSpaceMap_eq (A := R) (B := ofGammaSpace P)
    (j ≫ (toGammaSpaceOfGammaSpace P).inv)
  have hsw : ∀ m K, IsWeakEquivalence ((s.app m).app K) := fun m K ↦ by
    have e := congrArg (fun t ↦ t.app (toCanonGamma.obj m, K)) hs
    refine Eq.mpr (congrArg IsWeakEquivalence e) ?_
    have := ((toGammaSpaceOfGammaSpace P).app (toCanonGamma.obj m, K)).isIso_inv
    exact ((isWeakEquivalence_iff _).1 (hj _)).comp (@isWeakEquivalence_of_isIso _ _ _ this)
  obtain ⟨g, -, hg, -⟩ := exists_extension_of_isCompletion (framedComparison (n + 1))
    (Functor.whiskerLeft toCanonGamma (Functor.curry.map η))
    (isWeakEquivalence_framedComparison_app (n + 1))
    (fun m => ⟨isNFoldSegal_of_canon (hY.isNFold m),
      isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
      isDwyerKanEquivalence_of_universal (hη.level m)⟩)
    (T := ofGammaSpace P) (fun m ↦ hPs.isComplete m)
    (isInjectivelyFibrant_of_iso (toGammaSpaceOfGammaSpace P).symm hP)
    (symmMonoidalFun.strictify Z ≫ s)
  refine ⟨P, symmMonoidalFun.resolutionUnit D ≫ s,
    η ≫ (toGammaSpaceOfGammaSpace B).inv ≫ toGammaSpaceMap g ≫ (toGammaSpaceOfGammaSpace P).hom,
    hPs, hP, h0, fun m K ↦ (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app D m K).comp
      (hsw m K), fun m K p ↦ ?_⟩
  have e := congrArg (SSet.mapπ₀ ((s.app m).app K)) (symmMonoidalFun.π₀_mk_strictify Z m K p)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact (Canon.IsHomotopic.π₀_mk_eq (hg m K) p).trans e

end HigherFusion.Arm

end
