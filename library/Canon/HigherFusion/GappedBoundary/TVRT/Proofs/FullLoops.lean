import Canon.CobordismSingularities.Proofs.Looping.Target
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal

/-!
# Loops along fully faithful functors

The loops at the unit are arrows between two objects. So a fully faithful symmetric monoidal functor
is an equivalence on loops.

## Main results

* `RefinedNotions.OnceExtended.isWeakEquivalence_loopGammaMap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace RefinedNotions.OnceExtended

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{0} (n + 1)}

/-- A functor is fully faithful when it is so after a levelwise weak equivalence. -/
theorem fullyFaithful_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z)
    (hf : ∀ K, IsWeakEquivalence (f.app K))
    (h : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (f ≫ g) x y)) (x y : Y.Obj) :
    IsDwyerKanEquivalence (homSpaceMap g x y) := by
  have hf' := isDwyerKanEquivalence_of_forall_isWeakEquivalence f (fun K => hX.2.1 K.unop)
    (fun K => hY.2.1 K.unop) hf
  obtain ⟨x', hx⟩ := hf'.1 x
  obtain ⟨y', hy⟩ := hf'.1 y
  have e := h x' y'
  rw [homSpaceMap_comp] at e
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (@isDwyerKanEquivalence_iff_of_levelwise n)
    g hY.1 hZ.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hy)).1
      (.of_comp_left_of_isCompleteNFoldSegal (hf'.2 x' y') e (hX.1.homSpace _ _)
        (isCompleteNFoldSegal_homSpace hY _ _) (isCompleteNFoldSegal_homSpace hZ _ _))

/-- A fully faithful functor is an equivalence on the arrows between two objects. -/
theorem isWeakEquivalence_homSpaceMapOfEq {f : X ⟶ Y} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (h : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y))
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (K) :
    IsWeakEquivalence ((homSpaceMapOfEq f hx hy).app K) := by
  subst hx hy
  exact (h x y).isWeakEquivalence_app_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
    (isCompleteNFoldSegal_homSpace hY _ _) K

/-- A fully faithful functor is an equivalence on the loops at an object. -/
theorem isWeakEquivalence_iteratedLoopingMap_one {f : X ⟶ Y} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (h : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y)) {x : X.Obj}
    {y : Y.Obj} (hx : objMap f x = y) (K) : IsWeakEquivalence ((iteratedLoopingMap 1 f hx).app K) :=
  isWeakEquivalence_homSpaceMapOfEq hX hY h hx hx K

/-- **A fully faithful functor is an equivalence on loops.** -/
theorem isWeakEquivalence_loopGammaMap {A R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
    (hA : IsSymmetricMonoidalComplete A) (hR : IsSymmetricMonoidalComplete R) {r : A ⟶ R}
    (hr : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (r.app (1 : ℕ)) x y))
    {e : (A.obj (0 : ℕ)).Obj} {e' : (R.obj (0 : ℕ)).Obj}
    (he : ((r.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = e') (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopGammaMap 1 r he).app m).app K) := by
  have hA' := IsSymmetricMonoidal.loopGamma (k := 1) hA.1 e
  have hR' := IsSymmetricMonoidal.loopGamma (k := 1) hR.1 e'
  refine isWeakEquivalence_app_of_one (loopGammaMap 1 r he)
    (hA'.1 (1 : ℕ)).kanComplex_level (hR'.1 (1 : ℕ)).kanComplex_level hA'.2 hR'.2
    (fun k => ?_) m K
  exact isWeakEquivalence_iteratedLoopingMap_one (hA.2 _) (hR.2 _) hr
    (objMap_app_gammaBase_of_eq r he (1 : ℕ)) k

end RefinedNotions.OnceExtended
