/-
The targets of a theory lifted to the next universe and of its truncation.
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Inclusion
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Lifted
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.HomAdjoints

/-!
# The target of a lifted theory

A theory with values in a small 3-category `A` is lifted to the next universe before its loops are
taken.  The strict models of the lifted theory have their values in a resolution of the lift of `A`,
which is levelwise equivalent to this lift, so it is as complete, as monoidal and as adjointable as
`A`, and so are its loops.

## Main statements

* `FurtherProofs.TVRT.π₀_mk_strictify_liftedTheory`: the components of the values.
* `FurtherProofs.TVRT.isSymmetricMonoidal_truncationTarget`,
  `FurtherProofs.TVRT.admitsAdjoints_truncationTarget`: the target of the truncation is symmetric
  monoidal and has adjoints.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
  HigherBord HigherFusion
open CobordismLurie (liftGamma)

noncomputable section

namespace FurtherProofs.TVRT

universe v

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The values of a lifted theory are those of the theory. -/
theorem π₀_mk_strictify_liftedTheory (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj)
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((((symmMonoidalFun.strictify (liftedTheory Z)).app (1 : ℕ)).app k).app (op ⦋0⦌)
      (ULift.up p)) =
    SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit (liftGamma.{1} A)).app (1 : ℕ)).app k).app
      (op ⦋0⦌) (ULift.up ((symmMonoidalFun.evalAt A k p).app (op ⦋0⦌) Z))) :=
  symmMonoidalFun.π₀_mk_strictify (liftedTheory Z) (1 : ℕ) k (ULift.up p)

/-- The target of the strict models of lifted theories is complete. -/
theorem isCompleteNFoldSegal_liftedTarget (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    IsCompleteNFoldSegal ((symmMonoidalFun.resolution (liftGamma.{1} A)).obj (1 : ℕ)) :=
  isCompleteNFoldSegal_resolution (A := liftGamma.{1} A)
    (CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hA)

/-- Resolutions of symmetric monoidal targets are symmetric monoidal. -/
theorem isSymmetricMonoidal_resolution {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}
    (hD : IsSymmetricMonoidal D) : IsSymmetricMonoidal (symmMonoidalFun.resolution D) :=
  (isSymmetricMonoidal_iff_of_levelwise (symmMonoidalFun.resolutionUnit D)
    (fun m k => (hD.1 m).1.kanComplex_obj 0 k.unop) (fun _ _ => inferInstance)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app D)).1 hD

/-- The target of the truncation of a theory with symmetric monoidal target is symmetric
monoidal. -/
theorem isSymmetricMonoidal_truncationTarget (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
    IsSymmetricMonoidal (truncationTarget emptyBordBase (liftedTheory Z)) :=
  IsSymmetricMonoidal.loopGamma (k := 1) (isSymmetricMonoidal_resolution
    (CobordismLurie.AnyUniverse.isSymmetricMonoidal_liftGamma.{1} hA)) _

/-- Adjoints of 2-morphisms pass from a small 3-category to one equivalent to its lift. -/
theorem admitsAdjoints_of_lift {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {Y : NUpleSimplicialSpace.{1} 3} (hY : IsCompleteNFoldSegal Y) (φ : liftedUple X ⟶ Y)
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) (h : AdmitsAdjoints 2 X) : AdmitsAdjoints 2 Y := by
  have hL := CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hX
  have h' : AdmitsAdjointCells ((liftedUple X).cells 2) := fun f => by
    have hf := CobordismLurie.RecursiveAdjoints.isAdjointable_cells hL (by norm_num)
      (CobordismLurie.AnyUniverse.admitsAdjoints_uliftFunctor.{1} h) f
    obtain ⟨ω, hω, e, -⟩ := hf.exists_right
    obtain ⟨ω', hω', e', -⟩ := hf.exists_left
    exact ⟨⟨ω, hω, e⟩, ω', hω', e'⟩
  exact ((admitsAdjointCells_cells_iff 2 φ (fun k => hL.2.1 k.unop) (fun k => hY.2.1 k.unop) hφ).1
    h').admitsAdjoints fun k => hY.2.1 k.unop

/-- The loops in a complete `Γ`-object with adjoints of 2-morphisms have adjoints of 1-morphisms. -/
theorem admitsAdjoints_loopGamma {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)}
    (hD : IsCompleteNFoldSegal (D.obj (1 : ℕ))) (h : AdmitsAdjoints 2 (D.obj (1 : ℕ)))
    (e : (D.obj (0 : ℕ)).Obj) : AdmitsAdjoints 1 ((loopGamma 1 D e).obj (1 : ℕ)) :=
  RelativeLoops.admitsAdjoints_arrows hD one_pos one_lt_two h _ _

/-- The target of the truncation of a theory whose target has adjoints has adjoints for
1-morphisms. -/
theorem admitsAdjoints_truncationTarget (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (hd : HasAdjoints (A.obj (1 : ℕ))) (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
    AdmitsAdjoints 1 ((truncationTarget emptyBordBase (liftedTheory Z)).obj (1 : ℕ)) :=
  admitsAdjoints_loopGamma (isCompleteNFoldSegal_liftedTarget hA)
    (admitsAdjoints_of_lift hA (isCompleteNFoldSegal_liftedTarget hA)
      ((symmMonoidalFun.resolutionUnit (liftGamma.{1} A)).app (1 : ℕ))
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ))
      (hd 2 two_pos (by norm_num))) _

end FurtherProofs.TVRT
